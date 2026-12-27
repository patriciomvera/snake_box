import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s37591 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 70926620958785) (lf 8707854084876131860516) (lf 57349)) (node (lf 1008911880453079196) (lf 783718703467708456) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 4228243487) (lf 7822194189957278826520) (lf 4228243487) (lf 4228243487)) (node (lf 1153045214564942032) (lf 120955406614536) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 92919001325701) (lf 3260709) (lf 8191345257408394657840) (lf 92919001325701)) (node (lf 92919941079177) (lf 1135014321366990912) (lf 92919941079177) (lf 92919941079177)) (node (lf 127557309112518) (lf 9298023790048298139676) (lf 127557309112518) (lf 127557309112518)) (node (lf 16712016101) (lf 120955675049996) (lf 16712016101) (lf 16712016101))) (node (node (lf 14429642887) (lf 3211615) (lf 14429642887) (lf 14429642887)) (node (lf 1071961176664227982) (lf 95667980976156) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16376365269) (lf 963880282963492908) (lf 16376365269) (lf 16376365269)) (node (lf 17248936169) (lf 127552879132686) (lf 17248936169) (lf 17248936169))) (node (node (lf 846764701413228684) (lf 13087653934) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 138001528627387) (lf 125356405981236) (lf 138001528627387) (lf 138001528627387)) (node (lf 139103053717661) (lf 1144030867007455316) (lf 139103053717661) (lf 139103053717661)) (node (lf 17114833147) (lf 129753110380576) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 1597573) (lf 17249050849) (lf 120958896275516) (lf 1597573)) (node (lf 95119098552483) (lf 837764098019508268) (lf 95119098552483) (lf 95119098552483)) (node (lf 70922862567473) (lf 7822284261949826400280) (lf 70922862567473) (lf 70922862567473)) (node (lf 59930162520101) (lf 122054918258696) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 1155085) (lf 3391797) (lf 140750776959046) (lf 1155085)) (node (lf 8560118009301034123400) (lf 1008923970718318603) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1794243) (lf 8264898036627138740254) (lf 1794243) (lf 1794243)) (node (lf 16846266603) (lf 129751768203276) (lf 16846266603) (lf 16846266603))) (node (node (lf 32437673631771) (lf 3309929) (lf 32437673631771) (lf 32437673631771)) (node (lf 12953460909) (lf 102265185058846) (lf 12953460909) (lf 12953460909)) (node (lf 8120967255) (lf 9298276000423524368428) (lf 8120967255) (lf 8120967255)) (node (lf 1153052362330144976) (lf 90170288537626) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 88521357615247) (lf 15033983072) (lf 88521357615247) (lf 88521357615247)) (node (lf 68723570860077) (lf 14228717652) (lf 68723570860077) (lf 68723570860077)) (node (lf 105784551419033653416149022) (lf 9150548947436481200212) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 68727329366109) (lf 8117459193125526880288) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 106501) (lf 3293449) (lf 130855172161606) (lf 106501)) (node (lf 8412526040113556504708) (lf 864786795295408174) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 141300197728417) (lf 8265105198911463276568) (lf 141300197728417) (lf 141300197728417)) (node (lf 1099008067021611172) (lf 9445795890026731372552) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 96217938911367) (lf 3408193) (lf 140753058660456) (lf 96217938911367)) (node (lf 130304007577765) (lf 1135032463510175844) (lf 130304007577765) (lf 130304007577765)) (node (lf 6375989319) (lf 9371810772940340330536) (lf 6375989319) (lf 6375989319)) (node (lf 139104127639725) (lf 8560289126291302236172) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 8043618172539877081226) (lf 3252619) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1396149973103722518) (lf 117659019165736) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 6376087579) (lf 1026930678283665460) (lf 6376087579) (lf 6376087579)) (node (lf 2007157) (lf 8117360110635189665818) (lf 2007157) (lf 2007157))) (node (node (lf 8191210140627843104918) (lf 1008913529116033048) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115557187741) (lf 136353804124246) (lf 106115557187741) (lf 106115557187741)) (node (lf 1144036915530088606) (lf 9372063005305799114848) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 139104664395965) (lf 9445795903220870905888) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 10134560903) (lf 3227925) (lf 130857722298476) (lf 10134560903)) (node (lf 1384489) (lf 954870335869190202) (lf 1384489) (lf 1384489)) (node (lf 1859779) (lf 8264916049926136627228) (lf 1859779) (lf 1859779)) (node (lf 1071983720075411622) (lf 87970325725196) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 10182981046451145162756) (lf 3178833) (lf 8560289163674697580624) (lf 10182981046451145162756)) (node (lf 34637904994319) (lf 94568200896536) (lf 34637904994319) (lf 34637904994319)) (node (lf 15101206729) (lf 9371972902526925963304) (lf 15101206729) (lf 15101206729)) (node (lf 110621361574202983892762670) (lf 8781388847497343172622) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 51129505521677) (lf 3408255) (lf 51129505521677) (lf 51129505521677)) (node (lf 12953526453) (lf 136350985551916) (lf 12953526453) (lf 12953526453)) (node (lf 12839492374438441861204) (lf 1117002671636545600) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16443547861) (lf 8560280126788628873242) (lf 16443547861) (lf 16443547861))) (node (node (lf 10625756950164884652056) (lf 1116978478823964700) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 139100905971869) (lf 6641530511643681980440) (lf 139100905971869) (lf 139100905971869)) (node (lf 53332555735073) (lf 6936696422425988169736) (lf 53332555735073) (lf 53332555735073)) (node (lf 140203773386943) (lf 8117360116132747804708) (lf 140203773386943) (lf 140203773386943))))) (node (node (node (node (lf 90119) (lf 141304359002361) (lf 8781650068370359042084) (lf 90119)) (node (lf 15235063971) (lf 878307491728326696) (lf 15235063971) (lf 15235063971)) (node (lf 12953575583) (lf 9297933715856727310360) (lf 12953575583) (lf 12953575583)) (node (lf 1153045214564843680) (lf 130851011411976) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 756688309476966532) (lf 3457321) (lf 108864268189756) (lf 756688309476966532)) (node (lf 97318121808009) (lf 117661167542358) (lf 97318121808009) (lf 97318121808009)) (node (lf 127557309112456) (lf 1117002669220626460) (lf 127557309112456) (lf 127557309112456)) (node (lf 136904835899561) (lf 130851279847436) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 3825475609) (lf 3342687) (lf 3825475609) (lf 3825475609)) (node (lf 35737416622121) (lf 13423050780) (lf 35737416622121) (lf 35737416622121)) (node (lf 47834326425623) (lf 1135017068803883052) (lf 47834326425623) (lf 47834326425623)) (node (lf 17248936113) (lf 8191246159524894654478) (lf 17248936113) (lf 17248936113))) (node (node (lf 990895282651873420) (lf 13087752250) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1126004373065261210) (lf 116560715481146) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 9298167940976811344028) (lf 1117010368754810966) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 17114816747) (lf 103364830920736) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 1597575) (lf 17249018049) (lf 130854501072956) (lf 1597575)) (node (lf 125906229436579) (lf 954857688331354156) (lf 125906229436579) (lf 125906229436579)) (node (lf 96716463925156082222497824) (lf 954873082366558232) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 13134604255219359170596) (lf 140746616209416) (lf 13134604255219359170596) (lf 13134604255219359170596))) (node (node (lf 9887652997285959254020) (lf 3424567) (lf 140751448047696) (lf 9887652997285959254020)) (node (lf 26941055082509) (lf 1035951072684589152) (lf 26941055082509) (lf 26941055082509)) (node (lf 1925259) (lf 9150539910550412492830) (lf 1925259) (lf 1925259)) (node (lf 1941613) (lf 8781541968785162420236) (lf 1941613) (lf 1941613))) (node (node (lf 102815008792731) (lf 3309933) (lf 102815008792731) (lf 102815008792731)) (node (lf 4094074917) (lf 123155906297886) (lf 4094074917) (lf 4094074917)) (node (lf 6510256153) (lf 1008916279371497518) (lf 6510256153) (lf 6510256153)) (node (lf 1153052362061512880) (lf 96767358402586) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 122606352326807) (lf 16644137080) (lf 122606352326807) (lf 122606352326807)) (node (lf 68723839311925) (lf 15436677222) (lf 68723839311925) (lf 68723839311925)) (node (lf 123710025195679) (lf 8486511196778003169364) (lf 123710025195679) (lf 123710025195679)) (node (lf 114852675792889672121417788) (lf 9445624766435030515744) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 11074084997) (lf 3244301) (lf 127557308317776) (lf 11074084997)) (node (lf 6912548903) (lf 1035935128356700206) (lf 6912548903) (lf 6912548903)) (node (lf 7121298999747529801888) (lf 9298167903037351002136) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 57731273252903) (lf 84671790792716) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 783713206178758790) (lf 3162439) (lf 8191345269503022563398) (lf 783713206178758790)) (node (lf 103915460010125) (lf 1144040762276560998) (lf 103915460010125) (lf 103915460010125)) (node (lf 6375989263) (lf 1035937876733116456) (lf 6375989263) (lf 6375989263)) (node (lf 16980484301) (lf 9445777877827245113356) (lf 16980484301) (lf 16980484301))) (node (node (lf 33537319477275) (lf 3449251) (lf 33537319477275) (lf 33537319477275)) (node (lf 1564839) (lf 136350717116456) (lf 1564839) (lf 1564839)) (node (lf 14832853147) (lf 9298167918430513791028) (lf 14832853147) (lf 14832853147)) (node (lf 8121131061) (lf 8117414153830718210074) (lf 8121131061) (lf 8121131061))) (node (node (lf 1318945) (lf 1144021517937393688) (lf 1318945) (lf 1318945)) (node (lf 139100906021045) (lf 126458870415456) (lf 139100906021045) (lf 139100906021045)) (node (lf 70925010329693) (lf 78074452492296) (lf 70925010329693) (lf 70925010329693)) (node (lf 9445872513900345000124) (lf 1343524) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 11208351879) (lf 3162395) (lf 8707709976285125509168) (lf 11208351879)) (node (lf 57727649128485) (lf 1144016569262653498) (lf 57727649128485) (lf 57727649128485)) (node (lf 12027736546106338197510) (lf 8264925057125391384604) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 66527500754985) (lf 8560009903114404757516) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 10182981059645553180676) (lf 3293521) (lf 9445732885811436437596) (lf 10182981059645553180676)) (node (lf 97318524477583) (lf 105563317338136) (lf 97318524477583) (lf 97318524477583)) (node (lf 14698586323) (lf 9372080988917983051816) (lf 14698586323) (lf 14698586323)) (node (lf 17114718439) (lf 108861181181966) (lf 17114718439) (lf 17114718439))) (node (node (lf 6241624093) (lf 3309953) (lf 6241624093) (lf 6241624093)) (node (lf 12953526441) (lf 105564793733166) (lf 12953526441) (lf 12953526441)) (node (lf 12839492374438441811996) (lf 8412724209487914467392) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 8658034793) (lf 9445732849527552720922) (lf 8658034793) (lf 8658034793))) (node (node (lf 88521357631641) (lf 1135014318951071772) (lf 88521357631641) (lf 88521357631641)) (node (lf 9298023808194401697948) (lf 8264843990133075312664) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 8657838113) (lf 90169080578056) (lf 8657838113) (lf 8657838113)) (node (lf 1153061708313116862) (lf 103365099356196) (lf 1153061708313116862) (lf 1153061708313116862))))) (node (node (node (node (lf 286739) (lf 17249067257) (lf 108863462883376) (lf 286739)) (node (lf 55528357437477) (lf 1008913530189774888) (lf 55528357437477) (lf 55528357437477)) (node (lf 17114325179) (lf 7084360455804573614104) (lf 17114325179) (lf 17114325179)) (node (lf 15504023779) (lf 8560081958509419560968) (lf 15504023779) (lf 15504023779))) (node (node (lf 900812294652502150) (lf 3506479) (lf 129754989428796) (lf 900812294652502150)) (node (lf 128104447385737) (lf 138551887888451) (lf 128104447385737) (lf 128104447385737)) (node (lf 745539) (lf 9150593952646429409308) (lf 745539) (lf 745539)) (node (lf 136904835670185) (lf 8560081960708442816524) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 88520954929289) (lf 3457381) (lf 88520954929289) (lf 88520954929289)) (node (lf 1369129474381430824) (lf 125354795368476) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 122609976533143) (lf 8412679162496524402732) (lf 122609976533143) (lf 122609976533143)) (node (lf 15906709681) (lf 9445723835731228196878) (lf 15906709681) (lf 15906709681))) (node (node (lf 34636831121435) (lf 1638595) (lf 34636831121435) (lf 34636831121435)) (node (lf 35738222026805) (lf 138550948364346) (lf 35738222026805) (lf 35738222026805)) (node (lf 1826911) (lf 1117015866312949856) (lf 1826911) (lf 1826911)) (node (lf 16846119099) (lf 108862389141536) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1335443) (lf 3162371) (lf 1802332) (lf 1335443)) (node (lf 125906229469349) (lf 1026927928967725100) (lf 125906229469349) (lf 125906229469349)) (node (lf 96718788228420168508112928) (lf 1135017067461705752) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 134706081112293) (lf 9445669789237164769288) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 918828891447050372) (lf 3391803) (lf 130856648556636) (lf 918828891447050372)) (node (lf 59926672416781) (lf 1135030259721961539) (lf 59926672416781) (lf 59926672416781)) (node (lf 14027432077) (lf 8412490009113151242280) (lf 14027432077) (lf 14027432077)) (node (lf 1639370194860933164) (lf 8560226075896518934540) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 120409073885339) (lf 3244399) (lf 120409073885339) (lf 120409073885339)) (node (lf 134702859460773) (lf 139648580960286) (lf 134702859460773) (lf 134702859460773)) (node (lf 1549291054145634328) (lf 8264979113515059462196) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 1666398940121808978) (lf 114359544709146) (lf 1666398940121808978) (lf 1666398940121808978))) (node (node (lf 87421577519247) (lf 17046790270) (lf 87421577519247) (lf 87421577519247)) (node (lf 33538661785629) (lf 117661971955796) (lf 33538661785629) (lf 33538661785629)) (node (lf 140202699612375) (lf 9298185950421209350228) (lf 140202699612375) (lf 140202699612375)) (node (lf 139105067180221) (lf 8707854082677108604960) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 1006706695) (lf 3162383) (lf 127558113624156) (lf 1006706695)) (node (lf 11342766215) (lf 878307492533633076) (lf 11342766215) (lf 11342766215)) (node (lf 9445602264933327044768) (lf 900812294920142876) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 131407277777095) (lf 7305604284502109274124) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 14161207443) (lf 3293511) (lf 8707863110767084290118) (lf 14161207443)) (node (lf 846773498580074636) (lf 1144050654123114616) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 184724396580942) (lf 8412670153098246389800) (lf 184724396580942) (lf 184724396580942)) (node (lf 9298226494919463764140) (lf 84671925010446) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 6241361947) (lf 3219847) (lf 6241361947) (lf 6241361947)) (node (lf 1515577) (lf 98967589650476) (lf 1515577) (lf 1515577)) (node (lf 14698569883) (lf 9298023806540972556346) (lf 14698569883) (lf 14698569883)) (node (lf 7852564533) (lf 122056126218266) (lf 7852564533) (lf 7852564533))) (node (node (lf 35736342749209) (lf 878296495806578716) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115557138605) (lf 126459138850916) (lf 106115557138605) (lf 106115557138605)) (node (lf 6510338081) (lf 8707502788712033533960) (lf 6510338081) (lf 6510338081)) (node (lf 2089087) (lf 122056797306916) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1122313) (lf 3326235) (lf 122057602613296) (lf 1122313)) (node (lf 57727649128457) (lf 963877535526600768) (lf 57727649128457) (lf 57727649128457)) (node (lf 963880284776317062) (lf 7084360458003596869660) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1621361843598311464) (lf 6493992581253686394892) (lf 1621361843598311464) (lf 1621361843598311464))) (node (node (lf 10268893331) (lf 3277145) (lf 8707908159957497610334) (lf 10268893331)) (node (lf 131403519221903) (lf 123155503644696) (lf 131403519221903) (lf 131403519221903)) (node (lf 14698569875) (lf 9297969755648862617644) (lf 14698569875) (lf 14698569875)) (node (lf 131407411994799) (lf 96766553096206) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 121506840682651) (lf 10469531676) (lf 121506840682651) (lf 121506840682651)) (node (lf 16711622825) (lf 123156980039726) (lf 16711622825) (lf 16711622825)) (node (lf 139103053766869) (lf 9298276011418640646208) (lf 139103053766869) (lf 139103053766869)) (node (lf 140754200461496) (lf 90170691190816) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 123705863954585) (lf 864777999202385950) (lf 123705863954585) (lf 123705863954585)) (node (lf 1564735) (lf 7822131139562495524888) (lf 1564735) (lf 1564735)) (node (lf 123710025212065) (lf 7674584199774221926408) (lf 123710025212065) (lf 123710025212065)) (node (lf 70927023841377) (lf 108862657576996) (lf 70927023841377) (lf 70927023841377))))) (node (node (node (node (lf 1106053) (lf 141304358772929) (lf 129754184122416) (lf 1106053)) (node (lf 88255274414894044227608610) (lf 1144021519011135528) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1581121) (lf 7084387477402337886232) (lf 1581121) (lf 1581121)) (node (lf 15504007331) (lf 8781496930589865377800) (lf 15504007331) (lf 15504007331))) (node (node (lf 221195) (lf 3260721) (lf 122059079008326) (lf 221195)) (node (lf 6789194545579406164104) (lf 1008922877850550356) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1679555) (lf 9150611967044938924060) (lf 1679555) (lf 1679555)) (node (lf 8255283307) (lf 114358605185036) (lf 8255283307) (lf 8255283307))) (node (node (lf 101165338640520) (lf 3457383) (lf 101165338640520) (lf 101165338640520)) (node (lf 11879702697) (lf 92369580261406) (lf 11879702697) (lf 11879702697)) (node (lf 122060220711062) (lf 9298167914032467279916) (lf 122060220711062) (lf 122060220711062)) (node (lf 17248886993) (lf 6936696432321592819738) (lf 17248886993) (lf 17248886993))) (node (node (lf 52229017165839) (lf 14362894422) (lf 52229017165839) (lf 52229017165839)) (node (lf 33539064504365) (lf 123158187999296) (lf 33539064504365) (lf 33539064504365)) (node (lf 69825498701855) (lf 1117019164847833190) (lf 69825498701855) (lf 69825498701855)) (node (lf 68727732019293) (lf 127554087092256) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 1089541) (lf 3178761) (lf 1949806) (lf 1089541)) (node (lf 6641602578041397330052) (lf 1135001673426501676) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 106115557171377) (lf 8412670144302153367576) (lf 106115557171377) (lf 106115557171377)) (node (lf 1099008067021611234) (lf 8707863076682223829000) (lf 1099008067021611234) (lf 1099008067021611234))) (node (node (lf 9961593097067773902854) (lf 3309885) (lf 130856782774366) (lf 9961593097067773902854)) (node (lf 59927477723149) (lf 1144037459110920259) (lf 59927477723149) (lf 59927477723149)) (node (lf 5436465223) (lf 8264979106917989695528) (lf 5436465223) (lf 5436465223)) (node (lf 15906726117) (lf 8560280119092047478796) (lf 15906726117) (lf 15906726117))) (node (node (lf 6862900449933387776138) (lf 3342703) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 134152768102564) (lf 102265856147496) (lf 134152768102564) (lf 134152768102564)) (node (lf 6376104027) (lf 8265006135112823734324) (lf 6376104027) (lf 6376104027)) (node (lf 2056419) (lf 130852219371546) (lf 2056419) (lf 2056419))) (node (node (lf 122606218043535) (lf 109961363521547) (lf 122606218043535) (lf 122606218043535)) (node (lf 95507501207548606221221916) (lf 138552693194836) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 1144037465621479638) (lf 9371954913417183887446) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 141304224653501) (lf 8781650066171335786528) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1543626759) (lf 3293455) (lf 129757271130206) (lf 1543626759)) (node (lf 11745419399) (lf 1026927929504596020) (lf 11745419399) (lf 11745419399)) (node (lf 680003) (lf 9150341751067296202780) (lf 680003) (lf 680003)) (node (lf 1071984270166999238) (lf 8781343810401557757964) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 5704491033) (lf 3244363) (lf 9445795924111591833670) (lf 5704491033)) (node (lf 1062952877763625100) (lf 1144052856904466556) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 22549364817) (lf 8412724196293774934056) (lf 22549364817) (lf 22549364817)) (node (lf 13503584176538450182222) (lf 87970459942926) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 2214830093) (lf 3441021) (lf 2214830093) (lf 2214830093)) (node (lf 4362543145) (lf 116559775957036) (lf 4362543145) (lf 4362543145)) (node (lf 68725987057749) (lf 9150539925943575281722) (lf 68725987057749) (lf 68725987057749)) (node (lf 16712114357) (lf 140747824168986) (lf 16712114357) (lf 16712114357))) (node (node (lf 53328528777241) (lf 954848888547205148) (lf 53328528777241) (lf 53328528777241)) (node (lf 139101174472877) (lf 139654620758136) (lf 139101174472877) (lf 139101174472877)) (node (lf 6510321745) (lf 8559982879317617229832) (lf 6510321745) (lf 6510321745)) (node (lf 14093884496544365527102) (lf 6936768495413189017636) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 9740061028098481635332) (lf 3244321) (lf 8191246178216592326704) (lf 9740061028098481635332)) (node (lf 89464347826474012186542088) (lf 1035935129564659776) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 128107132035271) (lf 7084387479601361141788) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638257865) (lf 103363488743436) (lf 15638257865) (lf 15638257865))) (node (node (lf 10671546515) (lf 3277149) (lf 10671546515) (lf 10671546515)) (node (lf 1071961176731410598) (lf 139648178307096) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 134155184283858) (lf 9150449846254446313516) (lf 134155184283858) (lf 134155184283858)) (node (lf 16040960233) (lf 8117414147233648443406) (lf 16040960233) (lf 16040960233))) (node (node (lf 103914654638221) (lf 13087604776) (lf 103914654638221) (lf 103914654638221)) (node (lf 1414164371881811994) (lf 105565196386356) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 139103322218709) (lf 1008922878186094676) (lf 139103322218709) (lf 139103322218709)) (node (lf 8523849851) (lf 114359947362336) (lf 8523849851) (lf 8523849851))) (node (node (lf 123708011454621) (lf 1134993976845107230) (lf 123708011454621) (lf 123708011454621)) (node (lf 8523358271) (lf 7895963151853741735960) (lf 8523358271) (lf 8523358271)) (node (lf 141302345474257) (lf 9445471630853560107016) (lf 141302345474257) (lf 141302345474257)) (node (lf 70927023611969) (lf 127554355527716) (lf 70927023611969) (lf 70927023611969)))))) (node (node (node (node (node (lf 155653) (lf 14167680482238421467232) (lf 8781641061171104284708) (lf 155653)) (node (lf 1008911880453079192) (lf 878297596123529256) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 8523341855) (lf 8264916047727113371672) (lf 8523341855) (lf 8523341855)) (node (lf 1013431976714698912) (lf 122054918258696) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 110511187370117) (lf 3326245) (lf 8560280138883256778800) (lf 110511187370117)) (node (lf 97318121824393) (lf 1144019867797536832) (lf 97318121824393) (lf 97318121824393)) (node (lf 114362699792520) (lf 9371810766343270563868) (lf 114362699792520) (lf 114362699792520)) (node (lf 15638241481) (lf 122055186694156) (lf 15638241481) (lf 15638241481))) (node (node (lf 7895918115861830975622) (lf 3244383) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1450033) (lf 98966515908636) (lf 1450033) (lf 1450033)) (node (lf 1761367) (lf 1008916279237279788) (lf 1761367) (lf 1761367)) (node (lf 16040927441) (lf 129751902421006) (lf 16040927441) (lf 16040927441))) (node (node (lf 990879889489084556) (lf 12080734260) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 138001394393243) (lf 138550545711156) (lf 138001394393243) (lf 138001394393243)) (node (lf 139103053652125) (lf 1008923977697722454) (lf 139103053652125) (lf 139103053652125)) (node (lf 16980599019) (lf 130852622024736) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1138823) (lf 17249050817) (lf 122058407919676) (lf 1138823)) (node (lf 99517145063587) (lf 864785695783780396) (lf 99517145063587) (lf 99517145063587)) (node (lf 70922862567457) (lf 8265006119719660945432) (lf 70922862567457) (lf 70922862567457)) (node (lf 59930430971941) (lf 127552476479496) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 1206980094170578948) (lf 3473717) (lf 120960238452816) (lf 1206980094170578948)) (node (lf 8560118009301034107016) (lf 1008923977362178134) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1925315) (lf 8265006123018195828766) (lf 1925315) (lf 1925315)) (node (lf 16040943843) (lf 130851279847436) (lf 16040943843) (lf 16040943843))) (node (node (lf 85232590831888008332066826) (lf 3178861) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953460905) (lf 105563719991326) (lf 12953460905) (lf 12953460905)) (node (lf 6510272537) (lf 9372062976718496792620) (lf 6510272537) (lf 6510272537)) (node (lf 1153052362330144944) (lf 90170288537626) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 105014166282395) (lf 15301959780) (lf 105014166282395) (lf 105014166282395)) (node (lf 68723570860061) (lf 14362935382) (lf 68723570860061) (lf 68723570860061)) (node (lf 105785658228184424664121374) (lf 9298122900026426048596) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 68726792364093) (lf 8191246169420499304480) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 2483134469) (lf 3326217) (lf 140750776959046) (lf 2483134469)) (node (lf 8412526040113757855876) (lf 878307492130979886) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 106115288670369) (lf 9150548914451132366872) (lf 106115288670369) (lf 106115288670369)) (node (lf 1892455) (lf 5903597691702104670220) (lf 1892455) (lf 1892455))) (node (node (lf 86871016292486) (lf 3440961) (lf 130857722298476) (lf 86871016292486)) (node (lf 103915728511117) (lf 1144039662764933220) (lf 103915728511117) (lf 103915728511117)) (node (lf 7449731143) (lf 954873083440300072) (lf 7449731143) (lf 7449731143)) (node (lf 16980484325) (lf 8781650055176219508748) (lf 16980484325) (lf 16980484325))) (node (node (lf 1286173) (lf 3375481) (lf 1286173) (lf 1286173)) (node (lf 1564857) (lf 123156577386536) (lf 1564857) (lf 1564857)) (node (lf 14967087323) (lf 7896161325630509187124) (lf 14967087323) (lf 14967087323)) (node (lf 8389599349) (lf 8191147086930162090010) (lf 8389599349) (lf 8389599349))) (node (node (lf 8191210140627843104910) (lf 1116999920173121560) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 139101174472891) (lf 138552827412566) (lf 139101174472891) (lf 139101174472891)) (node (lf 1843297) (lf 9372081019704308629600) (lf 1843297) (lf 1843297)) (node (lf 139104127525053) (lf 9445804910420125663264) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 11208302727) (lf 3277077) (lf 140753327095916) (lf 11208302727)) (node (lf 22542605918217) (lf 1008913531397734458) (lf 22542605918217) (lf 22542605918217)) (node (lf 1630279) (lf 9297933718055750565916) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 7305631306099873546252) (lf 1908841) (lf 1908841))) (node (node (lf 10182981059645553180690) (lf 3211601) (lf 9445732879214366670928) (lf 10182981059645553180690)) (node (lf 61026184060943) (lf 95667712540696) (lf 61026184060943) (lf 61026184060943)) (node (lf 123159329734856) (lf 9371981909726180720680) (lf 123159329734856) (lf 123159329734856)) (node (lf 16040943847) (lf 96766553096206) (lf 16040943847) (lf 16040943847))) (node (node (lf 51131384602653) (lf 3441023) (lf 51131384602653) (lf 51131384602653)) (node (lf 12416622761) (lf 138550008840236) (lf 12416622761) (lf 12416622761)) (node (lf 12839366271999406669852) (lf 1135017070146060352) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 16443547829) (lf 9445723842328297963546) (lf 16443547829) (lf 16443547829))) (node (node (lf 10625756967207516225564) (lf 1116978477548462108) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 139100905906333) (lf 7084252369413516525592) (lf 139100905906333) (lf 139100905906333)) (node (lf 70925010313249) (lf 87970057289736) (lf 70925010313249) (lf 70925010313249)) (node (lf 1153061709118554334) (lf 8191147092427720228900) (lf 1153061709118554334) (lf 1153061709118554334))))) (node (node (node (node (lf 155655) (lf 17249067261) (lf 9445732855025110859812) (lf 155655)) (node (lf 124255955353763) (lf 109964250382376) (lf 124255955353763) (lf 124255955353763)) (node (lf 17114341567) (lf 9371720692151699734552) (lf 17114341567) (lf 17114341567)) (node (lf 1153045214430625952) (lf 140746616209416) (lf 1153045214430625952) (lf 1153045214430625952))) (node (node (lf 900803497552822404) (lf 3522857) (lf 120958896275516) (lf 900803497552822404)) (node (lf 128104984289445) (lf 125357748936804) (lf 128104984289445) (lf 128104984289445)) (node (lf 745551) (lf 7896161312436369653788) (lf 745551) (lf 745551)) (node (lf 16712016073) (lf 140746884644876) (lf 16712016073) (lf 16712016073))) (node (node (lf 270361) (lf 3514795) (lf 270361) (lf 270361)) (node (lf 35737416605737) (lf 116558702215196) (lf 35737416605737) (lf 35737416605737)) (node (lf 12617996332616565440534) (lf 8265096202707324796972) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16040730801) (lf 8560226076996030562318) (lf 16040730801) (lf 16040730801))) (node (node (lf 990895282853224588) (lf 12886040640) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 137451571470490) (lf 123157785346106) (lf 137451571470490) (lf 137451571470490)) (node (lf 9298167940976811278492) (lf 1144031966519083094) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 17114816731) (lf 8117414157129253093408) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 1204363) (lf 141303956119745) (lf 140750105870396) (lf 1204363)) (node (lf 99517413531813) (lf 1008900883859898412) (lf 99517413531813) (lf 99517413531813)) (node (lf 96718788228421268288241712) (lf 963880281621315608) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 13134604257418382426148) (lf 8117504215927661133832) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 112711552835717) (lf 3473719) (lf 122060555403356) (lf 112711552835717)) (node (lf 59926672416805) (lf 1117015862219309152) (lf 59926672416805) (lf 59926672416805)) (node (lf 1053962173263921290) (lf 8412724190796216795166) (lf 1053962173263921290) (lf 1053962173263921290)) (node (lf 68726792478765) (lf 9445624755439914237964) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 120407194837147) (lf 3342701) (lf 120407194837147) (lf 120407194837147)) (node (lf 11363716799950966136868) (lf 125354929586206) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 8120868889) (lf 8265096203806836424750) (lf 8120868889) (lf 8120868889)) (node (lf 1153051262549885104) (lf 103364428267546) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 105014166282383) (lf 16644595832) (lf 105014166282383) (lf 105014166282383)) (node (lf 35738221912093) (lf 16644636792) (lf 35738221912093) (lf 35738221912093)) (node (lf 140202833862871) (lf 9150593983432754987092) (lf 140202833862871) (lf 140202833862871)) (node (lf 114852675792886373586534460) (lf 9445669802431304302624) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 11074117765) (lf 3260685) (lf 130855843250256) (lf 11074117765)) (node (lf 6912598055) (lf 1116999921649516590) (lf 6912598055) (lf 6912598055)) (node (lf 9445602264933595545776) (lf 9371954879332323426328) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 13208364209916567371814) (lf 6493947545257412608012) (lf 13208364209916567371814) (lf 13208364209916567371814))) (node (node (lf 1204243) (lf 3211591) (lf 8781641079862801956934) (lf 1204243)) (node (lf 130304812884133) (lf 1135043454868357240) (lf 130304812884133) (lf 130304812884133)) (node (lf 7449731087) (lf 1117002670025932840) (lf 7449731087) (lf 7449731087)) (node (lf 16980484269) (lf 9445795892225754628108) (lf 16980484269) (lf 16980484269))) (node (node (lf 51129505521691) (lf 3473785) (lf 51129505521691) (lf 51129505521691)) (node (lf 1564823) (lf 138549740404776) (lf 1564823) (lf 1564823)) (node (lf 14967070931) (lf 7822284280641524072506) (lf 14967070931) (lf 14967070931)) (node (lf 8389566565) (lf 8781496940485470027802) (lf 8389566565) (lf 8389566565))) (node (node (lf 18144022470681) (lf 878288799225069596) (lf 18144022470681) (lf 18144022470681)) (node (lf 103916399599773) (lf 136354475212896) (lf 103916399599773) (lf 103916399599773)) (node (lf 53332690051105) (lf 78074452492296) (lf 53332690051105) (lf 53332690051105)) (node (lf 9445872513899808129212) (lf 108862657576996) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 13355835527) (lf 3195163) (lf 108863462883376) (lf 13355835527)) (node (lf 31338833158153) (lf 1144021520219095098) (lf 31338833158153) (lf 31338833158153)) (node (lf 127008023060679) (lf 9150368772665060474908) (lf 127008023060679) (lf 127008023060679)) (node (lf 66527500738601) (lf 8781370831999322030092) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1237015) (lf 3342673) (lf 9445777921807710224476) (lf 1237015)) (node (lf 131403519221927) (lf 13423018008) (lf 131403519221927) (lf 131403519221927)) (node (lf 14295916691) (lf 6862999537914772619308) (lf 14295916691) (lf 14295916691)) (node (lf 16040911023) (lf 114358739402766) (lf 16040911023) (lf 16040911023))) (node (node (lf 51131384569869) (lf 10201686040) (lf 51131384569869) (lf 51131384569869)) (node (lf 12953526425) (lf 13423198254) (lf 12953526425) (lf 12953526425)) (node (lf 123709890978005) (lf 9150593972437638709312) (lf 123709890978005) (lf 123709890978005)) (node (lf 13872528070710125199416) (lf 9445777885523826507802) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 106113677910173) (lf 1144000076588236828) (lf 106113677910173) (lf 106113677910173)) (node (lf 9298023808194401632412) (lf 9150287705672744402968) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 70925010214945) (lf 6493992579054663139336) (lf 70925010214945) (lf 70925010214945)) (node (lf 1148555359906676926) (lf 7305757420083579682852) (lf 1148555359906676926) (lf 1148555359906676926))))) (node (node (node (node (lf 548883) (lf 141304358969537) (lf 114361021104176) (lf 548883)) (node (lf 55528894308389) (lf 1035935127954047016) (lf 55528894308389) (lf 55528894308389)) (node (lf 12819226783) (lf 8412526029114077249560) (lf 12819226783) (lf 12819226783)) (node (lf 15772459235) (lf 103363220307976) (lf 15772459235) (lf 15772459235))) (node (node (lf 900812294652502148) (lf 3178801) (lf 130854501072956) (lf 900812294652502148)) (node (lf 101716705222793) (lf 138551888470140) (lf 101716705222793) (lf 101716705222793)) (node (lf 876611) (lf 9298167905236374257692) (lf 876611) (lf 876611)) (node (lf 9150634525732254580904) (lf 103363488743436) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 101715631349897) (lf 3539301) (lf 101715631349897) (lf 101715631349897)) (node (lf 1369129474381414440) (lf 136349911810076) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 122060220809414) (lf 8412724198492798189612) (lf 122060220809414) (lf 122060220809414)) (node (lf 17248919761) (lf 9445732842930482954254) (lf 17248919761) (lf 17248919761))) (node (node (lf 52229017165851) (lf 14228217940) (lf 52229017165851) (lf 52229017165851)) (node (lf 35738222026797) (lf 13423345728) (lf 35738222026797) (lf 35738222026797)) (node (lf 69825498701915) (lf 1135030264822464608) (lf 69825498701915) (lf 69825498701915)) (node (lf 9372081034554964132026) (lf 114359947362336) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 1597587) (lf 3318163) (lf 1818718) (lf 1597587)) (node (lf 99517413499013) (lf 1035935128222482476) (lf 99517413499013) (lf 99517413499013)) (node (lf 106115691421857) (lf 1144024266716463128) (lf 106115691421857) (lf 106115691421857)) (node (lf 130307766132901) (lf 8191345235418162102280) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 918828892453707914) (lf 3473723) (lf 140752253354076) (lf 918828892453707914)) (node (lf 33538124849165) (lf 1135030264486920288) (lf 33538124849165) (lf 33538124849165)) (node (lf 15906611405) (lf 7822203205952626606120) (lf 15906611405) (lf 15906611405)) (node (lf 1639378441399517228) (lf 8707800028486463782924) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 102815008776339) (lf 3260783) (lf 102815008776339) (lf 102815008776339)) (node (lf 103366442524836) (lf 94569274638376) (lf 103366442524836) (lf 103366442524836)) (node (lf 1549304248956272664) (lf 9297996781644673400884) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 2056437) (lf 120956614574106) (lf 2056437) (lf 2056437))) (node (node (lf 105014032031887) (lf 17047249022) (lf 105014032031887) (lf 105014032031887)) (node (lf 68723570810925) (lf 123159530176596) (lf 68723570810925) (lf 68723570810925)) (node (lf 122610245099679) (lf 8412724221582542372950) (lf 122610245099679) (lf 122610245099679)) (node (lf 139105067049149) (lf 9445723845626832846880) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 1543577607) (lf 3211535) (lf 129757136912476) (lf 1543577607)) (node (lf 15503532199) (lf 954870335466537012) (lf 15503532199) (lf 15503532199)) (node (lf 9445602263833815416992) (lf 8264898035527627112476) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 128108608413863) (lf 7674539165976971395084) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 14161240211) (lf 3342663) (lf 8781695123058330501190) (lf 14161240211)) (node (lf 1062952877965025444) (lf 1144050653250650179) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 22549241934) (lf 9150539916047970631720) (lf 22549241934) (lf 22549241934)) (node (lf 1957999) (lf 8117261024846317568014) (lf 1957999) (lf 1957999))) (node (node (lf 33537051025421) (lf 3375485) (lf 33537051025421) (lf 33537051025421)) (node (lf 4362543157) (lf 102266124582956) (lf 4362543157) (lf 4362543157)) (node (lf 16846119067) (lf 1135017069743407162) (lf 16846119067) (lf 16846119067)) (node (lf 16980582645) (lf 127553684439066) (lf 16980582645) (lf 16980582645))) (node (node (lf 53328528793625) (lf 837755301926486044) (lf 53328528793625) (lf 53328528793625)) (node (lf 106115557138589) (lf 136354743648356) (lf 106115557138589) (lf 106115557138589)) (node (lf 70925010329681) (lf 6051225685288554807304) (lf 70925010329681) (lf 70925010329681)) (node (lf 70927023726687) (lf 127554355527716) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 9740061028098481635332) (lf 3490079) (lf 127555160834096) (lf 9740061028098481635332)) (node (lf 89462576903014139050622984) (lf 1008911878976176192) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1035937878814244998) (lf 900818891990007836) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1621361843598295080) (lf 90169349013516) (lf 1621361843598295080) (lf 1621361843598295080))) (node (node (lf 10671562903) (lf 3178845) (lf 8781713150650979549278) (lf 10671562903)) (node (lf 131403384938639) (lf 125354526933016) (lf 131403384938639) (lf 131403384938639)) (node (lf 8043744303020015894674) (lf 7084387488397454164012) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 140203773485231) (lf 8191147080333092323342) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 103914386186381) (lf 13087506460) (lf 103914386186381) (lf 103914386186381)) (node (lf 16711622809) (lf 126455514972206) (lf 16711622809) (lf 16711622809)) (node (lf 121510733455517) (lf 9372062987713613070400) (lf 121510733455517) (lf 121510733455517)) (node (lf 136905574121656) (lf 96767761055776) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 123708011454623) (lf 109961767116830) (lf 123708011454623) (lf 123708011454623)) (node (lf 4362592315) (lf 6346436649659320827928) (lf 4362592315) (lf 4362592315)) (node (lf 141302345490641) (lf 8117306057544056471560) (lf 141302345490641) (lf 141302345490641)) (node (lf 70927023841345) (lf 114360215797796) (lf 70927023841345) (lf 70927023841345))))) (node (node (node (node (lf 1138821) (lf 17249050873) (lf 140749300564016) (lf 1138821)) (node (lf 88255274378863047984037892) (lf 783720902490964012) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 35738356162593) (lf 7822257240352062128152) (lf 35738356162593) (lf 35738356162593)) (node (lf 15772442787) (lf 108860778528776) (lf 15772442787) (lf 15772442787))) (node (node (lf 1155211) (lf 3309873) (lf 127556637229126) (lf 1155211)) (node (lf 8560118009301034123428) (lf 1117009268907638868) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1794253) (lf 9150620974244193681436) (lf 1794253) (lf 1794253)) (node (lf 8255299691) (lf 120955675049996) (lf 8255299691) (lf 8255299691))) (node (node (lf 828750302635278472) (lf 3539303) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12953460911) (lf 94568603549726) (lf 12953460911) (lf 12953460911)) (node (lf 6510272597) (lf 9371954890327439704108) (lf 6510272597) (lf 6510272597)) (node (lf 17248886961) (lf 87971265249306) (lf 17248886961) (lf 17248886961))) (node (node (lf 52228882915343) (lf 15033171979) (lf 52228882915343) (lf 52228882915343)) (node (lf 33539064504349) (lf 136352327729216) (lf 33539064504349) (lf 33539064504349)) (node (lf 69825364451359) (lf 1135043458961997944) (lf 69825364451359) (lf 69825364451359)) (node (lf 70926889492573) (lf 129753110380576) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 872488965) (lf 3211529) (lf 2097280) (lf 872488965)) (node (lf 8412526040113757855906) (lf 1135014320024813612) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 106115557171361) (lf 9150539907251877609496) (lf 106115557171361) (lf 106115557171361)) (node (lf 1062977070778040484) (lf 9445732839631948070920) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 9961593105863866925062) (lf 3326269) (lf 140752387571806) (lf 9961593105863866925062)) (node (lf 11068532865974057410596) (lf 1144037463741677664) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 6376005711) (lf 900825489865179176) (lf 6376005711) (lf 6376005711)) (node (lf 16980484331) (lf 8707854071681992327180) (lf 16980484331) (lf 16980484331))) (node (node (lf 8043492070650799079562) (lf 3482023) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 134153036538020) (lf 105564391079976) (lf 134153036538020) (lf 134153036538020)) (node (lf 6241869851) (lf 9298023803242437673012) (lf 6241869851) (lf 6241869851)) (node (lf 2056403) (lf 140747824168986) (lf 2056403) (lf 2056403))) (node (node (lf 122608365592719) (lf 109961364463640) (lf 122608365592719) (lf 122608365592719)) (node (lf 95509714830349899516968988) (lf 139652204838996) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1008928926708973726) (lf 9150621011627589025888) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 141304224522429) (lf 9445732852826087604256) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 2617368583) (lf 3326223) (lf 130856782774366) (lf 2617368583)) (node (lf 15503581351) (lf 1116999922052169780) (lf 15503581351) (lf 15503581351)) (node (lf 811075) (lf 6641602571436743295004) (lf 811075) (lf 811075)) (node (lf 1071984270166999206) (lf 9445426597056309575692) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 5704687641) (lf 3260747) (lf 9445804931310846591046) (lf 5704687641)) (node (lf 8707709976289488437388) (lf 85772107743256) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 123709085556937) (lf 9150593959243499175976) (lf 123709085556937) (lf 123709085556937)) (node (lf 13503516619794991923246) (lf 90169483231246) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 4093911069) (lf 3539325) (lf 4093911069) (lf 4093911069)) (node (lf 4362543129) (lf 117659287601196) (lf 4362543129) (lf 4362543129)) (node (lf 53332555767837) (lf 9298167921729048674362) (lf 53332555767837) (lf 53332555767837)) (node (lf 16980549861) (lf 8117504225823265783834) (lf 16980549861) (lf 16980549861))) (node (node (lf 53330676293661) (lf 1008892087766876188) (lf 53330676293661) (lf 53330676293661)) (node (lf 139101174472861) (lf 139654889193596) (lf 139101174472861) (lf 139101174472861)) (node (lf 8657838173) (lf 9445426594857286320136) (lf 8657838173) (lf 8657838173)) (node (lf 141304358887647) (lf 96768029491236) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1188972293469052932) (lf 3277089) (lf 8117504237917893689392) (lf 1188972293469052932)) (node (lf 89464347826477860678582280) (lf 1116998270033264704) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 114912455614601) (lf 9297996768450533867548) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638257833) (lf 1146892) (lf 15638257833) (lf 15638257833))) (node (node (lf 14429642899) (lf 3293533) (lf 14429642899) (lf 14429642899)) (node (lf 1071953480082833550) (lf 86871887822876) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14765695186) (lf 9298023798844391161900) (lf 14765695186) (lf 14765695186)) (node (lf 17248936173) (lf 108861181181966) (lf 17248936173) (lf 17248936173))) (node (node (lf 121506840682637) (lf 11543863340) (lf 121506840682637) (lf 121506840682637)) (node (lf 1414197357364871227) (lf 116560312827956) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 123709890928797) (lf 1026937276695609428) (lf 123709890928797) (lf 123709890928797)) (node (lf 8389615675) (lf 120957017227296) (lf 8389615675) (lf 8389615675))) (node (node (lf 123708011454617) (lf 1144001176099864606) (lf 123708011454617) (lf 123708011454617)) (node (lf 4228341807) (lf 8264898033328603856920) (lf 4228341807) (lf 4228341807)) (node (lf 123709890896033) (lf 96766150443016) (lf 123709890896033) (lf 123709890896033)) (node (lf 70926889590881) (lf 129753378816036) (lf 70926889590881) (lf 70926889590881)))))) (node (node (node (node (node (lf 286725) (lf 14167680482238421270592) (lf 9445723847825856102436) (lf 286725)) (node (lf 1008911880453062808) (lf 878300894658461736) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 12953575611) (lf 8412490000317058220056) (lf 12953575611) (lf 12953575611)) (node (lf 1153045214564941984) (lf 127552476479496) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 110512261111941) (lf 3375401) (lf 8707854091473201627184) (lf 110512261111941)) (node (lf 128104447402121) (lf 1144021520621748288) (lf 128104447402121) (lf 128104447402121)) (node (lf 1044949476249747592) (lf 1026930676673052700) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 15638241449) (lf 127552744914956) (lf 15638241449) (lf 15638241449))) (node (node (lf 1253401) (lf 3277151) (lf 1253401) (lf 1253401)) (node (lf 26941189365801) (lf 102265050841116) (lf 26941189365801) (lf 26941189365801)) (node (lf 6376054855) (lf 1026930677746794540) (lf 6376054855) (lf 6376054855)) (node (lf 16040927409) (lf 130851414065166) (lf 16040927409) (lf 16040927409))) (node (node (lf 990895282853224602) (lf 13087703092) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 104466222637210) (lf 105565599039546) (lf 104466222637210) (lf 104466222637210)) (node (lf 9298167940976811344076) (lf 1026938376207237206) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 16980599003) (lf 140748226822176) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 1204359) (lf 141304224555201) (lf 127555966140476) (lf 1204359)) (node (lf 125905424130211) (lf 878307491996762156) (lf 125905424130211) (lf 125905424130211)) (node (lf 70922862534705) (lf 9298023787849274884120) (lf 70922862534705) (lf 70922862534705)) (node (lf 13134604257418583777378) (lf 129751499767816) (lf 13134604257418583777378) (lf 13134604257418583777378))) (node (node (lf 1206988890263601156) (lf 3522869) (lf 127557308317776) (lf 1206988890263601156)) (node (lf 1417261) (lf 1117010368419266646) (lf 1417261) (lf 1417261)) (node (lf 1925339) (lf 954873082769211422) (lf 1925339) (lf 1925339)) (node (lf 16846282987) (lf 140746884644876) (lf 16846282987) (lf 16846282987))) (node (node (lf 85232590957988797898440714) (lf 3195245) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 864788446912544936) (lf 116558836432926) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 8120885273) (lf 9372080991117006307372) (lf 8120885273) (lf 8120885273)) (node (lf 1071986469257216176) (lf 7674584209669826576410) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 122606352326811) (lf 15302418532) (lf 122606352326811) (lf 122606352326811)) (node (lf 35738221977645) (lf 15034024032) (lf 35738221977645) (lf 35738221977645)) (node (lf 105785658228184424395685918) (lf 9371909876321398472788) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 114852675792889672658419772) (lf 8560181050895361425440) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 303109) (lf 3178765) (lf 120960238452816) (lf 303109)) (node (lf 1368103) (lf 954858784151855150) (lf 1368103) (lf 1368103)) (node (lf 141300197695649) (lf 8486511163792654336024) (lf 141300197695649) (lf 141300197695649)) (node (lf 57731273482311) (lf 78074720927756) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 95667109314694) (lf 3522881) (lf 140753327095916) (lf 95667109314694)) (node (lf 130304812916909) (lf 1117019164512288870) (lf 130304812916909) (lf 130304812916909)) (node (lf 5302181903) (lf 1008916278968844328) (lf 5302181903) (lf 5302181903)) (node (lf 15906676941) (lf 9445732841830971326476) (lf 15906676941) (lf 15906676941))) (node (node (lf 2214830107) (lf 3408249) (lf 2214830107) (lf 2214830107)) (node (lf 1515687) (lf 125355600674856) (lf 1515687) (lf 1515687)) (node (lf 14832853203) (lf 8412670159695316156468) (lf 14832853203) (lf 14832853203)) (node (lf 8121131109) (lf 8560081968405024210970) (lf 8121131109) (lf 8121131109))) (node (node (lf 8191210140627843072142) (lf 1134990678310223896) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 103916399665325) (lf 139652339056726) (lf 103916399665325) (lf 103916399665325)) (node (lf 6510338141) (lf 6493884492663606050824) (lf 6510338141) (lf 6510338141)) (node (lf 9445872513900345131228) (lf 96768029491236) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 13355786375) (lf 3293461) (lf 103365904662576) (lf 13355786375)) (node (lf 26940786663433) (lf 1116999922454822970) (lf 26940786663433) (lf 26940786663433)) (node (lf 12027736550504854511682) (lf 7822203199355556839452) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 66527500755045) (lf 8117288045344570212364) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10182981059645284696068) (lf 3244369) (lf 8560289170271767347292) (lf 10182981059645284696068)) (node (lf 11142328850567662002214) (lf 98966247473176) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 6107619411) (lf 9298275998224501112872) (lf 6107619411) (lf 6107619411)) (node (lf 17114718443) (lf 103363622961166) (lf 17114718443) (lf 17114718443))) (node (node (lf 4093878285) (lf 3539327) (lf 4093878285) (lf 4093878285)) (node (lf 12416622745) (lf 139649520484396) (lf 12416622745) (lf 12416622745)) (node (lf 12839492374438441861148) (lf 9298113881832055013440) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 16443416757) (lf 8560289133987883630618) (lf 16443416757) (lf 16443416757))) (node (node (lf 10625756967207516225560) (lf 1116999920441557020) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 7084401006900703232156) (lf 7822122132363240767512) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 8657838161) (lf 8117288043145546956808) (lf 8657838161) (lf 8657838161)) (node (lf 1153061709118554302) (lf 8707655926492527198244) (lf 1153061709118554302) (lf 1153061709118554302))))) (node (node (node (node (lf 286727) (lf 141304359002337) (lf 103365904662576) (lf 286727)) (node (lf 1351717) (lf 954870334661230632) (lf 1351717) (lf 1351717)) (node (lf 12819325103) (lf 7084333434206809341976) (lf 12819325103) (lf 12819325103)) (node (lf 6913040483) (lf 96766150443016) (lf 6913040483) (lf 6913040483))) (node (node (lf 900812293645844612) (lf 3457325) (lf 122058407919676) (lf 900812293645844612)) (node (lf 101716168319113) (lf 126457260564582) (lf 101716168319113) (lf 101716168319113)) (node (lf 876623) (lf 8265096193911231774748) (lf 876623) (lf 876623)) (node (lf 16712016041) (lf 96766418878476) (lf 16712016041) (lf 16712016041))) (node (node (lf 204809) (lf 3375461) (lf 204809) (lf 204809)) (node (lf 1369121227842879528) (lf 117658213859356) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 122609976631495) (lf 8412670155297269645356) (lf 122609976631495) (lf 122609976631495)) (node (lf 17248919785) (lf 9445669792535699652622) (lf 17248919785) (lf 17248919785))) (node (node (lf 1302559) (lf 13087801408) (lf 1302559) (lf 1302559)) (node (lf 137451705688218) (lf 125356808634426) (lf 137451705688218) (lf 137451705688218)) (node (lf 9298154428528259072156) (lf 1026943873765376096) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 17114816699) (lf 8191201133424225517600) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 1335435) (lf 17248821441) (lf 1622086) (lf 1335435)) (node (lf 95119098552453) (lf 1008900880973979692) (lf 95119098552453) (lf 95119098552453)) (node (lf 96718788228421268288241696) (lf 1008916277895102488) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 130307766132963) (lf 8191291192222633558024) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 774704907278172292) (lf 3522871) (lf 127558113624156) (lf 774704907278172292)) (node (lf 33538393350157) (lf 1117015865977405536) (lf 33538393350157) (lf 33538393350157)) (node (lf 14832771277) (lf 7822194198753371848744) (lf 14832771277) (lf 14832771277)) (node (lf 68726792429613) (lf 8117504218126684389388) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 102814874558611) (lf 3162479) (lf 102814874558611) (lf 102814874558611)) (node (lf 103916265447589) (lf 136350046027806) (lf 103916265447589) (lf 103916265447589)) (node (lf 8120967193) (lf 9150593962542034059310) (lf 8120967193) (lf 8120967193)) (node (lf 1007733) (lf 1261594) (lf 1007733) (lf 1007733))) (node (node (lf 122606352326799) (lf 16912572540) (lf 122606352326799) (lf 122606352326799)) (node (lf 68723839311917) (lf 16913072252) (lf 68723839311917) (lf 68723839311917)) (node (lf 123710025162911) (lf 9298167936022699835476) (lf 123710025162911) (lf 123710025162911)) (node (lf 141304224768221) (lf 8191345248612301635616) (lf 141304224768221) (lf 141304224768221)))) (node (node (node (lf 90169349832837) (lf 3293453) (lf 140751448047696) (lf 90169349832837)) (node (lf 11342766243) (lf 1135014320159031342) (lf 11342766243) (lf 11342766243)) (node (lf 9445602264933595545760) (lf 9372080980121890029592) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 13208337187768711561254) (lf 6936669403027247153164) (lf 13208337187768711561254) (lf 13208337187768711561254))) (node (node (lf 221203) (lf 3227975) (lf 9445723866517553774662) (lf 221203)) (node (lf 130303739076749) (lf 1135043453861691459) (lf 130303739076749) (lf 130303739076749)) (node (lf 1712209) (lf 7896161319033439420456) (lf 1712209) (lf 1712209)) (node (lf 15906480301) (lf 9445804899425009385484) (lf 15906480301) (lf 15906480301))) (node (node (lf 1946378253) (lf 3539321) (lf 1946378253) (lf 1946378253)) (node (lf 1368215) (lf 139649252048936) (lf 1368215) (lf 1368215)) (node (lf 16846151899) (lf 7896071256936496496698) (lf 16846151899) (lf 16846151899)) (node (lf 8389566549) (lf 108861986488346) (lf 8389566549) (lf 8389566549))) (node (node (lf 35736342749213) (lf 756690508633669660) (lf 35736342749213) (lf 35736342749213)) (node (lf 139100906021037) (lf 138553498501216) (lf 139100906021037) (lf 139100906021037)) (node (lf 6510338129) (lf 8190993954647226564616) (lf 6510338129) (lf 6510338129)) (node (lf 9335178535360133824700) (lf 114360215797796) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 13355901063) (lf 3244315) (lf 114361021104176) (lf 13355901063)) (node (lf 57728185999397) (lf 109964250579008) (lf 57728185999397) (lf 57728185999397)) (node (lf 127008023044231) (lf 9297942725255005323292) (lf 127008023044231) (lf 127008023044231)) (node (lf 1621361843598311524) (lf 9445453618654073847820) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 2080579607) (lf 3539287) (lf 9445795936206219739228) (lf 2080579607)) (node (lf 105015240155279) (lf 116558433779736) (lf 105015240155279) (lf 105015240155279)) (node (lf 14698602707) (lf 7084360466799689891884) (lf 14698602707) (lf 14698602707)) (node (lf 17114718383) (lf 127552879132686) (lf 17114718383) (lf 17114718383))) (node (node (lf 88521223397517) (lf 13087473688) (lf 88521223397517) (lf 88521223397517)) (node (lf 16711688377) (lf 116559910174766) (lf 16711688377) (lf 16711688377)) (node (lf 139103322218715) (lf 9298167925027583557696) (lf 139103322218715) (lf 139103322218715)) (node (lf 140754200461544) (lf 8781713113267584204826) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 123705863954589) (lf 878300893987373086) (lf 123705863954589) (lf 123705863954589)) (node (lf 9298010295745849426076) (lf 6346391613663047041048) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 123710025212113) (lf 6936714436824497684488) (lf 123710025212113) (lf 123710025212113)) (node (lf 2105473) (lf 8117414159328276348964) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 548899) (lf 17249067233) (lf 120958090969136) (lf 548899)) (node (lf 55528894341157) (lf 1116999921246863400) (lf 55528894341157) (lf 55528894341157)) (node (lf 17114325167) (lf 9150395792063801491480) (lf 17114325167) (lf 17114325167)) (node (lf 15369789603) (lf 8117414143935113560072) (lf 15369789603) (lf 15369789603))) (node (node (lf 106507) (lf 3211569) (lf 140750105870396) (lf 106507)) (node (lf 128104984289417) (lf 139651400097918) (lf 128104984289417) (lf 128104984289417)) (node (lf 876635) (lf 9371954881531346681884) (lf 876635) (lf 876635)) (node (lf 1925227) (lf 8117414146134136815628) (lf 1925227) (lf 1925227))) (node (node (lf 87971199107208) (lf 3359079) (lf 87971199107208) (lf 87971199107208)) (node (lf 11879702701) (lf 138548935098396) (lf 11879702701) (lf 11879702701)) (node (lf 122060220809366) (lf 8486511174787770613804) (lf 122060220809366) (lf 122060220809366)) (node (lf 17248919729) (lf 9445777878926756741134) (lf 17248919729) (lf 17248919729))) (node (node (lf 18144022421519) (lf 14228676692) (lf 18144022421519) (lf 18144022421519)) (node (lf 35738222026781) (lf 116561118134336) (lf 35738222026781) (lf 35738222026781)) (node (lf 69825498701911) (lf 1035953272043389028) (lf 69825498701911) (lf 69825498701911)) (node (lf 2072701) (lf 120957017227296) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1597603) (lf 3547567) (lf 1900648) (lf 1597603)) (node (lf 125906229502117) (lf 1116987274916986924) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115691323553) (lf 7896161310237346398232) (lf 106115691323553) (lf 106115691323553)) (node (lf 134705812644005) (lf 8560280116893024223240) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 7527046286980775231620) (lf 3522875) (lf 127558247841886) (lf 7527046286980775231620)) (node (lf 59927477723173) (lf 1144037459110920203) (lf 59927477723173) (lf 59927477723173)) (node (lf 14832738445) (lf 8264952085320225423400) (lf 14832738445) (lf 14832738445)) (node (lf 13429788191944845590572) (lf 9445669791436188024844) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 120407194820755) (lf 3285391) (lf 120407194820755) (lf 120407194820755)) (node (lf 1098981675520925860) (lf 95668786282536) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1549304248956256280) (lf 7822284277342989189172) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 2007267) (lf 127553684439066) (lf 2007267) (lf 2007267))) (node (node (lf 122606218076303) (lf 878294296514854936) (lf 122606218076303) (lf 122606218076303)) (node (lf 68723570810909) (lf 125358553464916) (lf 68723570810909) (lf 68723570810909)) (node (lf 140202699612319) (lf 8486511197877514797142) (lf 140202699612319) (lf 140202699612319)) (node (lf 141304224719069) (lf 8560289137286418513952) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 2617319431) (lf 3244303) (lf 130856648556636) (lf 2617319431)) (node (lf 11745419427) (lf 1008905281906409524) (lf 11745419427) (lf 11745419427)) (node (lf 1597507) (lf 8412471988117571960860) (lf 1597507) (lf 1597507)) (node (lf 131407143526599) (lf 8117261023746805940236) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 115459056910483) (lf 3162443) (lf 9445777909713082318918) (lf 115459056910483)) (node (lf 1062946280693858444) (lf 1144050657881211000) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 184724396580942) (lf 8265105207707556298792) (lf 184724396580942) (lf 184724396580942)) (node (lf 69826438324327) (lf 87970459942926) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 51129237069837) (lf 3391869) (lf 51129237069837) (lf 51129237069837)) (node (lf 3825639465) (lf 105564659515436) (lf 3825639465) (lf 3825639465)) (node (lf 9224371956933029675162) (lf 8265096210403906191418) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16712114405) (lf 129752707727386) (lf 16712114405) (lf 16712114405))) (node (node (lf 53330676293663) (lf 864776899690758172) (lf 53330676293663) (lf 53330676293663)) (node (lf 139101174472885) (lf 138553766936676) (lf 139101174472885) (lf 139101174472885)) (node (lf 53332689952801) (lf 84671522357256) (lf 53332689952801) (lf 53332689952801)) (node (lf 14093889002893577404478) (lf 129753378816036) (lf 14093889002893577404478) (lf 14093889002893577404478)))) (node (node (node (lf 1188963496369373188) (lf 3178785) (lf 129754184122416) (lf 1188963496369373188)) (node (lf 89464347826477860678582308) (lf 1008913531800387648) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 8486466154191170060422) (lf 9150395794262824747036) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128108608659657) (lf 8117306059743079727116) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 10268893319) (lf 3195229) (lf 9445804952201567518828) (lf 10268893319)) (node (lf 131404458745999) (lf 136349643374616) (lf 131404458745999) (lf 131404458745999)) (node (lf 1744981) (lf 9297996777246626889772) (lf 1744981) (lf 1744981)) (node (lf 140203773452463) (lf 8560081961807954444302) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 121506572230797) (lf 10604339230) (lf 121506572230797) (lf 121506572230797)) (node (lf 9150449853405299277976) (lf 136351119769646) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 139103053766813) (lf 9372081002112122585152) (lf 139103053766813) (lf 139103053766813)) (node (lf 140754200363192) (lf 103364830920736) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 106113677893785) (lf 954870333990141982) (lf 106113677893785) (lf 106113677893785)) (node (lf 4362592303) (lf 6420223625954293252120) (lf 4362592303) (lf 4362592303)) (node (lf 123710025113761) (lf 8191093033839028895752) (lf 123710025113761) (lf 123710025113761)) (node (lf 70927023808609) (lf 120957285662756) (lf 70927023808609) (lf 70927023808609))))) (node (node (node (node (lf 1204357) (lf 141304224751841) (lf 1540156) (lf 1204357)) (node (lf 88255274414891845003001860) (lf 878297596391964716) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 70922862583857) (lf 9371783742546483036184) (lf 70922862583857) (lf 70922862583857)) (node (lf 8634112179769926238370) (lf 114358336749576) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1171595) (lf 3326257) (lf 129755660517446) (lf 1171595)) (node (lf 8560081976655523119240) (lf 1135023667417153620) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1925325) (lf 9372062967922403770396) (lf 1925325) (lf 1925325)) (node (lf 16040960235) (lf 122055186694156) (lf 16040960235) (lf 16040960235))) (node (node (lf 101165808427144) (lf 3211625) (lf 101165808427144) (lf 101165808427144)) (node (lf 106114751766697) (lf 95668115193886) (lf 106114751766697) (lf 106114751766697)) (node (lf 8120885333) (lf 8486529189186280128556) (lf 8120885333) (lf 8120885333)) (node (lf 15638077617) (lf 8117288053041151606810) (lf 15638077617) (lf 15638077617))) (node (node (lf 86441664369572614550798358) (lf 15033524320) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 68723570860085) (lf 138551351017536) (lf 68723570860085) (lf 68723570860085)) (node (lf 69825364418591) (lf 8265105231896812109908) (lf 69825364418591) (lf 69825364418591)) (node (lf 70926889492541) (lf 130852622024736) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 73733) (lf 3227913) (lf 114362497499206) (lf 73733)) (node (lf 8412490009117514285188) (lf 1144008872681259052) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 106115557105825) (lf 9298113859841822457880) (lf 106115557105825) (lf 106115557105825)) (node (lf 1099005867797004452) (lf 9445777875628221857800) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 9961593105864873598986) (lf 3350935) (lf 129757942218856) (lf 9961593105864873598986)) (node (lf 103915728511141) (lf 1035953271707844708) (lf 103915728511141) (lf 103915728511141)) (node (lf 7449747535) (lf 8265006128515753967656) (lf 7449747535) (lf 7449747535)) (node (lf 15906726061) (lf 8781641047976964751372) (lf 15906726061) (lf 15906726061))) (node (node (lf 8043618172539944263818) (lf 3359091) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 516153) (lf 13423149096) (lf 516153) (lf 516153)) (node (lf 6376087635) (lf 954873084245606452) (lf 6376087635) (lf 6376087635)) (node (lf 1859795) (lf 6936768489915630878746) (lf 1859795) (lf 1859795))) (node (node (lf 7010483411371519295630) (lf 954870333587488792) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 106115557187765) (lf 123159664394326) (lf 106115557187765) (lf 106115557187765)) (node (lf 1144037465621479582) (lf 9298194964217533874272) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 139104664527069) (lf 9445777888822361391136) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 4764852231) (lf 3178773) (lf 140752387571806) (lf 4764852231)) (node (lf 15503515783) (lf 1135014320561684532) (lf 15503515783) (lf 15503515783)) (node (lf 1630403) (lf 6862963500321660567580) (lf 1630403) (lf 1630403)) (node (lf 1044962122311188646) (lf 87970325725196) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 5704687645) (lf 3293515) (lf 8191345275000580702288) (lf 5704687645)) (node (lf 1433647) (lf 86871619387416) (lf 1433647) (lf 1433647)) (node (lf 14027432137) (lf 9298167911833444024360) (lf 14027432137) (lf 14027432137)) (node (lf 13503584176538449985582) (lf 6493992582353198022670) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 6241394717) (lf 3359103) (lf 6241394717) (lf 6241394717)) (node (lf 8120705081) (lf 123156845821996) (lf 8120705081) (lf 8120705081)) (node (lf 68725987057693) (lf 963880284305670208) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980549845) (lf 8560226083593100328986) (lf 16980549845) (lf 16980549845))) (node (node (lf 53330676293657) (lf 1008892084880957468) (lf 53330676293657) (lf 53330676293657)) (node (lf 103915996946589) (lf 5829873772398985314328) (lf 103915996946589) (lf 103915996946589)) (node (lf 6510321697) (lf 6051252706886319079432) (lf 6510321697) (lf 6510321697)) (node (lf 141304358756543) (lf 7305703376888051138596) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 92919001325703) (lf 3326241) (lf 8191291214212866113584) (lf 92919001325703)) (node (lf 89464347826477860678565896) (lf 1116999922857476160) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 128106595147913) (lf 8265006121918684200988) (lf 128106595147913) (lf 128106595147913)) (node (lf 136904835915977) (lf 108861046964236) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10671546503) (lf 3342685) (lf 10671546503) (lf 10671546503)) (node (lf 1071961176731410574) (lf 92369446043676) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 16376307922) (lf 9371810775139363586092) (lf 16376307922) (lf 16376307922)) (node (lf 16040960209) (lf 120955809267726) (lf 16040960209) (lf 16040960209))) (node (node (lf 121508719763613) (lf 13087637548) (lf 121508719763613) (lf 121508719763613)) (node (lf 11585104751533025091610) (lf 117659824472116) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 139103322218701) (lf 1117009269243183188) (lf 139103322218701) (lf 139103322218701)) (node (lf 8523833435) (lf 122056528871456) (lf 8523833435) (lf 8523833435))) (node (node (lf 864779649745649816) (lf 774711504212951080) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 4228341791) (lf 8412471985918548705304) (lf 4228341791) (lf 4228341791)) (node (lf 141302345474209) (lf 1114120) (lf 141302345474209) (lf 141302345474209)) (node (lf 70926889590849) (lf 130852890460196) (lf 70926889590849) (lf 70926889590849)))))) (node (node (node (node (node (lf 548869) (lf 14167680482238152835136) (lf 8707863092075386617892) (lf 548869)) (node (lf 11208532131) (lf 864783496760524840) (lf 11208532131) (lf 11208532131)) (node (lf 12953575599) (lf 9150359763266782461976) (lf 12953575599) (lf 12953575599)) (node (lf 9445746397716005126304) (lf 129751499767816) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 110512261243017) (lf 3424553) (lf 8560289146082511536176) (lf 110512261243017)) (node (lf 101716705222821) (lf 116561655914580) (lf 101716705222821) (lf 101716705222821)) (node (lf 127556839325832) (lf 1035937875927810076) (lf 127556839325832) (lf 127556839325832)) (node (lf 136904835899593) (lf 129751768203276) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 2214797321) (lf 3318163) (lf 2214797321) (lf 2214797321)) (node (lf 35737416622125) (lf 105563585773596) (lf 35737416622125) (lf 35737416622125)) (node (lf 5839052823) (lf 1117002670294368300) (lf 5839052823) (lf 5839052823)) (node (lf 17248936145) (lf 140747018862606) (lf 17248936145) (lf 17248936145))) (node (node (lf 8117414157133615939724) (lf 12483387450) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 137451705696443) (lf 13423296570) (lf 137451705696443) (lf 137451705696443)) (node (lf 8265136760400524181660) (lf 1035945575461994582) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 16980598971) (lf 96767761055776) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1335431) (lf 17249018081) (lf 129754989428796) (lf 1335431)) (node (lf 99517413499043) (lf 109964250415148) (lf 99517413499043) (lf 99517413499043)) (node (lf 70922862469153) (lf 9371810764144247308312) (lf 70922862469153) (lf 70922862469153)) (node (lf 107598678076773038304280612) (lf 130851011411976) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 1206988891270258698) (lf 3359031) (lf 129756331606096) (lf 1206988891270258698)) (node (lf 33538393350181) (lf 1026943873429831776) (lf 33538393350181) (lf 33538393350181)) (node (lf 1794187) (lf 8265096195010743402526) (lf 1794187) (lf 1794187)) (node (lf 1126030764565946594) (lf 8117459182130410602508) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 87421711769747) (lf 3260781) (lf 87421711769747) (lf 87421711769747)) (node (lf 3825639461) (lf 117658348077086) (lf 3825639461) (lf 3825639461)) (node (lf 8120967253) (lf 8265006131814288850990) (lf 8120967253) (lf 8120967253)) (node (lf 1153052362329948336) (lf 8191093043734633545754) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 88521357582479) (lf 15436636262) (lf 88521357582479) (lf 88521357582479)) (node (lf 35738221977629) (lf 15302459492) (lf 35738221977629) (lf 35738221977629)) (node (lf 140202833862875) (lf 8412724220483030745172) (lf 140202833862875) (lf 140202833862875)) (node (lf 114852675792889672658288700) (lf 8707755003485306273824) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 9463472261) (lf 3195149) (lf 122059750096976) (lf 9463472261)) (node (lf 3154452519) (lf 1008913530592428078) (lf 3154452519) (lf 3154452519)) (node (lf 141300197630113) (lf 9150593950447406153752) (lf 141300197630113) (lf 141300197630113)) (node (lf 61029942616135) (lf 5903651734897633214476) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 95668115988618) (lf 3547567) (lf 140753461313646) (lf 95668115988618)) (node (lf 130304007577741) (lf 1135033563021803622) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449862223) (lf 1026930677478359080) (lf 7449862223) (lf 7449862223)) (node (lf 15906676909) (lf 8781695091172493295628) (lf 15906676909) (lf 15906676909))) (node (node (lf 18143888236557) (lf 3424633) (lf 18143888236557) (lf 18143888236557)) (node (lf 1515671) (lf 126455112319016) (lf 1515671) (lf 1515671)) (node (lf 16846135515) (lf 8265105214304626065460) (lf 16846135515) (lf 16846135515)) (node (lf 8121131093) (lf 103364428267546) (lf 8121131093) (lf 8121131093))) (node (node (lf 8191210140077751713934) (lf 1135014318682636312) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 103916399665309) (lf 125359358771296) (lf 103916399665309) (lf 103916399665309)) (node (lf 53332690051153) (lf 76974940848136) (lf 53332690051153) (lf 53332690051153)) (node (lf 9445872513900345131196) (lf 103365099356196) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 10134610055) (lf 3326229) (lf 8117414165925346115632) (lf 10134610055)) (node (lf 26940786647049) (lf 1135009370007896122) (lf 26940786647049) (lf 26940786647049)) (node (lf 12027664488512300269574) (lf 7895990175650529263644) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 57731273498665) (lf 8191075021639542636556) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 10182981059645553131524) (lf 3260753) (lf 8781650099156684619868) (lf 10182981059645553131524)) (node (lf 11142328850567594819598) (lf 102264782405656) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14430150867) (lf 9372062974519473537064) (lf 14430150867) (lf 14430150867)) (node (lf 16040943791) (lf 1163278) (lf 16040943791) (lf 16040943791))) (node (node (lf 6241361933) (lf 3211649) (lf 6241361933) (lf 6241361933)) (node (lf 16711622837) (lf 102266258800686) (lf 16711622837) (lf 16711622837)) (node (lf 12839492372788973043740) (lf 9298122889031309770816) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 9298276040562678857908) (lf 8781650062872800903194) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10625756967207516209176) (lf 1134992877333479452) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 9298023808194401697964) (lf 7895909108658213191704) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 6510223393) (lf 9445453616455050592264) (lf 6510223393) (lf 6510223393)) (node (lf 1153061709118423230) (lf 8781442902787499622436) (lf 1153061709118423230) (lf 1153061709118423230))))) (node (node (node (node (lf 548871) (lf 141304359002305) (lf 1441840) (lf 548871)) (node (lf 29140078370853) (lf 1008898684836642856) (lf 29140078370853) (lf 29140078370853)) (node (lf 12819325087) (lf 7822203197156533583896) (lf 12819325087) (lf 12819325087)) (node (lf 6778806307) (lf 8117360100739585015816) (lf 6778806307) (lf 6778806307))) (node (node (lf 7379454317793297612932) (lf 3440943) (lf 127555966140476) (lf 7379454317793297612932)) (node (lf 128105521160357) (lf 136352865214584) (lf 128105521160357) (lf 128105521160357)) (node (lf 647179) (lf 8412724189696705167388) (lf 647179) (lf 647179)) (node (lf 15638012073) (lf 8117360102938608271372) (lf 15638012073) (lf 15638012073))) (node (node (lf 2214797321) (lf 3391845) (lf 2214797321) (lf 2214797321)) (node (lf 1369129474381430828) (lf 123155772080156) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 118211661586583) (lf 9150539918246993887276) (lf 118211661586583) (lf 118211661586583)) (node (lf 15906709713) (lf 8191345238716696985614) (lf 15906709713) (lf 15906709713))) (node (node (lf 18144022454287) (lf 1638539) (lf 18144022454287) (lf 18144022454287)) (node (lf 1548349) (lf 136351925076026) (lf 1548349) (lf 1548349)) (node (lf 9298167940976408625308) (lf 1035951073020133472) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 16846250171) (lf 8560136014899087638560) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1597579) (lf 9482770506747171569856) (lf 1704016) (lf 1597579)) (node (lf 99517145063557) (lf 1008913530458210348) (lf 99517145063557) (lf 99517145063557)) (node (lf 96718788228421268288176160) (lf 1117002668952191000) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 130307497681061) (lf 8560226073697495678984) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 918820095354028164) (lf 3359035) (lf 129757136912476) (lf 918820095354028164)) (node (lf 59927477755949) (lf 1135030260728823904) (lf 59927477755949) (lf 59927477755949)) (node (lf 15906513101) (lf 8264916056523206393896) (lf 15906513101) (lf 15906513101)) (node (lf 1639378441399517284) (lf 8191291194421656813580) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 120407060603027) (lf 3211631) (lf 120407060603027) (lf 120407060603027)) (node (lf 134702591025317) (lf 138549069316126) (lf 134702591025317) (lf 134702591025317)) (node (lf 1549304248956272724) (lf 7084387492795500675124) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 1007715) (lf 108861986488346) (lf 1007715) (lf 1007715))) (node (node (lf 122608365609119) (lf 16913031292) (lf 122608365609119) (lf 122608365609119)) (node (lf 68723839311901) (lf 17047289982) (lf 68723839311901) (lf 68723839311901)) (node (lf 140202833862815) (lf 9371954912317672259668) (lf 140202833862815) (lf 140202833862815)) (node (lf 139105067180253) (lf 8560280130087163756576) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 1105927) (lf 3326221) (lf 122060555403356) (lf 1105927)) (node (lf 11745435815) (lf 878304193998700596) (lf 11745435815) (lf 11745435815)) (node (lf 9445602264933595480224) (lf 6420223628153316507676) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 128108608643271) (lf 84671790792716) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 10403111059) (lf 3260743) (lf 8560289158177139441734) (lf 10403111059)) (node (lf 130304812884109) (lf 1135043458626453624) (lf 130304812884109) (lf 130304812884109)) (node (lf 184724396580942) (lf 8265096200508301541416) (lf 184724396580942) (lf 184724396580942)) (node (lf 139104127590605) (lf 6493947546356924235790) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 4093878299) (lf 3187075) (lf 4093878299) (lf 4093878299)) (node (lf 104465954029718) (lf 95669054717996) (lf 104465954029718) (lf 104465954029718)) (node (lf 14967070875) (lf 8265006138411358617658) (lf 14967070875) (lf 14967070875)) (node (lf 8389566517) (lf 120956614574106) (lf 8389566517) (lf 8389566517))) (node (node (lf 53328528793629) (lf 774704907143184412) (lf 53328528793629) (lf 53328528793629)) (node (lf 139100906021021) (lf 139653010145376) (lf 139100906021021) (lf 139100906021021)) (node (lf 8657838175) (lf 8559928836122088685576) (lf 8657838175) (lf 8657838175)) (node (lf 9445872510601273245884) (lf 120957285662756) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 13356032135) (lf 3277083) (lf 120958090969136) (lf 13356032135)) (node (lf 57727112224777) (lf 954870336271843392) (lf 57727112224777) (lf 57727112224777)) (node (lf 1035945575462789314) (lf 6862999529118679597084) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1621353597059760168) (lf 90169349013516) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 5838725143) (lf 3227993) (lf 9445804943405474496604) (lf 5838725143)) (node (lf 131404458762415) (lf 117657945423896) (lf 131404458762415) (lf 131404458762415)) (node (lf 14430134419) (lf 8264952087519248678956) (lf 14430134419) (lf 14430134419)) (node (lf 140203773485287) (lf 129751902421006) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 103914654638235) (lf 10470121500) (lf 103914654638235) (lf 103914654638235)) (node (lf 12416524441) (lf 117659421818926) (lf 12416524441) (lf 12416524441)) (node (lf 123709890977949) (lf 9371954901322555981888) (lf 123709890977949) (lf 123709890977949)) (node (lf 1153058410180968632) (lf 90170691190816) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 106113677910169) (lf 837756401438113822) (lf 106113677910169) (lf 106113677910169)) (node (lf 9298023808193998979228) (lf 900806797093486616) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 141302345490653) (lf 90169080578056) (lf 141302345490653) (lf 141302345490653)) (node (lf 70927023841401) (lf 8707709969688055742500) (lf 70927023841401) (lf 70927023841401))))) (node (node (node (node (lf 77978150488493595035746308) (lf 17249067201) (lf 127555160834096) (lf 77978150488493595035746308)) (node (lf 88253503491431971867082756) (lf 1135014319756378152) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 17114325151) (lf 9371756720948718764056) (lf 17114325151) (lf 17114325151)) (node (lf 15772475619) (lf 8560136001704948105224) (lf 15772475619) (lf 15772475619))) (node (node (lf 122891) (lf 3244337) (lf 120959567364166) (lf 122891)) (node (lf 128105521160329) (lf 963886881576763476) (lf 128105521160329) (lf 128105521160329)) (node (lf 12175328519692063621130) (lf 8486529180390187106332) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 7449976939) (lf 108861046964236) (lf 7449976939) (lf 7449976939))) (node (node (lf 101165808427158) (lf 3408231) (lf 101165808427158) (lf 101165808427158)) (node (lf 106114751783081) (lf 139648446742556) (lf 106114751783081) (lf 106114751783081)) (node (lf 118211594469526) (lf 9150593961442522431532) (lf 118211594469526) (lf 118211594469526)) (node (lf 15906513073) (lf 87971265249306) (lf 15906513073) (lf 15906513073))) (node (node (lf 34636831121423) (lf 14362435670) (lf 34636831121423) (lf 34636831121423)) (node (lf 68723839311931) (lf 117660629778496) (lf 68723839311931) (lf 68723839311931)) (node (lf 53332690001951) (lf 1117018065336205412) (lf 53332690001951) (lf 53332690001951)) (node (lf 70926889607277) (lf 122056528871456) (lf 70926889607277) (lf 70926889607277)))) (node (node (node (lf 7158066364012550996100) (lf 3383707) (lf 1933420) (lf 7158066364012550996100)) (node (lf 125906229436549) (lf 1116999921515298860) (lf 125906229436549) (lf 125906229436549)) (node (lf 141300197744801) (lf 8265096191712208519192) (lf 141300197744801) (lf 141300197744801)) (node (lf 134706081079461) (lf 9445723832432693313544) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 1171471) (lf 3195197) (lf 129757271130206) (lf 1171471)) (node (lf 59926403915789) (lf 1144037459983581280) (lf 59926403915789) (lf 59926403915789)) (node (lf 15906480269) (lf 7822257249148155150376) (lf 15906480269) (lf 15906480269)) (node (lf 1639378441399468076) (lf 8191345237617185357836) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 120409073901723) (lf 3309935) (lf 120409073901723) (lf 120409073901723)) (node (lf 134153036562613) (lf 98967321215016) (lf 134153036562613) (lf 134153036562613)) (node (lf 1794139) (lf 7896071253637961613364) (lf 1794139) (lf 1794139)) (node (lf 2007251) (lf 129752707727386) (lf 2007251) (lf 2007251))) (node (node (lf 122608365592731) (lf 878307490654584856) (lf 122608365592731) (lf 122608365592731)) (node (lf 68723570745373) (lf 136353669906516) (lf 68723570745373) (lf 68723570745373)) (node (lf 140202699579551) (lf 9150593984532266614870) (lf 140202699579551) (lf 140202699579551)) (node (lf 141304224653533) (lf 8707863089876363362336) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 4764803079) (lf 3260687) (lf 140752253354076) (lf 4764803079)) (node (lf 15503515811) (lf 1008913530995081268) (lf 15503515811) (lf 15503515811)) (node (lf 581699) (lf 8486258964412544385052) (lf 581699) (lf 581699)) (node (lf 131407143297191) (lf 8559982881516640485388) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 3557007385) (lf 3195211) (lf 8781713137456840015942) (lf 3557007385)) (node (lf 1062952877965025420) (lf 1144052853146370172) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 184724396580942) (lf 9150548923247225389096) (lf 184724396580942) (lf 184724396580942)) (node (lf 69826438291503) (lf 6936696425724523053070) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 51131384569883) (lf 3416479) (lf 51131384569883) (lf 51131384569883)) (node (lf 8120639541) (lf 13423181868) (lf 8120639541) (lf 8120639541)) (node (lf 1810525) (lf 8412670162993851039802) (lf 1810525) (lf 1810525)) (node (lf 16712114389) (lf 130852219371546) (lf 16712114389) (lf 16712114389))) (node (node (lf 35736342732825) (lf 954848892238331932) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115557073053) (lf 138555109113976) (lf 106115557073053) (lf 106115557073053)) (node (lf 70925010329633) (lf 84671522357256) (lf 70925010329633) (lf 70925010329633)) (node (lf 14093889002893577273406) (lf 130852890460196) (lf 14093889002893577273406) (lf 14093889002893577273406)))) (node (node (node (lf 1188972292462395396) (lf 3211553) (lf 130853695766576) (lf 1188972292462395396)) (node (lf 89464347790445215167578120) (lf 1026927930309902400) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 1035945575395639430) (lf 9297969746852769595420) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16712016103) (lf 96766418878476) (lf 16712016103) (lf 16712016103))) (node (node (lf 14429659287) (lf 3244381) (lf 14429659287) (lf 14429659287)) (node (lf 855780697969049742) (lf 138548666662936) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 761941) (lf 8265006130714777223212) (lf 761941) (lf 761941)) (node (lf 1144045712696983726) (lf 103363622961166) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 121508719730843) (lf 11275427880) (lf 121508719730843) (lf 121508719730843)) (node (lf 1531963) (lf 102266661453876) (lf 1531963) (lf 1531963)) (node (lf 123709890928845) (lf 963886881912307796) (lf 123709890928845) (lf 123709890928845)) (node (lf 2056315) (lf 1310752) (lf 2056315) (lf 2056315))) (node (node (lf 123705863938201) (lf 1008893187278503966) (lf 123705863938201) (lf 123705863938201)) (node (lf 4362592287) (lf 7822176175558769311768) (lf 4362592287) (lf 4362592287)) (node (lf 141302345490593) (lf 8707601867903835865096) (lf 141302345490593) (lf 141302345490593)) (node (lf 70927023808577) (lf 122056797306916) (lf 70927023808577) (lf 70927023808577))))) (node (node (node (node (lf 1335429) (lf 141304224751809) (lf 114361826410556) (lf 1335429)) (node (lf 88255274414894044227608580) (lf 878300894926897196) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 35738221944865) (lf 900825488791437336) (lf 35738221944865) (lf 35738221944865)) (node (lf 1876069) (lf 120955406614536) (lf 1876069) (lf 1876069))) (node (node (lf 1269899) (lf 3375413) (lf 130855172161606) (lf 1269899)) (node (lf 8560118005452542083208) (lf 1144030866671910996) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1679499) (lf 7822176178857304195102) (lf 1679499) (lf 1679499)) (node (lf 15906726115) (lf 127552744914956) (lf 15906726115) (lf 15906726115))) (node (node (lf 1269787) (lf 3228009) (lf 1269787) (lf 1269787)) (node (lf 11879686313) (lf 98966650126366) (lf 11879686313) (lf 11879686313)) (node (lf 5839167513) (lf 9150611975841031946284) (lf 5839167513) (lf 5839167513)) (node (lf 17248690353) (lf 8560009910810986151962) (lf 17248690353) (lf 17248690353))) (node (node (lf 88521357615255) (lf 15033172035) (lf 88521357615255) (lf 88521357615255)) (node (lf 33539064438813) (lf 139650862661696) (lf 33539064438813) (lf 33539064438813)) (node (lf 105785658228184424664186958) (lf 8412679184486756958292) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 70926889361469) (lf 140748226822176) (lf 70926889361469) (lf 70926889361469)))) (node (node (node (lf 2483101701) (lf 3260681) (lf 127556637229126) (lf 2483101701)) (node (lf 8412526037914533249156) (lf 1144021519279570988) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 141300197728433) (lf 9371900836136794882072) (lf 141300197728433) (lf 141300197728433)) (node (lf 1099008066820260004) (lf 8781713103371979554824) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 81605370723245044522893318) (lf 3375425) (lf 130857453863016) (lf 81605370723245044522893318)) (node (lf 97318390243469) (lf 1117018065000661092) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465167) (lf 9150449844055423057960) (lf 5436465167) (lf 5436465167)) (node (lf 139104127639781) (lf 9445723834631716569100) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 8043618171440365453450) (lf 3539315) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 466983) (lf 116559507521576) (lf 466983) (lf 466983)) (node (lf 8255168603) (lf 1008916279774150708) (lf 8255168603) (lf 8255168603)) (node (lf 137455329886418) (lf 96767358402586) (lf 137455329886418) (lf 137455329886418))) (node (node (lf 8191075032088930599054) (lf 963877532842246168) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 106115557187757) (lf 125358687682646) (lf 106115557187757) (lf 106115557187757)) (node (lf 1144037465621446814) (lf 9298276029010826690656) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 139104664527037) (lf 8781713116566119088160) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 9597689991) (lf 3195157) (lf 140753058660456) (lf 9597689991)) (node (lf 8486285992611741450374) (lf 1144021519816441908) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1728707) (lf 7084324429206577840156) (lf 1728707) (lf 1728707)) (node (lf 1071984270166769830) (lf 6936696424625011425292) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 10182836931263069306884) (lf 3342667) (lf 9445723872015111913552) (lf 10182836931263069306884)) (node (lf 26941189316623) (lf 92369177608216) (lf 26941189316623) (lf 26941189316623)) (node (lf 15101206733) (lf 9371954888128416448552) (lf 15101206733) (lf 15101206733)) (node (lf 13503584176538181550126) (lf 90169483231246) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 33537319477261) (lf 3383707) (lf 33537319477261) (lf 33537319477261)) (node (lf 8120639529) (lf 125355869110316) (lf 8120639529) (lf 8120639529)) (node (lf 68725718556701) (lf 1008916280579457088) (lf 68725718556701) (lf 68725718556701)) (node (lf 16980549813) (lf 9445669799132769419290) (lf 16980549813) (lf 16980549813))) (node (node (lf 10625612834976808796184) (lf 1008913529384468508) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 139100905971885) (lf 6420169582758764707864) (lf 139100905971885) (lf 139100905971885)) (node (lf 70925010313297) (lf 87970057289736) (lf 70925010313297) (lf 70925010313297)) (node (lf 140204578824415) (lf 7674638258362913259556) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 110511187370119) (lf 3195173) (lf 8560226095687728234544) (lf 110511187370119)) (node (lf 97318121824421) (lf 1135012668542779456) (lf 97318121824421) (lf 97318121824421)) (node (lf 128107132035209) (lf 9150449837458353291292) (lf 128107132035209) (lf 128107132035209)) (node (lf 128108608430249) (lf 114358605185036) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 14429708439) (lf 3162463) (lf 14429708439) (lf 14429708439)) (node (lf 8781505959783715618958) (lf 94568469331996) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 134155184283858) (lf 954873083708735532) (lf 134155184283858) (lf 134155184283858)) (node (lf 16040960177) (lf 122055320911886) (lf 16040960177) (lf 16040960177))) (node (node (lf 121508719730829) (lf 11678081070) (lf 121508719730829) (lf 121508719730829)) (node (lf 105016045559963) (lf 123157382692916) (lf 105016045559963) (lf 105016045559963)) (node (lf 139103322218653) (lf 1135023667752697940) (lf 139103322218653) (lf 139103322218653)) (node (lf 8523833403) (lf 127554087092256) (lf 8523833403) (lf 8523833403))) (node (node (lf 1008894837821505688) (lf 878296496611885096) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 8523341883) (lf 900814493674995736) (lf 8523341883) (lf 8523341883)) (node (lf 141302345375905) (lf 114358336749576) (lf 141302345375905) (lf 141302345375905)) (node (lf 70926889394241) (lf 140748495257636) (lf 70926889394241) (lf 70926889394241)))))))
set_option maxRecDepth 524288 in
private def p37591 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x478c0ee8f4312d615ee0798116885715ec215898a8af720ac905842b0392485c90d857b231a25ba2bdc44f240625bc1e9857b1306036c4c9521b839625aa90bd20b0392485c90cc4510696045a901d20312dd485e905901b06da0dac4158ecf135225ac3f789b10b56483e2928996905720ac4ba520b885620b44c54e4b813e026c9078e4b02c23d028fac12106f920ae21581c9013e02740df85ad23ea265c4c58409105606f44d480f30a4a25aa8fac1c90856257c4c54f43813e02744f7c347068606f24afc09f013a47d2215c1c90856406c3f9895f238226c24afd20b12e922fe1f983f913de22944fd442b8fda482c7a181c9013e026c04e8975238206fc2c889b10ef248541fc87d712d625740eb835b12be25bc45f8187071e10aa90ac09f03920274909c0f3037a48461a18116a41f051c0a58e8ea41b257c4ae520b9e8610640e4809f013606340c181cca32b4654215520989c2263a7a1d2091e8617bc80d81d10ffa26a48a9868b131d3d0e9048ef392ea3b3e04f809d1d9e3d0c0c78ef29d9f027c04e819303323b3a904c1c9013e02748e081bf0bde406c3f989b094f746ac53d520786e21dba902c5410336048a901c17d131625ac1b5910524030d2c22851ff83f2113a8fec845129e21a48fdc0cd024547e64648922a3ef1d5c8bc51f5881211441a381bca3e7048c8898844a3e31a448af51ef8a5a25aa8f6c0ff23d7139c28b51e9869a06f28f3c8cd12822152462c8c5118e256a8f2c1c9013e00bc016801b004602748f181bf0b6e105c0de9151133a07744b551e392ea07544ce41d192ea07444b548af92be22ba4e2caaf03ba27128f0c41305ed399e2bf81cd92de07344ba4e43813e027404d8e671c8e066c72151a38d0a468a8efc67b23b14776183897ea3b7262c4d487f713614766129865c9183230421451d7880e093c18b82f6a3ab1a243b751d38eb61b0c3e251d1881211428e7c3710ea61a343b751b98e761f228d7c75b235d46d61b4840b0646112a8aed15d236a46e28dfc1691ca9229620891be906b20d445251cd8f021f8a0e6c1cd1315472e0a88f1aa32715fc0fc9192a3930f541b091c78ebe0cda8c9c09f0136464a8e2c95f1285470e4d687fd1315222649d8888a383027c04e85af037d46fe04f878d0719392672e8e81029639228dec09b06420b5c04d802d00360c84363823f05a146ee36587caa3732a0c4008ab6928f25244a351b78eb61f228dac7f50fee29ca8ccc09f233146ce3c087c6a3630d8419b51af8d861f1a8d6c8a1128946ae8d58aaf0ffa29ca8d5c7fb100229fa0e1c0f3082e06f20dfc1bf0696070a8d4c1e1234f211c8d2c95110ed468e3ad86c30c72468639c87c4a33f1d7c3e4519d906a23128cdc14d1d6d3ebe7b08eb9028e3eba8ccc4050709246649d8918927b1d641b3876e906f20dc49e8730a32f184432e5195918222864ab88a0a3231e343f348a7906e229c1a048879292221a48ac95f122929a612d86eb0cbd28f63a9876e93d7027c4f589fb147a4644534519387b6061a8c8c121073e3caa8c7c7630671463604f809b0305462e3c6873e9cef41d43cd906e95a3406415b8e7695972b2c56887f314f5462615c900ca30f0fec8c2c77b06f5460e3ff8acaa3030b541e8823ea2ff084413a42fd8f021f9217dc2fb06920bf28becc070a4e30028bdc20704bd218e49a8862a2f3139c27e51778a9204ea3e7c1a3033e0d3a3e5c7cf0e661f2a8bac7870715448e27385148c831d548aa463b8682448c45f445384ae186432d411d8c761cd43204115823a0d1c08a444f88a60d0c2274cbf998232f43fa8cbea2e71d5c3b94d119a22148468951718ec218e28b7c81922db102c3f3516b86de0a82490c04b221920ce4198920a2d3026c16684b7009602c28b3c369054245961a4844aa2c70db43ba5161911e2524454447388ba11ca8afc3710ee945765688aab0ff229ea8adc36906de080a48ec673124a254448e45018dca12ac27685b10f1614541a587e689f713ec39b8500a2b31ccc39d84f8a2af0afc05842a384a6197a14ec29d068a0a8a8aac3710ee5454607980f10b76129c01b4c43a2a230ec621851b188d454e1b9877499af0dcc3b94cd3a2a6335c66d851b19a5454e8a98cd50a3a333a8a9c5210a4e33328a8cc351882147461b4c358a42149c61a514f813a03128a6c25b2297184432d51498eaa1db28a3c0ff0b6e105c28a873b0fcd451602182a9228702948a0c30d227f211c4a88894a27b027406180c5011a022c07f841306de4422886c09b221911361b0844ca277212c89cc93511f144de34e84aaa26b152c39f513380ba44c617180baa25f153c25540a5812a0292896c2672257015c03b51298ea61dc205dc0970175449e14a808ca24b0dac22848c9929e2322891c95f114d4486144808ca23f041c0f0511d80ba02ea88dc2910119203620b8781101944664229117929e214288ac111069d444e4a78868a22321ac4a88852a21f24a4483884ca21b12c4058510b8c461ac2406c5af101a1f9a884c253069d0de61c98378a20f10443c68388a20b0dac0fa8116a207096c330510184a6196a87ec5270a5a148487e467f84a619fc235865ca1ff0d4c10a83a5065543f661c8d9f21f703dc28a50f980da11da87bc60d0c9508b6110822d006d30561a9835b1829) (ReplayFast.packedGroup 6 0x27406352a388124a8c0e252af881e0e22956c84712a220ec955c10f00e9391e723815f0292058c72a4e47a55605ac0ab8e46a55739940a98f1ca5531234245923b8f4648ea953c7a317394a965cf8b990fea2e6a929c5e30ac9031e06180c70052494a951c34708914a8643d81dea53f0d1417c529d883e0c3a44ec8bd11394a6e10081ff06d6112a485c01912154a6608781e4a47748ec359529784e244aa94ac0270479242e013823890e7242c4395161821e2ba2173c34122c20b9a949d27d00f14a4627b8562a51f03cc7a0528d89c22e4a945c10f00f54a260a381930ba2447a943c10b03cd4a162b19283a48a238a492c92512a2238a940c4490696046293fc0e124fb20ec42fc95110bd20f64a0883d00f549ee0828202a4f30d2c22452778216038293ac5b901fe145a430c94110c149ce12782f8a4e309c4937c10d00f700f403d5243813a16ec06184e7248549b6083848f24d7077c434c869129e21d24f8c54313e149a602f80470119499e475887d917a21f2932c04f00e9498e04e80c6a4c3107c0f1525f819a037a92ec4ad0bf6138a92dc27100ed496601984aaa4af1f842de52558092044c1468092a4a71b9c25552518f0e0e1a927c4610e7d493602380ae916f254445b524b86d61122924c5c90ac947ee45e884e891f123c24591faa48f017c8a7487b926a21ea922c95111e9490e0338516a483152c28b523f813a48a400c80c2a47b179c26c523b924e44e42b252398a8616f291bc5430fb617bc2de52358bbe1362919c5eb09b148c63ae87c6a457026c915522f813a48aa90ec03b243948b62f284d8a457017c06148f991f224d447384d8a45312d404e922782f602ba912c03b0149488e26c92218626487e44d88e8a43b1234901521b8d9a1b241f751918bca4642904c17d0409464690d9191097612fc78390bb2412179c7cf520980d6127c904521ba32212e42f290a0a43300ec03b51fd828e47f28c8d219232212e425e84bf0b86126c77d909f0fb616f40d685e71f2147f68fe8f4290df24d44375219897e3b9c24f806b018646440d692178bce3dda90ac5e71cc1483e2ec920b8bce3e528a2c269228948260d680c2a407470405251ef857a0c928f2c7a3057205ac359910f014d4716359892911f5111621b8445069d470688786b2a35717642f38faca327044c0455143807609c48a15191897640ca8c6c6ed105d226e483889aa30723ac47e84d10916158a86fd0dd21be17342ec90e8a1bf437486f85c521c543762e785e50bb643728a8c02b003a12dc05a5067a21211ca7a1c095008205640514f41811a022c1b781169e7b069c0d5834e9e53092487b4ef38bc21362767c0410152443c3584929920e24a2747c4a50b75399e3c588150b4e1f8a725c6e509552b5e07d8514959710448c84a8386e20a8253fc365066d29ee5658a7b14fe1fbc5414a7b8fee1ff456b4a2180ea2146428894f107127ee53d91ab23062aaa4fcc3470686071a4fbd1c3135127c62f8858a93a702944e2c84712a220ec03a48df91be125a4d1c0a512d71344452c84f117a23aa0eec40f0709074e205844a8397072c04f81dd203626b44b581f903e6074c4b78975087610cc4d18987114a0e344d887330fde1dc44d449a3813e0484794496b935a25ac0ee901b0396129c24f809f013626744af87f106da26c4205844b1346162c4b7855d1d1e05347a049a382fa404c2ef9014932f250441e496b893e482427189ad03ba406c4ae895f93521fec4ce495d86da1a2c3ba481d8e661dc2168c2d113a60e844e742d187460edc51041dd839611048cc89ad130e074c40e81eb12ea20a44d482d103b920764ce89ad094e127c2c5896f0aba0e8c83342d18882074c4ce9199130e04844b781f523dd07764d6809f01363cf41ce83a1130625ec16882d7045608d44bb89a30e1a19ac7a241d3a332261c04f81f903e625bc4ba83a302423cf20e5cf730387074c4d681cb038607241ed81dd089d072e0e581c30392257c40e81dd92ba070c0e4880f03ba265a4afc95d03a6129c24f918d13cd25760e989ad0396070c0e48825103b257c4ba41cb83860724767881d12de073c0e58e4b133a25ac2f7836b2431207676781c303a620740e481dd135a0f6c407844e903b070c0e991931359077625385bd1de616e20e8d1c512b907364a889248387070c0e681d10392027c04e84a7037e16e407f8f43133a262c0ee811712d507460e989ad03a2073404f81c9013a06fc2d68f430386271480d881d1352483c4b549c58fda44a48ed41d1a42a07360e181d30392027c04d81cd13ee074453f89c513e1074680d81d313621fdc0e889a923c626b24fbc1cd2036070c25385bd1d9e27dc4f887f913f507360e184a722a2072404f809b132e07342f78182938b3b3c73385ed1c96060c4ea41c383a6072404f809d2382202c40a8a7f155e07544e281c313f147060e491e52382074c4d692091ccf0724733860aa3cb406c2f491e514e5478e1b99128a2a316f44cb4ef3813e027420480ff037920ae34692068857102c40b845083a710ac4ce882b1de6074c4b54ef3932e20ac21581c922a1265e0e4809f013a06fc77941d3813a072404f81d312ea10240de80ff0a46265a8a8c36b22a2045a8c6c58b1c954546017802d0036008c07b9150905710ac0e4899d1316)) (q (ReplayFast.packedGroup 6 0x4f9e0c993e58a82048a9bbc15926ee4aaa988c4c326214f8e29d818f02464f8643481e0a55b014495653df804e08fa966d2cd048549de27b9276a7bb117489b53db833207829ecc1990ba24f5e9e493d583c24f4e43d8856a7a301bc1a753c989924f229e7c11515b54f360c7848f01714f2e06680e0a793066405c53c780ba13140c78147223302e488c80a2a78b1a74897c09f225d4f0e2079250a78309bc89553bf86ca046a9dec8471e854eee4cb92aaa773011c05753b7896e0b3402580b4a76b12dc16380b2a767218c42553b190c221b29d7c2a901494e263ac9388a75b066c4a453ab8eb20cda9d4c50527394e9e3238d86a74b13240cd80bca74706b491753a1818a3cf4917539f8bfa162a9cec4c30c8e11929cdc6a10d3e1cfa9ccc0cd029a24b29cbc239047a18dc19b53958a0a119a9c9d1a50e7e1a84255539191aa24029c7c73d0a294e36991938b90a201ca9b9c4c926e54e261b38770a70f00c411e538586ce0cda9c1d225259a48629c0d36524494dfe2a8873ea6fb245c4838626a58b1ef43d791a5258a1cfa9bac40d24a14a5e9ba9296a6f7053499f537980ae271601d8167021a27140515377a59a028a9bad2cd24494dce0cd80b8a6e324042d0536fa28202a29b6c84701514dae4298847014d4da6133810d00f12466208878d0fd50d0648c8340a6cf030c033834ea6cb21249b1c99724dd4d8602380b0a647132c991535f90de125a9aec54111be21c4091535b8eca29fa9acc53b024944560899114a6af144408153338a724cca9aad1fb01454d4e42280a2a6a316849a7c905119d4d363ae87c8a697232441c534980960afc056534789d603529a2c7db0b714d0e066815102454abe3c892ae81fb03e407e8036a683445c05c533f819a048a99ec1a3027e4cee1c392510e761ccc99cc4fd0b194cde0bd84b501654cd63cd86b6a66717142b15331a22202fa997c0d5006d4cb63cd86b2a4f7106493d532b90722324233532991ba23da993c01901854c969728088a6470144898532180d60b74064531f840e00da4b2c8b512c94c76359931b892a15928bdc65722f54c56889853b262a048a98cc167014d4c5e889853b024a4c5600988a8a62714ec0668124a623191c234530f926e2342985c04926154c360288074a6170a2404453098076028a983c2f1229d4c162828ecea60715044a4530180a202e297fc2b124494bf615892f4a5f70bc493152f980d6032297bc84725eb010405252f3800202ea96dc78d08220e1a936c2e3223948760cd892d240b002c05c51fd8d2e0b8c36e51f38be248e28abc65108e544f61418293069d3b3e02e8466986b01ac061496980a2211488b80ba92af017c89e4955813247f24a8c14524d9253e04a8ece929301048f9494189724b6a49fc4b909a524ee15792d0926b0ac490e492d8132481248fc76509f9231e04d9156917b14b461a412581320492232c45708c911a622b84688247026409140bd812e02f205fc097017d02e604b80b888cf115c233437987f60de2051c0950145029e04a80a68153025405448b5918e22d2445c8c7111520c64a48830917722f445d4883917a220a438c8bd10e1219e45e886690b722f442d48d592a2235243fc95110fd244649d8910911b24ec446490f92ae2552483c957121d22c64ab88b091ff241c4b448b9920e22e2478c93511e123be4a0891e91bb250447748cd92822332454c94f1151005e4a7801691b7253c49648d9929e23fa398c93f0e61125e46d849691af236424b48d591ae125a455c8dd092d22a646a8496868322ac1a0483191520d0200bc831002d4bc604f809d037d47560b680af093604ea88ec4c5012e44724aec82912b92b5e2778ad6a39f0dc48ea51b5902e46d28bbc09f22ed04f604f813c8273027c09c413f813e04fa0a0c09f028111de22e847688df117423740c9813a032287cc45d21f130561ae8c148277027c09d44f388be13ca059c09b016502d604d80b4815b026c05650ff8ea243fa23ac45d08e911c622e84708c3b118430e40c3813a030a058c09b016102be04d80ae917f206c8e743f787ee22fa320c6890c8124ce36e85a31266241649a8904a3e702540a680cd23e602a28d2c54723494bbe089829301114bb6282849708ce235c4a888caa5d70ba41a74937920e24da974c7d30db94b9e31186b6a5cb018497252db812a4b6a972c063069d489e04d84b5244d4b8e34b86dca5c3150c2f885baa5b300f496c524d813612d40bd924ca5bf147c03a52db80764b6a96ec10d11d601d4421c8bd10854b6e051884f909e22f447584d2a5b3043403a4093856e3f1a048c0910032024a96bc7a30ac94b5602b92188487015c955423b8486007c11d40c5813a01a417980c4a34b151439f4297852e0d3a456c341118e22b2435c95110d523d68d288f4a57302742a781b525714b4e9698e5f1c9a052c74a52d3a5a6051c0b08f48a5a73e2c0aa8f18a5a30ac473c52cf84e201ea966c83b108f254442352cb884e2e4a964c42720554b1e213879b17394b1622f84aaa58700f489552c180ae4afe01e92aaa57b0ac4813528da51a2e6294bc03b252d4256845879b21293b4e0b4814f1da54aee2a18586a57304ec01280c2a56f1e2c3f352b58f461aca959c03b04e2029489f831299cb339466e87f519d14ac624384e2818f) (q (ReplayFast.packedGroup 6 0xd2c1a1811aa4b3496409f555396262c2c28e8b0caaa3014425f9479a8f201d29efc01927bd274e028803b13a5553e5898527161d11a6234945109a555362f384d0aa9700c411f55498baa1342aa3d3df011155160858aecaa871a3c14e554187262de2a9fc4c51d9d54f656d8b0301b62c2a00bc057002d54ee25f84d0aa7320f4424553783364c02a9ac165056602a25d4c665175154ce2bc875d0f8954c62d7952f882e1fa2a96cedf1e06188c780552b896a05fc05a4ceb8a2a22f21d5c3ab07620e7c6974c5f99d633b462d839118bd33b66758395073633b2737c2b91cdd54a6028934100ed33ce2e684d099d7317467583a719e5549e0be83ea99eb33c467a8e871cdf0acc7ea4cf599e20ad415c8e6e99e3549c67d8cf1072233d2a93d52719e60e746765527872e0ea46755525855e0aac7e35523a1120abc8355521829e3cfaa8fc0f501e200daa8ec4bf017528860288a210175546e0be87bb0b1154661158766aa2f188c74f521da226445c264921c90df21bc4734d9da74a3674429800326d9545602e94a6aa2703ec01b50698caa11da6c2c5050c4636127f7c76506713f6615c82b71fb13f967f7906905663f927f7c2ad05523fbaa57cb5d16b614845b04d9181f200da6c4c779295e1e9c48789609b07360c6c48c2d0a4230ba6c4c5250a4636426c1cd83185614b46c45511897e02f205fc05d098a02faa87c5cd2a1b12ec26b550b897e134aa12c7492849542641a895aaa0f22bc4a9550580a201daa81c153014d54060a7901e8cfb19f43b94db7819a36726d0c30f112644726ced3a51887444449648bd988622f46ce85230a3e36aa6cecda10a5236da45ec52b117a14946ce54f789ee53daa7fc697097a22a2a7ec18d0a061692a7dc1b5245d53e60c685baa9ef059ca66913b0ac553d629c84bb11a9163e02e84688b13162424d858ea9e7104c17c54f1896202baa77c5d909a14f360a293cca9db104c20a85bca9af211c88b94d7014553ae28285c51b39505e0239416a9d31f4c2d154e782fe0b0c05954e5a3f624e28e0d1c10151538e0b89176a68714ec9a1533389ee4ccaa70c47b09c5537e45d88fca9bb1f4c64a54db8342030aa6cc1a1245d4cf699e813aa9af000405c54d5887a0802a69c4d129a3238ca67c847299b01040b380a2a997015c23354c9803200942a48175027e45dc05a858b081e0f3492854c78a76125aa0bc4b7282d5316124866704f1530e11c823d0d0224f240ec7e90fc60d0c40e51558d224552a60c6eb297f096c32d516f8f0216ac8b754bd8a9e04f23c2c03704aa0d3a3c1c7830f0a12aaa5dc6c50d0618e2a5cc019004e090217ac2f5296f06ac93154b588fa01948ab54b3896a05ec2c3510f8086188c88754b180d6453aa57c7790fa952b640584150dda0bf2a55c7f329530fe42164d979c961f92665c75f14fd33266cb8ccb199219946634d979b2e19ac3348d949b2f36643338d96a94f12fc269945f017552963c087e6a49314e492454a38a8612aaa50c4bd09a5516622b9458a93f015ca4ed31128a224faa4dc2bf0169513e0b0944f28b5526620b87eaa92f177c26754959152248c35948c78096231aa49ce8f0b72105c3f254919112228aa47c5430b7552360b8948b8a92161aa44c5ef2689521e9de88e2a90b47ec8c15483807652060b080a2a8ff00f4a3ec4b928f7179c1219479a8a61342a3bc17b276951d62a4813ea8e7265c96c547180ae4b629a0d3411071125e24b946fa2721582a36d1c9047551ae020814d019a028c42288491192218423394110a460382a34c1ad0185519e9998539282551960d68200a8c71cf4353546185ba498a96ec03d25b9517e42d88eaa8bb063c05c545b8bc21342441c88312555166988869711ad515e47084cea8ab00fc9e0893f28a7210c475537780764ddaa28c8cd11c9513e45280a2a89b4a0c2b4544b924a24fa887c6b1221e0292a24c03b288f24fca22c8a50149510e29d88d4a6bb03349ae5441835a4bea9ddc03d27754bde26992f711c550fe01e8667225550f618680bd1127445c449543b8bde162aa1cc365022d4e469c885a087131e1c1c45437807e4caa0dcc1b9018522ae49488aaa86b017426280b891af233446b543390b64f22436c10f10d950c69158413248d50be0dd922aa85b0bec632542b85c602f29e1c13f278604ea4abc06512ad506e023941aa263132c8985429896a506aa13c79b0bc615a2a12c3570ed5508e1a682f8a7eb4fd48bb541fa83e0382a10c58b0b0e1d743c1873ea83f002c03a541d819a4f9a3c6c78d08221f92a0dc175015d50660da922aa82f0b1c058541591e2233a237c06f0cb611ba9ebc1990b964f5a955c057007a4c449a592aaa82744e424b53cd807a0144955883b107221ac88b93cca6e321ac9b8528fa51e022aa08c51b08cd21b602893d88c332334436425784ae1864105495788e2255c239540f81fe1462a06c6970d610a5e1428296a8174ef44655409a80a158aa03c4c711514bae06192eb229d501643388fca807017c98552eb88264baaa00c04900be44829ffc4ef0a2d4ff60c680c2a7f70b748a753f98082028a9fbd3ef04854cae12180570982141499553f583664fce255813f0f1e0e1a9f8c5430b094fbe41d884726114fb628684f2a7d708a401b4731916a1cc29f4c3430381) (ReplayFast.packedGroup 6 0x14e42d056b7831a0502b5ac5c929d1593e024964ead6711ec92e56b1a5ca022ab57c5430be2161ab56c86110f15aae02380acad5315240bb858cad4f05bc1bf81a302715a960d2854f02de04eab51c2cf01615a86005887710be0382b11c5d10a0a13042d0513380ba1314b119132a2430124890569fa45e53cc923569d8c6608f2b4dc3730ee15a6647194eead2f56a41a754ef897e53bab4ac5e72bbd5a4eaa4886f283955be023806508f655bab48c60717494b7e96f84668adb15b4255554989765522b47c5030a655a3602893c8ad1720dc4a987a6ad1312ac927c45f249d5a1ea1181c0a7fb013c9fe568582ea1524258809b29e24fd600e802127e950760a2941cad070b343685681a306210c433941ea79705149e5567f95e214945de567d8eae1db2b3dc527168559e692281cd0ac61254358567788ae14e426088a8aceb045456f567380ae4e52b38c057108a23249ca526fa8a649baa42c5d9299a059c27b9484a91709bc01f95b8a55f12d4a454137826e4abab37c4bf28b551ce0289473226159b604b805d28b159ae2738512acd307c404554078a72501aa12c2a901512596171892c8aef15dc27d47d587fe1dfc1bd89650fa946b6b2c91ad2849599e25b80b4a64f4c9ca78531f88ba01bc98f539589824e52a55c7e91596102c1f54f8d8de612aa462c779118a52aa78ccf1903363e32969c77b0f4d391e72392d2accb0eb435687a4acc71d14335966186be1daab2fc8af230945563ab9154acbb0d743a183970ef610b4462c8c50f49596e346915eacb31d24195565786c20cd63af8334acab207c1b69128aca7027476a565182fa5902b27c289047959363a9876cac6f027cb1b564b882a1fa23ebc7f30ef21f5ab24c40d0719591e016801b2712457c11f5645a22e003c05c485989962162b21c415294959063dd858aa7df1dfc3eb4077807601449f78076ac7f1d948bc563d86c61d8c1188338a2af11e48ab48318eb258f202dc05900b620c2b1ec3670ee558ee1b387590669223e418888f05c958e63b291b0ac6f10341c24ccb813e026c0c081f70312129c24f836502fa0cdc66587650b0958d622e845f2aad58ce4d0899d006d074e1b6881303a54a061b581f5250158c60d091d52c5f0094061562d973225745e5562b861e44fc05456298ed22f2ab13c75719ad58963ee81af0b79588e8f39310ac432eacb0fd15322be0242496c19b125a444405f561d86de0d3ab0dc3d7089d586605e961791260c3ab0ac161014d584e024832d051a08e2b08c0472b49583e1868359061d424684882ad1d415836153929cac1705fc980560982ea02d2b03c08b0d1e02229d7c043275d581625f805104e24862b01c0a52c03211c47194a0abff1f0439f55fb8a8657ea938c849132e49c2afec54b0b7157ee2f685bcabf30a9cac455f3a6460b8c9e95473a8e621524a8c14f031e107c0838950aa6f1324a9b53d391260c32980c04b2be525464a881df27a64c02afbc04b059202c2afac4a30ded57ce16480b4abe3057488f55ef80d20be2af6d45309b156de02b95b6abd701ac61a8471031a140c2d055e98bea138aadbd5b7127d579e85793431ea957960d6923eabc70d9419955e191ca265c94555df82160782aeec73d2bb7082c01b559980d623a4acc8937092a1b6242cc85901755766032808cabaf0bc492355d58a0611daae9c05d2621574627b8b6ca5074a0c2b255cf8d060472ae6c2f12961572ea4384d8832b01640ca80b8ab931d6453f5341a68201d2ae3c051257d57160c78f54a52b006494a485990b224dc36e55c3804e114c23953c1807e4f02ae0c05d2622234c42d84cb017556fe23d95bd80ca11caaddc4e1179518463088658a4fb01e493e80deab7312fc02884d32b6f514c03b521989a6514c90c52d5927e514c96a53bba7762392adac01922194d2e023910ca257015c895934b262156ce17195b1a282029aad7c53b1291533ea678852a41310f490455ad82f20b0c05655ab896a506aad4c0cf033e04eaad3c363066556960bc80acab47058c93055a180d6455aacfc281040e08e2aced13b014d566e31b862f0e7d24ce061914f031a0b74499559991d2238449b88d90b46167c0c68503019211dc16e86430dbd54360f68c34a323171ca8648b389a6464426c488d888210f43944379897a12ec85c42bb860e0de415d888d1165565e3d18697238156561b28118ab270924ac8c60d0c99496625e84d48707027c2a9838324b13b3e2628eceab1f179c087955092c7258c3eb558d847a08ec10483310e7d562e25b82cf0165562620f8312ab0f017cac2d28f245d50ce982805d2866234aac1c4b1118d4d4602b850526a2119aac0c53b0296048aa7cc1630b9614e496b4ecf9192445c02e8ecf0172140ca7c557f8966129435d858caafb17b4271557b85620292abcc03b02c24fdaabbc0ff0a2955d639a84feaae7068461a557189625382ab7c08b08e203dc7a0535582c223f62b2935511f955b62f3955b821e556c26c556b835a30d2ab4c4b127714f4603693d0914b010405188a5127d522e0ba948aaacf03cc2dd537780a24ddaab2c5271abd135e2f284d6aac7054c90e4d0b9a2e14ac68555618bd2173c7db555f8bd2079a4b5c96b0145557622e84aa97c30ca45f0555ba8a601eaaacc06b08e1555e07b8516aaab)))) (q (q (ReplayFast.packedGroup 6 0x602e4648844b013043c2f49807828e469e0f091a7014560163f78356b0071e7421183bab0031f4495287f70ff22f2abffc16f03f95ff62aa84aaaff71e74bb257f9857a5be2bfbd7af2feb24dcbf9c8e9294147be21e91ee9183174c26748a191422302bf8c79b2ec95fbe31f8692afdb1d8c53f57eba272159a9afc0950a824d7c9cc57e985160124be4447580ca11d2bf3c73b0f8921663e98858afcb4f442888476afc71a5c35757e18bf612b42c5534180a24d02b98d73129415f7e25f950b28be02f2767c5431d9d5f7634b97d8afb74e2411f57d98f3a480abebc58b0eba1f1c39d84fcafab1fcc3f78d60afa712fc7dd57d1afa208128bdc2eb22f55f460798200af9f0ea45a857cda6fe0502be5c18d04015f2623e95d8af8f4454992559782d6565abe2c34502315f0e0b092538f36494abe0c54902ee162a96fc05725bd4fc625685ed27e15efe0a680a2af0b017cb77804927465e12a9cc2672a724ebaba1c5d12e855ef602f911aaf77017cb7793a0ae4b05c4b925251880a0f0c92857b982ce1e6c8e057b7884e079abdac461041200da34dc1810b1114fe34d853f11515ece12d865eaf631d6c31f5141a28255eabd7c4bd2f3d5eb60be8588af570d841a7511b8092446abd4c2a91fa9569602595a4af4f01ac239979ba962096ca795631af3658c2bd2c4c72dfd5e8e086815101c15e862f8854324ad5e7e34b86daaf3b0b4c99b579b8032536aa2bc4bd28ad5e66a289394af2f24942675795a22a0a5c04455a585925692bc9c2af0f461adab81c473186a194c0d581a7052e5c0abc8c7a302ae1592bc7c80f05f95e360d094e2af172394a8757898ec60cdabc3d35b066e1d7c2c45785813a1174a588c3503563cf43c2825b2f072b5c23b56ef8092044cb775781849e0a6abbfc9250d6d5df6203844aaef7101c17c525f8292041c194925eaef31a5ca0348f58f4623d2935c19324d6507233ac67508ed5dde416844eaeeb107cb95c10b2e55525615787a32929226643d8898aee7102c3f457718f1e0e2abb7c65708ed331e2448cc6aedb14dc2de576b8292079abadc0992eb55da62ec84d8a877150ca1d57678ca211dabb2c6970d655d8e15787a3263b058c98e537d8fbe1e4a37ac6f508ed192e306937d0c955d863e886f6aebf0f7411f575d822e0222badc53b29fd5d6627d88bca8470d2ca11535d81324d72babc73d0c715d561d48356aea7033c01b5751897212ec83c46138c2612aaba7c17f05a55d36269974ba43e0c32ba4c34d068a045aba3c481251d5d161468281069d5d0e28294f8ae8303cc1a7529d855e4a72099c0f902655cfe20682f8a6430c3c0c69320ae7b00c411c573b82924982b9cc2af256958be0da962f02814cfe0a2933eae6b14ecb9a573785ba52c247ac1e711ea15a2a4ac697292922ee45d892aae6b052c2b1573381e6033c8bb5609896a5822b98d4ff11c15cbe0678140ae5b05d42a4858cae57056c0f354f9832615042d051c5a9f21e8c8e2572985925b7ab93c1752e4b152409e53918a72172c9c856ff81325bfaa79cc3529e652c2b91c409089104ce207813303815c860b981c0ae3f109c18956c3896a5b0ab8ec8db12455c6e02f806b090d3c760a6815902ce3c729f5c23727d54e1e00e9386ae33027422e806b186a52c4255914d0b6611dab8bd10308f2196a89dd13b015106e603381b8ae2b14ec0aa8564ae2711742428990ae2310f41f7570f80d24baab86c2ed24c55c2e0358c35034e4baaabfc4b32afe1b427c5c16702ca3e2ab84c4bd09ad5c1e17681ab01915c160428090ae07445404854458b8e177c71d4fbba88a134a6f2cde70bbe37926c8c5c70bbe3eea042d4b105da30d402f82931b220214239847101fe44226c8c293052a52c417682e9186a1174aeb805f12ae5b5423b84531b215c06240808ca72712cc9c956ff8a8222a2b7ec319229d5bee02b9310adf30a1cb6f56f78bc2175482756f58baa17ac87456f3836a030ab78c171034258bc8bb56ef851a0222188c2dd06214dfe2a9937eaddb126cb75c4a50da15ba64719190adcf1da429a56e5891211cab71c1ad24c55b86010803504715b7e196823aadbb521ca5056db8e661ce431e56d9adaa11da9b3cf3d26cd5b5e02793faadab03fc1a756d387ce04a41f756d189661f0c0be89f0ad9f236c47052e9898e4ba26c8c05f013a44f40428d90acdb1204a0056658c020802b2ec4c32cd923163f988c4ab2f0ae4acb53e382964f8a98bc099262d4c5604c9314a48730d492154aba39a52aaa64c74b2cc9525e3fe965ca6a313049a85433898a50ca15dc393057533b625a94c887570eac67653ad8a824eb2887c2b7221d479625e9496a35b02548f2512788fe449a1abc3572359591e8a49646ac4b17dcb125305898a4c12a81c2b92a053f661588fd8a3130ac48c440938572024a9abc06d26ad5a8e25b96a2acb30d5cb2c559f8092567a3ebc3f90fad163e262858ea7df0ffc9f755938cce564a33ec7570cf9546e2fe951aa9cf12d4a7356cd896202ca989c15126253ca63338f28ac1712d4b0556cb87a658e2b2bc3d52cad3fbe1b28feead9303dc8f551cf8eaa473ab63cbd9173e1ff45ed56c5866e08eab61c5492ab94486032847b22415b062a481710b155afe0f894e2ad7b238cb5dc5e72a755aa63e196a8ad73) (q (ReplayFast.packedGroup 6 0x21c448451c1b04a40ba686c5411a193fe648190349b674c544794c05980a4ea2688c089068a15ea686c5052c464d3c9ce4c05919a5e2a099c13315433f242c1c2b71cf504ce0998319248d04cec2a8903026636cc25e90350b06188ca06892b23f6029473d45839f7639ca099c6a91206575c923922f05d20bb4099847b2b7e5564b82865b01ee5b5439e87350e720dac1b2851529f616b41c684e30e3e0c5425681830f8a0f9462f8f47212a3a4c7c4814718c504ce481924705ba3444aeb82e90cbe1aa408e813301221c7c18a84e10b06188c6588c051a2659f42948d0c8b073e64550810b180504ce917857b06e60d940798903248e0b7468895d705d2197c0c682ed0d520474099858303813446c2a86971ff239cc7b88ff102b2130c32380a929ca1b6a2c1c71f062a32c42c18aa10bda33ba658c62319612a867cc85e92181160e74f90ad05b356bc7a9413392060b64917857b06e60d941b595d7248e0ba432f98550d52047402f809d29f62a840998ff91ce63dc47fb8ff102b21414054980b273904ce041985b0af60dcc0c686a9023a0c5427084dd0266160c3118d10826715ec1b583652da615240bb85870f821ecc1f284fd249e04ccaee45838d2e160a8a6c62320692a8634b83152da61e5455091c102b233247cc4aa199923a7a2c1ce9f21363e6485a90ad012a115c261914c85b348bc2bd836506d6575c92382e90cbe0bb4354805f05b21c7c907808d09c213749f985832bb6423c7498aa11f11160e9f9922f013a53ecc2d8582a7e761547398fe92fba3ffa2c1c6a905b215ec1b9836506d604742c184fb0316334cbad93f318be423c7498f892116188c0ae983ea7e704cc09b93f2aeb7287c1098a308b071aa42a485832fae161a67ac73b0f8d160e2a486a905b2615408e8697028604a42c18cf5211e3a4c934c623307d160e0a186a90f2a160c8e095171461483e16c922f0af60dcc1b2836b023a00740108083241e49a4aedc181307549a616c922f0af60dcc1b2836b29f6616c9348605295d49a616c809d095a1524271983527e5483e664908e9b67429474c8f931fe62a863118159307d240e02f829530ae011c04489032e0e28b688a82e9248d240e14a985724d2017c02380892f92449ca0b809d145a0a940588499093612d4915924709f615ec16e82e906ca40dc38d860b205e12f490784cf11d224dc97187d1120616e4aab873d09de576a481d02f0d2e616c819950f11c623a4481893725d24282516d857282e28b481b40df808a056c06f4a2d852a615c934805f008e02248938aa10586539c0568173245615ec1b2871b0d06182c81784bd1e5a483c2678a2d19de2384bad8ff499df33bc65782131a252a8602f985715425bcc92380471b6606148e2c315015936ce25a831501612a8602f8047224e0a54be492690112578c817810530b640cc34b8295008e5f2455095ab096a02bc0a18db31f225a4c7a64db388ae543c47188e110be2324bd293951e463d1c000800b01bf0ca406f4aa18c0613eca8788e312063e4484491c5212d240e2e684570a0a2a8438d86830d1653d47fa90df0a0a240c6d9585b81ee1462c2bce7b30ae6154c2d9603056e3f22c2dc711206d616680e82b31f91423684693031e8d615e38e902eb037211cc0d58558082011473958539cf6609625e954d9eee521ea43954c9a8f2494a0649038a0a334c1098d46852714140c994f90a820524480890310d62334c12812285070a0c149805f2e0e4d9ac28c4e11b69613e14a9269008e017c044922b0af60d9415f86830475613689c9332b09706142f681c0b0935d1c176805f251e070424080f3010a0222ba3c05f29625d1c064539190d624042d1514d8a0a4e42440c8631101347e1b688bc9a3b1c44160940109024534a584cb19a3a32c43348d1eb08f05347a45785834e5e12bffc1a12ffd46e639b91b8ae331f4c5e7514d85121c44a0182ed05d2017caeb809d090230d4079834f06ca08ec8a686c50d7211dcc23971909da1452c23c481022e11741b284ab0d7208ea36cc9370db1611607981c09a83050409d816f070d32166a08c8501ba35eac21c40f071961063e197c0b07f0adc34b894eb07b1eecbe055ff8f6657fab99c1772e655bd62f096f4b0770e1462f45838b061e0c25598398f8e60de39a86a6b06b15fc0948cf49cdf024c737583386d6045a13fc27f270d45c68b8873d09f934466888d1eadcf1794b734e6f9cde409ac18c5db2dcd60be0d2982d8bea0802b92d7ed04710a1e265934084ff0a1c13f834eab03068c1bf9724a40b063c9029580b05706349a0582987820502c13c06508f611c2639c32918e560960059394b047034c27e42598f0a09641a75445868a5112c10c2c52afd3b3e2f68eceb03f478cb2a8204a88b0d0c1804e33a88a38cc2e98e368f9f1f3c09d421790fe085ac0ec5051b73173c3e98db8b037238caa652ada55a028ac0cc4c926814aee2f692bab02f152c2e0581588fa11c2be5c7c309661b42b7cc5c32f9553a62658541033653a2abfc7c32afd5af628d953e85d70bacc0a4615908e5af221cd403186a52c407982ed022e584c19684392df2185431c87330eb65b4c1c683e6abb311ecaec581585de0d3a309c4610c25604e9c4823ab0230564054580fa2521dc43ab858cb01b0af40bb938722ed) (ReplayFast.packedGroup 6 0x575ac5ac5390b9a53dac59c14d2fad5e66bcc84d0b163107cb0c58af82b246a47a158ad8b9a1344a289304a73f1edc9cf58ab8dee1f6c39558a9800205740059276b14f0b3ca95568189ee5a02902c86b222e4812c52d6f3036a58bc034973f24c5628e34b9738b14306d42de56158bc2516c4719245039a5d8a996c2b12c2a2134425892922724cb424a97c2b13f30d427185ad2ab162761b581188deb16c437a589b82aa4c22c4cc03b01514c060b99300b12f063ca1a531ba6361ad2c4ac8290d021dbabaac7fd2ea95246195949104f1624e33b876d0eea1cd41a2865ab1231a048a44c7998f20ab41548fe898f341941598fda98bf13dc84543ab98be0eac63c8c6f072631c263cc3a5073231e2c47c2b3201903d607980f50185393674a81511c99623686f8bbd179614745d9588b8fde2e72c44d801179d187634f861caf8b0d34be2534781f2049c9a351ed8a864d148f69236b10f44c4a2f84d8b10b453c20980c2b1071dfc1bd5881809208f41b1974525ca5d4ac3fc15501455ede2f197b6b0fb13bc07d80d4a937012ca4d587b8eae1dc2c3cc69d207161de02197d28f27127424d840b080a1e4ac3ac7c507cd61ce02182b7221e12347dd587180d611cabd6c7c32f5961be13895b8b0db5284a2f9322b0d705e4ac558698d3a12cca51586784d22d12c32c29b0111618e5c58b7f073a2f32c30c16d2771617e134830cb0bb0c041925539821a54e2c2bd4a700025f4ac27c08100fa00dac26c5ef16e1606ec0d93aeb093011cb515841821e2b7ac1fc2712b6d2de65bc8b85073a2e72449c893253960ee24a8566a9af238ca6b88e082bf057c053580bb01660d6470966eb0230514b4a580ba22e444c90246158c2a3d0a9f9c4b927e55fce25993dcafc7057499957d7808225aabd2c1930a824d429ddc4b900ae4eeca2d578b807a563ab17c54f2c5d551627b9544af0f32041ce8c78ae8f1d3c96957078bce2e62b33c2cf2ccd5c16474922c8c6318c49c956e9821e5a3e137807aa7cf051c9f340098012003ca7f568b90ea07829f3d1132f4a004c9f3512782c6449a901c795240559b632186692d1e11dab11c5152c071ceca3155dd8c3e1abaaedd1230b19575e30b865aab0b057474d54fb8ec245e2a7ac043288d512ea2597648c2300ecb0142a385461844229823ca9cb1f4c36cc6d911a14dee9bd8f76a97712d499dc1752852152400e813b027e103c99d547ba9ea5ba2a2cc623056a500ea0689292fe54dee21c8107010a4deaa00c8c910b94fd61b29786a7e700eca3d51e589666102492d1e5124a5fc29ced2d928a652829c8c193283a15049c848bb82b60ca415a879d11754e3e75287d31d394dee231811509062baa929c53b0296494a9b8c057269f130ca2c532fafe242ea46bc8d72ce54bae3cd97e2a42f12d404e94290a9205d49fa51c5858605ccb6648bbb00622ec35b51c182d2449e3d185689a3b1c742434a2d89f624c627b8aec91df1d7c19d44399bfa02165168439010a500c088805f2dde4baa21cc931099a23bc04284391a3a3fe68b490369a3b021468e8ea088730214024828911de1aa449884cd2806500402f95d71cf64d2446382bf309e12d492380c328620ba4079834f09020d9421c823904760614104845329765bcc23b873721f524c64778085126240bc89095831d2d24c6477893108c60214a0084811d33560c73d4931810a012402f9127309e3a62477cf772dba23bc042902f224240b2477c4632382198c8e28f77010a500c91780f3248e0b7402f828925d61c5c1b290370c8e130c34b86db125e24c442388ef1ff20a9411d871f0c3e40ec3b4866ca38b59b404251c1a06a0214024805f224e40ba7fcc041302119c641986709fe7499c0f04d9591061ac2686c54126e24dea042c085145932160b3931918e761344254a2dabae40e2481c1931a1921be8a98dba850717442828db4810b017c042970710de011c1418a2d011121be02f80852e0e21bc923922f05d2069c88a913d012211ec8168e7b010a48bc0c694d927463fe48198f2d2752150430c937a90df240c8178e7b010a21bc61a902c90df4e8c0c681a120663cb4a87854110de4dea481cc7312063fe404293a3180a3fda639cfcd1207240c042846309023fe49d1805f190a36547f98c7301913fce02f970705d2445418c809098e7017c0429707034e44f4048911503de07a41749037064a0b14af18c729b2b3a746028e9898e740740b28c72990b191c231805f2bae1aa42c18623023a34146ca831f062a197c32c809101920d1439e873503d213f419c8c848c431884b454133a6063d4a042c133265e485c09994171faa4d3c90b8133008e505c481805f1fe604748e097471ee212f461a808505ba179c08584cf11d2239449b88dd2f5e190c23b85030a66199433491c50b5a33629a7d21712063f4a90bc133242e4cbe92383152695485e90b8133282e40da90bc903026640d43118047282e017caeb809d023a4704ba3845d186a0214174808901e64714b798315016212d427d932f08ee16b4817903109ee485c6d3532f8cb6114c39e932ea38b011c02f8085011230d4079974705d21174aeb809d30924d3c01b812723894d3e229820b271e11da8e0c04700be1204ac24133a38204cc907c717206d47068e08e7a921337048a98c4a90e3))) (q (ReplayFast.packedGroup 6 0x5da28c9c05f23264e82902c8e3240a2382318c03f26d118b6138956c8c3b18b431842098412195430e4fd98bc200f40838fd8a59f099cab652a185c6529a8d0c4d328a64c3288dc2b12fa5423601d8fbaa01704345704fe584ce56da7ecc4b928f1369e01e85d9021a5a026d2c697115650326d1c2ab0435367e17191449b331cf4aba4d8f90a24b3a6c3c4cb28553616213810f2abd35f695088569af707fcc4e82009aef0ac4bd44d0799fe341c28e8d009a0b48bc02f966899df137c1394cd3aba6329698786470d2e130c36d427384e60c64b58807d04c212b427d811109ba446c25784b109360b74652840708261054c4282010b7a050c28c8cd31aee596c38382fa99a740dcc6298c9198713dc8374cb19e7e41c40cd8ef0994b5ac4139824f222909ce88d8cb1194a012425696b109f6044426e849b011a017c13982fb0e0e587c661841324ae14646bb8ba30a362e92661c063317d10a6baf823c84e7329402484dd011a007c65884af223629a410684ad2d6213ec08981c900e20c0c18a831b1afa593c11c87630c7229fc39e838f25ca555c1f88d7719a655941ac84291186221c13982491b32361c2908d8e9963329426e871d2f7a1c0c17d4ca5ad62044c26e911b095e126cc3a8ca519621c643818cef0ee2330c88197ee99871cf439c8cc299df1cdc3998cc3aaae36042dc4cb1895e047488d8a69194a4e8c26e98751a865ac40898111095a12c416e90371986631467783151afa13dc7fa8cb1215933be27b8ff5215a45148374cc3895a137427d84af023a40dc6c284b11af66154082849b1986145c39b873b067233bc38f87071a0a631c6cf96a505b536167fa8d85215935ee73995171af5367e98c81671092218407080cd1e7e3b447918f531eae09a4ad94d059a0a631c67f4cefa06e04743e28d810b7a104c0f481ef034a33bc16a838d07de0eac80e4cef862a0fbc1c683ab20563fa474985db056e33ba6c0c6ed082a1f92661c49b0b7235dc4089152994b12b4b5884fb0222137488d84af0962146481b8ca5023a330c27b8d7722a6206c6c090b51fee36163118d7a9b0313dc2e298d51b4e35e6a8b8e729987425c7fa90ad1b0a42aa652c4ad09623294c628ca50e3a12c4c2a84af09ba61d46a1911b095a126c16e98c7198648bc6bc8143027613dc77e8f4f275a42aa6bcc0a9108a445c27b9097223a3bf2661c4af0e3a631c38187192d62330c88d96b10222044c38184dd30ea12bc2098d3d03de1c74c6387190a3212b42588693231e35fc6bc82db295d34f612d834e9987044c9c491e30ee21ccc17d81ef03d2104c0c684af0962536416a8d79071a0eac8464ca58e321c0cb2584dd30ea12bc38e96b10222446c28c84ad09f612c46bb86812712478c6618ca503de34f4751938f177535f638e871f22a534f66bc8d3c86ab0d54a484d79895e12c417d82d5245e07a41f74d3d85b634f467f4d779af235dc2908d7c9aff1d6c8d0863e9a870074012808c9a7b3f647f24cc39af2350c2cb8cc31af634f46c0900b1afd350e6cf8ccd1b4a350c6d185992017084c3f8900ab1ab17146428da70d5a36b200fc027003e0232c67c16724d132c615b8cb0b0eb5ac4089911b095e12b4258849b05ba098403e824f06325e0438c8703305a0bfc2038413082a08042de8143206e6154c3a98cf1d463a747228e971d4a130c34b85c50a72025c22b879b09ee125ac67d8c70152212c89c95b1266641c2c3ad06f1d3656c4800c2a905624002c16d88505f15ac626e911b0122093c18c92552d621a3438182ff274648bc0d385191b055ac626e911b24aa60b4b5883470a324e8cc3a58c7b18e40dac62c4f71d3561d6c3a8090ad630244bc080492d6161d6127925506320bdac16c4dd012260b4383965b1b0560b692a84dd012253b618c9272a4ab101c2098202a2370194adf847b08e2096cc6284df0dd653b418c867b05fe4954203911aa9db56fc23d84df0dd6631403284710122633c92ac25b0936530439e911529da43ea88dc06508f6022c024911b054a0d2c1a18413081a61d40fe511bab7e11ec0328471305a446c02492550116023408890670826105426f849b0b7a5304c69c73d21f560b6c1698c52b7e1bac18a82fab1a31fc46b558cd8fde1fd46b65565aaca3582c16d8c508f6019423895bf093660b4c66834b0686101c2098415081a61d40fb85bd0dd643ec39e94c1319f1c7417d587588f6019423884af095a12c424d808b040600742ff85f5028214540c487370e760ce4c3a58cdb05a6314adf825b08f663340f4809106321bac17f58cdb18a12b427d847b2b7e633404898cf0bfe634cb0f98d0b1a7096c14a865105fd63466838cff0a562ffac67d15b0cf65e02c66d5bf04b64452c65c31706d25df2c16d8c52b7e11ec032847131961c74385825b0602196c1a5840708261cf4c168514b19756fc37582fab18b56fc12d847b00ca11c49d1922f310a069c28a873d222a024414b94c0a11b423474958c19d2e01747224d05823a3a7cc6298c11a09632615895b0b18f0adc1588fdab18b40dc74698c3855639cac60d0370c4639cac5fc05f05ed62f64fc915aa7a74f4c05d578186325e02aefc5d12bbd4f5e0ae93d6b177066c9a19111286931cea66816718e562e602b967311a6210c96c58b78fa62be2378c6f104b6) (q (ReplayFast.packedGroup 6 0xd9421b8349089207bc59647ab87fa47d22aec365073e10dc1a4844903f62f34598837da6b62ee41b2839f086e0d2422481f503f64d6c2c48bb318b20d941cf84370692112c3f6844903de42449ad855d0f5632a46ac83fd02420e8c3bd837d116a256c19b8741192d1eae62c855d06ca0e7c21b834908961fb422481ef03f642449ad87430f5632643358c9f0746403413482711fda38549728049066e3d2439b876321fa205c75b4c9fa6b60d94bc48d5699331fb42ae87432cc225144878b89192f0e8c96947ab993e32dc1fe812107461dec3d592d298b357241cf843706ca0d2422481f503f64d6c62bd3f5161d315662a8c591931315664b8c550cca315a64bc6690cd6325ac23c05f0191553e587852716154fd69fa8b0aa5a340349689026aa032c5458b87ef16254c3e1828afc84f30d7c12382788e5b0d7c3964437886e0e7c9ad930f089e07ec0fa8b0b2712553a9fac527162532263fd87f11939321e6438c88a61f0d942228116a35707ecbbb4599961e2bec2cc8b169eb73244647866b18a510de1b29847086d3c6e2e691aa9da73c6c7698f9502923d3a78dd08b1e8e052c7c44ed382c6055c78d4437886e50e275bc14327ea578ca5e859731f2393405a8227006e12842de443782865eac2049907320242449ad8365086e0cdc8e493f50e6e3be47698139027a52f400e849b015e43ec2ca902302ca3ada769c14327ea578c72698eb009602bc9318ed29df3050cc7b855a9da73d6c9878ed31df13d6ea808f5aa61f3ccc2cb849b029e40ac811930f0ba62ca27b0cf610ed23d8a598c52717ad165e24d85bc8b2b63fc2cb8b310b2a2c9ac84d02b2046174c80f45978b2e16645e25907880e5eaac82c0c305ed63e61b298f893c30d94c2349d793ae2782bb7c06f2edd275e4eb852713b5611e0fd8116ad8b081c11e51bf8eb25b14b1d4e4da37e39340b398469c9b46fc7264f49813e026c8df8f49029a3a52c81c829127963fe5e78bbd0b3a2ca2533ca67212a409a533c79f0f3a42ba51cc2b9206d279e98f865a873f0d94bc498fe85a30b4451c8a67073e279a643cc510cd2321ac80c40b2f5563fe1b2811906ca0c84af1964f040e5eac21a8116b1fb0ae480e51bf82ca053c8df58fb8fde337ac7cc3370e6e035264dc66b1a2d316664d866718b163de2af855d176563d628e8998b1e710141c358f180d2030a174c06905d20322c77c51b133142461b28405066e1ccc1c345598ab62c3c2ac8b0a8ab72c545dc855b179924ee49d9090849b094412643ff915e0ffabd1c03d09ee5e8ac76d4bf08ed63ae02594f0b1d3059c4a058e7927e5144a9f568b831e4874b4558078076601ac72d11310ea577ac71c6ed05f11bce25285c11d1e1bcc20a85f30fc9632635284aaae2b176c3cd9714b1671e6c92456a180ae4b729ecc19927b25a84aef5203a4064fc2a35d46b316560660cc9818a6230174c649310b1c31c4c8135835897e063c05c91173069637e0cc8d86ac3b017c062808b011a621407a961c866b08ac19a424d849a00dac07c7890fc514be28285cf0a5d5ea61948004a26f027489b544d8bc25134a2d4e358fba104c2de421f986a030c033851884330db4c074005843e001410c4df39c1e3f84bd48df29c1f383c84182671c69383e134826f1c1d637631190ac852713041494f1988ba121a6b6cf191f3135266a483911ad9636e2d6940eb1b31cf439c8554a63749140e6931aaffb5fac493461b806a082c39e87390c365ff27b2c199031e3d9278ccb671f353b5e78c8ed696cf188c7b843f387e60fd45b3446d95ae00dc23681010a31046e038811ab1af084c7e9580b8e3e1c743ba575586920d0c14c5529833654a2b44c4bf301555563d786bb0f7a5a228bfc5f5035a06e4931917f2eaa145aa7fd5553089515ea7f9456b1ab00ec99558cd8812112ac64d4512a15631e0cd8d0ca2234e648889536aacb033429d803d2ac95e962e897a49a8f351c92c58bf82ba369ac56c1992bbd62763ae9178b12b12c4af4588f82164f2aa0fc99710c2507abaac73b0a9636042de517f8b7616fc2a68d808f57541c1be47a98cd6084cbaa472d848e0c148bf433586c60cd2218c7a90e5a1eaa217c363069d0cf6218833d085d0e861d0839907660ec463d43a1874231bc1db8d3287430e841cf8c769a5f0ecc1d08d2e95a32b447e2588387260eb41d28d329cdf39bc73c5875868a0d3408d57efa792517caa446718ce22342896c03f2259385e70b97bf84ce5ea61388fd29c2f385c1348deca71f064c9c757a18fee63329cfc4b3273d5d1e1ce9746af330aa4c47576980825efab61c09f2d8536462f08d90ae2f096cb8b549787e6525a8fec4cb23f9545e2f89516841318bc104575f86da62521ffc3ff310555f6256957cad7b06bcbd053ff803250a207dc0fb27fd24ce2638932a0cf4f448335599898e566293ec03d24f9507e01e941ea8431294a1056b18f1212aab40c6e90b7159a60b694f0908320cc42055b7ac2e49b2ad9d5bf008e19ecaec5575821614d2ab2c4f725225014bd152918bb24a42aafc8e309b1554601e85d9021a5542679c4bb11c233caa8bc5432965524646496bca8f312fcc5654538982015ca15c5cd2f314f8606282f526cd4e3ea0e85d5028a041c9f053698be6408a987c18d033616f4811530d91c6) (ReplayFast.packedGroup 6 0x47d69229290a397152c25551bf993a31fc64187f518f932768df8c9d0ff232428dfc7f7100232528d0c2712be5195ec4281c080df01bc32b8472a30f4a14267513580920a44be450fd897214142e685a090a30144a8288512261249ea378926a1230b8c491892b1252016c46d889d11d247f418787f924b14146a8f8116a02b01449ce427f819e09fa800c6fb0c1515f602580ae8adb15f42b64fed83de15ea7d8c36d0edd3ebe20592b69f27104cba04f618e9e0ea41954f4986ce46fa78fc7572d353c3e2a685b89df30f848cf47598eb24e1275dc12903b93ade3ac83670671040608095129d03547c03f4389879e0e22128c251045939d63d19764852b0a54be446d582fe562a232c505092a12342e68e75120a167c36a950f28a2119273ac8e72a1d39c62bc84f89c9303349f148df8d2e132c46f4e158c865eba47ec5390b8e23f26e2c0cd2f4532fe02889c4994307cc0614c5780d65b925e2c5f1035a48e24b4c96924492e4665f8ce50fe61ff43ff8dc092c71f4c2828bc484f31d0c13c87ef11162534b30477d896257da1fcc2e309964f4a02dc4bd1246236c495889d222e0b8c8fe9131017a0c3cb0783f90012166c02d877d12c5245e25e911705c647f489880bd061e583c3bc83f90012166c02d8962920f183448b89070c512e261bd95070f4d2d1e0ae8c52968b188c5a249e18ffa40aa2d8cb49168e19945a2455d821a156a24fcb8307222e421bec5df0bc63e4a142c5b1256d020e5e58bcd0fde2f3a03fd59513c2020c1be83d307aa0d94a1c8433231e58f411b8285093e01fc6e2449f8b121d8c27e845f0a8a13ac2c5849f27d50a1627d837d010632844f0943908820d948c78229046e1574b1e843303de0f4c1de83d5050a37145c48c569b8b4b940464b8980fe38545928995176e2ecc5c481210d0600dc2908f611b8a2ec270ace15179658cc5c58b290a3a1a0c0908bbd1b8a3d8270ac51b0a4e26ac5e0803730fa371627794bd21f51576015802309f615726bbd00f1ab30ac473d4d5796024c3c57f4cb7810a256c2284cab88fe0472654c7ef1699327e4579186992f101c18d845087f70fec1bd48138816204c2284b8d971a56147304b319e3a3922568c78b2269256672781511d35020eaca837d07a2020c7f78365166222d602489588ef705748e5408386ca045c1be83d307aa07ec142808284a7630c568408386fa10f4129877b116a020c74095a517a5020e1be808307a22d5a129c8b504a60df4a1c81fb07a60f54142905297a740541558fce971b059c0ac8f948abf01042af477b93c21dea4adc409080e611a3bdcca106fa0f4464f837d07a60f54142877a8f570a244ad477b9942020c45a825306fa0f4c1ea8ba516122eb43bd81ef0f561ab46558bd28f5722d412981591f611dee1de838f0ef61ab4829477b97a62e3459587fb0e861dec3d59507192d32863ac837d06ca3282041c37d06ca020c3ac8ca199521dc22adc4bf2341020e04189e1194222d480a83650ab532ae2938bb499430df41e983d50509020e1b2811906fa50e421983d1010e020c65096c52f5532861be83d1287258440fd88b504a60f4c1ea8c9f050a40046504ca98882045a650cebb055639d264fcb5d16c2149c5ac4c998fde362262cc0472a5522d64f088b4975335dc56848b5ab2a0df41e983d50b123fbc1e88049116a256614096c4916b0df44ac943884a70d941be8253116a2cc64ac81168ab33ebc2ac8e5702c23c7a4c9c4c926bd15662ac8fae92b7012494a808c92b310cc88a48b584a60df49df84332f55094e1b282530ab70df421e81168ab3052c0aa8e6887473714748826f1ce10a1677c855884a75654129837d07a20a147f78207009208f2142c37d07aa0f44142990307a6562c1b28349116a0ef4abf83a30df61a7422886d103de126c09e855a911b05444ad455b8ab622344ac954f1df2256e0a68ebe92b325644ad8121161e1fec58a495b97221fec5c5495996521fec597488d96262e3c0908b2c8ab73d647a78ef90ab62c3c3fd8b1287470df41ea83d106ca0d241e988b5050a640c1d181168953127c25486d0874755fc1a4874d03de110444698f1095e1b4427184a9094a1a8423d8d970b7a0e8cc2d95531df23c3c8729081219244cc87349478bb61714762474d8932128c368428586fa0f4c1b283d507a20d2445a82530e1a1c3c37c845103de0a14b628fef2afe5654972808d08fa257419c87370e66555c3f2988d0d27165cb7585bc850b0d9414280490231157e0b394cd276603a2142c37d07a20d941a4870d08a207bc37c870f07a622d41298fef067255fc39b87330eb21f9408c80830d26194caab85bf3119094e1b282530abe3fba129c37d07a20f4c129957f0e9a56541428087320641445d58ba9174d1d361be83d306ca0f541a48323116a1d342ac48b583f620b4228474d86fa0f54191834906ca1d34228882d1df11d361be83d503f63be221bc49f093209321bec365086e0df4af1855f850204622aed6331352149c4c9437da3920df21d1c59130b616521cfc52713550df61b293ab06fa0e8c8488b8f06ca0e7c21b8349089207ec848852717150e8e1be8365073e10dc1a4844903f6316422587ed03de15742af874d07461dec64b895912a6251c45783370ec61eac45a85271942598c65548b5873e))))) (q (q (q (ReplayFast.packedGroup 6 0x2a14a988a7495931a344e5c68f21451d367738ba9201d1b5e81d992f053240744c68421201d1a163429065084e3e22342c42108463e1a18bc68f13210a66509992f207625e41b486d70532112c205868f0d1a64ca14cd92f201e00cc50989790dae1a141df84a107ae04fc16782cb06d264bc73d8f2d062e10cc3a6824f05ee0a649d092728e9b11748168685054a292c773805d0df20fe481c431786d200a47bb8451062e051c20489cb0192063c77346858d0a1d3236bc97906d2284cc9786d72a9e112a36bc4070816118422e86f923be26044d386d713652af63fe89aa951b1ff43ff8aac941b036c5064a4b8052453a509d0350e5f64bc230845d0cc664c4c9f99430d961b0c5098abd0e5e19ac54691d91415284e2308035004211745628abf146e19648ec86eb142a08f45258211060a3f6a397d9430d861b2cc988663325e128c24c8461006a0084017845d157a19ac3978781258a553c8cf8241142628ce3748658942712640108c7914651cbe36186cb20762b243fb87f5328a651c5098aa90e5e1384afa87288e5f0da401a80210e5e0904bc0594788c2117432e954f22cb0d148b24ac988c2117456491d914316516230845d14f247645044abd8d8640ec230845d157a196432e86e92a9e0d141a48ac308961fdc53b594388ba198c2309931327e650cca286590dfa1ba481d84813265651681d845d158a2b1c33587fb157a2a34b4f8aa8b28764fcc9886632076269c230845d0cb2118422e91d90dd2285450b87ef143164fe331846108ba64fc32e83450ee9650650b87f3143164fec9889a6b27b1e049274f6186a63d82c9dd8cb236a57d2c9cc4a31f173e2c1b48c970ded31e60588c791d263a341538e72b26f26bc4d587fd131964c633199310dfa644e22e9912b2672a3c54987ef1529290e5268a42b25f64bc38886ff326564d6c938a16b23b64744bc5933a06a64c622e902d0c8e40e2c97c71708ba1c4423086ff0cb211742408a8cb25b2a2c3328a8eb257616473d46d78dae40e2c92d925158d64a651b8a330cd227fac93ca090ffa2852c92cac50ffa29e2c91c485214729b454787fd15250df61be90a30bd63e52c90ca570ff2297a89dd13b0ac9647e1b48316aaaf117c22e89ab0a5a14844b695571331647633489aa944300ec51055b785c656dac8dc75f047d646624c8021015d645e24c802101620f5c05759158d062642c89c4811321644613081050111643e22e8483132164361388850b21705e4a78439f873e58cac83d3990c324c12c64c09d0a9a6322c81c227046600da900c347240160560329814a82b50542984e539ca605447565787af0e31ee1c883a918f563fe04f85492fe533d639b8cf4b1ef14ec0a89290b18713dc08685d90a61628627d84f2b057042cc1542938ba20a4ac46d1cf2985613e069959ab08f42ec732cc732165230625d88c09cbf39940ad8e5eaf57207c7d857a38a96566aa64c54d2b3545f681582ad2035450615883f905c600048a048098f021d4c40487c69f170da4191842a8e5b19ac396472f87aa208c1b0831b2ef9189e10886ad0e9619acb31894b128a244448786270e5e532202dc05b2ec939967c58e5f02d239928b8c7550c71343e8be85290a5a343a74ac76122e1293652687fd149533a63fe87f719d1202e40582fc9cbf397c0ac815d1d29397e7c58e5eaea7027c0309752af13153cc5048ed8812101c9314317880e0c5c2284431886254241954835906a23b2bafc57f104246eaa8fc36f2a3e613c08c43898252103c1c4433587be0cd218ec369063a112a925c1f524955c761b4831d08914b8e124827a9e531d54baf464d86b2183412482130ea20cac44f88a3122a24444448f290c9a189c13a94510d2e130c18592e32e3a1acaba0c5430b15213e42780a6ae4b4f4423b4d97ad62365a72ac14d1ca9169e2d38faeae47053473081451c9d5bae1b083d108955a7e270868309015a6e4f79722aca30b0c9a55535808654d2902c4bf240a1352b20d0af31ba3fd2b1ec2a91cf533f6923824f2d3d2ea6171903884a7094c5d48e8698b70e7462d42539752094a4b2c0cd12c933e667c8cfcabef126c27153358bbe5e5c99a55f3897e268aae4c8e909b156564179499040153962fe9640a72b2f3499ccbcb0ffa2e62139c4e304e6491a6dac6471b69370e88b86971152003c8984ca5994a4ea2534d57b1e7d097632f8a6904ba453a36cc6470db25bea6b7c7c30f761c8a692c057272a130432394e49a470aa47dd4d219b82370c3fe8d6e99f71cec3998791267105360a68f2c8d9f05340b38f32838b0d1c1a181c48d7f1afc36784aa99f3348467d87ef19f134863fb87f31a4133f66928cfd0ffa348aac2c36106d208faabfc499004202c2abbc75d09f1553e3d887bf249d544e133803f10a148c63c19230aa0f0d241a182a0a8fb16ccabb50f784961b5c87b546f88120712a28c247061209d236fc421054e0c3a23ac7d325d21b7c24a86430b3e140c23a54398a72131c24b53f58a8659429f1d227266e4f4e00c8315229d4efe01f947ca767153c09d47abacee23ca00fc2890f56007cb928090a21f1a5c88753ab85625034491892b222e47ec89880012af54e766cf900ca70b0aac806535fa01a4c3e15592e584ce57ca969d43528be24fa14cc369049e0a6291ccc432a6d) (ReplayFast.packedGroup 6 0x20de01a8021311918fe3aa863e8d13193451d80eb102519364b980eb0f960f841f1803500421d4c3448241102622fc32689fe9027126401080b112b11a2623086390c7e1a24b704777abfe202232ec75709f9160e01a80210eb6646a13aca13206d074e0e9877703a603ac32e881304ea113c2508033106e586c5024275a06e198c181832106360c8c4be89ab12f226044538aa10b060d7c123838f2dc209d41ea83bd110a26bc64f89889027074c07590370cba00d4010868d0eee204c19094c31425204e0e9877700520db464b914f0cba1a3433b868101d640dc01a8021089e204cafa8d770e9a460450e477789320084c8b80b10c6b0c8422741d38cba03ac24c80210c6a0db434586770eee0c8448a9917015e074cbbe91ff2bea138c39349158eee03ac31a832105ae00d432e868100421a348c047778cba18d434580eb2afe1ddc4538a268eef55fc21e872f144d18d607586352afe1ddc21e88378e5e25f23bbc6352afe245231ac32101d620dc31a87cb0042489c16b4635864220dc32e80eb0932008431a877703f202bc16b4777864240ec24c803500421ddc205844b09c61a0cac282d28c6b20dc19082a50cba03ac81d80350042117c39389b50eee102c8da844b2dd60d1c1b582d7244e0b4c11f8635249e13fc3ef8cea936b40dc24c8021005211748d581f9015e581c4d7879d21123a4c80f94491c2520de81d83d107ae20dc0fd8973130a035c4b6483780660f5c25083bf027e0f6424c858b13be645c19f465d81d640ec25080330cba645c8b19037106e10f43958a2f14660efc1ec813f2fc226d24efc9e913ca1fec4ef4a3381d6197441b843d206e645c5194a2f887a0f5c1ed81f91aee28dc51d87fb145d20de07590370cba645c41b83d714660f5c1e99037322e0c8cb708a13954225f241bc0eb206e458c32e9917006a00845098321064620dc81a823d154228dc4ff866b1461284e07590370cba645c5098a339aee25f2509d917094200cc502c3bf027e5c8c4b94a038b5e2b2a4dac33f12e5256655090368cbb197424c8021064202c448ac0eb114e25f2486c46108ba28ca32ec0eb206e1c8c48a86ed2efa0db44ac865d211e41cc15782d712f919760758723122a1bb4bbe836d12b22434230845d22ca197416b88a732512566227903b09320084057922723fe1f2c3bb491588c211748b2865d01d61c8c48684a30dee074c48a991d134d2456075890d004200a4251872308c211748b2865d0dee102c225836b011240dc81d8035211e41cc711879d12f226bcbdf8781235e5612486c46108ba4764c9d83230e45229e73d8a39203920de23080350042047431c833104711cbe6bb9036867f1b3c4ac42998eba13f213ed7012e2503ae397903501d61be4c97833e81d709f431286f901d664bc14c8a4b080e4a7c64b4299a0760a6436b87778eee20dc55d87ef156520de3fa87fb15b11dde5678ad50fe22ab236bc02919410a6601494692ee509f6075829904c21b2c361827d2cae19361078fc88c4b1a2c4c8433f85f61d344c0427d806a0084b4e40eb81d62632090c1211e8d09de13e833f04ed083ebad820f04222962284c687152503ae075992f201d10763418681214503ae4da829906161b5c81d80eb14063d243458a930fe62a52075c7d1136a0a6481d84210dae1cbc50286770d0203ac3ff8ac7158219349c48a5c81d71b5c4d789b505321b5c50286810cee40ec20e830906b21cbc354845f08ba284c5238aa9154e3604124874b0c1a1ddc312890d122a229c41b959301d6142428b8aa2942726d414c86f9061264bca98802901860bec4c04a05a0762af44d749b5a076109c14c83090dae1064397992f1f3226d45028a43082a1bb43f487290bea28365468acf10022aca502c93d22a62614b3e899501b625b24dac72f20761084847829906161b5c5018f49127a26d43f98a5f2cfa454c54f80db139126d651d8a5d0d8e0b2cc6b8ac08daf1cbcc97903b0dae41ccaa78421211d1b5e14c992f207626d436b875f2a9e493c3c08787140a0c2c832839314ca1fdc5354a0594061b2c51b4a038fee31e451f46d7aa9e128c24c8461005e1b5c96284fb18be265236bc29904c21b5cc97903b09461264230802f08423f6c962906f09f6280a4dac29904c264bc81d84a30932118422f802f0ea64e248f186d72a9e4b1427c89b5084241bc7ed8a0389ee0ca452949b584c2008401489b50d16023a4dad0651c26099c7f446d7806a0084319823e8533280c14c875309461264230845f005e44a49c491e306e226d49628a0509f2283214cca030dae52b481d8a13053264c450a868f151d64c63fb8a190d1e2a5214cc29914262824738c68f14d92b263ae8e7094070a64509903b1592280a7a4cad50fe62b3a501c299142640ecc9a868b14151b5e14c8a13325e40ec01486d71412280c7a48a1732821ffc50886f92a6264c27a4d03b325e284c14c86d7141264cc36586c32a9e27fc7a4901d074a2812c99ca03141200a4c9a8a1510021fdc5088a19101a1be4c98c0c90e9931e63fe87f70d962b6236bc299142640ec36b8c792a9e1a345214c798dae553c63c42fd882e0bf263cc299142664bc81d80290df21a343a680c918f264c456788010fee2acca988ad8b26340ec54687fd0fe654c456a4c79a0762a0453e87ef0ff6)) (q (ReplayFast.packedGroup 6 0x5c1d780d90286074c075909505b60fbc5c68f950586109c73b4121938e035c52e40d9a71202d681d80b503a664da05ac017028603ac81d84a100660364090875f065604fcc9e80b50fee1424208833f079215e44e4852b153d10460a19918816b1d7cc9e80170286074c075903b0932008454287f514ea104405a83df0f9629fc2bc89b70a5629ba208c1d320761d7cc9e8a850fea29d4019801702861284075832b027e117c22e833f2e460f242bc85f1136e29bc289851f14e10fee22f84f88243074c0908a5107f613ec537852b0a3a26dcb1a8a7087f740ec0e9801707f62a143fa8a750af20a621fdc781249e1d7414cc0dd14dd048681d845f0fee0a6400b814301d6126401081210f96083c16d80af17190b6e00b8143094200cc16d813f2d4a2b2a16dc14309320084145c0af067d048600b8143094212642c3845502861284019820f101a04ec883828b0242293c06e8a6082430e54090428b93da03744fa420f953e037452f40d9802e074c81d8a7d05b60a2c2bc8a9b041e40ec00b81d314fa0b6c2bc8a9b079203644e143c98ebe118422f95ff14fd0cae3af878707921f1a145c45f2aee03ac3e580170286128c24c802106560e0c14583df016a0cfa195ca9b01d6005c3e2875f041d0b6e2848781249e1d743af828b9536083e06e8a5a802f074c075903b0942118401a802108be25cc1078275002e0cac16d83fb082215fc2c085090f0257fc92791af0b060904145860c882300d401089cb083a08fa1fdc2db0656005c1068275041e25cc075903b08c210a431c87330eb640dc3078a5b159e3d243ce87971ec2360444f8a4d115e0fec53292db082205dc1c6460f81d640ec21484610c721d6c346442985b60cac00b8275041e25cc0e980eb2076118401a802108ba08fc12091d908521ff43078a0d324a2b0418f86650e5641cc2fd84271f31183e400846108ba47642bf83e30c7e2aa418f86650c1e423a214c2db002e00d40108241047e09d4107897301d640ec25084290afe16041f1831f0c1b1a14a5982d68853118422e801700420b6c01a823f23b20cac5628abf0c1a296c3a88241041a09d4075903b141a2b3c18f8f610e56228c2708911325a18a216dc27505b60cae00b80eb006a0084b2d97db08c21d543408638802f005c75b801704ea0b6e107897301d640ec4d587fd135e40ec2bf83e10ebe46cc284401784ea083c4b981d301d640ec19580170852283481b8691159e296c7a486ad0f3a28dc32686891fd2084c16d99348d1311740be817702fe6154344992704263fc47b88f231ce64f1c76f4691885240ec346c2750ffa26ba344c31f05a910a681d8275002e25cc107857f0b020cac075846108be57fc344880114b61a341098215085228dc16dc31f05b605ec342468d8a1212647f4842307223dc4532948d220d1a2654c8aad0a5614744e096351545183e21090728a13142455d87f71559142640087f915a910a650888011429005e13a820f12e603ac81d80170afe1d4c2148509101220ac50887f914311426107845588c2117caff4429802e25cc107857f065609d4075903b0ea6118422f95ff249e20243c3992104263fa41c88a630ff229aa00bc32b002e2974549842923e2285a214c20f042610a43458fd28853128424c86632cfa10a42c24017865609d4107897301d640ec25084990ffe142481b86ad0f3a09dc2c28a57002e198cb3e42778852264200bc74b08aa11741098ff11fd23d840be817702fe228c7b88f2330aa39cc4888889084e026406680a90c5209dc422860f002d142613a903b0ffe596c508842914150cae13a820f12e603ac81d832b08c215fc28497b10c7f2a9c4008abe8a13118422f863f154e1fe43bb8ac2865709d481d832b15821ff43ff8abf154e2a2c214c45d0d161384240432ba07603ac08e81d3083909d60e9898c841f25cc0e980eb006a0084107827515021f2c1f083e308520cac11c442983a609d454080eb0f960f8c4098a2484eb074c075903b04ea10a408e8a772c821e6c81b4429a07603ac13a874914ce074c284863f14ee1a245048213042210a2344c69114d9142681d80eb04ea1d2453381d31ce2074c81d80eb0f2a40dcc938509083a29da284c6ad042610a651283dd14a109d681d80eb14ce1e540e98035004209d42848e71083a10a2284d03b01d61e540e990370f3629f43fd8a750fde2a1428490ad121a29e43348647326a42c4536868909c21caa13ad03b01d6299c230827522e240ec0758a67006a0084b2d842884eb00d401086810d1a10a2107c275041d1d267fd879b1fe9142622e909d0f36425a13ad03b01d640dc3cd9030841f25cc0758035004226bc3e583e107c6083c13a832ba346090213ac0eb0f960f8c13a80eb0f960f8cabf420f935e25cc07587cb07c600d41f0838f0a1240ec01082391afe083c01a80210472204a107ca37143e27fc518835d0fee1d24107866b147e0caca5688a3143a2224a28468988ba0a2c144870b3245193601480c3229e1bb4a98450992e619343448509106e0f74b1d48378a1220dc52e80eb0c7e2b0450b82131fea221478f84f71539221622f88850eae13e2442c9c701b62a7231fc4610c7d14260758461110a1d542848638910b00d40109389047e20de8f88a928d1300d40108689106e090411e868d1279) (q (ReplayFast.packedGroup 6 0x3572074c7f30fee2f5a071c0e90006038a27fc86b28390ed6a2f98de87630ed41d88b6287370e741cd8b148947005c20a82588943005c95b96b10fcd11a625c846889330104230c14d0151117e22b853925d911761348dee887f051c9b5989687f7018c12f4195898a0654a1a911d032e223a1cfc06b29620b7470a847686bf015c29c934e86ab10044474323af7e421c138826f1fc50c5e68a8d130cce32ba017c3a9005d09f613d8fdb055e3fa213dc2b5270909de3a6911c84271a5c84886b081d71d0c07541d18e9a5eba075c35d0ed607443eb4033868e49e2017c74f1ec254243d2402982e6599a010c307114243fa00bc01704ee00a40108990805309f400b402188ba005c2708481004200a424196072c6a00ba00bc017207603ac40d8812805f26acc7a8994802f005c019898d005e2682019c0eb0ea600ca0fdc3e3237500ce01989a0806b0abc7c04033802e263407587f9327a26ca017c8011355005e07591c9062e03ac0fd89950eba084c4b980170932008405784a308c200d40178029006626141fd85792c6609ec1918405258a262416b839b25a225f2191c31701d607ec4ca875d002e40ec225836d327a26ac3fa89b2862f20ac07581fb132a1d741098973002e126401080af08c2117c18b873f2bfe456213dc0eb004200d4014803304f50c5e230845f062e113a00bc4990042084c05781fb01d6118422f8017088e10fc4ca89730eba0c5e39f84a100661e1c3d6813f1c8d09f6075845f159109164118634842703ac0fd845f132a1d742c084fe83f700d40108029006607ec109963301d61e04230845f0e7e1d4caab421381d607ec8b789990f02118422f873f0ea614744d541fb936603ac23081fb0eb61b0cc8a863883f7091413e89a104ee26ac109845d134a264433584e103f6260418b90f7134e19e4240431783f6260413b89ab04262694075891b11161cb4295897d12da0c841ec91aa83f7091413b89ab0636101c0fd852b12d909f681d80eb0fea26ac3128508848b03ac01a8021005200cc412881f073d084e4bc8213048909ee412881f10110916075842913660c8c41188bf207626ac4c887f50d1e26842708728842725e4075846108ba477c41188bf327240ec4d58245042664f2122c9b32bea1fd48eb86d71341084e075875f0eb60c8c01a8021236a645c1ed83d92a9e09041298a1f01ba2742075c9af002e0c5c0108029106e022404680712c6a0914075882710521a1c345883119ae1d0413e98ef14222a9c52b8a750492199c109827a84fb0c5c0108029106e022404680eb0d16589c4ca427b87520d52075c0eb1355091618b8021005220dc0468017134e118422e86790cb21c1c24040eb81d60c5c41b8035006600840149633011258d4290899881d70c5c0108029106e005c046845d105a1384b4f84810cc61c0433c80eb0eaa263400b87ed135e1d0cb30894b11120d7c18b8021005220dc0448071061626944d3897d102a1ea4a628973130a08341ee95e281d70c5c4bc89af0e86005c3f6883700e209f41af96611296222413d8245101a03aa40ac3af0fda1d0c3b5894d233a2514487881513661de4a54815d0f4d20de00b990f0e323c644c8482b8882005a3aac31712f107ee0fd91248d0f1d540108029011a02243438cd6901b00a44064819a0260b8c775431788ba117c00b8819062e13842fc85f30a26005c41389ab1512147427d8a8690230d1c1a682a0862f005c40c849909c60c5c4158811113d20ae41b9155114626fc41589bc9147228c41585231531228e5518529152d20de4518837154614b455248a39382270c29089be913f128422f845d0a261c6e28b80ff0b790c5e24c881909c60c5c38d488580e2121a41bc5250a462ab2415c51f0a36270240cc317322520464088813806a0084014803310112036c1682fa9013555cb19471b810e3c6213ec27d002e1264010871b0e2a1c7c18f971312fa02c4144895884fb005c38d80210052117438f827c8f2f3a4c3d18e9a8eef1294a49441185721042139c2732b0d1d5e20a98e28ea30e9c63d4749810a33f2348c17d29c91a3622f91ca8d1317bc9fa4681896e5a0a32ec06508e109ce68282728c9b0eb4697463f82a25592314c4c12e85183e3f682da84eb010413a460d87c65d7a2d3c36b1fd9160e07898f88a7f12b495d45098ea65eaa27cc8190b4d1156276947c8853102cbc7441d83da612a208c0412fb10f2602097b887070d1cbf2432b893a508216dc4cd21bd0a660ae9276851717bc8f6427585725f72123c4c70a7d083e01f925e8243051493540eb848e092452440d983363c5a05ac40506c20ef42254017802e050c05a812101b203ac195827509f6083a13ad03b01d609d400b80d90fe6297414580d7138d0a2e05a80eb01b2297400b8f1f079103ae07580b50ea6005c0a184a109321184010845f006602bc92795ff0f0e04fc0e9c14d1d26053c72740eb816a1d4c00b814301d6128c24c80210f961f141c1828a824303640e982db0242294454080b5002e050c075903b08c2117c1958a6707d2462c3ab829885b702d43a9993c824302d400b814301d6128424c81211e3e163416d801701b202d40908f1f14ba0f2606e8a9c8243036400b8121002e050c05a832b01d60b6e16d90368657128424c845f0cba163216dd03b0f36) (ReplayFast.packedGroup 6 0x26e69df8dfc936f18847bb84b91fee179c26888e111922364b3986291bde56ac79148218c423ddc41089a5a86640ca410c6211eee269481a89b7286e26e418186f9104126e64db94370df227b24dbc6f9216d26967e986f91ff518867bb86211eee26944db93bf0972179c26888eb10fa3b9c1dcd2fb077202140c698111bad26de7bb89a5277e12d404d888f13d237f24d2c9a5060651fc4ef8dee934b026c447947f105b12d450b4821936e38921dcd3ff260d037e4b98f770772037c310cfc9277e5aec4709117312e14f65048dfc81bf284c06f89a484f70a94a95827a848f179c6a340df9eee4efc26682470bce4964471885f021614f43108a0526f60334a7380df1ded188625a8ef113fe4ee4066817f01be403229ec5e724b223ac43e88e911360aac77385e7096a4ee40a189c8848f1aa42ab84571eee13346e58483022a4dec2f3810b137230b470692590e4e20b4a2b85ef1042209c15588e10fda307c7108c31185e351c20f82470a7a1d0c31049a59eee1aa4a3f84b5099a269450bc9e91bdd26ce4d996ba942b042c06f4a139eee3ff49df8e09096a12e42f395ab277213447ab817f11c6042c06685eb21252826ad58f2c940b011c4ff94291da127fe9bd95ab1e7d27a69b0974f277122de01f8fe487730ee481b45eb90be037a1dcc9730bd63ddc1dc89ff116e505c3888e22916f01742f39887201d0ee67bb89ff0772505c71343b99ffa41dc71385e72866011c85c98a70a86424c153841f02160ca40ad972b10ee21d442f88b7222e037c1dc9897286a032c1bb96b71ead26cea2f98968bd717ac4f489b31e0613349bd89ed940a27b24c0c41f13021362502c4b505a605fc9dc8e0693db12d49b08e2493d33fec2f5cfc90bd627b416389b3140a3b9cad58a0b13d128163868e2293db28146fe8f7713da00fc995903293db04547bb85ef099a120c2f3810f185917ae7bb84cd14120b1c167844f13da3b9c50586090bd528464c8901b084640322f5ca0d203640342f58423173128364c897069417011c04d942f00be491c17c9273068a09544578088941327fc6fe8a05896a4d824ffc07113db04547bb84cd0906042c57549e9a456491ca18968693cf12d404d882a93a3256cb8e4631abda18c24d2d37b1dbd25ce4b989a51cf526f615a87a302c64c6a4d2d0371eee40c44d289d113d23f244f389ed137a40724fac7a30bc2516c4719245039a4c724f6c9c3201d279e7bb89e713a127a602e8f770bc212e4b0a84d52fde238c470885f222e50d40c68fc913d240cc80e81732766032c022829893d33ddc4f3c05d306a3cb24e8c9d11dce2796042900e93bf3b7c0428fda93a33f241558ee70bc212e426a88eb10fa23a444d815d1391272e81994191dcd2726023805f248e48ac16e818d061a64440f049bd82ba26f24e3c8e311d6491442f887d0ad2038c1d481e693870b0c4e0c1732d5526fe20f95f93222079a4dec329135d26de781808520e926d6a1990aa93674efc7bb49af8bc213dc085918310ce038a4d2cf77134a26ae9dd8dfc934f0ad473a4893a4da0b8c44949a59f9e3ddc9df8e009343107cbb54985a6f637424b9c973130a2666a0b8e7a930b3ddca3f8dfc930323ac43e972a92e740c473d8f771302011c2f084b928b6238c9228fc912e626648069667198605cc4c2499991c6217c0b18cc3134125ce25b89730972516c475887d0bc25dd480e49819eee26644c093bf1bf52686194810b01c526667bb84b928b623944cb898128e237aa4c0cf7709722604a2d4995808a623a4c8c41f25912636b448f3e9313095c01b43bb854e0ca43cf83ba84ef09dc7824985ae6a3cfa4c0cf77130a23944cb8980930b23944cb92c11bdd26068968dfc92fb5a8c0c24979808e58724b9c2cf26c125b604c9442929b12fc97b494ba9a253ba477cb1511de2c0a4a2c7830aa9005e00b99029237005cba94915802e632235fc0170d7d244600b8d96921f005ca8f490d802e48c2128c01704a115b600b856c81fb005c07e4259802e096245fc0171d01040600b8100915f005c828424d802e0932451c017226d11b600b846c9143005c9e2489f802e6202447c01730d1187600b861c9117005c9f54889802e4e4a41bc0171f191e0e00b87829057005ca514785802e1e12414c017225d209600b8e4a8a03005c28044ab802e12aa116c017045900de00b8036904716d4250481f8a9e60a49d9481b8a8a151cacd96ec902b36447d9481398864dca406c1cd2bb9124e16e94a6843724fc311977e802b00542498d950435202627b91868faf238c3d6d24531ed085e19482168f4b176494294ee8f034874470476b8f3e177c941953a8eb724fc47188e1248a159ca4885648827104c8f482fe8cb3188c13486588383005cad5943100be011c91580c5013645a4c3481c1068e03d437c98648eab005c91584b7226e04ac9dc47418f220e2a10bc26929425274471800d042d1cb6278959a8daf23dc43080e28d63015c2a192370bde4d140c685030172479ca654687858654aa2adc54329110d5601f983e84d705ac96b42638f461acc954979681db014425f803f2b72156c26994a704c609ac4709117017203b41aa4679831a06d49a18f168cb31adc00283a9062518d691a8421244113be27684ef27ba279a312c53b12a916066b08d5f0a42)))) (q (q (ReplayFast.packedGroup 6 0xc9c29a941721850c9e13b805d2fde037c19393bf206e12dc45094171c4109de25c945b11c2445c02e949d016e09dc02e97ef01be40dc25b88a120650c9e02e97ef01be3fec25b88a11fed0046050846301ca0d5c7bb805d08d2192449f88e91066238c43f885f31ce2384a4e8327060600447e4432780ba11a432194a705ba24fc47181cd293a5fbc7e4903320720c4e3548663099a62ac34a910b0556403a12fc623021313dcb3c40e580ba037c072810904be037c0b693b50cc60474234831301be05b49da8663023a40c406f8fc90c462c446fe816904d90c4e49f88e5132e198c266846300e21214a1f8ba68213042407280df04bf05b49da9036821340c412f80e52aa2042406f90392942238c0e689a71bfa09b64e1901c8213039406f95510211097e0728705206904260b68def138613ec7e384f702d22c2a072d00f02120394818805d08d21924c73893f11d2226c471887f039a529c969840101de072425c8fc9055609a431186590626001499a83530c7610b2084c109127e017496e4109821203920cac4b909a6238c0e6875a821312e426988e11192163c3219117286a063402e94a705ba037c354816d1bfa40d40239861015a126c8ea82d32b5204f4012803106fe0a5c12f979481cb039425b903681cb037cc308a088023445c0228623032a0424193826d043a19cc008851d01c9037e79680df28fe28e424194e7090626cc06f8a39096a231c49f88e310be117404280cd1db62854772445d839213349bd8dc8820f499cc0840df81be28e47bb8483020e117434c86b19dce579481946998132115c2a09731207111769138019260e3b9a083c4831eee28e425a817b01660a94a7380df020e11744f88795289640e222ec6992065041e35880df1472118c7bb924d0906539c0bd86990d5212e4266845d2046053c08346b19472291c7bb4699819a204c0a7901c88bb05ec25a809b2a2e1ac410dc90d13e1037e51c821b01be120c22e80cd028a1a640428eef312e204c42a9117119a2384ae9953f2466418482c90630a06156a34cc45d0906037c10d81c91472133434c8821130a4aac86148219472086c22e84b91c0e015c95f8839132e232447294cb2466140c862855b10411a660a280cd312e4f344098855222e38e446688e12ba654fc9198e3f0a06156c720445d8906037c10d81c91472133437f937b0136505c22e869925563c1234cc09b282e372c22ec145019a625c9e6881310aa445c46688e12ba648cc713888f0df638ea06fca390436037c25a81c908c6028446383b881bf086c0e4846301420ee406f916920e9086e7bb80df1472086c22e900d30d641d2241c0df201d1176a739477204d086e7bb814f147205ec92684cd08c6041e2418b0881bf28ec7bb947f1e5a28e451d84b909a623a444d88e1222e037c6fe88eb10fa3ddc25a8145312e041c10d9361054a179c4e4421bac163bda083ca3b13423dda06fca3b1eee51fc51d84630142037c0838f7714723cb425c84d311d220cc44d88e310fe21ac0e686a90606155c0668145105a0aac31182692216086cafc80050ce60c4c24a86990e9e1ff420d8b890249085e331830308b9041e51d8f771472085c525960b22d2409c20f8a392c16409c02b8f77020e4afc0ad883f10f6179c0f34a4b88c6085c51d80a101be18b47bb4a4986060e3c20f844f197527b60bf93b89303179c4c049bfa4ce5dd210bc9bf042e45a479b49bf842e375c7aa80471476118c05080df1eee0c0c51c84b50136629c4f68ed100be4ee40e081431e8e26fc2ea8a0b1ea126fe26c88e911d6226c43e89bf1e4127b602e91332fde3d444478f569343042c2f3923d24ce268210bca39147626cc7fc83031dce27b423180a101be0c0c25a8dfd008e4d840e098a7054a3f2480e9039008a085a4d9ca3b13663dda51dca3b1472291e9268dfc94873884b688e12916f22dc76d4a3fae8e597c4a94a3bad4224fa51cca2f206128de15a901c946717847bb4a2f945e3cb2518c1792ccd22de45b8dca945f12e4512475b82d21e8cb9c84950eb5289e24a91f48f5b1eb4b4c4a258fae134a3c0c7812321287e02384b72d4606140574a1daf7e3d12409c05d1025286625c942a942f174c3184a1391361754ae44a099bfa00f47e48fe5201d28166e594551dbd25ce4b995f888bb121414e8b3d04e211724ffc8e9113609a4afc901c93d327fc7bb89e91fd237bc20f827119765ddc66249ff9fb64f0470649e9a78209a4afc8e1286ab3b7c77883551b95277e13495f89373126c3f081af0b8126de2a684aa935f544c773406382b6107c0314973a43e48f2410ce251eaa4e3c85b406391d621f42f3928680c30a2447088eb222e21f488e82dd064a10640f381052616009c0308063252a08e48cb99010ded1a96475887d11d2226c4e446298a9a1a94255453580ba3f647134357877239ec7bb90311ff2083427b85e7097213444719245224e239446e815d0216509c4d783570a69188604e888e877339ec06fc9731eee037c31083b90c5212d4a1996bb277e38844709117312e506c7a84629896a50ccb5d88e111ca445c4cb98971e4e05d4ae393b91be90ee641086211eee26dc35484b50972179c9df84d111c223ac46c887d1372277c31483b928363b421dcc4b5077227a24efceff2b5648ac7a8818d3021) (q (ReplayFast.packedGroup 6 0x1e0c8cf49ff8966152445143bb82d210843cf924929be0eea4f4d40101cd04862118120939306044b741c1a49a07024dec87b2bbd03660cc80d8936f06bc92b41e3884e178c0f147558b923ad230dc755143e011c51884b70c36228a4d9c1992b452686b6d89a0935733e41858d7131a235ca4d0d8d90aaa1cdc31e49858bba042c0ae87692f6e0b9446e887892c74ec49a149419c2e403249fcb4b166e0e7459c461b813a017c923922b008e4ee4179812b030a4e8c0d3861b122b00dc489c4f101a922464488dfe916f009409c48ad89f6631458548a58ed256ec5d54891af7e41fc1378fde87475efc1d1482191462454bd146219d1a58f47394493802240ba231ceb30df63ad2008c4b90022265c47284d2802351c40088dfc842f2b442df40df851247ba008c21708c6229406f801102ca407206fc62111490046008805d01be0a2424991ee88c72244008c4630d52085c00884b900821cbc7dd46219042085a231d037116e188423180df0e220b0414484b30092085c26688a5029a027c2a49701252a1ae42554621916e12cc31086d3042e037c456814302ca05640a68f770a9256a49cf8913201a406c16587c32da241c4aed94ab12c5244e10b80410c42085c06f84b929423eec47082a5222e49b448982910c664e1cbc68ee692271b4c2668728919b4e6c25548b7915a085c0b39030915b085c02080a3108e238ca508620914b229410b4891810a3b9a439c60103391d6ec16914e8e0b0ab480e46498082513a322cb430c770c2c5cc4621a06e18842598217114a0534c3c862b813e15242554621842e24fc4718847299a40c22aec4b32d51141e2ea977488d30b2cbe544398f3e409a212c53b2f21100600e954a86ab1a844db42e989da144a172c4f72ae90b8672293a31d3906762f2962881bf085c0ce80df05bf00ec2ae419d81be63a406f803b06aa60fc4a08143293e1d6c0ce93f31eee0b7c17282e11dba18847f042e581be10e416f80df06aa1d6c01d983f1282527c0a1819d27e63ddc170d4411db50b7e06f83550eb6512401d983f1282527c0a1819d28a600447f186ff1542401a0ced0031fce3b849f994531eee40242f881ad28ca0ba421a80ef88864d9a06fc2df06aa4c4406f805d060612e496994a708d2100432482e5112221cca4382df31ce0174a5392d3080203bc17084b928d60672170d47905bf037c3ad863a81bf521445b80df0eb63f143548355262201743ad893f2a2a639c23488e905ba0b7c17085070c86191441988ff0e0a400c34e86fb200a1bdc2f287690fa2200c4038425061222b433989130e9618aa382c355127e238488b9435031a639c2819479262201743ad84b909663f5c46688a125c21c1479048cd8eb63f4245bc75b01be22dc7e784b30eb624fc47088d9119a0274451888f0a6e3f4450c93fd21f923363ad8eda916f1d6c1aa84b91db63f5c6028fd12a9a4e8c6f440df8eb63f143ad80df1fa920b642392fc8eb70d543ad826f25a91d6ea42875a904305647bb48138bfa47923adc75b06aa12e41dc80431f76229415981591eee403c37f88131c3e42c404293111dcd204e81c9311180a3b9c0428a428eb70d54c3990368e0b51747bb46c18772403a34cc54709551966c5c8e9c86ab0d5410b463b9bd2021476d43559f9240d431d871106a918eea7a82b7206d163e066881286ab403c10b8fc900860d5229ac74d017512760e692450f465ce40b4983a8873004412994488773010c69143558552511a10bc0111cf5037e15894f51f910046008821701be012c21c40df86aa00440ba80de86ab118c050849d07720d5410b8011096a4ee4266937b14090d56008835501bd127610b801101be1216913801d096a539c22ec549267910e615f960901bd0d5e0ba8438842f004422e82171c1a0d5ca3f8f7686af0d5c10b80df2c623bc210bc01101be56ac00880df02ea12d42be8216890705d42a484b523ca162c36091512785085e06f80a1099a118c2419631042e0ee2241c357116d1176ad580de887312d42be43578022037c0ba83558a924b4c0c6813b003a50a213bd823278506560b693488023004481840618dce12aa008c277032a00449a480a108c628bc0b68f7706ae021477384b928b6238446486630bc2012c15f80b1093a4d240a184632ba6018481c419586aa09dc00881951eee28bc80784b92c2a407416489c0832b0044ad28a2f2c623b9c807819520390d567fc801084ef09dc4d58f7684ef28bcb188ee72aa237f2084c5390b8e4a0c8c840e5a5b604f2008d0310022037c25c80e506aa09dc33181091eee1784a2d88e311ca265c9e084391b96505c4e1952d1e0626f477b410980220422216c4f71615042608480de86ab039400880df06aa3ddc76f808508590d56b188ede81cb004406f84b904ee3f241aa81091eee516c072900f008e40dc01489fe81cb039480743559f92198c06f84b9099a118c242829d06aa58c47bb85e128b623a4472889b132e4f044f48e0d02e605741348c50885b4eec6f742778022037c050846306ae0426b188ee681cb188c2f0893f11c60aac0ae81088023028423180e51eee0d5c0088277215e10b422e941721624aac70f445da0de44cc858442d8142118c072835700223ddc13b90af096e017406f88a12fde42aa193c03d303109de02e949d04ee) (ReplayFast.packedGroup 6 0x1224aac85b3186927fe0e08e0c93bf1be41dd86ff0382384c0e08e0d054e122470086fb1c6618047148d030f3e1b2c6c943bb864612dc04d86ff0776277c9ee853703821bec37c829d13fe195a509c7ff072e40aa4ffd7bf1be609bc50e89412036055c3b58ef49183230465e49e58fde417a4efc1c10df226cea5889a38dd6315a1ddc6f90df60c8c04d84b727ba153c37f89a307763bf483790ab2166014450b43bb8776522c7838a5b1de10eee860908f20e60eec85a49a383821bfc37c829d0df60c8c04d84b727ba153cb188607089e26341be8cbd14221a147cf498daf7e09bc839437dadea0df47cf4989882e52924c2c16526d9239e9bf93dc87232d445a9839116a9230666e87f319bd202614e865789122cf2191c323205d188642489972a090c8e1918fc8874710842e9922286470c8c0e08dfc86470c8c52186f90746202432b8323097663fc01f8e8504de3914a948e4e87470c8c1d195cd0c410e8e0e08323101257341d18e8d0df63a9446088e911365cdc18648098646195c0e086ff053a0e8c4bb888f1d050c8e249832320590ee608689d28647195c37f832310121be425d88e70772522c77848e7b1fe262425d803f244a268c42286fb0ba6445c78a95371ed5202637c86570dfe0704191829d11ce09bc4bb888f101248944c28847097e238c37d922d1e25239e4c688e712ed263644790b48d83223c244898e86471bfc19184bb0d8126261549072930b00fc7dd48e784ce41ca191c657013a223c37f832310130aa483843238cae1bfc37c809d111e0c8c9c047d7891211c232bc657206116ae2d586068caf521473d461b8b6e11da2d1c5030b3d0b862ef86308537017c04280c5053619220e0d02f1f92168c04282e10382186a324c65701850b8617088090b461f5c32494b520691f5e4f285a28c935cdc8a242e185c22024a5a85a3010a0274324888f1d3e3a6c7468ef311d2226c13488e68c930b843248e4f2d263a72170c5a305c24e8c73042e1901219242d182e11cc252d402f809d245e453c0d38e9b2fe6151428a9069298211da170ce611c9e02dc17087d7232120262d188090c9202742498985111e425c24980851eee3a5c83593af109644e40b08f4d0a764a424c2c4930b4619244048f771d2e26149d7884522263d34a0e9098930b3a5c021808520f25d442ea8a471345202632485a3092602145238e97245e06349d187a59e9a4c0c84c46498b4602142498649036a498c16e902d296a40d480791451cf5192632485a313fe02143d294b510123a7c85a8a65215920264ff8809130a4ebc42388e32a9240ca4c2c9ff101209a474d8e9d232223a444d88e78df63a94b1e971e901341c48378a651d191e964ff84931d2e426453290968c93168ca6c8f768b4740bc52786490136011ca0b94b50f4a168c40498ff314e223c7688ef71dfe3c0476c8edf1de20a9c2ea819304d2562444c973a9013505ca5a8f011db23bf477886fb130a3c1a2d1ca4f0c92026c0239417296a1e942d198ff314e223c7bb880920e63d4c84790b51eca05242ea921d10ea5cea404c69d096e026caae888f008e629cc7f84bf0a6e2024473818f247a238c470886b222e5174005812302924072473cf5114262632404c09b111e011cc5398ff282e41c48068a531e7d168e3248a4f296a1e947bb85a3215a178440492051ea520262f094b5282e41cc25b8a5f114242d4847819902c6498443d88e72cdd168e3d28a4f0c923ddc34e84b70136557429b80470b46297cb338143247a238c43588091e9e063c99f4809897e178440445a38f4a293c3248f770d3a12dc04d955d0a6e505c2d18ed3097e48f447188e911c221ac44d9117131226340c78a4d0245263679189df1e8d26264c6906e8b47192425b88a10f4a3ddca0b898911d621f42d18ff51fee3fa44d98fda8b471924a0b87a5149e3ddc25b869d0136557402380650b452626b3795492155168e25b88a10c065bdc26c88e911c2226c88b88d90b46408c4ef90708b4712fc29b809b0d3a0664a8885a305ba1f4437d86f71422113c6518135131119263248ee6949b002ca2e4649949e1924c7f8a631cf629b444784bf0dfe070c5268f23031e051ca6b923c94db293c3248e7b14c612fcc7f8a7107721bfc8388f3f196229b2538c4bf1fee3c8c0cc8a6daa92051ca6b46498c923b9a532c0430976513a324d03114c6299425f864894cb298c2f087a514da2994a77968911ca23ac72788dd10fa29c40c68b8d2d2929c62a785bb0a066314537c10b0a6129b68188a6d02c212fca77944f29ae010c0cc8ff694db3a74a7797ef11c60004005885f053129ae12b847694cb1e948004a638f4a3dda4d9c5e1136529865088b06948f291c73e4a5f808e00a24b9c26912e529767bb86032dee2e92529c149243a33ca3d2ca53096e4ee40a1924d01361a74527955d0a6e40bc8188ee709ee1e9252dceff07763bda529d02f1dce1bfc73d8fc914a661da52cd22d2175295e2958bb294a70aa480748fd8f3e23f2528cc731fed293e249902c949b010c15497d294970aa4af94a4785524042521c4931cf928ee0c48e4d12dd28e686f899c946312ec25f8f088537017cc42834701ea0a6c9924a2fa4aa0bda50cc53902d2461a462c74b11892856259845d82e21172126c24d0535282616596de940b))) (q (ReplayFast.packedGroup 6 0x642447e4a3badda08ec9c380b5028113e637f81c10df619a40ff8189013e47fc34e86cd27ba20a409885511f5e13e4097963900da33aa27cc6fb14f107fe33481c10dfe1bec5618ac703fe2b0451d8ac904761b349ee84f922c62792564c75906c2112c20589e495832b042a78600958f070437f86fb158610240f9844b06c20db411d93df237a1b349ee8137050a2afe4f281a514f3280c86f9862940740acc84808287372c3c5828b03073664224f2ce4d13c919a60e086ff0df6280c0c4809f140a19a453c96ed04764e1c94a81410eb24b6c074901b091211cc3758a5516aa2ccc1848b4e94f3070437f86fb1586280c334820303121a743668abe8927124c85448fd94f2407a334c1c10df6062404f8a0502861bfc561869d03da04a409581a52aba1b3411d87590c8a2a5456380e90dd22b2433488fd055a3a7a564cb550ffa2d8a563ca5516be2ccc33590c08c8b403481599090c8a2a1a501c1c10df6280c5028ac5813e28ea501c6ff03821bec561820503fa2b1c3ac8ac52dda4e1c5678e4d027e280c5644acf960e2bf45888b1516262bfc3fe8626958b1bfc0e086fb15861b345628e4d013e06940d193dd256e2b26074865520552b1e0e086ff0df62b0c10281fd04762b1472681a50c012b1636686fb12de4f742d486009587113c72f818b160e2bf4588896f14222b0c5028b1507522c0c3ac8b130ffa19ac7de4a058d961b24502823a958740346f082711f1d2b0609d813d016a100255fc8290c0123f6806901b1c22420c83f8e91210e00f447e4abd806660ca1c8ca4d07210c8e244806f06452aee80f902302124082559c01b005a08f2556c4d9203d2a2627d81890df61bfc0e08aa9025e5bb49c3814125b61a4c86f8a7514aa2a24860412f813e1a743668017025e5572554c09f04121a7411d87670d9a2a9e9bf955c954b61f401b4aa3990632043f78c7e953f0c1c63587fd18d92a7680f902b0bca29e254dd78718de31dc1cb8c7095330c2457e4a97a2ce25ec8ed8a548cd316c4335866917a12a565c78bd7072e2e6a074d6c701d2622c5cd4a9383fe63341024a8f83fa170405a8a7d0e7d16765ec8b2d0b3a2f02546cb4b19522d224f2cafd16222c4c58a8b170cd62792545cb0516262c54a4b8b06951332bc64d8d12950f346468b87fd19ed2a1665c8cbd19b6525c66e49a39346453a540cce531f6336a536c06514d907760ee81af035229f41a7873f0a1a5dba13ccc531926324464a8f5b04f231a2536c6e9228e11da20bc41709411706286854b08ee1ba42e0467fa4aa1bec0e082090d3a29b48da81eb0dee1a4c33f859521be618c8114a6d84063aec20b8a6c94ab45f4745402f94aa00bc5574a7fa03e40ac2f28a7494fb15349be4a7989b2238c42380a71d2529de86f8082850b1ba414284768c371ba430d4a6d893e29b24efcb1519122c3a0abd02b02ae277a53acd212f4236fc3f98d6a94e31d9c9bf4a6d94c640aa532d4b1018a1bacb6c4a63b0025b1a52dcb9916e20c1c5ae4a1d943a407a529ca5314b60e746b28c250a3e359a52dcc111a6a147c69b4a539a96306428f8d4c949b29341cc9540949b2ddc1d28b84948f291c6a48d5a948f291c1d4839d1a9d291e69883971a71290e811902b0ba6622250ed0232056174c5d2449f96f2127c1cb83a916ed285e1a789ff891201ba4efcb0307362c120abc9df02ae3afa4efc16b02a63d8a4c6d78718ea31c463b949718dd1d5675687551d5d20569bf813a8f031e047a347d7805a08e21d0c3a118c6316c62e47ad9ed238ecc4d8ec482af055c72d465582ca05a475f464d874633c43268d3b07323542249cea5217662d485943a38832620c6784323adaa0a9e9e88470843b5bd440a41c1a05e124c81686f91f920704191821d0caa0a9c34e809b2d86223cc3590331bae5a4c6f142a7864608740e086551c0a026c44786ff1bf609a470982a70df6380c1d18e288cab070437f829d0caa09bc32b476b854e407232ac1c10dfe0a7480b82670cad18a63df86d08ac71fbc3ea43bb8f220e1a10ec21d1f910df601e986e843b0704249821d1c36087419183bb0df2124c84b876b21363bcc47289972dd10b863df873e843b08740e08e1f03820c8c1be821d096e22841708dd70f5a372a170c1c106460eec1be821d0dfe0b3c37c84b70d3a026c255854b0c521becc358c5705c2190c32a89ff0e7e1efcb76861f09b223a44198e2304d219ba170c5e11bc9087637c9031007e0c8c25b869d01360df4255853711420eec37d82cf0dfe1f5c170826f2b723c1c7788ed10bbe18c491a8151001a238c472924510fe265c2b185652d1e1e5406d96ed0c3e0872170d0731e02430402882e08faf0704191837d096e1a7404d84ab00d6315c37592f90b661f5a1bec1c106fa37f23b5d86b1eed0df61be8a4e8c6b49bc26c437d86460eec37d86f90dfe070431a8e0f30d60df4aad8f948c6b0c8c1dd986b06460eec37d86f90382181c37d8d910dfe026c25b93dd0d3a0a744c686350ed626840b98b471eed1dae1678caf096e1b4466c8215196a595c65e903b084e3dda31ad01b1f0e578491943bb892640b40e086ff0646277c50b86f90776384c25b88a101364f7429b8e011c1a1bec153876b04d218d4705476b9b9e376471e81570ed5285e0e0832313be026c25b93dd0df2) (q (ReplayFast.packedGroup 6 0x71c024806507661bec36386c50d8604bc0c48e4d026e5bbc19b81dd0896101420583a12a0240aa0eec1c10c6e019409b96ef066e0824362812f03121b0c36386fb0d3a07fc0ee8087072256f20eeca9303fa077430041378382082431b86c5025e062436186c70df6113c09b97ed03fe021cade86e9064507fe0e08049047200b40ff4137889e019402480890462182c09b82508767335c032864101110ec627d89d68737019402480370e5a4f721ccc88b12264f721c8c6e9074907fe37d81fe84a340ac4fd828514fd07fe14283a4838f070405a86370dfe082437d86c70d8a1b0c09781891c9a071c794916723622b149ee8741074240348158d57162a2c4c376839a838f02d436186c50d8e1bec0e0863704a21d6419b8229046e5fb41a3834307222b140ff820503fa4f742d481c68723027403589151145094672680b50d861b1436386fb0dfe1aa456293dd0e821934806902b160e2bfc213830b1516473c57e41cb92f6072c4bb830512fd07fe7238251162a2c1c4f08b1283df143c0814157930e260c1ce89ac826f04dc1d88b83076e2d4209bcb0315fe0ecc58a4135803a5cf2097c09f11cd04b622581fc81e3021c87d865c81cb030cc428a64816b04dc03281c100921bec37f86a9158a055c3ac81ef238e0cdc39b876501e202d40c581890392039411180371236227c0968127025e04d40fa91ff0d2633aa09ac0e92056295454a8b5516c6525c5a9412f8dd21f84bc140e5838204dc02486ff0df6055c56280f1016a062c03281ef238e1d6404481f503d207dc54440b580ca07bc19b8737238e1d645628049025e088c01b80b51c9a0354c3e8aff069611dc52a844b0dd203a205ac22300ca07bc8e396ed0eb22b1444f80e5064602d4204813c81cb29b4072412f80ca07bc8e396ed116a1d640248089270e04bc7268ac9159d04be3e7857b027503c60e0806503de012434e86cd0456089c00b93dd011222fc2c180f1026a04bc4149665022d055e562813703821bec37f869d03fe08ec8af81570286062c0c484fb07221e5436493dd105204c430090df15762d745c5839916fd0e460e08049048200c411d828d00ca1a74368876707220e940fa844b0f2647fcc79867f01150e96074842e8723082453692db2f99055e0e08049048200c411d828d158a1a740ab86c90f060a149a683913196112c92886f7081204e47268b0908d6554a1c8c3a50722228430743918c02437cc444157838201241208031116a08ec34e86d12dda07041468391089e46d4225879331e61f3c726950102ad0e6e3f78b16872307041d283230dda29b496d8139072239348068a9d153e2c1a0ffcac5026e01940e086fb04121b3436593dd03fe062c0c496ef26fe13ec3ba876683ff1bec09b8ac50d9a0a149ee86cb00ca070410481ff045a13c48af8323063a0d2c27d8a7101a90c8e0748322850b0194374850108ed07fe36586cd038204dc02480650df60824044823f005a13ec8a993dd15521d9c726874113ca2b44300839a83df01241468365011104de37d81ff0dfe2b143648783233e4f74365879503de459c34e813702860624098882907222aea09bc6ff03de541c56281ff0d924f7437d86cb03821e0c8cf94b9050a457c8b383a5026e183e72684f9960e2c4c3fb8b16826f1bec37f81ef22ce07fc3658ac50d921e0c8cf83a52a0e4f740e094b9050a1f2439b915f0d3a20a409b84f903fa45ac87d976e89f3397c30391be826f04dc1c8901f0c02290a1d2d02b0caa2c1c58183a515fd0e5e5708b610a562d620ffc6ff0df607bc8af9167158a070434e81ff03120e5c09892db025a557407486cd085e0d8c1178437054110be8158a5516aa5f3c5b1439783fe06240c586ff0df607bc8af950722ce204456281c1072e5bb427c8141003a00c412089ff085d13e60a181ed024e069427c849f06c6088c11793d1006d13e6815990926722aea1cbc69d0d9a08ac414849f094203a481541ff8dfe1bec0f7915f22ce2b140e086a9064603a496d81ff1c9a29845454323a05619541918b07162a08ac1d48b0283ff457ca839167038207fc09e94bd09365bb4250822b01d2127c8154323a0561954128cb07162a0eb457f41ffaa0e07040ff96ed027e0074018824106c60c8a0ffd50722ce1b3411593dd093e04d4411902b04a22a0c07441ef8dfe2b1437d81c1158607fc8a98a05072e4a040f791ab25360d2c205840500fe27942008138872f070437d81ff22a61bfc56184f9031207dc0f483972dda4e1c0a092db0d2603a452a8b5d14f22cca1cbc4f90312027c36693dd02621a7441486ff03820a940ff86fb158607dc0a188fd152a124c1cb88010ff62e721cbcb8b17320e5c5e644f983fe070437f86fb158613e4b76823b270e1d645678e4d027604fc0f881a525b6298c32a864489f307fc0e086ff0df62b0c0e486a90d9a13e4726915312de2a2c3a093dc89f31b340e086ff0df62b0c34e88292cca1b3404f93dd0dfe07040ff86fb1586068c09b8135104613e41b293d1002d13e60e086ff0df62b0c0ff81f122a62afa0ffc1c10cd207fc365946c83ff19a420c81c10dfe1bec561869d03fe050c0c481eb23fe027c51d82a50d9a13e49ee88290eb204c447e9863127e29e430790a50eaa41b49598e2d0b9238aa53cd01b218209c471990a891fb) (ReplayFast.packedGroup 6 0x18040e0804900ca1bec0ee822521be0ddc142802b2c650dde0e082cb0df6437c11286c32c220e3c36982db041218dc09786fb078204945578aab156e276c3f7842e83bb10cc0e0802f80920194165807f0111000e37d8601038202d416586c50df601b486f86370a1e1dbc10686a90d86000c118822507ce2b2c53a812514e62abc55b8779005d04969ee87910735000e36181c1016a0b2c36286fb00da437c31b850f0ede1bfcb088209025e019415393dd050a14dc53a85ab06960e6486f83e707de0ddc0a190a909b2238c43581dd000604947ac45ab809201941048637025e166427d888b07322b5c08888bc854f28ac5398a0f086e0a9a2ccc2cb04720f9c016838d0f224f72287d14909e70a34196843b02260dd2278c51101a2628215dd59b07025d120dbc5112acd01fe088807f2b3e445208fd0ad00df31cc85a406d838202d416582090d3a01b437f81b709e21bec0e3806f0da21efc3d882bb037a047a15dc73f0a1a152cbb7955d05422aca08fc69d03820b2c36887b10f7e2284104832d0e7e52e42a585c12aba143c2d791da80df070405a84f10df606dc08f81bd00dd047e37d81b709e601be30581c1041202d416584f10dfe01b40db82bb0d921bec34e848900de0a8408f823b252a14442d6833102322a3c39f8577878e29f215dc2cb0a1a5dbc15082ba89e71bec0db860b038202d4165832d0d920f9c90d84f129721bfc1a28a0922d61bec0e381b700da08240f6848909f61704239876723161bac074901b072e2e4c1838b6a89e301b436281c10912263c19b93dc854f0c2c80d41b780da070405a82cb04121a740db82a70da21efc3d8873f06a314342a585bb2aba16e4011861a854f070405a81b70df61bfc03682a706a213c42288409066e495a278c1c1016a01b437f81b7054e13c41a8c6c310422284165869d08760da44f783370b7a557437681ca854f01b40db81c1016a0b2c37d86ff06a21b0c0e088210d3a0cdcaae82a7086e25ec4c5834924ae406c8f091dc89e3070419b89b7054d0d460e0869d068a0d0c41086c305ee0cde2a594c885ef557421b897b131607fe17b91dd203506de37f806d016a070424d86c50df607fc0db81bd08a2102492b41bd86d228220dbc1ff0d8a070405a84b700da126c16586c9037a0a9c92b81b7081e060c1f541bd868e0d0c19694b92dca1bac37494b10b2e5b4c0de41ff816a1b14036849b0d9226dc153843b03fd0a9e9e882a70b76186c2dc42a78a22285a0ffc1c903820b2c1c786a906a22824196915b2972186c2448baf175a2e9c4628b92838f24f48af823a823f26e424482a680db1bec30081c1016a13cc37f806d038202d4165811f0df61a740e386d10f620f548b685990475071e36180b50dfe047c278806d0df6071c03581ff240219220ffc43b27c1071e0e0811f0df601b431b8fb109e2071c0df833703fe4f747d78493166215da2ccc369064515de4ef8599043a438a249cb31161d0cde0e080b5023e1bec03686371f620e3c36983c114724f747d790df05b72f3c5c580830fa907fe4ce81ff12dd071e03680b5087610cc37f81c1023e1bec31b8fb109e21a7424985770942020c19181c705b62a3419b82711c3915de4af89ac80db1bec300806c8a1f1a740e082cb0da21becaae801b005a026c120842f07c225ba036c0b5038201b4279c04b2d4501b608f84f100da1bec24944f1838202d416582090d3a027c9ee85510aa64dfcacd862880db1bfc0e080b50596047c37d869d09e21b443df87b1045e13cc9ee855509da12240364501a54a6004c44880117b101b623894b900da4a54196950720cd13ce00d802d22ba08f4a8394a489e31b0c2448bad174a1ffc5c94437803600b4c4689fa823f1b2408f4337a1c23d747858e2f22223ac215dc49b270e15dc279422f927a481c11d41ff83fe053472941ff885e177c2e9919b1ca9047e0e080b505961bec37f86c503fe0cb408f822f0dd2102c8b684f12e4a1cec4088514845f1a7437f81c1016a07fc08f83bd07a61bec49e832d0d8a12dc24d82cb06464e1c09f8601071e1b4c53b842f162e1f54582411f8df607fc05a81c1065a1b1437f82cb041a1aa419b86ed0dd22b2c1f584f1045e541c1509725086e61f408f816f026e16ac15d4137a1ba04da15dcb7117322d7415d8b8a89e34a54b7243378df6180419b4463ad4e5a5a19bc6fb03fe24f425b8336885f22341dbc14d1cb50ece6898d69061633621d0cc8f18a631f46308c910c4e324a1c8ccf914ea2e440e389ab06165e843fd8d74866f298c249425196862e645ae8bcd0c4e2f2a0ffc6c50dfe070405a82cb047607fc1b489ff054107fe0e086c5016a0b2c11d86fb07de0f9c1bb8acb04a207fc30342518d3a1bfc0e086c5016a0b2c11d86fb07ce2b2c191834507de457ca8394b9096e09440c18a632da6406cc82813714b50c8ea8388110542442412786f683ff02d40b781430df6457c13084b70d52170c4d980e906461364471884710d60774000800303fe3d8c78890e91c6e444475f432388c63d7c71890e322223c32128c0b503820b2c1f7816f0d8a08eca5c89a3317907fe3d693590976376c90c8e5a83bb211c43580a31d7e4c4c72d41c7838e17242ef907c838f42042e9907a816b07048b480b4826f087485440b58382082437f80b50c6e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4e1c8e483bd09f65bb453e93ed2b1903460e086fb0c16082406887e1033e03c439f850d2bf903c616583310f7e0f9c207869281a3070437d860b01a20a3416588b504120d3c288838301e21efc3d8873f0a9613c2078d6ed2d0103460e08049059601941048a0904760cc404481170af6144410b81b6805f00840e080b500061bec0368071071e1a743698607026e00bc0de8cb701a20a24c8f920108a251bc1f8840508162e2c37b8bcf0efe0dec45889610fb216542358ba481a306f437d8c97037a1bec165820d0d3a08ec9c3893d23920ef41e986812dda04fc37f842b166209e2017c6fb004204dc303806d005e03441a580f7179604bc043967f0a2a139c078412f8df6008409b969081ef03441a1834b004201b403281c100925d72068c02f038202d400186fb004204dc303806d059622d403282090d521b4c0978289051a5d1407b847108ee021c0ee87bf0f621cfc06881ef3142154407281be83bb07fc3758a5b203503de0328049041a03dc07f808b08d664145e48bcb178e2dc412586650e8a192a097c02f038202d400186fb004204dc303806d00920b2c45a80650412282411d9387069e0cc4c24808901e603dc23b812f07c22054249412f83fe1bfc80d8251076500be0e080b50596000c37d81c6804307040368049016a0b2c00188b50df60194104869d0dfe008427d81c709e600bc0ee9115069e04bc0d49357006209048e483d3151d07763f081af033e1cfc2869816833f1a743d8838114f904be02482cb116a082434e9115069e06a49ab803101a2090439f81fd0f6215da010c021038201b400180b5059610cc37d9163038222d488a84fb21be1804078cbcb14ae2bc2010c6fb0c020082017c3310f7e1d9a010c1c1041202d40368003005e03c437d90df004103c6165809f02de03c4198822326fe227c1bf81a3027903c60b78049059609041f783e500621efc1bf8815033e5d12010c1dd005e0704036804900ca02d4165961100061bec010842f01e2088c097803730fa11c40439758825f12a41f089da81e3070405a80030df60b2c03686ff03ba00bc02497bb039222d434e84fb01e2021c88a95bd07e20704165838f0dd604ba078c0650406022c8f088bd08d6451c37b402183ba00bc0e080b50df601b401080f1010e080c10283e1043903c61118065009256f4238987d006e1ba48ae402183ba00bc0e0806d0092019405a82cb00060824120802d0042021cade847101e207fc36484ee804307040368003016a0b2c0ee97bb0dfe072445a86fb071e28bc1018205043a0f3c5cc8b5d16fe2f1c5b88c1507e6008210eca6d14e907fe3748a7483bb00bc37d915e825f363469f8d5f1a520d4c0108d02811f1324c63402f838201b40248065016a0b2c00188b5011e10cc01741259a16300a047c1c100da000c05a80490df61804165823d005a08ec49e833100ca1bfcb0882090d3a023c368812f27ba0a143d883e10e7e13b423b86eb0a02406c2178d56811f070400180b505964e1c504806d116a126c047816f08c5023e36481c100da000c05a86fb21be1804165823b127a1bfc0e486a90da6049456586e9150a023c5cc8bcb179a2f1c9ca8626824b437c300893d2c220e3c1c8842f07420f1c16d408f950e0c5c860402fa22a0222001c06d0382012405a82090c6e1b1437d812f000600bc8a4860b011e0a24118828d05020494228840b08120cdc2de412583820b2c37d869d10420cdc361835107ce16ac17b408f85961a7419b955d005a026c11c8b3103ba0f4c1d8402f800607040368637016a1bec1c786d30c0e00bc7d88137011e0a241468451080a102c36182da811f070437d80030c6e00bc7d8806d00921a74092834b0686102c20386f700ca13ec08b808f08d608a206cc0d91dfe3e5c0c78f5081b3036476c81931da104960e080b5059601b436286fb0c6e00bc7d880030c0e1bfc90084512c260dac01693dd0202566c27684e91179040639d915919d500be0e080b505961b1437d80030c0e01b40328049005e08c411291cf020204941cd802b25e258cc4ba898b13520754400821d1f5504963d8838107cd040637d860721be1b0c0e082cb0df6473c112828104620a241f38acb024a29ec04e8a7303fe28aa017c6c3038202d4165806d0d8a000c37d82090c6e04bc8a481010dfe0d2c01790df0c0e019415382bb07320f9a15dc1c1016a1b1437d93dd00da0a141a591490092000c104869d081a0e0437b959b09de13a4114c607022e22f2080c6c30382082431b8049025e00bc16586fb21be181c03286ff0b320a9c1148399020213ec45788bc805f01241658343065a16643d8838d07ca45a40c14003838201b431b86c5016a0b2c37d850f0ede000c15d8433005e1a7403f83372e8a55740d4802b26ad00be219802e8577070437f82cb2c22082431b8049025e0ddc21b86c30d3a019419b955d005608c416583ef07ce07dc0f693570b820aea2d5c3812b3510de16586fb0d3a0cdcaae802b005a08e427d93ed2b361ec453e87df078e29ec80d842f139a273c18589d486ef07041659611041218dc024812f0d3a077411882810d860d4419b83e72b3626dc8c58f0f0a220d3a0eec2cb0df61a7419b955d005a08e427d86c306a210dcacd842f14fa0f1c4eb4003838202d436286fb0c6e01b4287876f0006) (ReplayFast.packedGroup 6 0x492010c753004208ba0eec16f0279072e0089088838f0eec1c2809f095507060b29088837b145c45e41b78bba0b920cfc16d0909055e26186d882a706b433c413fa292071a075c7f701d504de37e8002825f12e4518410387b2091207bc4c708e903c604b8dc2803f012400f40e5800662aa03fc7ed14cd01b604b88de805f0d34b874023aad645fa010d38922520a3c11d401ba89a3dda00bcd1b19ee1fcc68c4003949e1be40018017111e070400d87af0f7a00ac2a184b304121a7439f93ed0af20d4200dc6fb0006005c44781c10dfe006c4d6869d005e591c4c589a90ffa1d0c1ae901b004228447cf40218aae0834354838f059611a4218897b13060c2c11889768037000c0e0801700360194c7f96ef0df65af4b6886ff0896008200bc01b0382012400184b304121a7400b80230f7a1f0c962802d0d861b2c8d882408047005c37f80230df600be00d81c10006082434e86d3089e0e3c16584690c6e62448d297f3005a584c4d689a908a210ac20289b10ac6261a011c6fb0382006c02480650006493400b86ff31fe12cc34e80232fe600ac01791992dde458c225834b0816102403691ab23fe0224aed807f054a08ac078407f85a227ac811902b0b3a1fbc4d6406d80ca5bbc225840b22c646642c5858514065b2c0ab402f809212cc165846902fa10cc2c6858b00fe07cc04494fb02065d12011c0170dfe006c03281c10092000c25982090d3a151c2a291a52b3611a43689163004646ac2b595190111008e0e080030036005c03285470a8a566c8b186ff0d3a11a4b77844b069614542048faf0b2a42ec04185e5208d005e00d802f0382005c016802300921b0c3658241047a0d8c8e3402f8df6005c253809b0046070400184b30d3a00bc03686d1054a039411580f72056262c4d683a9130503de0e096470136000cc7f8a7b25b603c60ab80f681cb070400184b30036008c00b809b094e00bc036802d00ca012411f808919964d6c2c640d1ac7e1612017c6ff005e000a036c01700461b1c0e086370eda00b437f801b00ca000cc7f806d0462034432689f72055034604d9107074901b6b778049272d005e01181c1000663fc25982090d3a4b14aae85470a8a4694acd86fb0d021b443a080170c12034415280f70302074c54d40178382006c00184b30d3a0824962955d0df60a148d280230dfe63fc0e484b30a8e01942a2959b0da21d0415286810d5201b407b80e50eca005c2c1987d01e242a409784d911c6211c75280a702a63d62078c0f10b8622f2078ca750ade03c421081d3154503c683684d911c6211c0788e8c81cb1d9c2b9856b131a291c072814f076d03962f2814d0b9e3aba036c4b30a8e1514acd86d10e820a94340893d0eea59f48a983470a2a01b48158a5321520394097c5cd217501b62a28775068e14548a9967d127a01b407b842114a503dec848aad11c6211c74980f183a6029a036c5450eea0d1c28a91532cfa24f48068a5300da0396523856f15361d441ca83af1a6501b62e785e520f9008e37f801b0382000cc7f84b30aae082434e86d3071e0b2c23487c30df618dcc4891a52fe6228c01181bf131625ec4d489ad07ee470c3a1901b1b12477437689b080476244032817d2a4e0fbc2c68acb046245e453d847720361bac011806d13fa0c1c500406d86160c2450d40239446281c1828a408037000c360801a8043223cb6885f12d7a26741c28987131626b437d8a1280371bec0e080030036008437f869d00461a7437f844f08d218dc16587c30412469403697f3192e072a011d2012a0e0da48848f8a80431bec37f801b000663fc25981c104121a740108023258a4bc44ba898b1422594c78b819b1ef9008e0e0800331fe008437f801b04121a740118681005e46943a086090912287424f80d18eca1a6a05ac06b01c900bec7f84b32fe6228c978898b12ea284478b8e431dae054c4e44023838263fc25982090c6e4694bf988a325e225d44d6898b14223b5c1d483ad130608d44bd402180060704104869d08d218dc017401b8006008437d80b503821bfc34e846922ce006c39b848901e2112c1a5851508e20064011802727be22fc3b28ba11746147c575401b80421a7400181c10dfe11a437d80b522ce006c10491a5236246f4bf940b58382008400d800331fe1a7423486fb039202d43de917501a102d605a83430006008437d877503821bfca83801b0d3a11a40e498ff0d5204bc399838b091203da097c1c1000663fc10491a501a25fcc883963714f625fc4bb898b0612406a05ac1c10042006c00198ff0d3a11a425986ff0df60724104812f045620448af80b5094e15148d292b7258a14543b38323091215acaac98bc816b63fc1c286a9016904be0e080210036000cc7f869d08d20e1437d81c90d5203443de848901e21dd407bcb8717262eb4a4b8baa81e31cdc1a3832f0a2a4f7c23840d18382000c10486a9234a1db405ad7f31352261c4c594970d9626b200dc1c100061a7423484b30dfe1bec10486d1038e4b1400d802d013608f4a8394a5152d01b61048361234a5fcc00d87d6805f46942448003131e5fca010c1c10c6e000c25982090d3a12244c791a52ab9000e0e08209016a0b2c036804900ca000c37d8021005e182c06881bd01e20a24228840b0812067c34985c105c103c6165869d0476)) (q (ReplayFast.packedGroup 6 0xca493e40b981720fcc6fd459b8a7212ec03584cd186a57ac0c684890b361944aea43f7841248ca1f9c0b907ee182c1f998bf1f0d182e05c94851d1914d688b85348c0f5e6c23b45fda84601ac04e82f9068a096c23b8ad704b1177e56b85150aa204ea1fbc0b907ed174e16e976080371e8c27b801a8b8f06d461a45c191f263da24cc847093116be15a92e68177002c05d45aba88a09621f7c76507dd168e08a810b15b512763c7849c8b3b464447488e1126e23641cf85030b35071e1c3878f038d166e25d85c72d71166613091ee84ff0af42a781a304fe5a922c1c7a302d20ad4131416b857205aa002c3290009143eb9a84ffa80a4f2a264c15d0dae449a05ccdfd09fe13242b180b92c6218fc79640b98a1e05b49da8583206e05b40ca84bd1dce3f2480e8051134e0ad44918929124a445c474903b0172496422396f88b0705b49da95ad0586007405996a5093604ec0c69037097a40cc29c919111c2445c00480b91dcd15de34b853b097a4964a2b88e311c2116c22c9245262e15942b9d1850f421e643984563b17e3dda2a5d58f1eed13fe27f8dfc8a1f554431f8ed089ff13fcaa88ee689ff004481695cd207113262ab84c903922e34a428da71b8d132600894851b8e3a5c73084c92ae6554472244c98c7e393a24ec79109550bde02f89d105ee0222222d419143d039616e864301c908be11792fc814b0294807440780925d14044435d8f3a1e7c84241ef83360334a74887127c9029605281ef06ba293a0f7c0a503de40bc200c011226a40b20f7c401249a39ec817840109260294203872503de1d34773870530ad101e8178003206e3b9c158894c83df12cc3db82cb10361a4207bc2ad25790296200924d1cf6293c05294b1080e0b747e49145206902967738a4f080240bc222874d097e029424e847d0e1a40e47e4903b01ee07bc81996d12039127681c8fc901e3367c81a40a5949e1004926902f088a1c9481b825305aa1c9c07880a4888b000ca5a90371f9261cc81a424189ce1612078c5fd08fa05f4a8d84410f766054ade84e72a4e0fbc33b864f0eca462c41740a58fda11f49269855014a57cc07885432c4a6054ade85110cee19ec329834f088a44541ba833b0eca343a078c845222e213449b8929097e10bc078976523fa361c2cd8240885f173485c442b8122350cb5f4401a062132424e963100be011c04d842b22d25694b7793a10e4a581cbde82910222491c3418401310a1e12200c583080110ae264849d2c624e8c023902f09fe000c25b93b9085e10aa27fc4c9093a58c49d1902f09fe1c94125842b885640e227fd3a300be011c04d82f5018a48ac92381a70dd6464cbca848108ee2b5c28a84f1806e1cf4105449d893a000c27d82fb0e9a2db427b9030893b127477344ef8f46249cb9c449d8992293c02384ef206240dc81784bf099213c4ad284d311c6407427b849c89e340dc08e84fb206a3f2427b8623176913be23e97c90cf656f2274c011212d13268188e7b290a40ba07bc5d301ed130e158822f014912a605e849f85c63a22217c42f296109e6157832904d2188c13c44938e56000c394422f909a08bc4224485855a01040b2962a88eb0b8c669446ba2a64e248af91492a8d098e13192a9092a4a0c26744259dee109476840f781ee1352234c1670f364c641e4884b092a5faa232c2e320a9118e008909e886710ec219834e886f11c4ae18aa484531e8c22b853b12da22a446588f3045110c60b78200885f019417d8c3529e607a4127808887e317641f8442ba05a3cb4819809931ee11943d5440b80865092204c0112059101e02f847d2e0510160b38165211502fe469885b017d100e43495f087ef554477143f3ac6218fc79f43f189ee28621e3d2cf1e450ede157901c876740741d8c41f253a0b7497c818d25310ebe7f88efb25ca427a002c0050d6d08be44d8937222e08ba13bc1750a9212d495782770b150eb615582b11ce50ea6ab188452a050e96b4684ff10a50e864de88568737042c56e43998982235a13bc7b504ed0e569268e7e87231094796438b9eee4b3c7e44381849652d4782437ba29a3f221bbc853000e23521aed78518690d061a080f086a301aca79979b2f064c7a1a0d1fd0b36361a19bc2690c46368a198d50f04ce49ba197c0111cf90c8ea07821e862f59cc469884325850c161389365313109aea048dc4844b258c6e241dd84e208920b5c16b2b3a09aa0d1c1a306fe077217bc95b24950b9641688ca85c3043c2e8853085b73714a02933285a3056c5f042bb80764d520e2c1c50af50a9e85a86231fed0a3eb9c9022850b18fc7a84279af2600164418004849323a412488e0848b583444c977480b712fc02d84d311d20914470425185c65eba125c04708fa255a124c05b048b226c49b89168483213449b889b108a3bfc48b90b8846b010c2f38a4a84630ac4308422f85621a5c17184cb2756450489891fd24da361cb0786db0492564c02c8403068108a621294110acd039e07394050acd08961869363112d088e93892fe843b05640ae8ebc842f603c3f1878b095503de47488e1126e236407b420980d61f4c25d85d311c20824acc88d905ba190c97c94fd08ed082603585d3098e1f4c47488e12b3224dc46c864325d211dc24a85a283ff000c81c41efaa6a44fc36f41259a1e) (q (ReplayFast.packedGroup 6 0x2e41188f7106623e5a118c0b9247a179cab6810f11c2239413388d911ba3fdc29884bb09ea53e495783c6815703b400486510172075c38086d304621b0447188e911c2073444d88ff11b202ac81982651eee56942cd83b72116174c8594265b17e40c2055c0b9099a075c35480ed00121c0430082312b42194433180111792573c345868f178e2f2c5a1874504ce0992004c40901da0de400480ab0096582c91480ed0172075c26988e911d6226c43e9033203a3ddc2e683b0815703b41bc828b001212d404d81d70d520b8491f839f034e115428a9603095500262048009009603b404d80b906060d42004c0ed017200440eb80ab2132427c7f890970b9a543c29c863100122382145c0b903ae3ff41558267050b19dca5840ab80d603b41bc809b0172075c18186a905c258c461a94b12f366214a79818d034e11dc28a84d30a0611542fe873b0e7a238435388d92f8a12ac055828b050a2f4c8054285986a06340eb859d05090a2e1bc90b9216210bcb5c40ed80c20e2c2b1960b074602e418181d70d520ecc14580ed1dcd0ece04d8543096a12ac1d9874d05f60454571810f1eed158e1d1809b0716150c25a84ab0d2a075c354856305c205ec14589f10d221e5405c81d71f920aac01f82670d6656e449497051e0d158e04d838b0a8612d425581d70d520b841d9c5f12a2e05ecba0875d0f0619721d1c38b08120e8cb05956b1eee02e40eb85e7247a23a4475889b10fa0eca1d1c0b90d3610221c5d0312aa20e2c7734311862202e21c5d031081255ac2b142e1871602e2118c4cd0e02437a030c011205a39ec0eb80b900c208c497f884711c6542c782922d0e023c1a132c2650db5018673d82e10172075c97f82b1109a226c1d194b105ba0c3c3628c35296201ac04e92ff108e238c45985c72ece16cc03045c7a47a3e721d1c1d701724bfc42388e305620e8c84684bb06f21c0452c43a385c2075c05c94b105624bfc426889b05ba0c3c0d6884711c601ac04e86a90606423426c88b3126a1e543ff83a30c6a1c048f985d921650e8e2e181ad218e17648588543291e2f1434496c101a2441c84982d707450b86366820d0cc602e400881d70606171ca58839f05ba140c1188e610db23a742ea954911d2239449b88dd2f5e55b408782e104ca14cc3a38d770db6500a36cc5c70172075c18182311cc20e7c61a86d30b5a179c0878af130ea53ca2e3c1d70172356436c86d71d3a1b3410686630b9a075c05c94032942238c0e697650e9601ac36e97370b8d1b7600882650db64fecbfb46db920e564236cc6d703ae1a5c25e806b29620b74bfb94a10c8623a44728477126e237428186dd0fa22f14c618e9a8daf075c11880b88d9b02e47e495391cf51b1697f884711c6134c26c84bb06f224d438087ff21751b0626686c10e02437c26c46c1a162464485c41d783ae102235bc54f09551a8e37884aa83af075c6fe468184e21a0233fc62d1da918d637a88368b8f5d2c26c44898bb218d20ebd037091245a481b80b903ae13340018311a07261b477341d7a06e133400181d720710826b9b914283af19fc2e384bd017239ec81a903304e2134c84688e311d223941048705108e226c4cb903b261201ec3518f772962075c18846a3b16a053440990308cff133400190390b8e1b02325c70d2075171e25e8e7b09a6238c42393090c96171cb91464b9cf602e418184cd0c9652148184489891240dc35180b9099a000c33f46a38d4613340ff46a3935e02e2244c6a3206e133400180b90606133424446a3a06e3f2405c86a3099a000c13386b70d8340cc2e684d90e1a082481d46b7885e18d2351c0b90d3755ac1c54693ac1261f2340c03d10a119fe76f986d1ff919ee0e6889b11fe174e3ce84210d660c3c40286950ba519e699081de8cef0b74ba6467582fa0b143e1971124123fbcbd6466980060b14c2e464b8c962f1232ed46309f91956a1186488c9712cc04e8355000652c420a87e505f2096c3868c568c8b149c57a432b85da52da145c4b502f627c4a8b809b121a0cac145455b80d630d432480ff14d603f2195c4b5013620ac351817b2a2e17c44f8832b121a14342ad448989125e9a05cc0b9201d18fe0be96ae817302e46fe4107831e041a2a5c18f30210b7e066819b024621c4a744107820e134a0a7c19b0a82173425f80972a1e515cb2288e0817302e420440ed807a152a05cc63f2b9a3b9c16f863f017240c40a786d30c8a12d40ba949b007a563c0768f708c8b1914bc58f168c8b4f347bb414f896a5734a73817b118e067c77386d3029e03b4791414f9f924074066814f065223bc91c879513e240ca320c6ef08ed18fe20482df0c7e02e48188645186a0634a739217096a231c3208fc91e5a3ddc80e820f2d5a6042322c2df0c7e02e48188645096a539c46394b1022a0c547bb810f15c228dc7e44645a9620c5499b4641a8ee40da31fcee7202a40e2314c18f1e71182e13783f285bf0044816860b2b9a0b7a305c2df1cf600443058629304a427a314ce7b0c1618a47ce863f06f2521a31fcc35021e179c0c681b5300e3d5a30ec06b013a187428686752ab118a673d98530c1740e420495732c02182a16fce7b05be3b9a313d21509b1186e2829414873f5fd41cf4611821a2baa307c91929561ee41f5460b829a4c221f9c0cd029e) (ReplayFast.packedGroup 6 0x15600d805b00aa075a056c0112135015602a84fb04da058c0568fd3008a057427b828b161605cc7a940ad84da00242ec8047023a097c056814306f9097e2ec82a504be098c26c8ee7099a002405285d928321dec352426380123f6c778804528320a2c79f425facde403c471815d144e0c4a0b1c27d00aa09b42668009014a1764023826305a602b40c2941904be058c77b42639fa6160c84741638f46058c131425f897e59bc4fa88e31fd2057412f426d899a0024055c0a51eed01562668009014a3fd48568f9520de59041558269241648f46a388e311d242c40e6889b1066015405541d7899a002400d80a500b63a347308d791d360eb42f08d471d4648f447188e9039a226c41981d68397231c15f93490512011c04d95ad032a007c0db82890d064a520dbc49b25de022408881f703ea07a419285970b7661f4251401b9cf6016c13d8009010a09b489a81b720620e0c7bb801b0396270c142838b944a3b4200dc00904da44d48188383010a06dc9a4814300350e0e0048085226a06dc0ca85d907060de626788e3248a0e42142d68900223d32136d03100120a141bc826d0bb20024042838b1db23c04768810b09ee2894c7b84bd11ee3c1446e87092dce3c1a1c5c4bf09aa238c92298f71e590de681885d900120214773835baa76238c92282e6850b002446382bf26920a2402384cd2b5a007c240806526164bbc0fb81f503d20b84be38325082a165a13dce7b04f60de40048047052a00447f8835b1eee28cc124908913860a147a6435b86b60e0e00480472b5a40721bcc0091cf6011c13d829500b613a213dce7b00b60474818837904f61764004901d0586270c27d877b06fb1364471924509ee2d642b486ad176909ee2ec837d04f63e621bed55f06f71e8c0e685af1f910de600480472b5a40c408e835b211e3f1c2ec8623178e17dc3e5902b0f362f521add30d248a1764173c4f723810a16022828a846305a47e98f53008a0ca429d80cd01cd06de25c84bf1df5041e74d85d91cc263145c6810b036e0a1407191872cb2139441a850a80b70b9c02d81071cf612d400489ed04610c4e25f84d31f92238c0e680aa8463026c25a882b001208c48078f7706f21b9c9234231a01e3ddc80e85e7137e5aea0ebc00900223a5ca5a8e9f1d1a39cc1d68d7904d20c3433782dd0c860c4a083c2e7020e39ea0eac0110461041e7bb8009010a3b9c25f800900e2041c29e405b85ce0d6c73d903903ae582c0048a0b201e016c76c8ef70bce1364474889b00f71d3494e405b83ae01ec80782e306f607540eb900f06f6582c7c490912ff6016a1bdd60b076d091e00480472c12152c79f407b8022075cb05952300f5075e0eb8009096a27b20eac4bd0012075432195bd08fa500cba686672069084e0ba858a83af002410981d7049611f4ade8643201e549412381d506f3260477b41d5897a0b8c1288939126e227442d88e9061e361c0ea84d4848f3b6417197f683af0044004804703ae01ee844801120d63ddc0048a0b0bce3bec26c909100f5084e004837914165494109837b2a5a091a1bdc2e3097a5284a01974d2fee23a4333889b253a423a109cd6d04263b621bcd00d1fb65164839423d86960d341c18453229608f21adc009081239ec02384b5052a02c446382a520720deca014341a13e017478243319dbe0ca477b431180ca012414496ef22f65f1a173c009249a39ea170c2072c9e5fb4acf428f8bce572a145c4f7021613fcc7b428589ee29ba13dcfd3049313dc194810b099108c677485e7097e1354475887d0a963cba104c05f018606ec8a792731a220be20ebc27b1fba0abc7f5419182ba238488b810b09ee075c4e380010321075e0ae88e1222e238c42f810b09ee0a644e3800b032344c480640ed924a0922004c0091bf903961178dcc80a7052c02940b9a22e0d0203dd7fb04910186c3e931e80ab19bc186869501c9014e25e8697013215dc0c893148013075c05c8011001201840298e9721360ac4138960522864e0cb6b8efa80a702e40eb8231056200ec97f8849108e265c47180ed04e24accb02914324b6528403d835b07ea014c02a82e681db02e40eb823101da0024780803b223503b607680b903ae08c41588009050a082485f42858dae08c60308e7a81db002426689b280c3102405c8231096a0a140bd806101da61bc01c80ae80c301847734285801202e4142803d30de40d2118c0ed01720df40308efd001208c47804285850a018433f80b8850b01840048eec80c30a3c030804b24520a2a030c2e1051e03b405c82710012075c18184cd053a54940308311066212ec1424331816e1ac47cb43118d520474ab58b67198d0a3e07680b904e2075c17083b7051655aca5882dd061a5d3444a848d0976073414790aa85c303b405c827100120c0c266828b2b4a2022145c0611eed099601e927f00f508c605c82710911018603080ed801240d2055c2ab2215018631680b880130184204800901da02e40eb80ab0462194438090331dce0994b0583b70b9a543c81d88e311d219ec80e4265aaa240c2118c009062102ae00480ed1f9202ac19880b8815702e4133803f2b723bfa004c011205a03b4004870100d65d9c05582650462582c7bb80b90606113c26686091419099625a809b247e52c422a86e72ab908c626686090a06)))) (q (q (ReplayFast.packedGroup 6 0x11f400d84b30a86605423982571cf6026c02384ab006e1af4349425184a2179c05b84cd0036000c004825f008e629c26c88e911361d3480e960d201d098e47088eb222e21f46c3824684bf07247468627076a3a72128c5e7016e133400d800305f61d34266984d092507fe008801b00123a5c8358047314e179c17182452111018e0eb805b1ce63f6c91e801b0012011cc538fe900c6016a0ebc0ad03ab185402d40ad815a002202dcf7700b6006c26680090e22029202dc05b021313340ff801a80b704240eb81d5099a12fc02d82510c02097c02195f312d60a940a184cd0c02016c00480a50036000c202843d0c1e08145e79153300240ea12fc4cd0036000c7fb8fd31ffe1f4c0ce881d179d08f638a801a83ab08f402184bf04a2097c4b581432be60a942668009014a006c00181d5207610f43e1860f2e2220c4074425f8086133400480a50036170c33a990905665f4a128c01b099a002438a80a4847b006c25984cd001202940018ff71fa61734a8788e911c2239447f88d911ba1c547ff87d30ed253a440188071e461e5420c854902e25b042c684f52cfa5b9c5ec81052a6207f20ebc10903ae084e25f821329a640c2109c5d92061075e084801b2da207567e4985930ed0736266800900221204b0f814f9756426c3b490a082133ddc00484cd014a02b64cc801ba06e006c084828f0159042600d81090012021426680a5051e3e1a084cee70212073405641098012006c08484cd014a18547c34109821210240a797e90011053e0a781cd8c2a006a0a7c1090812006c0a790391eee002403282892dde4c2c08882eb23de63f44a6414f839a3ddc00d94a111c6211c97a82a50012042420480652616044400d86d3009212fc05b80a1099a40cc45385cd029e31cc06f97d71e5a40c43908143013e546c3dd95812e2216ac275891e839b0424204801b039a40e47bb8009051212fc18896bd05de47bcc7e8405109d073600d94a111c6211c97a81cd0da61024084801b099a0a9415c8f770e421fb4a5088e511ba0024144806500e2111c2fb930b17320c945a1810506b20cf416e88c32fee221cb3692e2839b006ca5088e3108e4bd436984cd0e421b4c2ec903102120024024840900ca0a24152823d1eee150c004828900925bbcb1284072f8e5b141708e952a350426084894d0035042600d80a112b1014e25a8108803739ec029801b00220024773824b205903b600484cd014a3e1a00dc01b016e03b40298011039a0664aa488e1222e5444004874d296a40b20e8c6d30e990736076826c825f40341ae901a82131524109401b803640ca076ce7b00a600440048047052a40b205ad08b316640aa002c2b50009014e00d8009099a014c18180a51cf6026c0238109025e180c076805f09261c949158979248e50c424086eb016a11dc1a3828d15ae145420397b50e6e1cec2d383730c724634b9487cc81db04bc81984cd00120c0c0528f1b015a03b426a88e3248a5f8c818412f8212582c81980ad203a5524475887d0a0d042626680090606029408e9033097604bc78d860309aa238446c810900be2f1c3929641245625e49238539031a120437595d50b4104262668009060602940978f1b0c060734819903509761354471887f0211073608e84cd00120c0c0528d6d178d04be0048047099a0c0c052812f2b560a6c392416390fe0cda097d0332a1e238c43f80ad206a042677397ef001a000419b8fc8815b00242668055860602aa029c01b00a639ec807805500120194266808501da02b478d86031336267c0979349057e4c2c0a18b5d020a1344475887d02c60734a3d86ab0211073600480851f2e3bfcb448f5113860d6c81141639dfa42ac9ed8f94825f133430180091e360214076811d178e59046b6952d054e135447188e110be445cc5493c8815b002404280ed00aa011cad680ad269206540a184d311c204bc2ec80ed09a6238c9228379084a1e04811412f9dfa42ac90e8f4e815b40d40048085015a03b625d84bf1dfd02b602d8009008e56b426788e320620dec80e405b8bb217348554055a01e12d4004924d008e133404288c72b5602c408e81bf01b22cac6b685e71652182418f8827163240d43358b2c80a7006c029805b00aa13342408a5d0012016c042812f00aa011cad680112132425c1f89088803f0afc00f405b899a120400480ad20e241ac602947920ee25e47784055801249347bb80852b560752029c0091d1a3a5c74e808528f2391200dc01b00b601542668009014a058c2ec805300be3ddc0088e7b008e092ca18941924563d340dc818d02960a5c0448ef3020a3fca029c4cd001202942ec8591039a03b47bb840900ca52d423e84730c8607441c084bd2c2a496447080091396014c76841d1897e1354474893704a240e2076c0091c8a0cbc89a84bf296a0eb426a80ed1d45073600485d9002241ac03294b508fa11cc83b864324b223a449b81d082c7133400480a51d3641bc9058011212e0194a5a847d049611cc8588efd0c864964b67825080ab015400d805b039a09b4004805f099a029481885d909b223ac43e8e7b2862506491581b9031a101c08281e10286058c76941cd80b6006c02a826d201e40c473d8009039a0b244e085d903ae170476841d7ad123cb20e6c5d909b2238c92281cd2ec640720b1c2c92d55) (q (ReplayFast.packedGroup 6 0x1b4c2a187190e1e0044136817d1d2e3a340e6893b2b6d09f60be87c32fc109ee23c925c84db17ecbf082fd08520802004c0091121098e004881884bf002480f42578012429a128c0091e61092e0048f24848f00248094245801240f211ec009208d08d600490488437002482642138012412a106c0091be107fe0048fcc83bb17c42a181712b5206946bd41d583aa075e23f925c839b3a940e68e8c83ab00241ca4029a06200a47bb4109821a182a014c05b1cf605ecc75924d00523f4c0848f012a26388a084c10920e500a60848029249a4cdc15286d31bfa1d340ee4109860600a60848028839b10847494163801237fa006c3f9061a00340b18894833f37045558216833b12c404d804700ca11ecc30843682bf011c9a5831f2bb1053e004904480371da4028803d021a006a084d6b3020f403c056c5fb02f64cdc04d84ad29ce51dc38f819f0642081410097d1023227e410d951680f3027c2a495552d81018e0048f7880b70024817405985fa16e202acea108ea3912014d24d090e497200dc26f0c4601e44208672802317b425685432bf616e40d491eb0a2e18fc67a93f0801739fc004c055099a006c0018059015a016c008909f001211f401498710ca6002c85880850bce01047a194f702160a2c4248537315e3d5c430818d0532032c083400b8052002402a84cd0036000c02c800b015a004484f847d2ab2018c56b90b900b6179cc38865306065a4c0858f57315e15240c68107a5f25cfc0a040638a86006c014805b0bce0154266800300b2002c0568011213e002423e98710ca60c0c0ac8f430216212cc57887b031a079c97c842705f2431c2f78e348017016400584cd0036000c0048f05010a41da02cc05900b6041c26c88e3277a02b202cc05b002200a402a801b00b240b41fb864a80b3016c0048029010a02b425e80593036403a02cc02900120154056805b002240b423e9559003612cc042809d201e40cc7e485e70c3a0d54286804905221364471806300b103b627d8cc3176502b6004802900aa39ec125840880c70b2cac6405b80521334004808501550156084805b2dba015202cc847203a0ab40af4055899a002402a805880b7016c0318059060609b408384cd0012029425e801b1cf6011c25b80ad088a4d849dc86032d460bdc5cc841f203902b6005801b00123c0476f8efd247a09a4474889b2bf23bdc52f838a80c7018c02dc05b1cf5018e02c830304da00442668009014a006c0018e7b0136011cc538063141656ac2ad902c80c701640058f011dbe25cc77b405ba2d2006a02cd00f0012006ca0b808500b212f400594871c8901660768009010a00a6773800b8036002401480590022002c2668003226a410202cc05b099a002402c8303014a002c00d80031f39016602c805b8c2a018a02cc00900b20194266801b0006002c0318029097e3e7483b90bf2dde08f43ba90c7290a067426b90b10be2238c47090b9108e075202cc4cd0036000c231800b801200a4200801b016e02b40a784cd001612fc001874d03ae05640e6400b80b6053c0ff800b00b107fe08384d8801702dc05684cd0036000c3a6814f020e12fc00488e311c2217c88b951d017a0004005818f03fe297c14c8f4e83ff23ac43e88e310be0a6483797752115041e0e485e124150166056814f00220724014820d097e3a3412f92150c4e3a6c5c68591318a238c472810b2542271c42f88dd00b2041a02dc1ff042602b4266805b0925084e056814f001200a40248c592c12179c26c88eb04c621f40c782472eea3d1a02dc0ad029e072405b825f242a016a0ffc02900360b3473d41d7ad76053a0e6c8e311c2211c88b92f3014502b60568615029f3ddc031894b0036133400480a500520b0438a8711039a053c85690b3027e21ca0a7c4cd00360024052802905821c54388813f029e019498581052942238c47088e5108e23740ea81d72169075688b84cd00120294014801b00061c4416082890e2a04fc0a780652dde12cc0ff80df087a05f43e1860f05ba549c07497df274a33ec0c68f5903aa538a0ffc01b0052133400480a505820a240508049272e00c450a81d327f1075e00d90bb00825da4b7380a31ea213d40b2855d2045053e00884cd0902053a0e6c01b099a0024052802905820a2438a8711002212fc0e69097215a42cc0328041261604fc08297090bca1da447488e512d62d2441988dd080a1b3cb36827f0c3e19b20e6c01b099a002405280290e2a1c440e684cd00120294032930b02220024985801b05820a2402496ef2da24e5c1708031005a445421a81af064a128c8f941d5b09e6032031c01b005245a473d405b899a006c00185ef05f61d345b8402983aa018c0eb81ff0426018c0eb805b097e02dc266801b000600248588ea31ffa5a24a2d80471eae23a4014889b21261d34b064213848a084c031805b099a006c00182351ff9091603181d703fd084e02d81d700c607fc05b801b099a000c0048ea31ffa1d342f38047314e091484941ff8036133400190768323063c79740638322018c109419180c639ec02d8009008e075c25f801b0bce40c4b44945b1e5a00a40c8406383aa075c02d81c9016e133400d80030012018c0ff825104ae097c02398a70bce0bec3a6827b089e28443048d2684f71c3400d420b841600da12bc00900ca) (ReplayFast.packedGroup 6 0x130c6fb41d18996058c08682631441024e17081af0126155c014823503a23dfc0ea85fb087a05f4100818d2412041402184cb268238120e8c093046a155c01481d1221e3e020e8c0430bf607440be843d24120804082818d050e37f20e8c32103a108d62ab8029046a443c12b409381261c5c0ff40938aae00a402081ff1bde3dc47fd85fb021a0a1c4e9818d012605f4a6a41af8aae00a40d782c51eee010c05282450bf60bbc83982a9066240fc936885305fa211c8f2846086630aa4021909b062349b4847898510a50bf626190bc85df0c44177817d095a17ec36982fd20ea1f0cbd696d123ca1c4cbf0967d2036129c10b814d13bd0bf615b8623281a248c83588c92ba50bbe0219799201e0b8c899826903824dba162cfd305de3dc4122d6b3014906be0d7824506620bf4162855d0f8605dc2a4843d2b52068cbf09711227a1d94334834506710cc67bb81770a92027c369805b0bf612b4bf0948d0f661f0427e873d0d4e12aa122c1af1f920914170c71700b509162ab802905c23e647c482451f350b8619082e104690c860b885490bf612b4bf0948d0eba13f438f8cf485c3097c12b824582ca49a20d7cfc905c206bc12282fd8e2e018a122c2c50f8612cc21e817d2e220fac67d984303fa044c7f7918f304107be11e821b03de0942047c23d04a20914282808e835f155c01482fd0da607440d796b3046906be0be843d046a42f47a985fb095a0adc10093ad216a1a2400889f1035e202a170cfc90aae0b8401442fd9f325c8c9348f9a85c3016c38b81d103ab423c85e82750e3e43020e8c14d24d240da001c4af0005057e0568e7b02be074418981c9022a07546fe810f05a30a3c80741d583aa0836a398fda83ab042c3698deb05f60b8c57141d1801a057c0e8871d03aa0bf416881c9022a3834171817f0da6042c6ea81c9031e05145ee841317bd07560e8871d03aa0834168c10f06420a3e01f805104ce4e32106ce13021638340a48dd483ab042c7ed8fe902923c8a0e8c1d503921b4c08a810b03a20bec10641d1821605d426581d10d0e007401c9177031a4d040b141d1839204540ba825f03fe074425a833b0ebe1d94b96420d84c62b8a0eac4cb05c208320e8c10b05a1057e006805b2b6611fcab4934b2b561c74abe817f054a057c0c8c2e30392132c06c96190e3226420afc28b201900360068ee702be40d20a4c41f031e0524147415f83220744ac1960b02be05d436982fb0e9a0cc40ea8dfc8663072408a900d1c1a043c0ad8bde82bf560cb05815f276e050c19781d51bae384c0c7841f02160a3a0afd60b2b060cbc26582e303aa375c709815f1c490cbe7068321a79a3cfa14ac4b5293605d412893cd02c50746b05804b096a026c36988c7032245a414a81d120e642f481f8893211d07460e88311a26640b20e8c1d120ea334c8354191a2d20642147cd7d1b0d064625a88c70da61c920afc2af031e62c2083c5d12d150036773815f032200347e9828f202d00360e48009053a1b4c0068311020e0b8c134811505f6042c5fa4107899612d404d8e0d021e00fcc0c934120e2063c2f6882b09063cfa006c311064200340838e2486430c4408e829d1c1a41d418bc26f16890c467ed8de9020f043cbdf81072645002614e80090cad06460af809b0da6011c02d934b2b560a54152903505de132c80782e3226609a40c8943c85df3f6c8998fca851f0a3c702424b83320e84c6f415f82be3b9c38b84cb282e0b1c0ff8163007e092c0ba9151305645da0afc15f1e020bbc76d811d2a5a539c0e481151b96043c1378bfd2b4e0cc460942ef808e1a1ca96811d06620bbcaf18b8085df042c579415f82be016c18994e70392045417783108627539ca5d42ef823a40d426582ef1c4a043c01f831685df188c18982ef1c2622ec38f8e0a862f57149a043138c462d7c15a8e13021e2bca188d4e7096a4cec17ecdef279a3c8a177c10f04de0c7c56f42e182c6092e128810f007e063c9a0420d84964f34106415f808e50a4343805b02be0b82175d03719a640b2170d0351f924074796902d2ba6042c06685eb11950a167468ea11d3a0a1475242cd831a57ea164c0510592445cb468e9c859320e495f8dc6856717e4c1e42ad88f655f2006c2690556003400083f8801b09a417182ab00190a6e2f69740852f634c8804295b04e56fc23d95c32afa11b2147c0512646043c01f8267271509fe019910483ab4c8c0878d8e820f20f442a40ad805240c201ad5131c3d00a601480ad1cba00d408340bf8bda14fc4869740806b3b5403195b3017e1c643878f8703aa582c1718de31f3e3e249918685006a585a0eac1d51bc64c3c7c041d5a8e63772083ce5d017e041c76a41cd8a7e5d043ae8059a2f20162083c10700c60734abe95692b56050c78b8f911f0e25947cb41cd88fe041e7c394731bc502fe38e8062815b00a40ea81cd00b61c3c99b82a50da605ec13f827b31d602b405f8dcb1de23b7c13386d31dfe0c5c1d740bf820e51cc08382e30da605ec13f933729e2007413d85fb017e51d402992af0f0e0f343ae87190f8d02fe70d8e211bae4c140cd80be851741c479f95210b1e41aa0e6c029039a002a02cc0590b7509fe13d85430e321c3c1368010839b075438e8e45039a371c13d827e850b0b8c34b885884ff196474b41cd84f6))) (q (ReplayFast.packedGroup 6 0x1b4c00f8077032a075cc4a871722d2550c38781a505c60bec6fe820daf7e2cd20d2c0b7039201dc05080ad032a075c38b986b201a1c4c80d879f0bb61c3c00f81a51bf613dc08681690ad2083447b8f4511ba60c2106c4f71b8a50142b441d783ae51cc00f816283af007c03b819502c6014405b81c9014202b40eb825102da4ed412341d782c63714431883f25b2058a0cac01f032a016c0eb94731c0d075e03b801f034a0b8c05b947303920284056855709f60c0c3698dd709ee14ec0a881b71c2605e4a1641b7b1461e8cbfe4195816e072403b80a1015a155c00f84cb012e065402d9895034a11e438c871d20d640dc80d8cc31e7e115c34b879b0bb6531a0cac0b7039201dc05080ad0aae007c36981b700b612c40d2819502f202cc27d82c305f61d346618f3f02a231920cac195016e072405080ad0aae132c04b81d7201a40dc661803d1e7e1a5c086853b0085075e02880b703920284056871f021240da0d2c5f5034a153c0b695a91af504261068109211e1e8c27b82308213188c13781d7205604247ac420d9fd23ffc79187a30bb613dc14741b7803e37f203bc05b036e1c3c73d807705c60c0c00f84cb1bfa1cbc4b441b79cf601dc00f8dfd0076643481a40ed8076643417e4077839202dc73d803500ee007e0e480b701da028402380ad003e0c0c05285f52ae259a4c4a847f036e45a416f41b7839202dc076801f06060294c4a847f008e53c40a1990b2cd217d4ab880a1015a06dc81b8713206a3f24816820d207506de26580970d2e06dc847909b1ea6072e02e8228836f0b8c6698ff104f2422200fc0b7039203b4175801f032b560c807401fab4a011c04d80a5118e065400f81cb057e4d24144848100ca06da175c1c9016e03b4023924d00b617d4ab894f12cd2642cc4a814308fe0bac7ed8cc320d641cc79f900d2ba6011419480cd13d10bae0e480b701da625423f80472cd217d4ab880a1015a1c5c16fd037206a025c796902d0a7601749a742d187ae0bda03cc4b300f10b3622b8398858b0124235402f868a00ba001c00311450aa600188a084db130422f41dd8d2e3a220eac1c914910446364955480ef01dc65f8dfc80ef016c03b8e0d09961b4c3a6824480ef483c81884cb03ba37f412283b9029a0b74c7e859900ed03b673d803501da0c0c17180a50bea0754024826d02210a1e8569133212d09b618180a50bea576423d826109c64504257903682230c0c05285f505c60124369822f04da1c4c23582fb16ea2dc429685210a4e2b8c5b78b6d022247aa136d0bd22664272076c26d050e155c02d85f50e3a1c6480d85db01d90a1e02d871d08fe4974837426d806a39ec136805b0bea155c02486d309f60aa466182c500ca0a1a162d0730bea1b4c83586472ba6232c4239319054a0a8c6d485db20361c4c39742a980b61c5c907903522420bac02082dd2b2e037c80e426d9cf600d402d82a9201e483c81886a90da6150c38f801104da05f481d827520390aa6b59912120dd0a1e23d98272b7e5764b7795e92bee144488484af2c4a1c8a131c7830f8908d62ed8a7481e31a5c15c92b480df13dc08680438f4605a42b388f311ee22a4430801301c100d67bb802980b600a4131803500de0b1473d80430e32294415493af109a24a4639870f050d010e7fa804309861c3c857406fa01e39ec07882351b3e01ba11aca5101e342b46cf8ff4806b098c02d802901e20b1411a8e7b05c6132c01a82cd00860aa44b4870f01550b366f794cf264500d601a8ff4846b0b8c2fa81d588fe138c6778b6a81e3098c02d82c501e239ec0ea82a905c6132c6cf89691c4507560ea8dee81e339ec2fa80f100823f4c89982351fe212bca70420d84d2574c323820c858b098c8074015a0de32fc706400784d2132c04b82ab0c4636940038014851f14ec6e294050ac1075601d81d484c7016c01482631cf50a1e99790b684c71c741438717206213ec38f82630996025c7ff8ff71ff6176c3cd82750a721a5c0b384f7092e3fa416f89d902de3c8a143c71f050e17d438b84fb051e098e1628263206d0b1681b98cf21810a3e7e98fff206e176c3b4879b09ee36b4b268daa850f1c5c7fa90af0d2e637415b894f02860534202843d305d02e634b80b884c71a5c15b83c8848b0434510420d8ed219c20ebc769123a4baa0e8d67309ee04342e2861a81cb115c05cc79b287100fe34b803f0996025c311826f0d6a0054455406d8d2e13dc2658dc50a762174430886700da4c5c98a88f708b611641fe85730acd02ae70684c31c49024e01d934080530744014810d05a20832014c5570052016c0e880ab012601046fd80b90e1e381a05cd57b109a211449b9117099647f405c8d870fa20b3407240ab8126074405581d71eed08d67ed84c31ff5074604981af8e3a016a049c1af012607447e98e05021a0a3c80b41d5af7e21420e8c1af01260a742ab8029008207440ea823500a2043434092d9050e20ec4238fc504de54d480696750bf65b448f28cb0846b155c01481af012607440ea82351bbe0a7436985fb048a05f48f2814d1c1a0b8c13482fb189d09169ce97992a6a213444d8dfb05c6617a11acdeb1bba0b8c2fd82352da247946fa814d1b6e374a11acded090a10843898df883ab07543408fc5221e40620eac04103aa443c70341d59bd6) (q (ReplayFast.packedGroup 6 0x155c516403f800e018a01ad369205500c60a5818f1b665cd2014c0291d32016a014c007003e155c0188029022a13ecaa28de28053001c01494172ca23ddc7e490370bba092480e40298e2e02dc01a810b1ce6155cc628ea100521c7c7524031803e058c00384cb0016018c0ff941709ee05742ee82570d2e092412f89c304a2063c4ca931510b900a60ae86970f36509c47d88f712522184bf886af042a038a00fc0b702be40c2007d1332069001e3698007016e007c2ab84fb001d001e1708006803f1b4c05b8007039202b400f805b0e2e1d3426582451bf9007e00381c9016e02b4050802900621c3c00f80550e2e1b4c01f804900ca0b2c151806f05c60bec5b9902d0c8e40d2037d06f20d617ecc8391e51e7d019636980b7003e001c0e480ad014200a402a80310e2e0bec01f806505c61c140378079008201da03cd097038205c45804077a2660c42037c2e30142074c6ce8f4d22663d4a032c03f095e02dc837906b201a17ec2828165051605c4a4682fb0e9a59ac633403180aa072405b80ad014200a4003801f0da6053c05282c105121c4438a813f0436173c03780652dde00c43e1843d02fa52ac0744031814a0a2416087150966012412f939702ca00c422e81ee80df023c240842b00f101560e480b7015a02840148007003e1b4c11e803f21321c5c83891330e1e42d201fc049226a037a003d037016e072402a80a1015a155c02d86d309f6001c38e800f85f61d34ae84007816e072402a80a1015a155c02d84fb001e007c369803f00de1df414e82fb0e9a001c1068fdb198641cc1378cb2800f38847118e0d1bde14e4003406f816e072405080ad003e025c3698077012614e42e2806f124263ac152814305f61d34055908f23424032055c5390aae13ec34b87a30aca23ec4798929280e628c6618a4480df01bc9af8fe8812742d48119071055e468203bc6971c42384c70685390b8a13dc277403f80aa003c02d9583023a00fc022c17905865b3201fd583016e072405080ad003e025c02280770a72024c0b696cd054a1c7c0378fc7211e40ac3cd803e80df00f434b84cb012e01ba049c097003e02dc0e480a1015a560c02280510e3e042203bc55709f63fdc81182a709ee04341948c392bc63512022c6971c42384c6f787a30089015681b805500ee003c2658dfd201e0b8c158896880ab01dc02a800f00b6007c6e380510e320a1203bc1af00ab1a5c007801f00aa01dc0498dfd01da403a049c4cb012e3a746e38e8d1d3e14e49918377321901de02a81c9016e00a402d801f00ee024c15e871f027e31cc85a90bb0bb62292049c07700aa007c04985390b8a05ac80e40938d2e46b4811407780aa1a5c0e480b70052016c00f84cb012e1b4c74e8e9f0a72171403b82bd0e3e3a9409f879b0fa61da4401896711aa2b348e68ad280ef007c74e85c50a72155c34b805b0996025c3cb871f1d4a1f2c3e987691006259c46a8ab109c22a4202ac1c9016e003c36980ad00aa024c055872302fa016c256800f08821eeca8d86910a8a01dc27e82a507dd02ae00781c9016e02b402a918900ed024e70f80ed20dd01de1dc80410155015603b80b7039202b4014800f00b6015415e871f027e024c85690b30b9e2292049c43d003e132c36985fb095a05f49048201020a06340498e23016a38a202ac05500ed02d63e985cf0ed2067a02ac05b016e0724056800f0e3e01540d18321216609d4845405587524444709400f80b6007c0e480b7001e028425880ad30c2015407295b30169039602a800f00b612c4c3080b703920284056801f0da6067405ad0b71eaa62ec84e405580b6003cab48143008e642c2589861016e072405080ad249a007c26580970d2e015438c95b30e3a039c29c85c501ca02d484484f7036d02d629c86970996025c22b9677292a23cc05a40e7812e42647a881cb2045015605b81c9001e0284056805b008e642c00f86d3033a1a5c9a582a52ad2050c81985390b8a48ec114400f803e039c0078ea118e642da007c00f01ce072405b802900b6007c04b869700aa1c6489a80f1032a171411780e58d2e155c8358cc301ca406a0cad07121760ac41e440f18d2e155c74e8e97318a3a944a380e480ab072405b80290092016c00f86d300aa037e23d8065304e56fcaec829701150156073800f016e007c02a90330a7208bc0ca40559d2e3a7c02a8e8c801f016c38e903700b6039c0d28697039202dc01491210aae007c265809701e2037c16e84fb09ee059c0eb800f2666066c479816f13b2501a0ebd09919a642d2078c05b01ce06940e480b70052448400f80f10a72075c114d0892cba423a0ebc2b9190903c68119099216a574c8fc80f0834b1a5c0e480b70052448400f80971d3a3a5cc60826c81cf40dc0e480b7015a039c117900e83473d1c13a8f58832b41ccb2e906a81cf40dc0e480b70052016c89080ad09961b4c34b807701ce037c16e871d001e066c0d185490329068e04f82bd0e3a037c67781a3060222d4acf87630c2618e20cdcf4d19a63d4a073c0b70392016c014912101ce422438e908f03365972073c0e7039202dc056807707523cb20cdc0770a823cb4073c0e700b5065684b8cd32159039e190903080ef007c81940458b8a14e427b8169008a0ca4a1c801301cd003e0cd89932732003c998401f816e) (ReplayFast.packedGroup 6 0x26d484b409389f6042cc2d80932156177427b8e49017605cc7a8409382160004049909680f302dc11e8097029d01560048031a066000402a8e9a801340dc018805b00f2045406f80091e5a4f346fe40e3895a14fcc4e829a8013026c00783030e06002206fc10b20661744031407980b600c408a810b001e01e42f687030e0e2bc42f48e8b20be382c0ac82b1060901e601880b7022a042c03c81bf01b22b7203cc031001e0c0c08a810b0e5e2b8416b817715b6056403c4031806240da05ec5ed0a8649d4afd4093816e06642828b27038a2bba018c10b001e0c0c05b805b095a00c404d9569269655bcad5814302fe024c41587070dca586c4c895fb24262ba2049c0b701b202f4a1980930bd2032e38390ba817b42640838f4c8063016c085800f016e02f4018902d1d9e211497e8e7a806312b4adf847b006220ac41486e91376484cafd40bd80b6042c05b80bd134a3a5c02a9098817b11ecc1395bf095a02f40df80d913e62fbc87d86e30a8a557205ed5bf095a027c2a486e32ab902ee1819023083e09fc5ca40b5883e23d2021c11515d900c637195be801f02d4007800720ed003e05a800f0e06091a007c043016a00c405d80bd03860cbc004c4b5105605d406580090bda003a004c57d0011032e0ba81150a8612d4b0580090bda14fc14d8ced0f761d743b691791b0616e43208486817b02d405d810b1c1a0c9c83840bb808600c405a80bb0e0655a49a5817f20e602f42f687072036586c50882d30bd21da41628d6a817b02d40218031017655a40bf900d2ade56ac14540bb848e02d605280ad800e40e2055c0071d450296385805a80db14140364031806239ea03cc2c91b8d010e021906f0086091c021800720ee1c0c83990750e0e019480d4043a06240dc021803100f2016a04bc1990c06177427d810b09ee30dc0e28ca681274f54a1a406589ee0574085806480f3177400380792b0659443858ffd0492424a03cc0070e163a8a021c04320610196c189329284d00d63d1879b006900c681b805b014201e403280310e16024c6bb84ad0386051c21f80a720d62114adf921d20e21b8c415409380b601e4018870b031e1894837403180b601e4018870b1e7d01960188f2d00ca37f2047c7070c0901e6018805b000e02dc7ab8147031e01947138079008201543129119217242c4156834080f3122c4aa4065828e00ec956403180b6028404f8079006240c42a4870b0e5e042c0ac805520e212b43838825203657ec2f4818d00ed00c60209481109621ec42488610aae13ec0b085dd0142042c03294f709ee0adc29b8b0b00622d6203cc08f00b6001c0ac8f4300aa211442590b9227201e4858957d08f63b3c84f40798aae177427b942709f601e45d9408fa6ee37f203cc5f3218d01de8d480a680db119c46788f10a6501960b085dd02163d0c27b855f109621ec89c81e703c20b9ca13856906a63d840cb919480630a6406585570bba062c0f083cb2d6d00a61098007800e00a200fc04712fa55a2007c277017d00368ac8d990d4d001e05b800f01420034003855722d2057a003c00700ca016c007800d011e042c171801f0da602dc036956f0e1e01e4143400d801e028402d80b7006201dc2ab800d02be582c049934b2b5611fc152957d0321024e032805b001e00c403b8557014202dc0af960b02160034258809b1c26056c0a4824b1bae38840ba8719017d01de01882e3001e016c032801f000e1b4c05b810b00da55bc9a582a500f20a1c84b87191b42109c859406d82161b4c03c8e1e807f387c0008e208063003c02d8065003e001c36980b71c1a41d4ab7956920d6050c018800d2b5611fc79f957d019a1d3449690708063007c02d800f000e0194706956f20d6115cab4814326960a9434b84cb0da6025c05b906f09f6330c2ee9467006241c479f8173201a0b9c47d892905f61d34bfd80771a55003e02d801f000e1b4c05b809301560b8c052810b007e02b42f682fb0e1e0ab4007871300d9003e02d809301561c3c00740ad9cf602ac0ac824b206502960529030815702dc052805b0126019400f86d31c1a41bc05590710e9a1c3c83995c1055a41aa055c0b71cf6007c0ac84cb0da60664c568875222e1d3405e40a5803e001c36980b7014a0b8c0858078814b007c26586d3016e3a34a668041108a212488b886105321d3405d4093811e39ec1179036811f007c80740798aae13dc27d8b6d00de2bb2000c4f702ba042c9eb800102164f6203bc5f3203501beba482ff06964842036d09b2142109c2f487691a4e458c6964065816e007c02884cb0da64b6429a8838807f045417d8ae2803f00fc00f8dfc80ab05647a18199137a212a021c11509f6551200fc01f26ee00a201fc03f00b61c7400f802900b6448481a902d2816574a01fc05b0e3a40d4170801f206e443c7e4401f80b61c5c00f4029800e3dda00fc02900e2001c73d803f2b06045400f810d00aa02dc0af90ae803f001c0148071022a010c08780551cf600fcac1801e8087001c0148e7b007e02dc056806500da0b0cb66817300863c5a036c0071f1101962ab84fb00e204541c787a3021a13dc61e871f0f9500fe014803f021e01c4003811500aa00a401f8e7b00e202dc0a7829502bd010e086803d09ee1a5c26580970a760544021806c80c72bac2708af080ab))))) (q (q (q (ReplayFast.packedGroup 6 0x200dc01b0022016c00081792ad20c0c0208703023a0a747e480432069006e000801100b6010400d903100a31c2cbce401b8962000438381792ad202cc161901b0e063f1480b801b1bf50106008805b00021df402592270e0e1f2c27d8041203a1e8c27b8bb880830044000804b244e40c2019d7710e8212aa016c7372fcd00763cd8054802b00ecc3f92ff1e7d004673d8011014a1cbc1dc8dfc802340dc000805b002a1c0c38385f5002240c481d85db0f36016481a40119cf60294000805b002a1c1cb598051013e1cbc008849911950046000805b014a5acc00a870700a20044376902d00ba1314397802d0dd217d4b5e87032a7e140c97081a9003a28aca088521145259f451a401d85aa0b5c16284f30065005602d8703206e029400a8e7b00b6010400e8c7320e20ac427b8469019500768379097003a42aa020c707206a40cc25680010bf601bc3b4902d260a233c478852f09ea523498288cb108e0104c838a6880df406c850801d85ca4c1200ace7b00b601bc00a9157009e52d400e89c52061005681a90370e1601cc00a801d9c4231cc70f4015803a0052039c47b023e1c1cb108769308d01be81b805b00021c0c38596b31cf61cbc0378dfd003a40d2037c3b91c1901663b48055979a59345e54053895a20aa028c4ad0a8620940084033ae8a0fec1a74029ab76366a00ec03b25fe09c4310400fae2a3c5a000c0011eed00360868de68013209405e85b919ea139c9f84007928a12aa000c0ad026e003c00e841f001a00040048303000e042c27d805100b22af45ca401d8002002400e400d801e00040048055001a00a4003803312a23d5a019c0071c1100a60038e19279a3d2a006c05500520034258809b00020024007854902ea00cc14d80bf0216045400e841f00a6056c5f140538bda203c07185b88067015400680010052003c18180b702160454037841f02b605d45f1844f00664a8c2fc85df00a62fa45f396550a422faa037c00700aa002408580011c320c9c8114055816e003c181802900020034ad58055001255f423f872300de007420f80071eae063c591921302162ba2037d69b102e57ea02ac00f0012000400695ab003a107c1818007016e06fc03c8b23157a0e6a00ec0072125003600380092186001c0008009001e3a8c07b80b702b2424c053884d11360c0c03d4001800e002400e810b00b200740008009016e484c00384fb00a218a45924001803a00a4004800f013e000402a84b102e61adc0069569021604540038051060602dc17d8be5181e05742324055800e002400e810b00aa016627d805115d90156003800f0012007400080b7060601bc02c821d00aa153c27d8051022a2e545b6830706122d6459f83cb0102021c03e928f2e5e3d0202cc5a73066033c40f405589f601445854001803a002400390550002416a028c4f721610076014805102fe12b4004801d0a8617b414d853f0f761f0402c401d803a00a4028817f2ad204540038009021602dc0df807915b900760148009012600a4039805102fe003c18180b700aa4804a37972722ee0efc00e952a80ab003c0048051005205fcab4810b00e6045418180b705f6001c5d48c0d084e431a028c009000e430c0038009011e015408580510832003c04b92fd109621ec0ef818f0169023e0288029095a00240078303000e15240bb807324020864c1980930216023a049c07302ee152425685ed0399023e90081770a92155c1c780b72ee651bc09e917706fe0efc1e183bd08a20da409a8253180e2fb46048c0b0e86065c64c40518012001c8618051011e003c2ab8029001202ac04940b5800e3ce2055c10b000e02ac1588f43008221244308f57031e25249e5849509ea480a049c00700120154085800f0836109c05b81bf00f20e3c18180b715ba2bec0378b1d060e2c6c1ee83cb07c62c7c5908a3f165d023e02880290012003c1818007016e042c049808e812f001c02a810b1cb2063c0ef887710ea21ac88b848f0951024e2f68543095a262c574957d09560454909847f08f63a3c6b796c927e1023e02a807903be21dc43a884725fa396490e8ec280f3063c0cc8f6680ab05640a28e5880a300a4004800f000e02dc0858051084e01cc766815900a901ce25682b280ab05dc1818adb2e6601bc08b8b0106de2a62028c009001e042c0288159060602dc574806f093e2da2028c177160d00a60048028806b00d421c40438c46619a01fc4e1161d00c604784e2801300fc08584f700b600c400484fb00aa010a01fc03f0012414a018c05b007e00c4004800f20a617740858e4909ee057400384fb1d423d54a66884b10f65edcbba8051218900fe02d8009021613ec01f8055022a24c48184055801213ec085800f060655a49a587072c3601542ee84f71c922e54213899102e63d6202ad0b3084e17a494640518a9e17cc3ed8c8d0b7a36bc09487d51aa900fe00780090062016c5c690310bba042c181872f1cf64cb4a7b8077207606342f987db2ed900c6004803120a6000482c40318012003c02a8115021602dc27d803100f200fc2588051037e03645f884f721560e947a740518216014485585dd02ba13dc05a8be502e6408a028c03d00a2042c000968d10da21540ad8997211601cc98082671fe90156004800f00aa042c27d80792ad255bc0498aed09ee) (ReplayFast.packedGroup 6 0x1cd427e41b7831a01620d7c1a1086106b63999836835317b438c818e834b58b427141a39b7a59346dd419f893a0e32052c0990149067638f85ed0e16063a0cdc6a1033302742554197855262920cac1c70366103493141918f861c4c04e84af004617ec0be82170e1e5eb4b3e89de812f025c2b64061a9e601840a44023804600020c7c4ad0a8602d405680a70a2e02f41a587e482eb33d4120402380b6008c0c7805b2ad606e492096250e3e5b8c0d698f102ea0be20c7c191031e51a20c8c71f00b5063e2fb81ad0b7e1f740ba95ef2dc505d602d8707004501d601d9225109a212444d8997061e49ec03a41718a522fca0b6c7530f890036038810f001905ae36395ce82cb012cac1809d06a1058e25294db034200949318141081a3502072c19301c9049e2e78126810302740888080827b1f4c09e41278fa6049a0afc34d00ce1d6a0aed62f0f1a5e220adc5cf1265053e0dd970c827b131c2828647275223444678937120a167c2d28495031a5184370412f8fca06ec0974127979e13845d740cf812a4dc2008c0112f3903060be84ad0bf61c8c6b78691287611042a395f72b2a05f44ae820522a6589ca8d409b80e20452043d423018219243ad812704aa00da03cc415094101ce00084b70d52026c04387330e721a8409e835502b6097c81191690f0612ac3c5814f0da20b1c03981370e1e40ac067829d1282409481487d319c2057403c91651f6252c43308ce70cca338a0aeccc119d21db4673414f810e056c0a7825e82b71a8425b82cf0f621b4402d814fa2d21c3cb6d413d810e1ce4399873b01362222043c087027a1b5412f40c9ac920e3420780c8827b1c5c00080870daa5a1409e804700be04dc926820902a504f604380010daa1c4c8159169027a053c914923f266e49742fd817b003204dc387954329321b2c8a7875b1282162403c834530f62e420a7c70f026e00048b480870daa250414e8713089e04f4811902b2d0a12dc04d8135029e12ac0a9801929e215d42b788c10bae3dd20a9c655229d053e4a0829d2056113c0a784e11eea284465d414f894a1aec5c8967d0b0904f600086d522d212dc04d888f13ce57942f685432afa1c4c38786bb2a86161405a902b089e25048fb92430b6e2e42043c087203904d6a4c87eb025f105493140878002016c043869d30d6562cb5181730032453c09786490e2e508a097c0870002016cb5180190186453cc42984930d60b3c8b4869f0d3a04bc38794bf09f6045423b85ad0b6e1c5ca7992730e261aec1a291d10eea04d4280901a826b04d409e8b911f0904f66f997bf046a379a09ac1351be604942ee863a826b2cfcb3d8b48825f016c00096a30032453c043958b02e6592438b80012d4600648a7869f0d3a440c0619885309261ac1679169094a12dc04d875b24e60d1435c87130e1e1aec4888c9707ce3adc8188135025e03a48608e0b2f7e16c2097d01b20e6178c66484e114e9021e02d84b7013612ac097868d0aa204f438b8087204105260358606810f408c276873d0e6e00048b48713026e1c3c8dc902b019e1f8c14e89410c7a1724812814909c2021c12e876d199105265408fb1118104f6000986b2d460064324834d0e2e04dc3ad412f896e026c2558137025e408438784b7013612ac09b813d019f00049159569282e017c92380cf088a04ac32a413d896e026c2558137025e45a438b829d128204f4389902b0292113c7c48a110bc632f20a4c0012c62008c2aa413d800212dc04d84ab026e04bc38b813d2c6217d42aa413d896e026c00084ab0e2640ac733916912820a7430285a90186498cc78801905f253c488683430c1a1dd4546412f800212dcc24958b2d4605cc00c8555018616a42d984e30e2e1c3c0978486826b00047ca8f991f223e746f181530c325bea097c607000104b638797be80db130403641298e6e5d5a091c5130a321cdc1a38772823f59f4b2693f0821312b42c383db0101041e04e882a81f7172ca0e81930805004e0098491024500060008ee681ef03ec278851681e32d241858b6081db2e545cd851d172d039e0738bb70a4a2bb2073c51f0a3a2bd2072d8e52839037e27b850e81b31f4c26385d727210166a41884b10f60162069c4e11b15033e917805f2ad2011c0f48749011101de0858076819711e4bd340b5816a12aa002c79d000902ee15a97a8816f098c3c19836816b1ddc05585b880371aa418181c90aae1f2c2278a11258e006a056c73b0a9a02ac38d85b8815715343c484aa814f1cf4353868c814b14eca099252813f1a5c97440978f0660e2015c02b01a64dfc46640938a725ad2047c09f154d021e2378470810312b42c2407d8d2e349203dd499105d01e68b2977a80e7638412f406f8ee6315202ec541059901662ee911e80ab0f2cb17818280a3099c1f9404180d655aca588c3531b21154c76401ba54e40aa008c17b31d500060568137206e016c381804100020c0c00880510035010e22a84ed0a2a43ec1a3834b0259000602d87030036155c02d870700020104385811d0f9613ec661812f1fb641cc3118db08023016c008934b0082000438582d280030044000805b0036010425881792ad202cc16180430e0601462ab84fb053a37f4bdf84f7167d010e008805b096200040bc80b30586403a00dd0310036010402d801100a2)) (q (ReplayFast.packedGroup 6 0x2146fe810f0392173c032971921a5019600085cf064602142828115188100d6000871d005e023c32f816f02ae057438b80851bfa00d4302819b021e17a40d1806521e2433c3cd95791d82471408a87cb1891019600085e9010a37f4087802f0cbe1da409881b70c8e019487941b78ed217a400e90d08347439486490e70ed2191c098c86f188900d60ae8157209e00040d09263062a536c01284430e3a05740b7815701ee1fa438b81a309c2137c0cf81b703fa5ffc09887cb204600d46b18d090726354a0dbc00101ee0684a6d802509be067c2a984e124c60c5418c871d005e023c32f815702ba454c1b281f702720eecb8891d3199242d20d1c001034206bc10187cb22a608d20cdc6051f5a3e8c7db8fb91f6a1e6c2ed87690c8e068a047c00102ae1c740ae81b10e2e00bc042808e82df00040ab871d02ba06c438b802f010a05bc047d5732962023c28a819a811f000439b873b0e7a196c353987109ba023a0cdc0010c0a01ac23b95592e2e624c39e8d99022a33aa0b7c00102ba41740ab871d0e2e00bc042865f064606ec0b7819b039218140dc84b12561066e000832303363aacb188fa88337000482e819b2c6206847658ec924c60b74652419ba0ba14143028fb31f7a17146da416f8002055c0ae905d03760c8c38e80f70fd21c5c0428dfd012a06dc0b7819b1f663ef41af8fc0833700040ab815d20ba06ec0428dfd01ee1fa419181b702de1c7438b81a124c60b740cd8ca503a243b20b7c001013a02146fe803b0e3a00bc32f815703621c5c07b90cd21b23ea486a834f2b2e536c221902b004a006401381af02de5ffc487816709c2454c64341b7a0ba0724c6a8605219a16540b081b6837700040428dfd21de074486d415780021c740ae81b10e2e00bc0428dfd2de212b4189862b2bae06ec82e81bd02ae3b347e198d521b506f6000806b2c4611da0abc00102ba417418996f10e3a0c8c0ab81b99d563b2473685050c8e4e9c270828282af00040ae832320ba12b431586952de21c740428dfd012a06e47de8fa90a0a191c0ab82cd274e164cc2841b98002057482e96f1010a37f408785d10371034e3e9850501a66072036c1151865015e02b806c837703dc0ae87e9000206ec2e796f1010a37f40938f9d021e06e20ddc0012de2057400080851bfa3e5c08785e90373045403141b38fa66074625810f1f4d06c600080670362030a0cfc09d028212746a0419b8002057482e80851bfa43ac0e890d4822f5c6c0004107800212bc2a9819a81ef000417681b324c503ae01d913a81c712b42f6809d00021c7c07581b9029e00bc0ae80230a86041c0ce811f016a06b4a58834f01c645e418d831903024fc41f0837481d7027400081b9029e00bc25895830e3e007c08f810729ce067407581ad29620d3c19d831b06e903b600084b108f2627a073c0010962039a075c00106320c7cada914e81cf53c49e980b2814f008c0da8182803f027400080a700be00fc011956f008e06e40da9569030a1df40428209018a03dc383801f26960f741f182d1000209cc65584fb00be03b404480eb23e2039c5d8852b178103b627d811706e60dbc076819f17862d045e08bbf0f522df20cfc4fb02d713840b595bb0a362eda0b5c51d0a422eca075c00100be022457791f101cd029e000803f036a008c6fe8115014e030c931801929e244340c283150efa0434075816b2eaa0a74381927282d713ecaa28adf02d6099c837416b9e4200f406f8fce81d7000401181b5007e37f405392630186006488694f1030a0c54086877d009e3c5c0118f6f007a3dec7b98dc504ce4a4a053cdfd021a06ec07581df004606d47698001007e12c4075857d09c607bc05994f10032453c18a816b09f6008c08a81b92b16067c61b8bf71872083423c87030d16029c0de41ff8a362fe2075c0eb0377008c08a84e115d503ae000809d09f600fc0da8023030a0e3c039877d03760454258859109c6573c0cf8c37187207bc5fb81ff041a11e438187190d1602b461d87e5187e1fd4075420d9ada17746f941ff871e01cc3be80230e3e0b0c38e8c011ada08442ee85e9200907be000868f2a865c6cb7e40eb8cd6598c4a1920d27de306c1c483c1187a03ac610419f800206ec0118115033e1914578419f813a00fc25884e30efa06d4011868b12ba20c40f7871f058659340cf83e683df04546fe8cc32a865efc56f41df80464f3a01fc023036a060c59888ad007e008c7bb403f836a000405080231e3a060c08581df245e2b6c2bd837309f62c245898b0b0a4e00fa0efc0231e3a02840c185a2836b06d40ae81de83cf13dc7ca41dfb14a00020ebc1b90a2d06d600081b50a9e075c373819883af00040ae81b500b60bcc26f87572f1106d600081b524c507361e7937482bb016c38f8001039a06d493182f10e2e075c26f815c83af000404e81b50a9e00940a0806700d6066424e80a70a2e1bca0e6d6f30001072e04e85430bda12b43dd95ff0a1a02d20bac001013a06e4abe85ed095a150c23c8719016a05d428b40a7813a1cec05340bd813a000425681070bda02b40c786a7014e06fc05e93f10fba202a0e3c2c3030a53c204ec09d0001051623d8dfc81cb051407240098bda150c2568707001107169f3935281bf177406f41c3823a1ae44d084aa83831d4c3b941bf8e7a) (q (ReplayFast.packedGroup 6 0x3e5c0208f9c807f000400280851bfa00ec0a380a3259a00fa047c001013a12b40428543029e1c74abe85ed023e244424381570a0101b604e8001095a40dc042806d011e150c0a7871d2afa17b408f8911090e055c280903a811f000400280851bfa00ec82e98091f2d01b6020806d0ba21c2c7ce406d800215040428dfd000a00ec9a8806d028e043c8d3406d80023e44ae68f9c808300042a08005012a02146fe869700ba01047c8815b1f3d010600080851bfa001401d8040808b02742f685430169004e88980132dfd01060a381c4807f000400280851bfa00ec00e8f4d2132427c34b81c4806742d485e90c1316642b2002c05b0e16016c01f8005006601141a3806d00021c5c258802f003a1c74020807d0332575cc38406d8002016c01f84b1010a01b468e84e280db00cc01f805b01ce07b40674045800200cc04c806c80670004002805b007e011400e8085022a02ec27d8019018619240ae80ff00661c7c3024033b01622f2002c00100b600fc0228717000a00740428dfd0e3e539c9f19027021a41640198f6d1f7e048487a40338002001401f805b27c61c5c02294e720b2021408a8dfd021a1c7c258801d20c602740008033204e085cab087d31896307404b8f81189a108c1ce8c27182e23b4226404580021c5c0428023003e1c74071403f800a0b8474340058002016c00286a90e3a00fc25893e301ce033c0f681a700fa138a01fc05b0e3e3a94002803f008a1e6c3ce8e9302fa3a6a022c001011e00140a5970b008a016c38581dd05ba05bc0c980a4807f0004047800502965c2c022805b0e16077416e803f01de05bc0c9cea3013e2a84497880d2ff105be3598ea31246236c04f40ef800200140a5970b00b6026402283150636008c354870b0e3e1fa400e83851d260eac1b38365040a17ec05287cb19f1029635488a6807f0004002814b186a069cb85806b008a0c5418d802f0f2a1e7473c8001003a0214b8883eb065a5924026803e811f00140118e9c808b000402d80050e3a1c7c3858023010a37f48a794b100320294022831f221a023a052c001000a026401780ee808b000402d914f00ce498ca58800500460264385871f0e3a007419280a527c6011407381fb083a40ec00086a9010a37f403f9033179a172407b40a5800202146fe805b000a1c7ca5880a4829700040428dfd00b6001438f80a58e16008c38e808e805300a43fb8d6281330cac000407d80021c2c011801d010a5c6c243914f008206540de819880db00bc9b3403f813a1cec39c80d50415001604e80010326016c38e870b02de052c01f84ad0e3e026410b8005003a02146fe80a500da396473597a51d5101b66fe87d300fa398c2e78769021e2424270806c832705bc0a5805b0e161c7438f8005003a396c7668e6d1d92240c755416f80b61c7c0028ea5013a000402d803f095a00bc38e870b013200740358649186a0574c4296d521f2575c0cc955909c2602ca588f9302ae052c38f82170b9e29d42b888bc8297001404c8e9c814b3b0476381271d910266000805b000a1c7c01f85ed0e3a047c0428dfd1cc23a7c752810f0bd21da408a8c46807f001402d803f0002016c385871d0e3e001400e80851bfa05bc0ee8e9d0326052c0528e5b1d9a02642a09370814b00042608457000a00740428dfd00fa396473580a51d79064e000870b005e00740358c3529626214324815d2daa556487c84dd032905be7608e691d8e3b2472b8eb90ab21a5c26381931b6662ca0a5ce511cc63a9c754819302961a5c263931511e662cc755400580b600140b7419b813a00043c185750f8e06b40cc419580025c5c30b98d9033105beac18fc8817700740e3910c800b000404e805b2b0612c4017801d010a37f438e80cf000a007c0ae81c3053e0c5c81a40058002039c0a1871d0e3e00740428dfd29ce0654002905f1efe409415a816e800b00040428dfd04de188ca73871f01763e140028f748177000400e871f0e3a1c2ca7381950d5202146fe80bb205640a406c902301c7045407140bb84de188c10788810175065678b8f3b1e6a3cac31188ba82df083c19488651172600a0aec34727d1056e000869700d61f4c0ad4141813a1fac3c48698827705040e6813a82af000418d94b0827f063409ccc35000104c656d8af103b62ba200ec01d00b503ae00080851bfa42cc0759096811f3a7c74e808f1d4903de84b90ad01d742ac03e90b0819f0004061926300320c5488640b9800202146fe8065205a40cc03e9038811f3a5c03e8ea280cb00040428dfd20ba14e475290a1019e431a02bc5c50a7203aa01acc2b185e1474614401d8e3e1c2c00081b1005e03dc1a7815d011e0c8c0b781570e3a1fa438b80851bfa00d42e7801d00ae58c40d0844324c60c5403284e109be02e4bff87cb032a03a4418967d027e19347378cff1a02147c5ff40b9800203dc0428dfd0e2e05743f4871d02ae05bc0478323006a007402b81a129b600942e7844300ca137c0cf855309c2498c18a8319004e0064b18915306ca07dc11c813907765c44a9989591a0d019600081a1035e080c3e5915314e9015e2e786051f061f4c06980571f4a1da44844057820a173c3e98db901a606cc55a8ab90a3e02e47d0401d8002173c0428dfd0392043c30280650ed2015c48487d32196007486b40658002) (ReplayFast.packedGroup 6 0x5d24270809082eb07048b993f0801355f400488850e1e05d2127c01f00b509361a2834301d5063e024818f03160232125c05f012d08b6a76805c843f05140074119804617ec09b821f045901c60388118809b01c402640a580e20292051c0710145022e0458dfc811b02346fe4089811237f2048c0911bf9044e0898dfc84170a346fe41a1850237f20c7c2911bf9062e23f8dfc808f011c6fe4049809237f202fc05f1bf901f6270807c827b17b40c7400983420022085c5cf0279015602a818a8087008c02140df8216037a05fc4ad017d02ae055820a808b12b40224249846a4a2a123c76b0169091694b80b4848358f405a423d846a44aa065c157019508e6256829a8117017c045408d80be0232044c05f011108d613880b4846301ac23b422f86d203820d6c1ad2c0613f2097c06b025d064e3738192843f087c09c422d826e02040a480592245064e0af813900d61bac097c1a708ee137422a8192815702ac09740d38fda034a114d52f2c96027a069c03301a5087e22a814882af11e40ab41cf8006086a0d7c1c9043e073c5cc81af15e1087e5918add035f07141b580e080532ebcbea8028826b04d43c4855301dd0276bdf9840810f150c1744009813a0022000c1af000100160028001013a021a09ec13d0001054e0028153000104d609a8000829300140a48000843b027424e412f825e00020c8c1910001032e00280cb0001086e002875b0001018604e8001000a0182060c00501810326064800082c7058c0004011800a00420b2c1650001086604e835481030204000418f813a063a0d4c09d0351065e0028197000102b604e80ac8157027405540b7813a02da10bc3230001085604e826280ab01540004043800a010a00ac0050029001e04e800680a7027402940bf813a02fa109c09d1055084633c8000841f0014bbd420d813a0014126420b813a085a104c0052f360002102d3e1000107fe324800083ef001450841f1800a1cba0f7c0050d090786002916483bf001490041dd813a1afa0ebc0051add073604e8910838f0014b7541c591da000207ec09d01f9070e04e8258837b027445741bba9b60002001c0030001044604e81108373087c00041b7b1e200020d9d6f1000106ae0028cc281eb03d400041a7b0e200020d1d8850001068604e888e833f5ffc000419d800a53cc000419ba6ce00020ccd6850001064e04e955c82df4c9c000416bac6200020afd4b10001055ead08000829f0014b0d414baa1a00020a3c09d0f05048617a8000818b031400040c7818e000208fd2b90001045679e800081ff00148ff40f7800a1c8a034c0690001019e033800081df027425540eb800a0be2073c0050891038e002844e81c3001422840cf800a112a061c09d045902ee00282d68173001416940b5800a403a052c0050541017e02f80008147001414e4037813a00da04fd263000102660618000812f453c00040938342000203cc1a7000101d60d5800080d701ac000406d80da01d403c8cce811f00040eb8322810b021428d851f15e102165de852915dd01f60b58bbd1762149c5e040798a3e335202ec001000a0172036c06d17f501d62948523199901b60ff8bf680cb0dcc7c9405dad8a4a543ad4059800200140af4041800201a4127914e807f00141a2834908a100ce04e8001082e01e4931402f95ea2bc42908aee803b001416a401780020ac4981818d245e030c9318dfd009e0b7403a400580b61c5c002400f80020274aac9871296230d422a86a2800b016c0009037003a0214017800f004602643859367068e00cc00b80050a6e14e47a784ad24ba066438e95d7037a121a002c001003a00147ab8697006602540428dfd059a3d340ad871f1eb1005e0009037001e1c2c00b8033005e02649b38373008200fc81c4041a06e003c385803320721a5c0008005012a02146fe805d205900fe00084c70d2e0334002801d029a04140428dfd007630d40c681e903e24d7400989dd13c6217429380e08067008c8194017801e008c819871d0002003c017809900461c2c0029367088602140508033095a1c7c2fd925d0282482410284872962229c0cd83152076173c00b40338002003c017809926ce110c01f8203031a1c7c0009037000a0074367870b010a37f401994b105ba010402c82db1eb10166c5988fb126e027c81c4041803a42cc8588f4f0a82056a019c001206e003c3858023003a02146fe803311e62324020869700b203dc8594059898e236404993151eb1010600080851bfa59cc84f4033a06e0014007870b0046028401980eb3166019201fc001206e003c38580230bfe00fca868005014240c405c9034807f00fc002801d0d9e2c2201fc001001e00bc04c9367068e136c03e400f8e3e00040029037003a02146fe803f1e3a010402c800f214255e47cf4059800200740028f1d010a37f401d8f9527ee425a007c001000a02146fe800f29063dda007c001010a37f4002803b003a2114424884b1192265c89c800f2f86494ca13848b25be3d32007c005003a003a020c001003a001401f8f1d186a06347bb8001000a02146fe803b0146212c43d810f00b207842f490b2807f000404e84ad000a00740428dfd007e3d6478b810f011e3d44c6a8f4d2b9a30d47ab821729fe62da01fc001013a40dc036818d186a498c178819d007e)))) (q (q (ReplayFast.packedGroup 6 0x460058010807b064c3818884801f002c0078011802240da007c05b001e017c0d1824b03161c0c10d94ed0101003e02f84ad001e03d401e84e300a65d2410d400f801e00f62fc85ed00be068c04c824b095a002c270808b01ee1b9c315400f8496017c0d18099095a002c00484e3043e003c10b803d003a0124079808900a653b201ec03916ba2b842918b5a801f12b400580390012084c3739603049a02b40478175017652ba005c00b001e016c38788850086026c308400f80b61c3c007800b007a04dc02681488087016c05e800b8086008c819804300be016c0d181370966011438787130046085c0a080990bf606cc01e800b01a2074c06540d18086017c02d81a3049604dca768713018a12cc022870f2f6617ec0d9803d001609f40be97ad0a8a13f40a687610322315486040cb831a032c8508127213d032e260850501963d5c86385cf1a19032ec0e90c11eb24ea4066861927c9010e259804300b60116387821e8087017c09b804500b61c4c12581a30436010ca7681c123c90206ba48090808b011404080878e26016a040c05b01c6065c2a4805f026e12cc12580c5020e04d407781cf0346093435e86bb00825d241288a63011240ac024833301cd011602f805b0e26010e09b8042807b04dc259805b0e261c3c36a8199007a017c04e821f008702640a98081008900f602d86d50e1e1c4c8b48073016a028cbdf803d01c6010c44281d5197610847c2404380b61b540cc916900e604dc259806b02be04e40a482090346054c1268455025e086419981110d7a039a01ec05b0daa1c3c3898137266e05ec92e86cb2fc2010c0a48884801700f402f81370966002c02d8713043e02640408045010d022ec22815d011602440249780810f3a7c74b8e9d1d46042c7524081b1b6021c04784e7010100f601e800b8e1e002a026c06b034604e40af813709661154077811101a21ae435e819d29da162c2c2823b04aa4d1c0268036807b00f474f400f89661384007403d80161c4c75280b5007a12cc007876909c2032c72e84270bd20692065c119007b00f409b8e9f1d2e08f475140c58e1e031412540c786da030a062c24d0ee90296034805f29724a541b180a4800b025c04c804729e2443400280f3000604ac0ff4053832612b4442811704961b9c029862b03fd030e0e280e08183071411740bd8e1e497408c8884813b017c04c81a30496011c06194f080c311540dc404ba2d2002201acb7b01ae2bb2014c0410149006e04b821b04b6026402c81492c4604ba00bd4ed04750036024800c8023016c0048e7b036602d42fd80231e5a005c81940098012016a006c11301bd00260048703001200a400884b100360064025809703460934a76803500c202ac070800c811b099c5c98b4d0fe61fdc5a58b49028e05b2006c059023602d400682671ee100365a68adf167600343fb87f3169244a45a540618e32002201ac0090e32002401480b50022006c02c8019012e093408d81a329da012c0709161084e003456f82671ffd006e0049037096253c4058803500361c64030817f02e6007c82a904f20ae03647994061801200a401a801100b253c425880b10e3202ac07181f700c2043c2f48ae91732046c1b9860d01d1018625880b1001200d481b94f100361c64065902b20ae410ca1481a920ba0a4c79d401b816a018438c801a80c302d41eb83e3258e1c6481d403580223dda018c01f0c0900a602f824b008e062c0d1870329da0232004c011096200c4004805f0496011c04c94f1016250a4079817f03fe03e410980610dce02f2004c031002212c401a98eb0efa0d5c04e80610012221427185c30bf215fc2b780ff01ee00cc7c280c702ba1dd4014406186ae012c030409d806200d41ab877d31d6012c04e80618326018204ec4b1110a138c2fc80ff03ee2e4a01ac011014602d4bdf811d013600d46b6810d17f900d6051809d016900c6008803101f2007c06080b52f7e028c01a810f09f604740f38d6d19a100d604d8ade806300440628035003e12c40188193110900d606280110962007c0b28885042e138c07b882709f6026c442810d00690316c75804b0022017c1258099018a007c00240c580221c1c062877d31d6061402f8099049612c4095825881f300e405c910d008e03e405a40c18962017c0238099034653c405880f32e4100460b58011018204f400c80470132063481882251e5904f625881be818305ac01180d3018240c409e9032831f12c42ff84e30e322212060c4b10afa012c02f824b031e02640d180c1018506fe058990b017104f627b81d10b8a14e47a6815104d503f679182251fe9034e011819302c9030ea7681e9011103062588707018a24842be804b02d6017c125809900f207a404480c312260962008c4b100460044913925d0182011c44287190e06085c819903b205a034c81c40f9af7e028c59940df8416022201cc2a503e2016c258910d124202cc01c80b5206e0aaca92817f02f205cc7e78f6f01be3c82056c4ad042617b4056813d0d4e1eec0df93f0818309ec0c980c08193087406440f3868e03e407980fd01120884106425981de073c37380f684af010410d41938326057a129c1b1018a0d3a073c0e7070e193203ec24b049a0124046837300be026426e86e701de115427d807c84a3017c04c80930383) (q (ReplayFast.packedGroup 6 0x10141df804280631fb40e281c700620daca9e40318016008c85581c50fda066c10281b7045242c40f994dc805b002c27d81670859001e02d802d09be001a013c00b1d4242dc64290ae800f002c007802f000e00b402d84b1095e008c3f680810452081409087e70176007439d87330e7245641968347045212bc3768703012e0064013876d0c7208fc1b78cea805b001c01780230fda00cc074802f000e00b439987370fda008c0198031175a2ebc3f98b928063002c011868b022e1dd404b81bb068a155412c402d8fda003c3b6802d00b61c3c00480ba805b002c3f6877106e20dcc3b69389005e008c02d8033016a003c031819f31221c3c345903709c6024419f8b0903da02649ef808d00163fdc7fa8e730f36015a003c05b005e003c3f6800700161d4c0fd86cb303e137c10a400780161fb402d802f0046022c00781fb0d9646ec0168063079a010c018805f0496026403c8515000e137c26e833f193a1602003c00b0d9600b400386e7016d00c6005802f0fda003c0fd91bb079a010c02d80630d9640dc016802301161e5405a8031000e1a543598923125623248fd92ff1d36393c74e96730a763a5c0c9815b1d4500c602d84df0a0100be0078035005e002c02d801f0061023e1a1834500a704dc07540318016016c25880630fda18140198055010100be00580350fda00bc018860500a607bc5cc4055801646ea029c5db001617a42e78fac8063002c0da818700a900be01a800f0062023c01780ab0136014c12540ab80b600c43f6808f005e00cc11486ed09ba1844125408f811e00c402d87ed00aa00cc56584af07d20074119822704560cb40de84dd0c22022202ac00b00a9023e00580310fda0f8c0458055823e2cc402a408bac86262404f4055801613ec5838b0b0356109c0f340318016016c3f6805507c600c400587ed011606ac0f384270a022c1c5cc91e303b22ba2045c00b09f62eec5ca87f91765015600587ed00aa020e302808181022e7c5ce87f1173102060408bdb0ffe2f3a040c7f30ff22f3202ac00b005e047c5988b17160e1fcc58a4035801e016c3f6814f038a038c06181c707b20db41b5805500c200d2031c2cf001100d600584fb0fda18144ef80830bd2079c01a40618016093a02ac00b003e002c061836b06da077c302810122d9014e3f686ed045101160f68098801f016c0298b65001e2d543fc804516b9003e0298b65001e016c3f680c306da2d5c5b087f509c22d72029c7ed00a60136026803280a7016c26e8b56809b02ac3f081cd0dda16d404f400f8016016c3f68023016a003c5b28acb045200cc0908205095e52945b1807f08760f9c5aa836306ce1ff4078400f8016016c01187d1009a2d7400785db21561c0c3e990b0809b016c022c4e116ad010e04988b7037500be005802300a900461ed80e2801f2d745b287f50ff21fc45b08b550a122d8a005c00b008639ea005c061001e02d4017814300b6002c05080450022229cc4c88491096265c43d82491b0a42f438c90c480230184007805b0016011408780b5005e050c0bb8f5501ca033485b85430bda004486287bb27e213d413282350e3242f2008c011001e00bc04d8061021e050c02d85e9084e36146118879021213d4a0f4045801e016c0178063021a05dc05a92ff109621ec4248997108a444c01d80610286090c6c2824901024304850804d08f201140ab805309ea072c9f84081801e016c017810d02ee01840a187bb008a13d49f887191ea6507485a4063805e02840088181016a003c97f8849132e00ec03080630102016c256862b0d2a02d42088061001e4bfc42489970076090c12490a10e32426a040c2432111018e017800f00b6043405a92ff109621ec424899700c2050c0318d85049240ac38c908e80c702d400792ff109621ec426889b056201840178143083e0842030c0111eed014e32781a6809b3d64944905c808b507c007403d81920fb2017c011001e026c026804500b612b4008800f0016014c0178147007a2b941ef83350ebe2b7c3e382350e323e6201ec02f15b60114008803d074e040c574403d805e014c022805b0016018401e80bf2056408c2e78062807b00f403083d915d22bac040868b15e9020602d801100c620047cf403d80c20044b268af50102016c0078aeb007a075a040d02b0ed23e3a030c0110f763e22017c053008a016c2568011001e2bdc11c80810bf21c64271858b0b12045c442854900c20264118815d0cfa00ba040c05b095a0044007803315f20204574808f01c5020600887f31f3d014e022800f016a016c25680110aae0204029838f01162bc42f6803315f2023c5748427017a2bdc3bc80ad078a4e245738af50e861e9c1ff8952815b016c256808b15e202f456d8ae501ba2bb42b580ad01dd02f600880450102014c0458af115b60f7c2bc8ae501ba2bb2056c08100b612b40458af10bda00cc57c8af7001e02d4008804500a6023c574841b084e0e3c005855715ca1d3c6c486d30359023e1c780b50182030c1b683d107b22b7c57a8ae515ee08d4133980481170044040805315b6011402d84ad0b86076c09881af0206030cba097c102b90206022805b095a00442fc87190e0e138c09881170206162cba0854902a5014e07181f715d10116022804d821a003a022cae1001600e2021c00b0011) (ReplayFast.packedGroup 6 0x26412580010392009c0058eb709f600e400e8b5116b2036c5704027ae920192010c00103920124125800f0e0e007e02f81a3043653b4ba480888037002c024805f0132060c59881ff01e600e457f400f8016000c00081f70036003c00f80a720b9007e00580030002006c0fb800f216631cc752400f8016000c859801f001e05cc82e80fb1eb1006e001800103ee006c75284b100c602ca00dc00b0006006c00f905c8037002c0018e648023000c81d4001800640ec005801101423ddc02d80b50046106438985ff0002017c04c81bb031a006c0f4803909f6008401382610112024402481450316085c015808504d22ecc7fa85c51fed0086005805f0376062427d809903d201e412585ff00460084020811506e233ac092873b07c6463403d4021812201b40a282168037002c02d8f770002017c0dd8011014217fc19f84fb0e26008c5858b0f0e0e1c64293851b1626006c0918b0c8003002c7bb805b0bfe004420c802d012600041018405004100b60058f7700b617fc38980110142106419f9309108a444c0108203031a579c0058f7700b602d400882b1014210642ff833f0042080c0c69309109a226c011802d0e3200ac122830d05ba057c3d2402d80163ddc02d8011083217fc050833f0042080c0c68023046a1c64015c0b5056204cc85a40219eee00449848849132e00ec082802103d2499404c402181ea008457e836f00e1008600580111eee016c05a897100761c4c04a8023046a0c2c05487070e3240dc42290bf216a5de485640119eee016c20c802102d60044015802d005e080c1008099020a05e4027804b0062000c05a8f59205601447ff402f831a00ba018c713001100be005800302d600b40c790b3044a3d62016c009026e0272015c0030016008c2ff905d21663d64850821709f605440e8850509ee017c0228c8a8023002c0018f7702d6016c2588139031a00442ff814b21663d640578225008d00460058f7700b604e4069801109f6057c0b584b1016a008c2718193028a11e40ca97bf014604bc01596cd195a32bc0f481708057018c35e80b88043000c0058f7700b6008c74d8ea51d3a1c4c2ff9037004201ac0dd8e4f0b8a00ac0c98ea2805704e40c6815f05ba14e426386970056267c4b6402b898e240449785a12f3e140c32182308043000c005805b1eee3a5c75285ff00463a7474d821709f66314a75400f8962011c03180b0800b1c3c002400780e60022001c7ed00b6001c01c813700060314003800f0022000c019824a8007016c00180198016007a001c0b50fda016c0038039095e0134001800f0022006406080c7025a2a3200cc00b0fda016c0038039095e0134001800f0106004601c802130d6091c7e4400f8016000c00382a500b61fb4490800f003200e425786d10e1e01343508163014a00bc04c8041047624f419f80110055006601680310032025c019c003000e016c3f68039095e04dc026824d018603a2018c00f000e0a9402d8039026e1c3c02e8041005d00b60078007054a1fb4b2d98128057000c02d8a6309c207b458440118016026400181bb03e607ac19f89de801f001c152805b00061fb401c84af026e18dc319804d0056003c00c8237012e026410d824d002200fc0f081eb037600f2008c7ed0ede0042015c7ed00b6001c01c84af009a000c09b8041240e086c02f802906d203a2007c00b00b6001c1528039026e18cc25789210fda003c10d890b016a24f401581c506c2083c06780c3013e0f4c049833f1aad00ae3f6804d0023000c074400f80b6001c01c813700b212bc317863700d2081c01b802b12261ae40774003805a1fb40188345147a003c01f805b000e00e4257804d00060a940088921016a140427092cb1cb900c6005805b000e00e425781470fda0a94008802d23a600be09b80a5043500b602d80070e1e00e2012c00b0c09000e0059031000602d40078f770f2a178c0b094830576212c29b853b10f6078c0c68099013e009409d8f2c8007001c008800f0f2a017c04c818d016a3ddc00b85e302c2078c43b92450aca14dc02f81a30092092c152803903ba000c1164011800e0084005805b000e00e42578147001e0a943f6910d2d9a01cc00c80111df20e3c04b93751499005e0059030801f001c02d800f002e00861208fc8802f1fb402d8007001e00b400b81bb01260094034809f00725a9c0294017800e00e4361800b00b6001c15287ed001e00b401c802f012e068c00b8023011604dc01094ed04760cfc8e491bf09c22c2200bc3e1026e1b0c00b402f8fda016c003800f005a00e43d8802301160a94018802f07c21b0ca5c403180be0f5421d94b9121618cc014402f80160cfc00382a50fda00bc03a838d07ca4e2427c402f80be019c04f81fd2c9201c41b283e4805b002c15287cb325612bc0a3919f236e04dc11d94b904ad003e00582a5124244340b596cd0032011c0bc8099031a091c07e40078016003c3f6802f0046001c0e284fb005a0f5c0f581f503f2033c0dc8d1e805b001c017800f005a002c02d81c5016a008c3f68063096205ac2be816f015e033c18e8033031a07cc00c804706da015404b80fd04ce023c03f8ce4805b002c27d8007005e00b4c628b0b00163a6c19f8169037606c47498069086500b6005802f004613ec003800f005a42ac2e780310d9e))) (q (ReplayFast.packedGroup 4 0x39ea000c0b500320004001801d0075000e02686a900020024011801d0005000602686a90012000400c8f99027e0004035804d004606ec0158e9e800300640078017009a08d4111804f1cba008c0038e9d0b8a2d0c00083690051003e02686a9004e088c004800e8007010c00c806b009a005c001803b037604e4017800f002a00b40c68697098e21140aa8012803301340188877108e4bfc43c89970d52006400482491d3d0066026803110ee211c97f81c9003200740074019803200f4023801d004a00fa018c0170bba043c09f8030809f01343548008809b40dc025c0870021002e005807d00b5011e076805a8007000c82e404580163c72021c15700b50106005833e807f138c02d403d8962016a000c001173100ee0018f9e806f002c855403580064282019c00b215900c600081e4805f000c863402d80063d62013c003218100860058f7a803f002c7fa401d8e32016a00cc47900b5003e0018ea4800f17fc02d40018002016a002c05f0346094c00f4001801e1c640008005000e002c0e48b8d09f6026c0878aed318a00649848849132e092200cc00b09ee42b2003c001016a107c00340058002072402f8019003a0014004401d801e1c4c01c805f001e00040e4801d2e921c1c10d401d8016009c27d8021003a0e5a013c02100be) (q (ReplayFast.packedGroup 3 0x4c4ac8023002a3fdc9818f22802b012c001804f001a256405a840b109a226c81a801530bd004e027804b0006005400680b512b20114009801f006609a4ad84013809e012c00b8003008a00344ac800f2b5e3c5a007c003002e177403b400d8096013c000800d00c2006a006c00900260004027800f009600640248079001a04540e18d3d0342022406a804103d21cdc094806e8033005c001801905b200ca00cc04b0071005e0c6800e802b0b740044013800e068a007c00701310026000824a800f017c000c0010006001c00b93790069001e030801d000202d4026800304464bfc84d96712169000e02686a90012) (ReplayFast.packedGroup 2 0x80030092001406f820b00150016004800d0002001c00240038006003c0b38007001e00840ac8002801f0044027804b00c2001c0018959001e32147cb4011809e012c00380610006005c4ac8021006e174403b4007801a001c0dd400d8022007402780410096005c001804f001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37591 : (runProg 6 (evenMask 217) (s37591,get4 s37591 0) p37591).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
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
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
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
  have Z4021 := (m.poolC true [7, 47] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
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
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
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
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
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
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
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
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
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
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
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
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 42, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z6409 := (m.poolC false [20, 33] [24] 0 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6411 := (m.poolC false [20, 33] [58] 0 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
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
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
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
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h21 h34 h36 h38 h44 h72 h74 h85 h98 h103 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6409 u21 21) u34 34) u85 85) u98 98)
  have u89 := (R (R (R (R Z6410 u21 21) u34 34) u85 85) u98 98)
  have u59 := (R (R (R (R Z6411 u21 21) u34 34) u85 85) u98 98)
  have u123 := (R (R (R (R Z6412 u21 21) u34 34) u85 85) u98 98)
  have good : Claims4 f s37591 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3283,Z7554,(R u1 Z3 1)⟩,⟨(R Z827 u72 72),Z4258,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u27 Z1570 27),Z4957,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2482 u108 108),(R (R Z6812 u21 21) u85 85),(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨Z181,Z3493,Z7673,Z181⟩,⟨Z1018,Z4548,Z1018,Z1018⟩,⟨(R (R Z1865 u98 98) u108 108),Z5146,(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨(R u120 Z2684 120),(R (R Z6965 u21 21) u85 85),(R u120 Z2684 120),(R u120 Z2684 120)⟩⟩,⟨⟨(R u91 Z558 91),Z3752,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1200 u85 85),(R (R Z4754 u8 8) u72 72),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R (R (R Z2169 u74 74) u98 98) u108 108),(R Z5465 u36 36),(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R (R Z2169 u74 74) u98 98) u108 108)⟩,⟨(R u120 Z2890 120),(R (R Z7133 u34 34) u98 98),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R Z718 u74 74),(R (R Z3996 u8 8) u72 72),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1477,(R (R Z4832 u8 8) u72 72),Z1477,Z1477⟩,⟨Z2374,(R Z5760 u36 36),Z2374,Z2374⟩,⟨(R u121 Z3132 121),(R (R Z7420 u21 21) u85 85),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u120 Z3304 120),(R (R Z7582 u21 21) u85 85),(R u65 Z23 65)⟩,⟨Z910,Z4322,Z910,Z910⟩,⟨Z1621,Z5003,Z1621,Z1621⟩,⟨Z2548,(R (R Z6843 u34 34) u98 98),Z2548,Z2548⟩⟩,⟨⟨Z247,Z3564,(R (R Z7740 u34 34) u98 98),Z247⟩,⟨Z1040,Z4621,Z1040,Z1040⟩,⟨(R u101 Z1898 101),Z5201,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u101 Z2734 101),(R (R Z6998 u34 34) u98 98),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z621,Z3799,Z621,Z621⟩,⟨(R u120 Z1242 120),(R (R Z4772 u8 8) u72 72),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R u44 Z2229 44),Z5506,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u120 Z2906 120),(R (R Z7307 u21 21) u85 85),(R u120 Z2906 120),(R u120 Z2906 120)⟩⟩,⟨⟨Z752,(R (R Z4024 u8 8) u72 72),Z752,Z752⟩,⟨Z1509,(R (R (R Z4859 u8 8) u36 36) u72 72),Z1509,Z1509⟩,⟨Z2404,Z5793,Z2404,Z2404⟩,⟨Z3175,Z7455,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3357,(R (R Z7603 u21 21) u85 85),(R u10 (R u1 Z40 1) 10)⟩,⟨Z934,Z4378,Z934,Z934⟩,⟨Z1648,Z5029,Z1648,Z1648⟩,⟨(R Z2593 u98 98),Z6882,(R Z2593 u98 98),(R Z2593 u98 98)⟩⟩,⟨⟨Z343,Z3615,(R (R Z7765 u34 34) u98 98),Z343⟩,⟨Z1134,Z4688,Z1134,Z1134⟩,⟨(R u37 Z1969 37),Z5372,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2788,Z7027,Z2788,Z2788⟩⟩,⟨⟨Z670,Z3854,Z670,Z670⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R Z4791 u8 8) u72 72),(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨(R u37 Z2291 37),(R Z5611 u36 36),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z2946,Z7337,Z2946,Z2946⟩⟩,⟨⟨Z773,Z4096,Z773,Z773⟩,⟨Z1529,(R (R Z4880 u8 8) u72 72),Z1529,Z1529⟩,⟨(R Z2434 u103 103),Z5851,(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3203,Z7487,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3415,(R (R Z7630 u21 21) u85 85),(R u65 Z116 65)⟩,⟨Z989,Z4480,Z989,Z989⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5095,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2646 u123 123),(R (R Z6936 u34 34) u98 98),(R Z2646 u123 123),(R Z2646 u123 123)⟩⟩,⟨⟨(R u10 Z481 10),Z3689,Z7808,(R u10 Z481 10)⟩,⟨Z1156,(R (R Z4736 u8 8) u72 72),Z1156,Z1156⟩,⟨(R u120 Z2054 120),Z5407,(R u120 Z2054 120),(R u120 Z2054 120)⟩,⟨Z2832,Z7093,Z2832,Z2832⟩⟩,⟨⟨Z686,Z3882,Z686,Z686⟩,⟨(R u91 Z1421 91),(R (R Z4810 u8 8) u72 72),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2350 u38 38),(R Z5714 u36 36),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z2980 121),Z7384,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z799 u8 8),Z4178,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1545,Z4908,Z1545,Z1545⟩,⟨Z2450,Z6782,Z2450,Z2450⟩,⟨Z3257,Z7506,Z3257,Z3257⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3291,Z7559,(R u1 Z8 1)⟩,⟨(R u65 Z866 65),Z4272,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1585 91),Z4964,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2486 u108 108),(R (R Z6816 u21 21) u85 85),(R Z2486 u108 108),(R Z2486 u108 108)⟩⟩,⟨⟨(R Z188 u72 72),Z3512,(R (R Z7688 u34 34) u98 98),(R Z188 u72 72)⟩,⟨Z1027,(R Z4560 u36 36),Z1027,Z1027⟩,⟨(R (R Z1870 u98 98) u108 108),(R Z5154 u36 36),(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,⟨Z2688,(R (R Z6969 u21 21) u85 85),Z2688,Z2688⟩⟩,⟨⟨(R u10 Z577 10),Z3757,(R u10 Z577 10),(R u10 Z577 10)⟩,⟨Z1206,(R (R (R Z4758 u8 8) u36 36) u72 72),Z1206,Z1206⟩,⟨Z2185,(R Z5471 u36 36),Z2185,Z2185⟩,⟨(R u120 Z2894 120),Z7140,(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨(R Z722 u74 74),(R (R Z4004 u8 8) u72 72),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R Z1496 u89 89),(R (R Z4840 u8 8) u72 72),(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨Z2378,(R Z5765 u36 36),Z2378,Z2378⟩,⟨(R u121 Z3142 121),(R (R Z7434 u34 34) u98 98),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u120 Z3308 120),(R (R Z7586 u21 21) u85 85),(R u65 Z27 65)⟩,⟨Z918,Z4334,Z918,Z918⟩,⟨Z1627,(R Z5012 u36 36),Z1627,Z1627⟩,⟨(R Z2565 u34 34),(R (R Z6847 u34 34) u98 98),(R Z2565 u34 34),(R Z2565 u34 34)⟩⟩,⟨⟨(R Z272 u38 38),Z3575,(R (R Z7747 u34 34) u98 98),(R Z272 u38 38)⟩,⟨Z1107,Z4656,Z1107,Z1107⟩,⟨(R u101 Z1903 101),Z5282,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2753,Z7007,Z2753,Z2753⟩⟩,⟨⟨Z647,Z3816,Z647,Z647⟩,⟨(R u10 Z1324 10),(R (R Z4777 u8 8) u72 72),(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R u44 Z2236 44),(R Z5544 u36 36),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u120 Z2910 120),(R (R Z7320 u21 21) u85 85),(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨Z757,(R (R Z4038 u8 8) u72 72),Z757,Z757⟩,⟨Z1513,(R (R (R Z4863 u8 8) u36 36) u72 72),Z1513,Z1513⟩,⟨Z2412,Z5797,Z2412,Z2412⟩,⟨Z3182,Z7460,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3375,(R (R Z7608 u21 21) u85 85),(R u65 Z64 65)⟩,⟨(R u27 Z945 27),Z4404,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1653,Z5040,Z1653,Z1653⟩,⟨Z2604,(R (R Z6919 u21 21) u85 85),Z2604,Z2604⟩⟩,⟨⟨(R Z352 u103 103),Z3642,Z7782,(R Z352 u103 103)⟩,⟨Z1138,Z4708,Z1138,Z1138⟩,⟨(R u37 Z1973 37),(R Z5377 u36 36),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u120 Z2793 120),Z7033,(R u120 Z2793 120),(R u120 Z2793 120)⟩⟩,⟨⟨Z674,Z3861,Z674,Z674⟩,⟨(R u91 Z1387 91),(R (R Z4796 u8 8) u72 72),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2311 101),Z5636,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z2950 57),Z7347,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z777,Z4120,Z777,Z777⟩,⟨Z1533,(R (R Z4884 u8 8) u72 72),Z1533,Z1533⟩,⟨Z2438,(R (R Z6735 u21 21) u85 85),Z2438,Z2438⟩,⟨Z3207,(R (R (R (R Z7491 u21 21) u34 34) u85 85) u98 98),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3441,Z7640,(R u65 Z126 65)⟩,⟨Z1002,Z4510,Z1002,Z1002⟩,⟨(R Z1788 u36 36),Z5108,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2656,Z6942,Z2656,Z2656⟩⟩,⟨⟨(R u10 Z485 10),Z3694,Z7836,(R u10 Z485 10)⟩,⟨Z1180,(R (R Z4740 u8 8) u72 72),Z1180,Z1180⟩,⟨(R u121 Z2096 121),Z5417,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u120 Z2837 120),(R (R Z7098 u21 21) u85 85),(R u120 Z2837 120),(R u120 Z2837 120)⟩⟩,⟨⟨(R u10 Z690 10),Z3891,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R u91 Z1425 91),(R (R Z4815 u8 8) u72 72),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2355 u38 38),Z5732,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u44 Z3069 44),Z7391,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z804,Z4184,Z804,Z804⟩,⟨Z1549,Z4914,Z1549,Z1549⟩,⟨(R u44 Z2454 44),(R (R Z6793 u21 21) u85 85),(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨(R Z3262 u123 123),(R (R Z7512 u34 34) u98 98),(R Z3262 u123 123),(R Z3262 u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u120 Z3295 120),(R (R Z7569 u21 21) u85 85),(R u1 Z15 1)⟩,⟨Z896,Z4288,Z896,Z896⟩,⟨(R u91 Z1592 91),Z4980,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u121 Z2516 121),Z6825,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R Z192 u72 72),Z3542,(R (R Z7694 u34 34) u98 98),(R Z192 u72 72)⟩,⟨Z1031,(R Z4583 u36 36),Z1031,Z1031⟩,⟨(R u37 Z1882 37),Z5175,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2693,Z6978,Z2693,Z2693⟩⟩,⟨⟨Z596,Z3780,Z596,Z596⟩,⟨(R (R Z1226 u8 8) u56 56),(R (R Z4762 u8 8) u72 72),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨Z2214,Z5482,Z2214,Z2214⟩,⟨(R u120 Z2898 120),Z7162,(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨Z727,(R (R (R Z4012 u8 8) u36 36) u72 72),Z727,Z727⟩,⟨Z1501,(R (R Z4847 u8 8) u72 72),Z1501,Z1501⟩,⟨Z2382,(R Z5771 u36 36),Z2382,Z2382⟩,⟨(R u121 Z3150 121),(R (R Z7444 u34 34) u98 98),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3317,(R (R (R (R Z7591 u21 21) u34 34) u85 85) u98 98),(R u65 Z31 65)⟩,⟨Z924,Z4348,Z924,Z924⟩,⟨Z1632,(R Z5019 u36 36),Z1632,Z1632⟩,⟨Z2578,Z6862,Z2578,Z2578⟩⟩,⟨⟨(R Z296 u72 72),Z3591,(R (R Z7757 u34 34) u98 98),(R Z296 u72 72)⟩,⟨Z1111,Z4667,Z1111,Z1111⟩,⟨(R u101 Z1935 101),Z5321,(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨(R (R Z2776 u38 38) u56 56),Z7012,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨Z654,Z3821,Z654,Z654⟩,⟨Z1351,(R (R Z4783 u8 8) u72 72),Z1351,Z1351⟩,⟨(R u44 (R Z2245 u36 36) 44),Z5591,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R Z7324 u21 21) u85 85),(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩⟩,⟨⟨Z761,(R (R Z4046 u8 8) u72 72),Z761,Z761⟩,⟨Z1517,(R (R Z4868 u8 8) u72 72),Z1517,Z1517⟩,⟨Z2420,Z5805,Z2420,Z2420⟩,⟨Z3193,Z7476,Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3382,(R (R Z7619 u21 21) u85 85),(R u1 Z89 1)⟩,⟨(R u91 Z970 91),Z4428,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1657,(R Z5078 u36 36),Z1657,Z1657⟩,⟨Z2626,Z6923,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z447 65),Z3649,Z7788,(R u65 Z447 65)⟩,⟨(R Z1142 u85 85),Z4726,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z5384,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨Z2804,(R (R Z7058 u34 34) u98 98),Z2804,Z2804⟩⟩,⟨⟨(R u10 Z678 10),Z3868,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨Z1394,(R (R Z4800 u8 8) u72 72),Z1394,Z1394⟩,⟨(R u101 Z2320 101),Z5661,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 Z2955 57),(R (R Z7357 u34 34) u98 98),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z783,Z4132,Z783,Z783⟩,⟨Z1537,(R (R Z4889 u8 8) u72 72),Z1537,Z1537⟩,⟨(R u44 Z2442 44),Z6745,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3211,(R (R Z7496 u21 21) u85 85),Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z141,Z3449,(R (R Z7647 u34 34) u98 98),Z141⟩,⟨Z1008,Z4524,Z1008,Z1008⟩,⟨(R Z1813 u103 103),Z5116,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R (R Z2672 u36 36) u56 56),Z6947,(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩⟩,⟨⟨(R u91 Z541 91),Z3729,Z7843,(R u91 Z541 91)⟩,⟨Z1184,(R (R Z4744 u8 8) u72 72),Z1184,Z1184⟩,⟨(R u121 Z2109 121),Z5441,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2845,(R (R Z7108 u34 34) u98 98),Z2845,Z2845⟩⟩,⟨⟨Z701,(R (R Z3979 u8 8) u72 72),Z701,Z701⟩,⟨(R u91 Z1429 91),(R (R Z4819 u8 8) u72 72),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2361,Z5750,Z2361,Z2361⟩,⟨(R (R Z3101 u108 108) u123 123),(R (R Z7401 u34 34) u98 98),(R (R Z3101 u108 108) u123 123),(R (R Z3101 u108 108) u123 123)⟩⟩,⟨⟨Z810,Z4210,Z810,Z810⟩,⟨Z1553,Z4928,Z1553,Z1553⟩,⟨Z2465,Z6798,Z2465,Z2465⟩,⟨Z3267,(R (R Z7522 u34 34) u98 98),Z3267,Z3267⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3300,(R (R Z7575 u21 21) u85 85),(R u65 Z19 65)⟩,⟨Z905,Z4312,Z905,Z905⟩,⟨Z1606,Z4991,Z1606,Z1606⟩,⟨(R u121 Z2529 121),Z6837,(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3548,(R (R Z7736 u34 34) u98 98),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1036,Z4596,Z1036,Z1036⟩,⟨(R u101 Z1890 101),Z5180,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u37 Z2708 37),(R (R Z6993 u34 34) u98 98),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z3789,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R u120 Z1234 120),(R (R Z4768 u8 8) u72 72),(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨(R (R Z2221 u108 108) u123 123),Z5492,(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩,⟨(R u120 Z2902 120),Z7296,(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨Z733,(R (R Z4020 u8 8) u72 72),Z733,Z733⟩,⟨Z1505,(R (R Z4852 u8 8) u72 72),Z1505,Z1505⟩,⟨Z2392,(R Z5780 u36 36),Z2392,Z2392⟩,⟨Z3166,(R (R Z7449 u34 34) u98 98),Z3166,Z3166⟩⟩⟩,⟨⟨⟨Z35,Z3351,(R (R (R (R Z7595 u21 21) u34 34) u85 85) u98 98),Z35⟩,⟨Z930,Z4362,Z930,Z930⟩,⟨Z1643,Z5023,Z1643,Z1643⟩,⟨(R Z2588 u98 98),Z6875,(R Z2588 u98 98),(R Z2588 u98 98)⟩⟩,⟨⟨(R Z322 u8 8),Z3603,(R (R Z7761 u34 34) u98 98),(R Z322 u8 8)⟩,⟨Z1115,Z4671,Z1115,Z1115⟩,⟨(R u37 Z1959 37),Z5356,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u120 Z2780 120),Z7023,(R u120 Z2780 120),(R u120 Z2780 120)⟩⟩,⟨⟨Z665,Z3825,Z665,Z665⟩,⟨(R (R Z1357 u74 74) u89 89),(R (R Z4787 u8 8) u72 72),(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R u37 Z2278 37),Z5601,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2939 121),(R (R Z7330 u21 21) u85 85),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z768,(R Z4081 u36 36),Z768,Z768⟩,⟨Z1521,(R (R Z4874 u8 8) u72 72),Z1521,Z1521⟩,⟨(R Z2429 u103 103),Z5822,(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3199,Z7481,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3388,(R (R Z7624 u21 21) u85 85),(R u1 Z99 1)⟩,⟨(R u91 Z979 91),Z4448,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5085,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R Z2641 u123 123),Z6930,(R Z2641 u123 123),(R Z2641 u123 123)⟩⟩,⟨⟨(R u10 Z472 10),Z3665,Z7795,(R u10 Z472 10)⟩,⟨(R Z1146 u85 85),Z4732,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),Z5397,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R Z2827 u56 56),(R (R Z7072 u34 34) u98 98),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R u10 Z682 10),Z3876,(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R u27 Z1399 27),(R (R Z4804 u8 8) u72 72),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2341,Z5677,Z2341,Z2341⟩,⟨(R u121 Z2976 121),(R (R Z7361 u34 34) u98 98),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z790,Z4155,Z790,Z790⟩,⟨Z1541,(R (R Z4902 u8 8) u72 72),Z1541,Z1541⟩,⟨(R u44 Z2446 44),Z6775,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨(R Z3237 u59 59),Z7501,(R Z3237 u59 59),(R Z3237 u59 59)⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3471,Z7655,(R Z165 u36 36)⟩,⟨Z1013,Z4536,Z1013,Z1013⟩,⟨Z1850,Z5127,Z1850,Z1850⟩,⟨(R u120 Z2679 120),(R (R Z6960 u21 21) u85 85),(R u120 Z2679 120),(R u120 Z2679 120)⟩⟩,⟨⟨(R u91 Z550 91),Z3746,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1196 u85 85),(R (R Z4750 u8 8) u72 72),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R (R Z2164 u98 98) u108 108),Z5461,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u120 Z2886 120),Z7122,(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨Z711,(R (R Z3988 u8 8) u72 72),Z711,Z711⟩,⟨(R (R Z1468 u21 21) u25 25),(R (R Z4827 u8 8) u72 72),(R (R Z1468 u21 21) u25 25),(R (R Z1468 u21 21) u25 25)⟩,⟨Z2367,(R Z5754 u36 36),Z2367,Z2367⟩,⟨(R u57 Z3106 57),(R (R Z7415 u21 21) u85 85),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z819,Z4246,Z819,Z819⟩,⟨(R u27 Z1560 27),Z4944,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2475,Z6805,Z2475,Z2475⟩,⟨Z3274,(R (R Z7527 u34 34) u98 98),Z3274,Z3274⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3285 u56 56),Z7555,(R u1 Z5 1)⟩,⟨(R Z828 u72 72),Z4260,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u27 Z1572 27),Z4959,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2483 u108 108),(R (R Z6813 u21 21) u85 85),(R Z2483 u108 108),(R Z2483 u108 108)⟩⟩,⟨⟨Z182,Z3496,Z7674,Z182⟩,⟨Z1021,Z4550,Z1021,Z1021⟩,⟨(R (R Z1866 u98 98) u108 108),Z5147,(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,⟨(R u120 Z2685 120),(R (R Z6966 u21 21) u85 85),(R u120 Z2685 120),(R u120 Z2685 120)⟩⟩,⟨⟨Z560,Z3753,Z560,Z560⟩,⟨Z1201,(R (R Z4755 u8 8) u72 72),Z1201,Z1201⟩,⟨Z2170,(R Z5466 u36 36),Z2170,Z2170⟩,⟨(R u120 Z2891 120),(R (R Z7134 u34 34) u98 98),(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R Z719 u74 74),(R (R Z3998 u8 8) u72 72),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1483,(R (R Z4836 u8 8) u72 72),Z1483,Z1483⟩,⟨Z2375,(R Z5761 u36 36),Z2375,Z2375⟩,⟨(R u121 Z3136 121),(R (R Z7421 u21 21) u85 85),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u120 Z3305 120),(R (R Z7583 u21 21) u85 85),(R u65 Z24 65)⟩,⟨Z911,Z4326,Z911,Z911⟩,⟨Z1622,Z5005,Z1622,Z1622⟩,⟨Z2554,(R (R Z6844 u34 34) u98 98),Z2554,Z2554⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3568,(R (R Z7742 u34 34) u98 98),(R (R Z269 u8 8) u38 38)⟩,⟨Z1041,Z4624,Z1041,Z1041⟩,⟨(R u101 Z1899 101),Z5261,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u101 Z2738 101),(R (R Z6999 u34 34) u98 98),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z640,Z3810,Z640,Z640⟩,⟨(R u120 Z1245 120),(R (R Z4773 u8 8) u72 72),(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨(R u44 Z2230 44),Z5507,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u120 Z2907 120),(R (R Z7310 u34 34) u98 98),(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨Z753,(R (R Z4026 u8 8) u72 72),Z753,Z753⟩,⟨Z1510,(R (R (R Z4860 u8 8) u36 36) u72 72),Z1510,Z1510⟩,⟨Z2406,Z5794,Z2406,Z2406⟩,⟨Z3178,Z7456,Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3359,(R (R Z7604 u21 21) u85 85),(R u1 Z41 1)⟩,⟨Z935,Z4380,Z935,Z935⟩,⟨Z1649,Z5033,Z1649,Z1649⟩,⟨Z2594,Z6886,Z2594,Z2594⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3616,(R (R Z7766 u34 34) u98 98),(R (R Z348 u72 72) u103 103)⟩,⟨Z1135,Z4692,Z1135,Z1135⟩,⟨(R u37 Z1970 37),(R Z5373 u36 36),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u120 Z2790 120),Z7029,(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨Z671,Z3858,Z671,Z671⟩,⟨(R u91 Z1379 91),(R (R Z4792 u8 8) u72 72),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2304 101),Z5617,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z2947 57),Z7338,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z774,Z4112,Z774,Z774⟩,⟨Z1530,(R (R Z4881 u8 8) u72 72),Z1530,Z1530⟩,⟨Z2435,Z5852,Z2435,Z2435⟩,⟨Z3204,Z7488,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3417,(R (R Z7631 u21 21) u85 85),(R u65 Z117 65)⟩,⟨Z992,Z4488,Z992,Z992⟩,⟨Z1765,Z5100,Z1765,Z1765⟩,⟨Z2647,Z6937,Z2647,Z2647⟩⟩,⟨⟨(R u10 Z482 10),Z3690,Z7811,(R u10 Z482 10)⟩,⟨Z1158,(R (R Z4737 u8 8) u72 72),Z1158,Z1158⟩,⟨(R (R Z2059 u72 72) u103 103),Z5411,(R (R Z2059 u72 72) u103 103),(R (R Z2059 u72 72) u103 103)⟩,⟨(R u120 Z2833 120),(R (R Z7095 u21 21) u85 85),(R u120 Z2833 120),(R u120 Z2833 120)⟩⟩,⟨⟨Z687,Z3883,Z687,Z687⟩,⟨(R u91 Z1422 91),(R (R Z4811 u8 8) u72 72),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2351 u38 38),(R Z5715 u36 36),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 Z2981 121),Z7387,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z801 u8 8),Z4179,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1546,Z4910,Z1546,Z1546⟩,⟨Z2451,(R (R Z6783 u34 34) u98 98),Z2451,Z2451⟩,⟨(R Z3258 u123 123),Z7507,(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u120 Z3292 120),Z7560,(R u1 Z9 1)⟩,⟨(R (R Z878 u85 85) u89 89),(R Z4276 u36 36),(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨(R u91 Z1586 91),Z4965,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2487 u108 108),(R (R Z6817 u21 21) u85 85),(R Z2487 u108 108),(R Z2487 u108 108)⟩⟩,⟨⟨(R Z189 u72 72),Z3515,(R (R Z7691 u34 34) u98 98),(R Z189 u72 72)⟩,⟨Z1028,(R Z4568 u36 36),Z1028,Z1028⟩,⟨(R u37 Z1879 37),Z5157,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u120 Z2690 120),(R (R Z6970 u21 21) u85 85),(R u120 Z2690 120),(R u120 Z2690 120)⟩⟩,⟨⟨(R u44 (R u10 Z578 10) 44),Z3763,(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,⟨Z1212,(R (R Z4759 u8 8) u72 72),Z1212,Z1212⟩,⟨(R Z2196 u59 59),Z5474,(R Z2196 u59 59),(R Z2196 u59 59)⟩,⟨(R u120 Z2895 120),Z7148,(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨(R Z723 u74 74),(R (R Z4006 u8 8) u72 72),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R (R Z1498 u85 85) u89 89),(R (R Z4842 u8 8) u72 72),(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,⟨Z2379,(R Z5767 u36 36),Z2379,Z2379⟩,⟨(R u121 Z3143 121),Z7438,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3309,(R (R Z7587 u21 21) u85 85),(R u65 Z28 65)⟩,⟨Z920,Z4342,Z920,Z920⟩,⟨Z1628,(R Z5013 u36 36),Z1628,Z1628⟩,⟨(R Z2566 u34 34),Z6857,(R Z2566 u34 34),(R Z2566 u34 34)⟩⟩,⟨⟨Z292,Z3577,(R (R Z7754 u34 34) u98 98),Z292⟩,⟨Z1108,Z4662,Z1108,Z1108⟩,⟨(R (R u101 Z1904 101) u103 103),Z5292,(R (R u101 Z1904 101) u103 103),(R (R u101 Z1904 101) u103 103)⟩,⟨Z2762,Z7008,Z2762,Z2762⟩⟩,⟨⟨Z648,Z3817,Z648,Z648⟩,⟨(R Z1329 u25 25),(R (R Z4778 u8 8) u72 72),(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u44 Z2239 44),Z5552,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u120 Z2911 120),(R (R Z7321 u21 21) u85 85),(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨Z758,(R (R Z4040 u8 8) u72 72),Z758,Z758⟩,⟨Z1514,(R (R (R Z4865 u8 8) u36 36) u72 72),Z1514,Z1514⟩,⟨Z2414,Z5799,Z2414,Z2414⟩,⟨Z3184,Z7467,Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3376,(R (R Z7610 u21 21) u85 85),(R u65 Z67 65)⟩,⟨(R u27 Z954 27),Z4412,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1654,Z5041,Z1654,Z1654⟩,⟨(R Z2616 u59 59),Z6920,(R Z2616 u59 59),(R Z2616 u59 59)⟩⟩,⟨⟨Z406,Z3644,Z7785,Z406⟩,⟨Z1139,Z4722,Z1139,Z1139⟩,⟨(R u37 Z1974 37),(R Z5379 u36 36),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u120 Z2794 120),Z7035,(R u120 Z2794 120),(R u120 Z2794 120)⟩⟩,⟨⟨Z675,Z3862,Z675,Z675⟩,⟨(R u91 Z1388 91),(R (R Z4797 u8 8) u72 72),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2313 101),Z5654,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z2951 57),Z7351,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z778,Z4124,Z778,Z778⟩,⟨Z1534,(R (R Z4886 u8 8) u72 72),Z1534,Z1534⟩,⟨Z2439,(R (R Z6738 u34 34) u98 98),Z2439,Z2439⟩,⟨Z3208,(R (R Z7492 u21 21) u85 85),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3443,(R (R Z7643 u34 34) u98 98),(R u65 Z127 65)⟩,⟨Z1003,Z4512,Z1003,Z1003⟩,⟨Z1799,Z5112,Z1799,Z1799⟩,⟨Z2662,Z6944,Z2662,Z2662⟩⟩,⟨⟨Z512,Z3696,Z7839,Z512⟩,⟨Z1181,(R (R (R Z4741 u8 8) u36 36) u72 72),Z1181,Z1181⟩,⟨(R u121 Z2100 121),Z5431,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u120 Z2839 120),(R (R Z7099 u21 21) u85 85),(R u120 Z2839 120),(R u120 Z2839 120)⟩⟩,⟨⟨Z691,(R (R Z3974 u8 8) u72 72),Z691,Z691⟩,⟨(R u91 Z1426 91),(R (R (R Z4816 u8 8) u36 36) u72 72),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2356,Z5735,Z2356,Z2356⟩,⟨(R Z3074 u59 59),Z7394,(R Z3074 u59 59),(R Z3074 u59 59)⟩⟩,⟨⟨Z806,Z4186,Z806,Z806⟩,⟨Z1550,Z4918,Z1550,Z1550⟩,⟨Z2455,Z6794,Z2455,Z2455⟩,⟨(R Z3263 u123 123),Z7513,(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3297,(R (R Z7570 u21 21) u85 85),(R u1 Z16 1)⟩,⟨Z898,Z4296,Z898,Z898⟩,⟨(R u91 Z1596 91),Z4985,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u121 Z2519 121),(R (R Z6829 u34 34) u98 98),(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨(R Z193 u72 72),Z3545,(R (R Z7695 u34 34) u98 98),(R Z193 u72 72)⟩,⟨Z1032,(R Z4584 u36 36),Z1032,Z1032⟩,⟨(R u37 Z1883 37),Z5176,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2697,(R (R Z6982 u34 34) u98 98),Z2697,Z2697⟩⟩,⟨⟨Z608,Z3783,Z608,Z608⟩,⟨(R (R Z1227 u8 8) u56 56),(R (R Z4765 u8 8) u72 72),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R (R Z2217 u108 108) u123 123),Z5488,(R (R Z2217 u108 108) u123 123),(R (R Z2217 u108 108) u123 123)⟩,⟨(R u120 Z2899 120),Z7166,(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨Z728,(R (R Z4014 u8 8) u72 72),Z728,Z728⟩,⟨Z1502,(R (R (R Z4849 u8 8) u36 36) u72 72),Z1502,Z1502⟩,⟨Z2385,(R Z5772 u36 36),Z2385,Z2385⟩,⟨Z3155,(R (R Z7445 u34 34) u98 98),Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3326,(R (R (R (R Z7592 u21 21) u34 34) u85 85) u98 98),(R u65 Z32 65)⟩,⟨Z926,Z4352,Z926,Z926⟩,⟨Z1635,(R Z5020 u36 36),Z1635,Z1635⟩,⟨Z2580,Z6869,Z2580,Z2580⟩⟩,⟨⟨(R Z297 u72 72),Z3594,(R (R Z7758 u34 34) u98 98),(R Z297 u72 72)⟩,⟨Z1112,Z4668,Z1112,Z1112⟩,⟨(R u101 Z1939 101),Z5331,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R (R Z2777 u38 38) u56 56),Z7013,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨Z656,Z3822,Z656,Z656⟩,⟨(R (R Z1354 u74 74) u89 89),(R (R Z4784 u8 8) u72 72),(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R u44 (R Z2248 u36 36) 44),Z5596,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨(R u121 Z2931 121),(R (R Z7326 u21 21) u85 85),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z764,(R (R Z4048 u8 8) u72 72),Z764,Z764⟩,⟨Z1518,(R (R Z4869 u8 8) u72 72),Z1518,Z1518⟩,⟨Z2421,Z5817,Z2421,Z2421⟩,⟨Z3194,Z7478,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3384,(R (R Z7620 u21 21) u85 85),(R u1 Z90 1)⟩,⟨(R u91 Z971 91),Z4436,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1658,Z5081,Z1658,Z1658⟩,⟨Z2630,Z6924,Z2630,Z2630⟩⟩,⟨⟨(R u65 Z450 65),Z3651,Z7792,(R u65 Z450 65)⟩,⟨(R Z1143 u85 85),Z4727,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z5387,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2806,Z7062,Z2806,Z2806⟩⟩,⟨⟨Z679,Z3873,Z679,Z679⟩,⟨(R u27 Z1395 27),(R (R Z4801 u8 8) u72 72),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2322 101),(R Z5670 u36 36),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2973 121),(R (R Z7358 u34 34) u98 98),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z784,Z4142,Z784,Z784⟩,⟨Z1538,(R (R Z4891 u8 8) u72 72),Z1538,Z1538⟩,⟨Z2443,Z6765,Z2443,Z2443⟩,⟨Z3219,(R (R Z7497 u21 21) u85 85),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3465,(R (R Z7648 u34 34) u98 98),(R Z162 u8 8)⟩,⟨Z1010,Z4526,Z1010,Z1010⟩,⟨(R Z1814 u103 103),(R Z5117 u36 36),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R (R Z2673 u36 36) u56 56),(R (R Z6949 u34 34) u98 98),(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩⟩,⟨⟨(R u91 Z544 91),Z3742,Z7846,(R u91 Z544 91)⟩,⟨Z1193,(R (R Z4745 u8 8) u72 72),Z1193,Z1193⟩,⟨Z2112,Z5443,Z2112,Z2112⟩,⟨Z2847,Z7113,Z2847,Z2847⟩⟩,⟨⟨Z705,(R (R Z3980 u8 8) u72 72),Z705,Z705⟩,⟨(R u91 Z1430 91),(R (R Z4821 u8 8) u72 72),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2362,Z5751,Z2362,Z2362⟩,⟨(R (R Z3102 u108 108) u123 123),(R (R Z7411 u21 21) u85 85),(R (R Z3102 u108 108) u123 123),(R (R Z3102 u108 108) u123 123)⟩⟩,⟨⟨Z813,(R Z4214 u36 36),Z813,Z813⟩,⟨(R u27 Z1554 27),Z4937,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2469,Z6800,Z2469,Z2469⟩,⟨Z3268,(R (R Z7523 u34 34) u98 98),Z3268,Z3268⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u120 Z3301 120),(R (R Z7577 u21 21) u85 85),(R u65 Z20 65)⟩,⟨Z906,Z4314,Z906,Z906⟩,⟨Z1614,Z4993,Z1614,Z1614⟩,⟨(R u121 Z2532 121),(R (R Z6839 u34 34) u98 98),(R u121 Z2532 121),(R u121 Z2532 121)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3550,(R (R Z7737 u34 34) u98 98),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1037,Z4612,Z1037,Z1037⟩,⟨(R u101 Z1891 101),Z5184,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u37 Z2714 37),(R (R Z6995 u34 34) u98 98),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R Z616 u108 108),Z3792,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u120 Z1236 120),(R (R Z4769 u8 8) u72 72),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R u44 Z2224 44),Z5493,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u120 Z2903 120),(R (R Z7297 u34 34) u98 98),(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨Z739,(R (R Z4021 u8 8) u72 72),Z739,Z739⟩,⟨Z1506,(R (R Z4856 u8 8) u72 72),Z1506,Z1506⟩,⟨Z2398,(R Z5786 u36 36),Z2398,Z2398⟩,⟨Z3172,(R (R Z7450 u34 34) u98 98),Z3172,Z3172⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3352,(R (R (R (R Z7596 u21 21) u34 34) u85 85) u98 98),(R u1 Z36 1)⟩,⟨Z931,Z4364,Z931,Z931⟩,⟨Z1644,Z5026,Z1644,Z1644⟩,⟨(R Z2590 u98 98),Z6877,(R Z2590 u98 98),(R Z2590 u98 98)⟩⟩,⟨⟨(R Z323 u8 8),Z3604,(R (R Z7762 u34 34) u98 98),(R Z323 u8 8)⟩,⟨(R Z1117 u21 21),Z4672,(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨(R u37 Z1960 37),(R Z5363 u36 36),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u120 Z2781 120),Z7024,(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨Z666,Z3830,Z666,Z666⟩,⟨(R (R Z1358 u74 74) u89 89),(R (R Z4788 u8 8) u72 72),(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R u37 Z2285 37),Z5606,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2940 121),(R (R Z7331 u21 21) u85 85),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z770,(R Z4082 u36 36),Z770,Z770⟩,⟨Z1526,(R (R Z4875 u8 8) u72 72),Z1526,Z1526⟩,⟨(R Z2430 u103 103),Z5844,(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3200,Z7482,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3390,(R (R Z7625 u21 21) u85 85),(R u1 Z100 1)⟩,⟨(R u91 Z980 91),Z4460,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5089,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R Z2642 u123 123),Z6931,(R Z2642 u123 123),(R Z2642 u123 123)⟩⟩,⟨⟨(R u10 Z475 10),Z3666,Z7796,(R u10 Z475 10)⟩,⟨Z1147,(R (R Z4733 u8 8) u72 72),Z1147,Z1147⟩,⟨Z2048,Z5400,Z2048,Z2048⟩,⟨(R Z2829 u56 56),(R (R Z7082 u21 21) u85 85),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u10 Z683 10),Z3879,(R u10 Z683 10),(R u10 Z683 10)⟩,⟨(R u27 Z1400 27),(R (R Z4805 u8 8) u72 72),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2342,Z5691,Z2342,Z2342⟩,⟨(R u121 Z2977 121),Z7371,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z793,Z4162,Z793,Z793⟩,⟨Z1542,(R (R Z4903 u8 8) u72 72),Z1542,Z1542⟩,⟨(R u44 Z2447 44),Z6778,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3245,(R (R Z7502 u34 34) u98 98),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3472,Z7661,(R (R Z167 u8 8) u36 36)⟩,⟨Z1014,Z4542,Z1014,Z1014⟩,⟨Z1851,Z5136,Z1851,Z1851⟩,⟨(R u120 Z2680 120),(R (R (R (R Z6961 u21 21) u34 34) u85 85) u98 98),(R u120 Z2680 120),(R u120 Z2680 120)⟩⟩,⟨⟨(R u91 Z554 91),Z3747,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1197 u85 85),(R (R Z4751 u8 8) u72 72),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R (R (R Z2165 u74 74) u98 98) u108 108),Z5462,(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R (R Z2165 u74 74) u98 98) u108 108)⟩,⟨(R u120 Z2887 120),(R (R Z7128 u34 34) u98 98),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z712,(R (R Z3990 u8 8) u72 72),Z712,Z712⟩,⟨(R (R Z1469 u21 21) u25 25),(R (R Z4829 u8 8) u72 72),(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,⟨Z2368,(R Z5755 u36 36),Z2368,Z2368⟩,⟨(R u57 Z3112 57),(R (R Z7417 u21 21) u85 85),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z822,Z4250,Z822,Z822⟩,⟨(R u27 Z1564 27),Z4945,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2476,(R (R Z6806 u21 21) u85 85),Z2476,Z2476⟩,⟨Z3276,(R (R Z7528 u34 34) u98 98),Z3276,Z3276⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3288 u56 56),Z7556,(R u1 Z6 1)⟩,⟨(R Z829 u72 72),Z4264,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u91 Z1580 91),Z4960,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2484 u108 108),(R (R Z6814 u21 21) u85 85),(R Z2484 u108 108),(R Z2484 u108 108)⟩⟩,⟨⟨Z183,Z3508,Z7675,Z183⟩,⟨Z1025,Z4552,Z1025,Z1025⟩,⟨(R Z1867 u98 98),(R Z5151 u36 36),(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R u120 Z2686 120),(R (R Z6967 u21 21) u85 85),(R u120 Z2686 120),(R u120 Z2686 120)⟩⟩,⟨⟨Z565,Z3754,Z565,Z565⟩,⟨Z1202,(R (R Z4756 u8 8) u72 72),Z1202,Z1202⟩,⟨(R u44 Z2175 44),(R Z5467 u36 36),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u120 Z2892 120),(R (R Z7135 u34 34) u98 98),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R Z720 u74 74),(R (R Z4000 u8 8) u72 72),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R (R Z1494 u85 85) u89 89),(R (R Z4838 u8 8) u72 72),(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,⟨Z2376,(R Z5762 u36 36),Z2376,Z2376⟩,⟨(R u121 Z3137 121),(R (R Z7422 u21 21) u85 85),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3306,(R (R Z7584 u21 21) u85 85),(R u65 Z25 65)⟩,⟨Z913,Z4328,Z913,Z913⟩,⟨Z1624,Z5010,Z1624,Z1624⟩,⟨(R Z2562 u34 34),(R (R Z6845 u34 34) u98 98),(R Z2562 u34 34),(R Z2562 u34 34)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3570,(R (R Z7744 u34 34) u98 98),(R (R Z270 u8 8) u38 38)⟩,⟨Z1095,Z4640,Z1095,Z1095⟩,⟨(R u101 Z1901 101),(R Z5268 u36 36),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u101 Z2740 101),(R (R Z7000 u34 34) u98 98),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z643,Z3811,Z643,Z643⟩,⟨(R Z1248 u72 72),(R (R Z4775 u8 8) u72 72),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u44 Z2233 44),Z5508,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u120 Z2908 120),Z7312,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨Z754,(R (R Z4028 u8 8) u72 72),Z754,Z754⟩,⟨Z1511,(R (R (R Z4861 u8 8) u36 36) u72 72),Z1511,Z1511⟩,⟨Z2407,Z5795,Z2407,Z2407⟩,⟨Z3180,Z7457,Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3372,(R (R Z7606 u21 21) u85 85),(R u10 (R u1 Z43 1) 10)⟩,⟨Z936,Z4387,Z936,Z936⟩,⟨Z1651,Z5037,Z1651,Z1651⟩,⟨Z2597,(R (R Z6891 u34 34) u98 98),Z2597,Z2597⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3619,(R (R Z7767 u34 34) u98 98),(R (R Z349 u72 72) u103 103)⟩,⟨Z1136,Z4700,Z1136,Z1136⟩,⟨(R u37 Z1971 37),(R Z5375 u36 36),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u120 Z2791 120),Z7030,(R u120 Z2791 120),(R u120 Z2791 120)⟩⟩,⟨⟨(R u10 Z672 10),Z3859,(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u91 Z1380 91),(R (R Z4793 u8 8) u72 72),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2307 101),Z5619,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z2948 57),Z7339,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z775,Z4114,Z775,Z775⟩,⟨Z1531,(R (R Z4882 u8 8) u72 72),Z1531,Z1531⟩,⟨(R u44 Z2436 44),Z6719,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3205,(R (R Z7489 u21 21) u85 85),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3418,(R (R Z7633 u34 34) u98 98),(R u65 Z118 65)⟩,⟨Z995,Z4504,Z995,Z995⟩,⟨(R Z1786 u36 36),Z5106,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2649,Z6940,Z2649,Z2649⟩⟩,⟨⟨(R u10 Z483 10),Z3691,Z7833,(R u10 Z483 10)⟩,⟨(R Z1170 u21 21),(R (R Z4738 u8 8) u72 72),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u57 Z2076 57),Z5415,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u120 Z2834 120),(R (R Z7096 u21 21) u85 85),(R u120 Z2834 120),(R u120 Z2834 120)⟩⟩,⟨⟨(R u10 Z688 10),Z3886,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R u91 Z1423 91),(R (R Z4812 u8 8) u72 72),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2353 u38 38),Z5723,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 Z2982 121),Z7388,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z802 u8 8),Z4180,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1547,Z4912,Z1547,Z1547⟩,⟨(R u44 Z2452 44),Z6787,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨(R Z3259 u123 123),Z7509,(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3293,(R (R Z7567 u21 21) u85 85),(R u1 Z10 1)⟩,⟨Z883,Z4280,Z883,Z883⟩,⟨(R u91 Z1590 91),Z4968,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u57 Z2490 57),(R (R Z6819 u34 34) u98 98),(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R Z190 u72 72),Z3531,(R (R Z7692 u34 34) u98 98),(R Z190 u72 72)⟩,⟨Z1029,(R Z4572 u36 36),Z1029,Z1029⟩,⟨(R u37 Z1880 37),Z5158,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u120 Z2691 120),(R (R Z6972 u34 34) u98 98),(R u120 Z2691 120),(R u120 Z2691 120)⟩⟩,⟨⟨(R u44 (R u10 Z580 10) 44),Z3775,(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨(R (R Z1224 u8 8) u56 56),(R (R Z4760 u8 8) u72 72),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z2207,Z5475,Z2207,Z2207⟩,⟨(R u120 Z2896 120),Z7151,(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨Z724,(R (R Z4008 u8 8) u72 72),Z724,Z724⟩,⟨(R (R Z1499 u85 85) u89 89),(R (R Z4843 u8 8) u72 72),(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,⟨Z2380,(R Z5768 u36 36),Z2380,Z2380⟩,⟨(R u121 Z3144 121),Z7439,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u120 Z3310 120),(R (R (R (R Z7588 u21 21) u34 34) u85 85) u98 98),(R u65 Z29 65)⟩,⟨Z921,Z4343,Z921,Z921⟩,⟨Z1629,(R Z5014 u36 36),Z1629,Z1629⟩,⟨Z2568,Z6858,Z2568,Z2568⟩⟩,⟨⟨(R Z294 u72 72),Z3579,(R (R Z7755 u34 34) u98 98),(R Z294 u72 72)⟩,⟨Z1109,Z4664,Z1109,Z1109⟩,⟨(R u101 Z1933 101),Z5318,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨Z2771,Z7010,Z2771,Z2771⟩⟩,⟨⟨Z650,Z3818,Z650,Z650⟩,⟨Z1344,(R (R Z4781 u8 8) u72 72),Z1344,Z1344⟩,⟨(R u44 Z2242 44),Z5569,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u57 Z2915 57),(R (R (R (R Z7322 u21 21) u34 34) u85 85) u98 98),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z759,(R (R Z4042 u8 8) u72 72),Z759,Z759⟩,⟨Z1515,(R (R (R Z4866 u8 8) u36 36) u72 72),Z1515,Z1515⟩,⟨Z2415,Z5800,Z2415,Z2415⟩,⟨Z3187,Z7474,Z3187,Z3187⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u98 98),Z3378,(R (R Z7611 u21 21) u85 85),(R (R Z87 u74 74) u98 98)⟩,⟨(R u91 Z964 91),Z4416,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1655,Z5056,Z1655,Z1655⟩,⟨(R Z2618 u59 59),Z6921,(R Z2618 u59 59),(R Z2618 u59 59)⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z3645,Z7786,(R u10 (R u1 Z411 1) 10)⟩,⟨Z1140,Z4723,Z1140,Z1140⟩,⟨Z2011,Z5382,Z2011,Z2011⟩,⟨(R u120 Z2795 120),Z7036,(R u120 Z2795 120),(R u120 Z2795 120)⟩⟩,⟨⟨(R u10 Z676 10),Z3864,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u91 Z1390 91),(R (R Z4798 u8 8) u72 72),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2316 101),Z5655,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z2952 57),(R (R Z7353 u34 34) u98 98),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z780,Z4126,Z780,Z780⟩,⟨Z1535,(R (R Z4887 u8 8) u72 72),Z1535,Z1535⟩,⟨(R u44 Z2440 44),Z6743,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3209,(R (R Z7493 u21 21) u85 85),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3445,(R (R Z7644 u34 34) u98 98),(R u65 Z129 65)⟩,⟨Z1004,(R Z4516 u36 36),Z1004,Z1004⟩,⟨Z1811,Z5113,Z1811,Z1811⟩,⟨(R (R Z2668 u36 36) u56 56),Z6945,(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩⟩,⟨⟨(R u27 Z518 27),Z3724,Z7841,(R u27 Z518 27)⟩,⟨Z1182,(R (R Z4742 u8 8) u72 72),Z1182,Z1182⟩,⟨(R u121 Z2102 121),Z5432,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u120 Z2841 120),(R (R Z7103 u21 21) u85 85),(R u120 Z2841 120),(R u120 Z2841 120)⟩⟩,⟨⟨Z699,(R (R Z3976 u8 8) u72 72),Z699,Z699⟩,⟨(R u91 Z1427 91),(R (R Z4817 u8 8) u72 72),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2358,Z5736,Z2358,Z2358⟩,⟨(R (R Z3099 u108 108) u123 123),Z7395,(R (R Z3099 u108 108) u123 123),(R (R Z3099 u108 108) u123 123)⟩⟩,⟨⟨Z807,Z4204,Z807,Z807⟩,⟨Z1551,Z4922,Z1551,Z1551⟩,⟨Z2463,Z6795,Z2463,Z2463⟩,⟨Z3264,Z7516,Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u120 Z3298 120),(R (R Z7572 u21 21) u85 85),(R u1 Z17 1)⟩,⟨Z901,Z4304,Z901,Z901⟩,⟨(R u91 Z1597 91),Z4988,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u121 Z2523 121),Z6833,(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3546,(R (R Z7696 u34 34) u98 98),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1034,(R Z4588 u36 36),Z1034,Z1034⟩,⟨(R u37 Z1885 37),Z5177,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2700,Z6986,Z2700,Z2700⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z3784,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R u120 Z1231 120),(R (R Z4766 u8 8) u72 72),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R (R Z2219 u108 108) u123 123),Z5489,(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,⟨(R u120 Z2900 120),Z7169,(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨Z729,(R (R Z4016 u8 8) u72 72),Z729,Z729⟩,⟨Z1503,(R (R Z4850 u8 8) u72 72),Z1503,Z1503⟩,⟨Z2388,(R Z5774 u36 36),Z2388,Z2388⟩,⟨Z3158,(R (R Z7447 u34 34) u98 98),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3339,(R (R (R (R Z7593 u21 21) u34 34) u85 85) u98 98),(R u65 Z33 65)⟩,⟨Z927,Z4358,Z927,Z927⟩,⟨Z1640,Z5021,Z1640,Z1640⟩,⟨Z2582,Z6870,Z2582,Z2582⟩⟩,⟨⟨Z298,Z3596,(R (R Z7759 u34 34) u98 98),Z298⟩,⟨Z1113,Z4669,Z1113,Z1113⟩,⟨(R u101 Z1940 101),Z5345,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R Z2778 u38 38),Z7015,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z657,Z3823,Z657,Z657⟩,⟨(R Z1355 u89 89),(R (R Z4785 u8 8) u72 72),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u44 (R Z2249 u36 36) 44),Z5599,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R u121 Z2932 121),(R (R Z7328 u21 21) u85 85),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z765,Z4060,Z765,Z765⟩,⟨Z1519,(R (R Z4870 u8 8) u72 72),Z1519,Z1519⟩,⟨Z2424,Z5818,Z2424,Z2424⟩,⟨Z3196,Z7479,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3385,(R (R Z7621 u21 21) u85 85),(R u1 Z91 1)⟩,⟨(R u91 Z973 91),Z4442,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1659,Z5082,Z1659,Z1659⟩,⟨Z2632,Z6926,Z2632,Z2632⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z3661,Z7793,(R (R Z455 u74 74) u89 89)⟩,⟨(R Z1144 u85 85),Z4728,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z5390,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨Z2817,(R (R Z7069 u21 21) u85 85),Z2817,Z2817⟩⟩,⟨⟨Z680,Z3874,Z680,Z680⟩,⟨(R u27 Z1396 27),(R (R Z4802 u8 8) u72 72),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2325,Z5673,Z2325,Z2325⟩,⟨(R u121 Z2974 121),(R (R Z7359 u34 34) u98 98),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z787,Z4146,Z787,Z787⟩,⟨Z1539,(R (R Z4892 u8 8) u72 72),Z1539,Z1539⟩,⟨Z2444,(R (R Z6766 u21 21) u85 85),Z2444,Z2444⟩,⟨(R Z3233 u59 59),(R (R Z7498 u21 21) u85 85),(R Z3233 u59 59),(R Z3233 u59 59)⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3469,(R (R Z7649 u34 34) u98 98),(R (R Z163 u8 8) u36 36)⟩,⟨Z1011,Z4528,Z1011,Z1011⟩,⟨Z1815,Z5124,Z1815,Z1815⟩,⟨Z2676,Z6953,Z2676,Z2676⟩⟩,⟨⟨(R u91 Z546 91),Z3743,Z7852,(R u91 Z546 91)⟩,⟨Z1194,(R (R Z4748 u8 8) u72 72),Z1194,Z1194⟩,⟨Z2117,Z5452,Z2117,Z2117⟩,⟨Z2850,Z7114,Z2850,Z2850⟩⟩,⟨⟨Z706,(R (R Z3982 u8 8) u72 72),Z706,Z706⟩,⟨Z1446,(R (R Z4823 u8 8) u72 72),Z1446,Z1446⟩,⟨Z2365,Z5752,Z2365,Z2365⟩,⟨(R (R Z3103 u108 108) u123 123),(R (R Z7412 u21 21) u85 85),(R (R Z3103 u108 108) u123 123),(R (R Z3103 u108 108) u123 123)⟩⟩,⟨⟨Z815,Z4220,Z815,Z815⟩,⟨(R u27 Z1558 27),Z4938,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2470,Z6801,Z2470,Z2470⟩,⟨Z3270,(R (R Z7525 u34 34) u98 98),Z3270,Z3270⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3302,(R (R (R (R Z7578 u21 21) u34 34) u85 85) u98 98),(R u65 Z21 65)⟩,⟨Z907,Z4316,Z907,Z907⟩,⟨Z1615,Z5001,Z1615,Z1615⟩,⟨Z2537,(R (R Z6840 u34 34) u98 98),Z2537,Z2537⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3551,(R (R Z7738 u34 34) u98 98),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1038,Z4616,Z1038,Z1038⟩,⟨(R u101 Z1892 101),Z5191,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u101 Z2729 101),(R (R Z6996 u34 34) u98 98),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z3794,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨Z1238,(R (R Z4770 u8 8) u72 72),Z1238,Z1238⟩,⟨(R u44 Z2226 44),Z5494,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u120 Z2904 120),Z7301,(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨Z747,(R (R Z4022 u8 8) u72 72),Z747,Z747⟩,⟨Z1507,(R (R Z4857 u8 8) u72 72),Z1507,Z1507⟩,⟨Z2401,Z5789,Z2401,Z2401⟩,⟨Z3173,(R (R Z7451 u34 34) u98 98),Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3353,(R (R Z7597 u21 21) u85 85),(R u10 (R u1 Z37 1) 10)⟩,⟨Z932,Z4366,Z932,Z932⟩,⟨Z1646,Z5027,Z1646,Z1646⟩,⟨(R Z2591 u98 98),Z6880,(R Z2591 u98 98),(R Z2591 u98 98)⟩⟩,⟨⟨(R Z324 u8 8),Z3613,(R (R Z7763 u34 34) u98 98),(R Z324 u8 8)⟩,⟨Z1132,Z4676,Z1132,Z1132⟩,⟨(R u37 Z1961 37),Z5366,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u120 Z2783 120),Z7025,(R u120 Z2783 120),(R u120 Z2783 120)⟩⟩,⟨⟨Z668,Z3833,Z668,Z668⟩,⟨(R u27 Z1363 27),(R (R (R Z4789 u8 8) u36 36) u72 72),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u37 Z2287 37),(R Z5608 u36 36),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u121 Z2942 121),Z7332,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z771,Z4088,Z771,Z771⟩,⟨Z1527,(R (R Z4876 u8 8) u72 72),Z1527,Z1527⟩,⟨(R Z2432 u103 103),Z5845,(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3201,Z7485,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3412,(R (R Z7626 u21 21) u85 85),(R u1 Z101 1)⟩,⟨(R u91 Z982 91),Z4464,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5090,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2644 u123 123),(R (R Z6933 u21 21) u85 85),(R Z2644 u123 123),(R Z2644 u123 123)⟩⟩,⟨⟨(R u10 Z478 10),Z3668,Z7803,(R u10 Z478 10)⟩,⟨Z1148,(R (R Z4734 u8 8) u72 72),Z1148,Z1148⟩,⟨(R u120 Z2049 120),Z5401,(R u120 Z2049 120),(R u120 Z2049 120)⟩,⟨(R Z2830 u56 56),Z7083,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u10 Z684 10),Z3880,(R u10 Z684 10),(R u10 Z684 10)⟩,⟨(R u27 Z1401 27),(R (R Z4806 u8 8) u72 72),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2345,(R Z5709 u36 36),Z2345,Z2345⟩,⟨(R u121 Z2978 121),Z7373,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z796,Z4163,Z796,Z796⟩,⟨Z1543,Z4904,Z1543,Z1543⟩,⟨(R u44 Z2448 44),Z6779,(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3247,Z7503,Z3247,Z3247⟩⟩⟩,⟨⟨⟨Z175,Z3475,Z7662,Z175⟩,⟨Z1015,Z4544,Z1015,Z1015⟩,⟨Z1854,Z5141,Z1854,Z1854⟩,⟨Z2681,(R (R Z6962 u21 21) u85 85),Z2681,Z2681⟩⟩,⟨⟨(R u91 Z555 91),Z3749,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1198 u85 85),(R (R Z4752 u8 8) u72 72),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R (R (R Z2167 u74 74) u98 98) u108 108),Z5463,(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R (R Z2167 u74 74) u98 98) u108 108)⟩,⟨(R u120 Z2888 120),(R (R Z7131 u34 34) u98 98),(R u120 Z2888 120),(R u120 Z2888 120)⟩⟩,⟨⟨Z713,(R (R Z3992 u8 8) u72 72),Z713,Z713⟩,⟨(R Z1470 u25 25),(R (R Z4830 u8 8) u72 72),(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨Z2369,(R Z5758 u36 36),Z2369,Z2369⟩,⟨(R u57 Z3117 57),(R (R Z7418 u21 21) u85 85),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R Z824 u72 72),Z4254,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u27 Z1565 27),Z4946,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2477,(R (R (R (R Z6808 u21 21) u34 34) u85 85) u98 98),Z2477,Z2477⟩,⟨Z3277,(R (R Z7529 u34 34) u98 98),Z3277,Z3277⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3289 u56 56),Z7558,(R u1 Z7 1)⟩,⟨(R u65 Z859 65),Z4270,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1584 91),Z4963,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2485,(R (R Z6815 u21 21) u85 85),Z2485,Z2485⟩⟩,⟨⟨Z187,Z3510,Z7678,Z187⟩,⟨Z1026,(R Z4556 u36 36),Z1026,Z1026⟩,⟨(R (R Z1868 u98 98) u108 108),(R Z5152 u36 36),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨Z2687,(R (R Z6968 u21 21) u85 85),Z2687,Z2687⟩⟩,⟨⟨(R u10 Z576 10),Z3756,(R u10 Z576 10),(R u10 Z576 10)⟩,⟨Z1203,(R (R Z4757 u8 8) u72 72),Z1203,Z1203⟩,⟨(R u44 Z2179 44),(R Z5470 u36 36),(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨(R u120 Z2893 120),(R (R Z7136 u34 34) u98 98),(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨Z721,(R (R Z4002 u8 8) u72 72),Z721,Z721⟩,⟨(R (R Z1495 u85 85) u89 89),(R (R (R Z4839 u8 8) u36 36) u72 72),(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨Z2377,(R Z5763 u36 36),Z2377,Z2377⟩,⟨(R u121 Z3138 121),(R (R Z7424 u34 34) u98 98),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u120 Z3307 120),(R (R Z7585 u21 21) u85 85),(R u65 Z26 65)⟩,⟨Z914,(R Z4332 u36 36),Z914,Z914⟩,⟨Z1626,Z5011,Z1626,Z1626⟩,⟨Z2563,(R (R Z6846 u34 34) u98 98),Z2563,Z2563⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3572,(R (R Z7745 u34 34) u98 98),(R (R Z271 u8 8) u38 38)⟩,⟨Z1106,Z4652,Z1106,Z1106⟩,⟨(R u101 Z1902 101),Z5278,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R Z2748 u85 85),Z7003,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z645,Z3814,Z645,Z645⟩,⟨(R u10 Z1321 10),(R (R Z4776 u8 8) u72 72),(R u10 Z1321 10),(R u10 Z1321 10)⟩,⟨(R u44 Z2235 44),Z5535,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u120 Z2909 120),Z7315,(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨Z755,(R (R Z4032 u8 8) u72 72),Z755,Z755⟩,⟨Z1512,(R (R (R Z4862 u8 8) u36 36) u72 72),Z1512,Z1512⟩,⟨Z2411,Z5796,Z2411,Z2411⟩,⟨Z3181,Z7458,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3373,(R (R Z7607 u21 21) u85 85),(R u65 Z62 65)⟩,⟨(R u27 Z941 27),Z4396,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1652,Z5039,Z1652,Z1652⟩,⟨Z2600,Z6917,Z2600,Z2600⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3620,(R (R Z7768 u34 34) u98 98),(R (R Z350 u72 72) u103 103)⟩,⟨Z1137,Z4704,Z1137,Z1137⟩,⟨(R u37 Z1972 37),(R Z5376 u36 36),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u120 Z2792 120),Z7032,(R u120 Z2792 120),(R u120 Z2792 120)⟩⟩,⟨⟨Z673,Z3860,Z673,Z673⟩,⟨(R u91 Z1381 91),(R (R Z4794 u8 8) u72 72),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2310 101),Z5625,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z2949 57),(R (R Z7343 u34 34) u98 98),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z776,Z4116,Z776,Z776⟩,⟨Z1532,(R (R Z4883 u8 8) u72 72),Z1532,Z1532⟩,⟨Z2437,(R (R Z6721 u34 34) u98 98),Z2437,Z2437⟩,⟨Z3206,(R (R Z7490 u21 21) u85 85),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3420,Z7637,(R u65 Z125 65)⟩,⟨Z1001,Z4506,Z1001,Z1001⟩,⟨(R Z1787 u36 36),Z5107,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2651,Z6941,Z2651,Z2651⟩⟩,⟨⟨(R u10 Z484 10),Z3692,Z7835,(R u10 Z484 10)⟩,⟨(R Z1174 u21 21),(R (R Z4739 u8 8) u72 72),(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u121 Z2093 121),Z5416,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u120 Z2836 120),(R (R (R (R Z7097 u21 21) u34 34) u85 85) u98 98),(R u120 Z2836 120),(R u120 Z2836 120)⟩⟩,⟨⟨(R u10 Z689 10),Z3888,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u91 Z1424 91),(R (R Z4814 u8 8) u72 72),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2354 u38 38),Z5730,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z2998,Z7390,Z2998,Z2998⟩⟩,⟨⟨(R Z803 u8 8),Z4182,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1548,Z4913,Z1548,Z1548⟩,⟨(R u44 Z2453 44),Z6792,(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨(R Z3260 u123 123),Z7510,(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3294,(R (R (R (R Z7568 u21 21) u34 34) u85 85) u98 98),(R u1 Z11 1)⟩,⟨Z894,Z4286,Z894,Z894⟩,⟨(R u91 Z1591 91),Z4970,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u57 Z2497 57),Z6823,(R u57 Z2497 57),(R u57 Z2497 57)⟩⟩,⟨⟨Z191,Z3539,(R (R Z7693 u34 34) u98 98),Z191⟩,⟨Z1030,(R Z4580 u36 36),Z1030,Z1030⟩,⟨(R u37 Z1881 37),Z5172,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u120 Z2692 120),Z6976,(R u120 Z2692 120),(R u120 Z2692 120)⟩⟩,⟨⟨(R u44 Z583 44),Z3776,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R (R Z1225 u8 8) u56 56),(R (R Z4761 u8 8) u72 72),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z2211,Z5478,Z2211,Z2211⟩,⟨(R u120 Z2897 120),Z7158,(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨Z726,(R (R (R Z4010 u8 8) u36 36) u72 72),Z726,Z726⟩,⟨Z1500,(R (R Z4846 u8 8) u72 72),Z1500,Z1500⟩,⟨Z2381,(R Z5769 u36 36),Z2381,Z2381⟩,⟨(R u121 Z3149 121),Z7440,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3313,(R (R (R (R Z7589 u21 21) u34 34) u85 85) u98 98),(R u65 Z30 65)⟩,⟨Z923,Z4344,Z923,Z923⟩,⟨Z1630,(R Z5018 u36 36),Z1630,Z1630⟩,⟨Z2574,Z6859,Z2574,Z2574⟩⟩,⟨⟨(R Z295 u72 72),Z3589,(R (R Z7756 u34 34) u98 98),(R Z295 u72 72)⟩,⟨Z1110,Z4666,Z1110,Z1110⟩,⟨(R u101 Z1934 101),Z5320,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R (R Z2774 u38 38) u56 56),Z7011,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨Z651,Z3820,Z651,Z651⟩,⟨Z1348,(R (R Z4782 u8 8) u72 72),Z1348,Z1348⟩,⟨(R u44 (R Z2244 u36 36) 44),Z5587,(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨(R u57 Z2923 57),(R (R Z7323 u21 21) u85 85),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z760,(R (R Z4044 u8 8) u72 72),Z760,Z760⟩,⟨Z1516,(R (R (R Z4867 u8 8) u36 36) u72 72),Z1516,Z1516⟩,⟨Z2418,Z5801,Z2418,Z2418⟩,⟨Z3192,Z7475,Z3192,Z3192⟩⟩⟩,⟨⟨⟨Z88,Z3380,(R (R Z7618 u21 21) u85 85),Z88⟩,⟨(R u91 Z967 91),Z4424,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1656,Z5074,Z1656,Z1656⟩,⟨Z2623,(R (R Z6922 u34 34) u98 98),Z2623,Z2623⟩⟩,⟨⟨(R u65 Z443 65),Z3647,Z7787,(R u65 Z443 65)⟩,⟨Z1141,Z4724,Z1141,Z1141⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),Z5383,(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨Z2796,Z7056,Z2796,Z2796⟩⟩,⟨⟨(R u10 Z677 10),Z3866,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R Z4799 u8 8) u72 72),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R u101 Z2317 101),Z5656,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z2953 57),(R (R Z7356 u34 34) u98 98),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z781,Z4130,Z781,Z781⟩,⟨Z1536,(R (R Z4888 u8 8) u72 72),Z1536,Z1536⟩,⟨(R u44 Z2441 44),Z6744,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3210,(R (R Z7495 u21 21) u85 85),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3446,(R (R Z7646 u34 34) u98 98),(R u65 Z130 65)⟩,⟨Z1005,Z4520,Z1005,Z1005⟩,⟨(R Z1812 u103 103),Z5115,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R (R Z2670 u36 36) u56 56),(R (R Z6946 u21 21) u85 85),(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩⟩,⟨⟨(R u27 Z531 27),Z3727,Z7842,(R u27 Z531 27)⟩,⟨Z1183,(R (R Z4743 u8 8) u72 72),Z1183,Z1183⟩,⟨(R u121 Z2106 121),Z5436,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2843,(R (R Z7104 u21 21) u85 85),Z2843,Z2843⟩⟩,⟨⟨Z700,(R (R Z3978 u8 8) u72 72),Z700,Z700⟩,⟨(R u91 Z1428 91),(R (R Z4818 u8 8) u72 72),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2359,Z5737,Z2359,Z2359⟩,⟨(R Z3100 u123 123),(R (R Z7398 u21 21) u85 85),(R Z3100 u123 123),(R Z3100 u123 123)⟩⟩,⟨⟨Z809,Z4206,Z809,Z809⟩,⟨Z1552,(R Z4927 u36 36),Z1552,Z1552⟩,⟨Z2464,(R (R Z6796 u34 34) u98 98),Z2464,Z2464⟩,⟨Z3265,Z7519,Z3265,Z3265⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u120 Z3299 120),(R (R Z7574 u21 21) u85 85),(R u1 Z18 1)⟩,⟨Z904,Z4308,Z904,Z904⟩,⟨(R u91 Z1598 91),Z4990,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u121 Z2525 121),Z6835,(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3547,(R (R Z7735 u34 34) u98 98),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1035,Z4592,Z1035,Z1035⟩,⟨(R (R u37 Z1888 37) u38 38),Z5178,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u37 Z2703 37),(R (R Z6992 u34 34) u98 98),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z3786,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨Z1232,(R (R Z4767 u8 8) u72 72),Z1232,Z1232⟩,⟨(R (R Z2220 u108 108) u123 123),Z5491,(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,⟨(R u120 Z2901 120),(R (R Z7294 u21 21) u85 85),(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨Z732,(R (R Z4018 u8 8) u72 72),Z732,Z732⟩,⟨Z1504,(R (R Z4851 u8 8) u72 72),Z1504,Z1504⟩,⟨Z2389,(R Z5776 u36 36),Z2389,Z2389⟩,⟨Z3160,(R (R Z7448 u34 34) u98 98),Z3160,Z3160⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3341,(R (R (R (R Z7594 u21 21) u34 34) u85 85) u98 98),(R u65 Z34 65)⟩,⟨Z929,Z4360,Z929,Z929⟩,⟨Z1642,Z5022,Z1642,Z1642⟩,⟨Z2585,Z6873,Z2585,Z2585⟩⟩,⟨⟨Z300,Z3599,(R (R Z7760 u34 34) u98 98),Z300⟩,⟨Z1114,Z4670,Z1114,Z1114⟩,⟨(R u101 Z1941 101),Z5354,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R (R Z2779 u38 38) u56 56),Z7022,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨Z660,Z3824,Z660,Z660⟩,⟨(R (R Z1356 u74 74) u89 89),(R (R Z4786 u8 8) u72 72),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2276,Z5600,Z2276,Z2276⟩,⟨(R u121 Z2933 121),(R (R Z7329 u21 21) u85 85),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z766,Z4080,Z766,Z766⟩,⟨Z1520,(R (R Z4873 u8 8) u72 72),Z1520,Z1520⟩,⟨Z2427,Z5820,Z2427,Z2427⟩,⟨Z3198,Z7480,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3386,(R (R Z7622 u21 21) u85 85),(R u1 Z92 1)⟩,⟨(R u91 Z977 91),Z4444,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5083,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2639,Z6928,Z2639,Z2639⟩⟩,⟨⟨(R u10 Z471 10),Z3663,Z7794,(R u10 Z471 10)⟩,⟨(R Z1145 u85 85),Z4730,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),Z5394,(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,⟨Z2824,Z7071,Z2824,Z2824⟩⟩,⟨⟨Z681,Z3875,Z681,Z681⟩,⟨(R u27 Z1398 27),(R (R (R Z4803 u8 8) u36 36) u72 72),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2329,Z5674,Z2329,Z2329⟩,⟨(R u121 Z2975 121),(R (R Z7360 u34 34) u98 98),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z789,Z4154,Z789,Z789⟩,⟨Z1540,(R (R Z4901 u8 8) u72 72),Z1540,Z1540⟩,⟨Z2445,(R (R Z6769 u34 34) u98 98),Z2445,Z2445⟩,⟨(R Z3234 u59 59),(R (R Z7499 u21 21) u85 85),(R Z3234 u59 59),(R Z3234 u59 59)⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3470,(R (R Z7650 u34 34) u98 98),(R (R Z164 u8 8) u36 36)⟩,⟨Z1012,Z4532,Z1012,Z1012⟩,⟨(R Z1817 u103 103),Z5125,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u120 Z2678 120),(R (R Z6959 u21 21) u85 85),(R u120 Z2678 120),(R u120 Z2678 120)⟩⟩,⟨⟨(R u91 Z548 91),Z3745,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1195 u85 85),(R (R Z4749 u8 8) u72 72),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u44 (R u10 Z2130 10) 44),Z5457,(R u44 (R u10 Z2130 10) 44),(R u44 (R u10 Z2130 10) 44)⟩,⟨(R Z2858 u103 103),(R (R Z7118 u34 34) u98 98),(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨Z707,(R (R Z3986 u8 8) u72 72),Z707,Z707⟩,⟨Z1447,(R (R Z4826 u8 8) u72 72),Z1447,Z1447⟩,⟨Z2366,(R Z5753 u36 36),Z2366,Z2366⟩,⟨Z3105,(R (R (R (R Z7413 u21 21) u34 34) u85 85) u98 98),Z3105,Z3105⟩⟩,⟨⟨Z816,Z4226,Z816,Z816⟩,⟨(R u27 Z1559 27),Z4943,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2471,Z6803,Z2471,Z2471⟩,⟨Z3271,(R (R Z7526 u34 34) u98 98),Z3271,Z3271⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3303,(R (R Z7580 u21 21) u85 85),(R u65 Z22 65)⟩,⟨Z909,Z4320,Z909,Z909⟩,⟨Z1620,(R Z5002 u36 36),Z1620,Z1620⟩,⟨Z2541,(R (R Z6842 u34 34) u98 98),Z2541,Z2541⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3563,(R (R Z7739 u34 34) u98 98),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1039,Z4620,Z1039,Z1039⟩,⟨(R u101 Z1893 101),Z5199,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u101 Z2732 101),(R (R Z6997 u34 34) u98 98),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z618,Z3795,Z618,Z618⟩,⟨(R u120 Z1240 120),(R (R Z4771 u8 8) u72 72),(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨(R u44 Z2227 44),Z5496,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u120 Z2905 120),Z7303,(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨Z751,(R (R Z4023 u8 8) u72 72),Z751,Z751⟩,⟨Z1508,(R (R Z4858 u8 8) u72 72),Z1508,Z1508⟩,⟨Z2403,Z5790,Z2403,Z2403⟩,⟨Z3174,(R (R Z7452 u34 34) u98 98),Z3174,Z3174⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3355,(R (R Z7601 u21 21) u85 85),(R u1 Z38 1)⟩,⟨Z933,Z4368,Z933,Z933⟩,⟨Z1647,Z5028,Z1647,Z1647⟩,⟨(R Z2592 u98 98),Z6881,(R Z2592 u98 98),(R Z2592 u98 98)⟩⟩,⟨⟨Z326,Z3614,(R (R Z7764 u34 34) u98 98),Z326⟩,⟨Z1133,Z4684,Z1133,Z1133⟩,⟨(R u37 Z1962 37),Z5370,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2784,Z7026,Z2784,Z2784⟩⟩,⟨⟨Z669,Z3841,Z669,Z669⟩,⟨(R u27 Z1364 27),(R (R Z4790 u8 8) u72 72),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u37 Z2290 37),(R Z5610 u36 36),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R Z7333 u34 34) u98 98),(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩⟩,⟨⟨Z772,Z4092,Z772,Z772⟩,⟨Z1528,(R (R Z4877 u8 8) u72 72),Z1528,Z1528⟩,⟨(R Z2433 u103 103),Z5850,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3202,Z7486,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3413,(R (R Z7629 u21 21) u85 85),(R u65 Z115 65)⟩,⟨Z985,Z4468,Z985,Z985⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5091,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2645 u123 123),Z6935,(R Z2645 u123 123),(R Z2645 u123 123)⟩⟩,⟨⟨(R u10 Z480 10),Z3670,Z7807,(R u10 Z480 10)⟩,⟨Z1154,(R (R Z4735 u8 8) u72 72),Z1154,Z1154⟩,⟨(R u120 Z2051 120),Z5402,(R u120 Z2051 120),(R u120 Z2051 120)⟩,⟨(R Z2831 u56 56),(R (R Z7085 u34 34) u98 98),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨Z685,Z3881,Z685,Z685⟩,⟨(R u27 Z1403 27),(R (R Z4807 u8 8) u72 72),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2348,(R Z5710 u36 36),Z2348,Z2348⟩,⟨(R u121 Z2979 121),Z7376,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z798 u8 8),Z4164,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1544,Z4907,Z1544,Z1544⟩,⟨Z2449,(R (R Z6780 u21 21) u85 85),Z2449,Z2449⟩,⟨Z3251,Z7504,Z3251,Z3251⟩⟩⟩,⟨⟨⟨Z176,Z3489,Z7663,Z176⟩,⟨Z1016,Z4546,Z1016,Z1016⟩,⟨Z1863,Z5145,Z1863,Z1863⟩,⟨Z2683,(R (R Z6963 u21 21) u85 85),Z2683,Z2683⟩⟩,⟨⟨(R u91 Z557 91),Z3750,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1199,(R (R Z4753 u8 8) u72 72),Z1199,Z1199⟩,⟨(R (R Z2168 u74 74) u98 98),(R Z5464 u36 36),(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,⟨(R u120 Z2889 120),(R (R Z7132 u34 34) u98 98),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨Z717,(R (R Z3994 u8 8) u72 72),Z717,Z717⟩,⟨Z1476,(R (R Z4831 u8 8) u72 72),Z1476,Z1476⟩,⟨Z2371,(R Z5759 u36 36),Z2371,Z2371⟩,⟨(R u57 Z3118 57),(R (R Z7419 u21 21) u85 85),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z825 u72 72),Z4256,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u27 Z1566 27),(R Z4956 u36 36),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2481,(R (R Z6810 u21 21) u85 85),Z2481,Z2481⟩,⟨Z3280,(R (R Z7530 u34 34) u98 98),Z3280,Z3280⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37591 ok37591)
