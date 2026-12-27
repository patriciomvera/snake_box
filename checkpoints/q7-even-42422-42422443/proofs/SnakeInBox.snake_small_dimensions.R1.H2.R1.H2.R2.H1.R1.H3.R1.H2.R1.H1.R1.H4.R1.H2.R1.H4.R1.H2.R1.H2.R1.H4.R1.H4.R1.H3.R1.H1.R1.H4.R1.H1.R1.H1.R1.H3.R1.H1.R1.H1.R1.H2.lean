import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s28747 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162479) (lf 57349) (lf 57349)) (node (lf 90068884532267570048622602) (lf 98417028759584) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14430150867) (lf 792723697592254500) (lf 14430150867) (lf 14430150867)) (lf 140203773485231)) (node (node (lf 2080497671) (lf 1144021519011135528) (lf 2080497671) (lf 2080497671)) (node (lf 134702591025317) (lf 107762474844186) (lf 134702591025317) (lf 134702591025317)) (lf 16711753881) (lf 16980599003)) (node (node (lf 10404224882845061103626) (lf 15302418532) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 8523341871) (lf 130855172161606) (lf 8523341871) (lf 8523341871)) (lf 70925010313297) (lf 141304224751809)) (node (node (lf 106113677910169) (lf 123158724870216) (lf 106113677910169) (lf 106113677910169)) (node (lf 8486430125394151096454) (lf 9445723834631716569100) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1071983720075411622) (lf 3424567))) (node (node (node (lf 1335429) (lf 3424633) (lf 1335429) (lf 1335429)) (node (lf 61026184060967) (lf 81373255860236) (lf 61026184060967) (lf 61026184060967)) (node (lf 12544308438262509879316) (lf 882802288551657514) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 2056371)) (node (node (lf 5436088333) (lf 1008905281906409524) (lf 5436088333) (lf 5436088333)) (node (lf 1564839) (lf 122056528871456) (lf 1564839) (lf 1564839)) (lf 16846135515) (lf 16980599005)) (node (node (lf 1810587) (lf 1144052856904466556) (lf 1810587) (lf 1810587)) (node (lf 11806492703664705503264) (lf 140752387571806) (lf 11806492703664705503264) (lf 11806492703664705503264)) (lf 15504007331) (lf 3514795)) (node (node (lf 88253503491431971867082756) (lf 136354743648356) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 876623) (lf 891790796914212878) (lf 876623) (lf 876623)) (lf 128108608659625) (lf 3342661))) (node (node (node (lf 4630618117) (lf 864774700667502616) (lf 4630618117) (lf 4630618117)) (node (lf 1071961176731410574) (lf 84671925010446) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 52232641470535) (lf 990888681219424304) (lf 52232641470535) (lf 52232641470535)) (lf 16712114389)) (node (node (lf 10182981059645083369476) (lf 13087801408) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12416622761) (lf 11811553322) (lf 12416622761) (lf 12416622761)) (lf 1567320846489067604) (lf 141304358985967)) (node (node (lf 52228882915343) (lf 1026919677798285356) (lf 52228882915343) (lf 52228882915343)) (node (lf 9445602264933327044768) (lf 8781370831999322030092) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 125909316706469) (lf 3408153)) (node (node (lf 6912598055) (lf 10737836064) (lf 6912598055) (lf 6912598055)) (node (lf 1925259) (lf 1071938082557263892) (lf 1925259) (lf 1925259)) (lf 7315742763) (lf 3293521))) (node (node (node (lf 11208351879) (lf 10604339230) (lf 11208351879) (lf 11208351879)) (node (lf 12886352046) (lf 90169885884436) (lf 12886352046) (lf 12886352046)) (node (lf 16711868629) (lf 1044943972181082182) (lf 16711868629) (lf 16711868629)) (lf 13872496543863466164280)) (node (node (lf 14429642887) (lf 14228217940) (lf 14429642887) (lf 14429642887)) (node (lf 1126004372998078618) (lf 129754184122416) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 140202699612375) (lf 70927023841345)) (node (node (lf 8191210140627843104918) (lf 1144050653250650156) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8412670172896167502018) (lf 882782498147827724) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 9003074085041038983332) (lf 3162411)) (node (node (lf 128104447402149) (lf 655411) (lf 128104447402149) (lf 128104447402149)) (node (lf 7449862223) (lf 792721500716531744) (lf 7449862223) (lf 7449862223)) (lf 1639378441399468076) (lf 3342685)))) (node (node (node (node (lf 548869) (lf 3285391) (lf 548869) (lf 548869)) (node (lf 59926672416811) (lf 12013142058) (lf 59926672416811) (lf 59926672416811)) (node (lf 14430134419) (lf 1153011673150603300) (lf 14430134419) (lf 14430134419)) (lf 1144045712696983726)) (node (node (lf 783713206178758790) (lf 1138732) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 516153) (lf 122056126218266) (lf 516153) (lf 516153)) (lf 1117010369560772760) (lf 9372081034554964132026)) (node (node (lf 12550660251) (lf 15436177510) (lf 12550660251) (lf 12550660251)) (node (lf 12819325103) (lf 15570108496) (lf 12819325103) (lf 12819325103)) (lf 15101321437) (lf 9482770506747171569856)) (node (node (lf 1008911880453079192) (lf 139651399532616) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 44535120453701) (lf 8781695091172493295628) (lf 44535120453701) (lf 44535120453701)) (lf 66527500755017) (lf 3440955))) (node (node (node (lf 1335431) (lf 3539321) (lf 1335431) (lf 1335431)) (node (lf 61026049810447) (lf 9395585036) (lf 61026049810447) (lf 61026049810447)) (node (lf 14295916693) (lf 107757508788266) (lf 14295916693) (lf 14295916693)) (lf 1126034062429536434)) (node (node (lf 5570207763) (lf 13087703092) (lf 5570207763) (lf 5570207763)) (node (lf 1515577) (lf 140748226822176) (lf 1515577) (lf 1515577)) (lf 14698569883) (lf 17249050861)) (node (node (lf 14832377997) (lf 139648178307096) (lf 14832377997) (lf 14832377997)) (node (lf 106115691323553) (lf 130857722298476) (lf 106115691323553) (lf 106115691323553)) (lf 59930162520133) (lf 3195149)) (node (node (lf 125906229469349) (lf 139653412798566) (lf 125906229469349) (lf 125906229469349)) (node (lf 1679555) (lf 720657309608706068) (lf 1679555) (lf 1679555)) (lf 136904835899561) (lf 3293511))) (node (node (node (lf 10000375941) (lf 1026904287253135384) (lf 10000375941) (lf 10000375941)) (node (lf 35737416622121) (lf 96766553096206) (lf 35737416622121) (lf 35737416622121)) (node (lf 14967038163) (lf 1071953475720052784) (lf 14967038163) (lf 14967038163)) (lf 16980549813)) (node (node (lf 1237015) (lf 963880280748900424) (lf 1237015) (lf 1237015)) (node (lf 16711688377) (lf 14764703786) (lf 16711688377) (lf 16711688377)) (lf 9298167940976811344076) (lf 141304358756543)) (node (node (lf 88521357582479) (lf 1144019866924613676) (lf 88521357582479) (lf 88521357582479)) (node (lf 811075) (lf 7231862344203410636812) (lf 811075) (lf 811075)) (lf 134705812644037) (lf 3162395)) (node (node (lf 15503515811) (lf 12013830180) (lf 15503515811) (lf 15503515811)) (node (lf 13758931085) (lf 84667764391962) (lf 13758931085) (lf 13758931085)) (lf 16040960235) (lf 3539285))) (node (node (node (lf 891803995751956615) (lf 810740301231980584) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 483379) (lf 108861583835156) (lf 483379) (lf 483379)) (node (lf 15101255833) (lf 999920069864292432) (lf 15101255833) (lf 15101255833)) (lf 17249018089)) (node (node (lf 31338296188949) (lf 1144030866671910996) (lf 31338296188949) (lf 31338296188949)) (node (lf 2072763) (lf 13153992772) (lf 2072763) (lf 2072763)) (lf 8265145767599913156766) (lf 70926889590881)) (node (node (lf 2214846489) (lf 123157382692916) (lf 2214846489) (lf 2214846489)) (node (lf 8412670172895966150788) (lf 8117459182130410602508) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 108203214782563847118798886) (lf 3326251)) (node (node (lf 128105521160357) (lf 14765416540) (lf 128105521160357) (lf 128105521160357)) (node (lf 16040714439) (lf 8781532972581023940640) (lf 16040714439) (lf 16040714439)) (lf 138554371817700) (lf 3293535)))) (node (node (node (node (lf 548871) (lf 3359091) (lf 548871) (lf 548871)) (node (lf 26941055082509) (lf 107764152664132) (lf 26941055082509) (lf 26941055082509)) (node (lf 51132995625029) (lf 8117450188125295378468) (lf 51132995625029) (lf 51132995625029)) (lf 9372022478413690945710)) (node (node (lf 7600842271574514024582) (lf 139646432993324) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 93696104730989123072213014) (lf 140747824168986) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 6376104027) (lf 68727732019293)) (node (node (lf 10805797005) (lf 16644595832) (lf 10805797005) (lf 10805797005)) (node (lf 17114325151) (lf 122060555403356) (lf 17114325151) (lf 17114325151)) (lf 141302345490593) (lf 3162371)) (node (node (lf 15235063971) (lf 139652204838996) (lf 15235063971) (lf 15235063971)) (node (lf 1477224663142154308) (lf 7231916388498450808846) (lf 1477224663142154308) (lf 1477224663142154308)) (lf 66527500738601) (lf 3440961))) (node (node (node (lf 1597579) (lf 3359103) (lf 1597579) (lf 1597579)) (node (lf 105015240155279) (lf 9395896332) (lf 105015240155279) (lf 105015240155279)) (node (lf 16443482325) (lf 122052099571754) (lf 16443482325) (lf 16443482325)) (lf 8121131061)) (node (node (lf 10403111059) (lf 12483387450) (lf 10403111059) (lf 10403111059)) (node (lf 8120639541) (lf 108862657576996) (lf 8120639541) (lf 8120639541)) (lf 53332555817045) (lf 16980549853)) (node (node (lf 1810581) (lf 105564391079976) (lf 1810581) (lf 1810581)) (node (lf 12953526433) (lf 7305550241306580729868) (lf 12953526433) (lf 12953526433)) (lf 64328745918533) (lf 3326221)) (node (node (lf 1026919682362613922) (lf 9395658764) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 1695939) (lf 8117306064141126238228) (lf 1695939) (lf 1695939)) (lf 1049465172316979368) (lf 3244363))) (node (node (node (lf 13221666949) (lf 1144021517937393688) (lf 13221666949) (lf 13221666949)) (node (lf 3288703017) (lf 120955809267726) (lf 3288703017) (lf 3288703017)) (node (lf 14967038103) (lf 990899676335702084) (lf 14967038103) (lf 14967038103)) (lf 991351)) (node (node (lf 10268893331) (lf 13422911560) (lf 10268893331) (lf 10268893331)) (node (lf 9150449853405299277976) (lf 15972810794) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 69825364451415) (lf 1153061709118554334)) (node (node (lf 122608365609119) (lf 14362001452) (lf 122608365609119) (lf 122608365609119)) (node (lf 1859779) (lf 882782497342308364) (lf 1859779) (lf 1859779)) (lf 134706081079461) (lf 3293467)) (node (node (lf 1384489) (lf 974890) (lf 1384489) (lf 1384489)) (node (lf 1062970472097415308) (lf 8191246166121964421146) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 16846282987) (lf 3490135))) (node (node (node (lf 352267) (lf 954855489308098600) (lf 352267) (lf 352267)) (node (lf 1466515) (lf 127553281785876) (lf 1466515) (lf 1466515)) (node (lf 15101239497) (lf 1071978764487606352) (lf 15101239497) (lf 15101239497)) (lf 1153058410180968632)) (node (node (lf 1261038684137005076) (lf 1026943869671735392) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 2072757) (lf 129755526299716) (lf 2072757) (lf 2072757)) (lf 9371950412022486253726) (lf 14167680482238421467232)) (node (node (lf 6509830175) (lf 109964048269376) (lf 6509830175) (lf 6509830175)) (node (lf 98531217821735768226848834) (lf 990868890010124300) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 131407277777063) (lf 3375413)) (node (node (lf 1044931881915957412) (lf 15839158380) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 16040714383) (lf 990879885126402080) (lf 16040714383) (lf 16040714383)) (lf 138554371768524) (lf 3359079)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539315) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11068532859376786243596) (lf 127555362160720) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 51132995510293) (lf 999889283538616356) (lf 51132995510293) (lf 51132995510293)) (lf 2007251)) (node (node (lf 3288604687) (lf 864790093830291508) (lf 3288604687) (lf 3288604687)) (node (lf 1515671) (lf 107762877497376) (lf 1515671) (lf 1515671)) (lf 8255135771) (lf 141304224768221)) (node (node (lf 1269909) (lf 17046790270) (lf 1269909) (lf 1269909)) (node (lf 70922862469153) (lf 140752253354076) (lf 70922862469153) (lf 70922862469153)) (lf 1153045214564941984) (lf 3318163)) (node (node (lf 29140078370853) (lf 136354475212896) (lf 29140078370853) (lf 29140078370853)) (node (lf 15638012101) (lf 882783597659455502) (lf 15638012101) (lf 15638012101)) (lf 13282128667113555558440) (lf 3195205))) (node (node (node (lf 7158066364012550996100) (lf 3309953) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 131404458745999) (lf 129751768203276) (lf 131404458745999) (lf 131404458745999)) (node (lf 134705007206597) (lf 8560172052492199690288) (lf 134705007206597) (lf 134705007206597)) (lf 7852564533)) (node (node (lf 1220629) (lf 1008911878976176192) (lf 1220629) (lf 1220629)) (node (lf 3825541145) (lf 127554355527716) (lf 3825541145) (lf 3825541145)) (lf 12839492374438441861204) (lf 70927023726687)) (node (node (lf 18144022454287) (lf 125355600674856) (lf 18144022454287) (lf 18144022454287)) (node (lf 106115288670369) (lf 9445399575458545303564) (lf 106115288670369) (lf 106115288670369)) (lf 128108474425541) (lf 3227925)) (node (node (lf 1026919682362613892) (lf 12013649934) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1794243) (lf 990873288056635412) (lf 1794243) (lf 1794243)) (lf 1925227) (lf 3178833))) (node (node (node (lf 4764852231) (lf 864777999202385950) (lf 4764852231) (lf 4764852231)) (node (lf 106114751783081) (lf 130851414065166) (lf 106114751783081) (lf 106114751783081)) (node (lf 118211661586583) (lf 1071964470836330564) (lf 118211661586583) (lf 118211661586583)) (lf 2039929)) (node (node (lf 10671546515) (lf 1144024269602144328) (lf 10671546515) (lf 10671546515)) (node (lf 11585104751532957909034) (lf 11811815472) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 105785658228184424664121374) (lf 1148555359906676926)) (node (node (lf 122606218043535) (lf 16643981356) (lf 122606218043535) (lf 122606218043535)) (node (lf 11953940559313576148996) (lf 7231916387398939181068) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 9003074085041039229092) (lf 3309861)) (node (node (lf 10920940896786378440740) (lf 13154803780) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 5436465167) (lf 1153006175592775706) (lf 5436465167) (lf 5436465167)) (lf 1639378441399517284) (lf 3195229))) (node (node (node (lf 1155085) (lf 11274838056) (lf 1155085) (lf 1155085)) (node (lf 93091568007182266614972436) (lf 87971265249306) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 16711852185) (lf 8523833435)) (node (node (lf 12416393365) (lf 15033983072) (lf 12416393365) (lf 12416393365)) (node (lf 4362592303) (lf 120959567364166) (lf 4362592303) (lf 4362592303)) (lf 53332690051105) (lf 141304359002305)) (node (node (lf 6510092321) (lf 138551351017536) (lf 6510092321) (lf 6510092321)) (node (lf 127008023060679) (lf 1071933684510752780) (lf 127008023060679) (lf 127008023060679)) (lf 1071984270166999238) (lf 3506485)) (node (node (lf 32438747504683) (lf 98415686270988) (lf 32438747504683) (lf 32438747504683)) (node (lf 1513262256791076936) (lf 8191345248612301635616) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 13503584176538449985582) (lf 3244397))))) (node (node (node (node (node (lf 90117) (lf 3211631) (lf 90117) (lf 90117)) (node (lf 90068884532266470469812234) (lf 98417296883748) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 14698586323) (lf 882795691481841700) (lf 14698586323) (lf 14698586323)) (lf 140203773452463)) (node (node (lf 3154370575) (lf 105557613084716) (lf 3154370575) (lf 3154370575)) (node (lf 12148056213) (lf 108861986488346) (lf 12148056213) (lf 12148056213)) (lf 1117015867253227720) (lf 17114816747)) (node (node (lf 10404368998033136959498) (lf 1117018065000661092) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12953575599) (lf 140750776959046) (lf 12953575599) (lf 12953575599)) (lf 53332555735073) (lf 141304224555201)) (node (node (lf 12953329817) (lf 125357748158536) (lf 12953329817) (lf 12953329817)) (node (lf 8486466154191170060422) (lf 8560289126291302236172) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1908841) (lf 3506487))) (node (node (node (lf 1597573) (lf 3449251) (lf 1597573) (lf 1597573)) (node (lf 61026184060943) (lf 84671790792716) (lf 61026184060943) (lf 61026184060943)) (node (lf 12544308434414017740820) (lf 96762392346666) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 1859795)) (node (node (lf 5436219405) (lf 1026919680415924276) (lf 5436219405) (lf 5436219405)) (node (lf 1564823) (lf 127554087092256) (lf 1564823) (lf 1564823)) (lf 14967070931) (lf 141304224719085)) (node (node (lf 10805747853) (lf 1026904284635430936) (lf 10805747853) (lf 10805747853)) (node (lf 11806492703664302850080) (lf 129757942218856) (lf 11806492703664302850080) (lf 11806492703664302850080)) (lf 8634112179769926238370) (lf 3547567)) (node (node (lf 88255274378863047984037892) (lf 139653278580836) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 876635) (lf 8191246159524894654478) (lf 876635) (lf 876635)) (lf 136904835915977) (lf 3162439))) (node (node (node (lf 2483200005) (lf 900803497686532120) (lf 2483200005) (lf 2483200005)) (node (lf 1071961176664227982) (lf 87970459942926) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12618104422856248672326) (lf 999895880608383024) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 16712114357)) (node (node (lf 10182981059645284720644) (lf 1135012668542779456) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 16711622837) (lf 13153894442) (lf 16711622837) (lf 16711622837)) (lf 139103322218709) (lf 141304358985919)) (node (node (lf 86441664369572614550765582) (lf 12885426220) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 565315) (lf 9445453618654073847820) (lf 565315) (lf 565315)) (lf 134706081112293) (lf 3424537)) (node (node (lf 11745435815) (lf 12013797408) (lf 11745435815) (lf 11745435815)) (node (lf 8634058124478226382986) (lf 1153002877057892372) (lf 8634058124478226382986) (lf 8634058124478226382986)) (lf 7449960547) (lf 3342673))) (node (node (node (lf 13355835527) (lf 13087522846) (lf 13355835527) (lf 13355835527)) (node (lf 105564995961000) (lf 9932455956) (lf 105564995961000) (lf 105564995961000)) (node (lf 14430150809) (lf 1071965570347958342) (lf 14430150809) (lf 14430150809)) (lf 13872528070710259417144)) (node (node (lf 7895918115861830975622) (lf 14228676692) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12953542837) (lf 130853695766576) (lf 12953542837) (lf 12953542837)) (lf 140202699612319) (lf 70927023808609)) (node (node (lf 8191210140627843104910) (lf 1144052852273938476) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 7822338331541218279556) (lf 8560172032700990390284) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1892455) (lf 3195179)) (node (node (lf 128104984289447) (lf 1466448) (lf 128104984289447) (lf 128104984289447)) (node (lf 6375989263) (lf 8117360113933724549152) (lf 6375989263) (lf 6375989263)) (lf 139104127639781) (lf 3162463)))) (node (node (node (node (lf 90119) (lf 3309935) (lf 90119) (lf 90119)) (node (lf 24741897609229) (lf 120958292295722) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698569875) (lf 8191147092427720228900) (lf 14698569875) (lf 14698569875)) (lf 1076488969238724782)) (node (node (lf 927828394254614662) (lf 548908) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 466983) (lf 127553684439066) (lf 466983) (lf 466983)) (lf 1117015867253129368) (lf 2072701)) (node (node (lf 12550627475) (lf 15436636262) (lf 12550627475) (lf 12550627475)) (node (lf 17114325179) (lf 15838576720) (lf 17114325179) (lf 17114325179)) (lf 123710025212065) (lf 1157564759124213952)) (node (node (lf 1335331) (lf 123159530176596) (lf 1335331) (lf 1335331)) (node (lf 57729259987013) (lf 738668407033200654) (lf 57729259987013) (lf 57729259987013)) (lf 66527500754985) (lf 3350935))) (node (node (node (lf 1597575) (lf 3187075) (lf 1597575) (lf 1597575)) (node (lf 91277957943850287122137102) (lf 96766418878476) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 121510330785989) (lf 1062957271447273514) (lf 121510330785989) (lf 121510330785989)) (lf 2007157)) (node (node (lf 10134659219) (lf 1135006071473012788) (lf 10134659219) (lf 10134659219)) (node (lf 4362543157) (lf 11006197796) (lf 4362543157) (lf 4362543157)) (lf 16846119067) (lf 17249050845)) (node (node (lf 1810593) (lf 10603560990) (lf 1810593) (lf 1810593)) (node (lf 141300197744817) (lf 140753327095916) (lf 141300197744817) (lf 141300197744817)) (lf 59930430971973) (lf 3244301)) (node (node (lf 125905424130181) (lf 138555109113976) (lf 125905424130181) (lf 125905424130181)) (node (lf 1794253) (lf 8781370836397368541204) (lf 1794253) (lf 1794253)) (lf 136904835670185) (lf 3457353))) (node (node (node (lf 11074117765) (lf 10201686040) (lf 11074117765) (lf 11074117765)) (node (lf 3288719401) (lf 107761669537806) (lf 3288719401) (lf 3288719401)) (node (lf 14430134471) (lf 8191345257408394657840) (lf 14430134471) (lf 14430134471)) (lf 16443547861)) (node (node (lf 2080579607) (lf 1008916277022687304) (lf 2080579607) (lf 2080579607)) (node (lf 12416524441) (lf 14898937898) (lf 12416524441) (lf 12416524441)) (lf 1826911) (lf 140204578824415)) (node (node (lf 122606352326807) (lf 13422362668) (lf 122606352326807) (lf 122606352326807)) (node (lf 1614019) (lf 738667310071709708) (lf 1614019) (lf 1614019)) (lf 134705812644005) (lf 3195163)) (node (node (lf 11745419399) (lf 11006828580) (lf 11745419399) (lf 11745419399)) (node (lf 15906611405) (lf 8191147086930162090010) (lf 15906611405) (lf 15906611405)) (lf 15906726115) (lf 3359063))) (node (node (node (lf 106507) (lf 864783496760524840) (lf 106507) (lf 106507)) (node (lf 1482931) (lf 9932767252) (lf 1482931) (lf 1482931)) (node (lf 16711868617) (lf 1044956066809086032) (lf 16711868617) (lf 16711868617)) (lf 141303956185273)) (node (node (lf 10330428900450345598996) (lf 14362435670) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1581237) (lf 120959433146436) (lf 1581237) (lf 1581237)) (lf 9371954918371161194654) (lf 70926889590849)) (node (node (lf 35736342749209) (lf 126455917625396) (lf 35736342749209) (lf 35736342749209)) (node (lf 1630279) (lf 8191246158425383026700) (lf 1630279) (lf 1630279)) (lf 131407277777123) (lf 3457325)) (node (node (lf 128105521225897) (lf 14764925020) (lf 128105521225897) (lf 128105521225897)) (node (lf 13893165199) (lf 891800692518862880) (lf 13893165199) (lf 13893165199)) (lf 130307833233612) (lf 3318163)))) (node (node (node (node (lf 286739) (lf 3391859) (lf 286739) (lf 286739)) (node (lf 59926672416805) (lf 108863664291910) (lf 59926672416805) (lf 59926672416805)) (node (lf 51132995624981) (lf 8560172045895129923620) (lf 51132995624981) (lf 51132995624981)) (lf 111830139851395718072385586)) (node (node (lf 2214715405) (lf 810743599766863918) (lf 2214715405) (lf 2214715405)) (node (lf 1515699) (lf 90170691190816) (lf 1515699) (lf 1515699)) (lf 6241869851) (lf 70926889558125)) (node (node (lf 1319067) (lf 16912572540) (lf 1319067) (lf 1319067)) (node (lf 1581121) (lf 127558113624156) (lf 1581121) (lf 1581121)) (lf 17248821469) (lf 3227907)) (node (node (lf 1017911383462019235) (lf 123159664394326) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 13490512069) (lf 7305703364793423233038) (lf 13490512069) (lf 13490512069)) (lf 57731139051561) (lf 3522881))) (node (node (node (lf 1335443) (lf 3383707) (lf 1335443) (lf 1335443)) (node (lf 131404458762415) (lf 120955675049996) (lf 131404458762415) (lf 131404458762415)) (node (lf 14832803989) (lf 127550328799274) (lf 14832803989) (lf 14832803989)) (lf 8389566565)) (node (node (lf 14161207443) (lf 13087752250) (lf 14161207443) (lf 14161207443)) (node (lf 4362543145) (lf 11006509092) (lf 4362543145) (lf 4362543145)) (lf 68725987057755) (lf 16980484317)) (node (node (lf 1810573) (lf 109962437656616) (lf 1810573) (lf 1810573)) (node (lf 12953460897) (lf 8707502790911056789516) (lf 12953460897) (lf 12953460897)) (lf 59930162274341) (lf 3211535)) (node (node (lf 1026913085091496068) (lf 12013633548) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1794255) (lf 8560027921910960783380) (lf 1794255) (lf 1794255)) (lf 9150634525732254580904) (lf 3260747))) (node (node (node (lf 13221798021) (lf 756691608145297438) (lf 13221798021) (lf 13221798021)) (node (lf 4362477613) (lf 122055320911886) (lf 4362477613) (lf 4362477613)) (node (lf 14430036119) (lf 999906875724660804) (lf 14430036119) (lf 14430036119)) (lf 1040503)) (node (node (lf 10671562903) (lf 13423370312) (lf 10671562903) (lf 10671562903)) (node (lf 1531963) (lf 17180917802) (lf 1531963) (lf 1531963)) (lf 69825364418591) (lf 1153061709118554302)) (node (node (lf 87421577519247) (lf 15033172012) (lf 87421577519247) (lf 87421577519247)) (node (lf 1613893) (lf 76971182997516) (lf 1613893) (lf 1613893)) (lf 130307497435301) (lf 3326235)) (node (node (lf 57727649128485) (lf 11811577904) (lf 57727649128485) (lf 57727649128485)) (node (lf 5436465223) (lf 990876586591518746) (lf 5436465223) (lf 5436465223)) (lf 1126030764565946594) (lf 3539287))) (node (node (node (lf 1155211) (lf 963862688562855976) (lf 1155211) (lf 1155211)) (node (lf 1482805) (lf 129752305074196) (lf 1482805) (lf 1482805)) (node (lf 16711950549) (lf 1153043558988234832) (lf 16711950549) (lf 16711950549)) (lf 2056315)) (node (node (lf 10268893333) (lf 1026943873429831776) (lf 10268893333) (lf 10268893333)) (node (lf 138551351525556) (lf 130855037943876) (lf 138551351525556) (lf 138551351525556)) (lf 1843297) (lf 14167680482238421270592)) (node (node (lf 4362346521) (lf 116561118134336) (lf 4362346521) (lf 4362346521)) (node (lf 98530627489893313900199942) (lf 999876089399083020) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 128108608413863) (lf 3391797)) (node (node (lf 1044936279962468516) (lf 15973376110) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 5436465225) (lf 999887084515360800) (lf 5436465225) (lf 5436465225)) (lf 1957999) (lf 3309929)))) (node (node (node (node (lf 1106053) (lf 3252619) (lf 1106053) (lf 1106053)) (node (lf 1433647) (lf 129754385449040) (lf 1433647) (lf 1433647)) (node (lf 64327672045589) (lf 1044925280483409956) (lf 64327672045589) (lf 64327672045589)) (lf 2007219)) (node (node (lf 5436088335) (lf 900818890849321012) (lf 5436088335) (lf 5436088335)) (node (lf 1564851) (lf 108862389141536) (lf 1564851) (lf 1564851)) (lf 104576584825608357357961242) (lf 17249050875)) (node (node (lf 14832328853) (lf 17046683715) (lf 14832328853) (lf 14832328853)) (node (lf 11806208975238511067168) (lf 127558247841886) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 6913040483) (lf 3326211)) (node (node (lf 55528357437477) (lf 138553498501216) (lf 55528357437477) (lf 55528357437477)) (node (lf 127556839325892) (lf 8560172033800502018062) (lf 127556839325892) (lf 127556839325892)) (lf 13282196222757367775272) (lf 3227973))) (node (node (node (lf 1089541) (lf 878294296514854936) (lf 1089541) (lf 1089541)) (node (lf 855780697969049742) (lf 130851279847436) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 121510330671253) (lf 8781532981377116962864) (lf 121510330671253) (lf 121510330671253)) (lf 7852433461)) (node (node (lf 46732801155093) (lf 1026926277485690944) (lf 46732801155093) (lf 46732801155093)) (node (lf 8120639529) (lf 129753378816036) (lf 8120639529) (lf 8120639529)) (lf 1567305453124927572) (lf 70927023726655)) (node (node (lf 52229017165851) (lf 126455112319016) (lf 52229017165851) (lf 52229017165851)) (node (lf 141300197695665) (lf 693631313797922828) (lf 141300197695665) (lf 141300197695665)) (lf 128108474425509) (lf 3277077)) (node (node (lf 1368103) (lf 9530433550) (lf 1368103) (lf 1368103)) (node (lf 1925315) (lf 999880487445594132) (lf 1925315) (lf 1925315)) (lf 7449976939) (lf 3211601))) (node (node (node (lf 4764917767) (lf 900806796221415454) (lf 4764917767) (lf 4764917767)) (node (lf 105564995961000) (lf 140747018862606) (lf 105564995961000) (lf 105564995961000)) (node (lf 999917328870719638) (lf 1153029265336959044) (lf 999917328870719638) (lf 999917328870719638)) (lf 70926621024313)) (node (node (lf 14429642899) (lf 963886877818667092) (lf 14429642899) (lf 14429642899)) (node (lf 11585104751532957909018) (lf 120958090969136) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 105785658228184424395685918) (lf 2105473)) (node (node (lf 122608365592719) (lf 16912449580) (lf 122608365592719) (lf 122608365592719)) (node (lf 11953940565910645915652) (lf 7305703363693911605260) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 8707908163813707907236) (lf 3326245)) (node (node (lf 10920940896786848227366) (lf 13288128563) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 6375989319) (lf 738678305187987488) (lf 6375989319) (lf 6375989319)) (lf 1639370194860933164) (lf 3244381))) (node (node (node (lf 1206988890263601156) (lf 13087604776) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 12416622757) (lf 90170288537626) (lf 12416622757) (lf 12416622757)) (lf 16711950537) (lf 8523833403)) (node (node (lf 12416458905) (lf 1117015865977405536) (lf 12416458905) (lf 12416458905)) (node (lf 4362592287) (lf 122059079008326) (lf 4362592287) (lf 4362592287)) (lf 70925010329681) (lf 141304358969537)) (node (node (lf 10805829785) (lf 139650862661696) (lf 10805829785) (lf 10805829785)) (node (lf 127007083520135) (lf 1152998479011381260) (lf 127007083520135) (lf 127007083520135)) (lf 1071984270166999206) (lf 3522869)) (node (node (lf 32438613270563) (lf 891811141905858572) (lf 32438613270563) (lf 32438613270563)) (node (lf 1728595) (lf 8781641058972081029152) (lf 1728595) (lf 1728595)) (lf 13503584176538181550126) (lf 3260781))))) (node (node (node (node (node (lf 155653) (lf 3244399) (lf 155653) (lf 155653)) (node (lf 26941055131685) (lf 1071955128611618852) (lf 26941055131685) (lf 26941055131685)) (node (lf 14295916691) (lf 90165322530852) (lf 14295916691) (lf 14295916691)) (lf 140203773255855)) (node (node (lf 81605370723245044522893318) (lf 123151745310764) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 16443154597) (lf 10335420442) (lf 16443154597) (lf 16443154597)) (lf 1008923978503880856) (lf 17114816731)) (node (node (lf 10404369013426299748362) (lf 1135032459752079460) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 12953575583) (lf 14764703824) (lf 12953575583) (lf 12953575583)) (lf 70925010313249) (lf 1157564759124410592)) (node (node (lf 15100813465) (lf 126457259802696) (lf 15100813465) (lf 15100813465)) (node (lf 8486466157489704943750) (lf 8781650055176219508748) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 66527500755045) (lf 3522871))) (node (node (node (lf 1138823) (lf 3473785) (lf 1138823) (lf 1138823)) (node (lf 61026049810471) (lf 87970325725196) (lf 61026049810471) (lf 61026049810471)) (node (lf 14832804051) (lf 999895880608120874) (lf 14832804051) (lf 14832804051)) (lf 1859763)) (node (node (lf 5436219425) (lf 1035926879670681652) (lf 5436219425) (lf 5436219425)) (node (lf 1368215) (lf 129753110380576) (lf 1368215) (lf 1368215)) (lf 16846151899) (lf 17249050869)) (node (node (lf 1319061) (lf 10200907800) (lf 1319061) (lf 1319061)) (node (lf 12953575601) (lf 130857453863016) (lf 12953575601) (lf 12953575601)) (lf 1876069) (lf 3383707)) (node (node (lf 125905424130211) (lf 136354877866086) (lf 125905424130211) (lf 125905424130211)) (node (lf 12175328519692063621130) (lf 9445624756539425865742) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 136904835915945) (lf 3211591))) (node (node (node (lf 4630683653) (lf 963853892469833752) (lf 4630683653) (lf 4630683653)) (node (lf 1450033) (lf 90169483231246) (lf 1450033) (lf 1450033)) (node (lf 12618104422856248672278) (lf 1044931877553176624) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 16980549861)) (node (node (lf 12147957909) (lf 1135014321366990912) (lf 12147957909) (lf 12147957909)) (node (lf 12953526441) (lf 13288128554) (lf 12953526441) (lf 12953526441)) (lf 15101305045) (lf 141304358887647)) (node (node (lf 88521357615247) (lf 1116998268757737516) (lf 88521357615247) (lf 88521357615247)) (node (lf 581699) (lf 738667307521572876) (lf 581699) (lf 581699)) (lf 130307766132933) (lf 3473689)) (node (node (lf 15503532199) (lf 10738393120) (lf 15503532199) (lf 15503532199)) (node (lf 14832738501) (lf 738675006653104154) (lf 14832738501) (lf 14832738501)) (lf 8255299691) (lf 3391829))) (node (node (node (lf 13355901063) (lf 1134993976845107230) (lf 13355901063) (lf 13355901063)) (node (lf 12886352040) (lf 96766955749396) (lf 12886352040) (lf 12886352040)) (node (lf 15101255881) (lf 1153030364848586822) (lf 15101255881) (lf 15101255881)) (lf 17249018101)) (node (node (lf 1253401) (lf 1135023663659057236) (lf 1253401) (lf 1253401)) (node (lf 1581243) (lf 140749300564016) (lf 1581243) (lf 1581243)) (lf 140202699579551) (lf 70927023808577)) (node (node (lf 8191210140077751713934) (lf 123156980039726) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8412634141899923931268) (lf 8707745985290935238668) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 61029942616135) (lf 3244331)) (node (node (lf 101716705222821) (lf 974928) (lf 101716705222821) (lf 101716705222821)) (node (lf 7449731087) (lf 8191147090228696973344) (lf 7449731087) (lf 7449731087)) (lf 139104127590605) (lf 3211615)))) (node (node (node (node (lf 155655) (lf 3342703) (lf 155655) (lf 155655)) (node (lf 59926403964965) (lf 130853897093162) (lf 59926403964965) (lf 59926403964965)) (node (lf 8043744303020015894674) (lf 8707655926492527198244) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 1144045712696787118)) (node (node (lf 927837190347636870) (lf 1597484) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 466967) (lf 129752707727386) (lf 466967) (lf 466967)) (lf 1117015867118911640) (lf 70926889607277)) (node (node (lf 8043618172539877081226) (lf 1144040762276560998) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12819226783) (lf 15972810832) (lf 12819226783) (lf 12819226783)) (lf 17248821471) (lf 1157564758855778496)) (node (node (lf 2885984291) (lf 126458065109076) (lf 2885984291) (lf 2885984291)) (node (lf 57729796874311) (lf 882783596853936142) (lf 57729796874311) (lf 57729796874311)) (lf 57731273269289) (lf 3375425))) (node (node (node (lf 1204363) (lf 3219847) (lf 1204363) (lf 1204363)) (node (lf 97318524477583) (lf 107761535320076) (lf 97318524477583) (lf 97318524477583)) (node (lf 117112149942421) (lf 1071964470836232234) (lf 117112149942421) (lf 117112149942421)) (lf 8389599349)) (node (node (lf 10403094675) (lf 1144013270727770164) (lf 10403094675) (lf 10403094675)) (node (lf 3825639465) (lf 96768029491236) (lf 3825639465) (lf 3825639465)) (lf 9224371956933029675162) (lf 139104664527069)) (node (node (lf 1220749) (lf 123155906297886) (lf 1220749) (lf 1220749)) (node (lf 141300197744801) (lf 140753461313646) (lf 141300197744801) (lf 141300197744801)) (lf 59930430971941) (lf 3260685)) (node (node (lf 125906229436549) (lf 139654620758136) (lf 125906229436549) (lf 125906229436549)) (node (lf 1925325) (lf 7231862348601457147924) (lf 1925325) (lf 1925325)) (lf 1117020816129425608) (lf 3162443))) (node (node (node (lf 13221601413) (lf 13087473688) (lf 13221601413) (lf 13221601413)) (node (lf 4362477615) (lf 108861181181966) (lf 4362477615) (lf 4362477615)) (node (lf 14430134423) (lf 891820483728162884) (lf 14430134423) (lf 14430134423)) (lf 16443547829)) (node (node (lf 5838675991) (lf 1026930675532202056) (lf 5838675991) (lf 5838675991)) (node (lf 16711622825) (lf 15570108458) (lf 16711622825) (lf 16711622825)) (lf 69825498701915) (lf 140204578824383)) (node (node (lf 105014166282383) (lf 1026937269984591916) (lf 105014166282383) (lf 105014166282383)) (node (lf 1630403) (lf 8707601870102859120652) (lf 1630403) (lf 1630403)) (lf 128108474179749) (lf 3244315)) (node (node (lf 15503581351) (lf 417834) (lf 15503581351) (lf 15503581351)) (node (lf 14832738445) (lf 882790194729222170) (lf 14832738445) (lf 14832738445)) (lf 16846266603) (lf 3408215))) (node (node (node (lf 122891) (lf 878307491728326696) (lf 122891) (lf 122891)) (node (lf 1532083) (lf 120956211920916) (lf 1532083) (lf 1532083)) (node (lf 14430052505) (lf 1071977664975962192) (lf 14430052505) (lf 14430052505)) (lf 17249018041)) (node (node (lf 1261038683667218452) (lf 14362894422) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 16980123829) (lf 122058944790596) (lf 16980123829) (lf 16980123829)) (lf 9371954918371161129118) (lf 70926889394241)) (node (node (lf 53328528793625) (lf 139650057355316) (lf 53328528793625) (lf 53328528793625)) (node (lf 43435608825863) (lf 8560181039900245147660) (lf 43435608825863) (lf 43435608825863)) (lf 128108608643271) (lf 3440943)) (node (node (lf 828759099802173604) (lf 14899634270) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 16040845519) (lf 8560181050895361425440) (lf 16040845519) (lf 16040845519)) (lf 138554371817676) (lf 3342687)))) (node (node (node (node (lf 548883) (lf 3424627) (lf 548883) (lf 548883)) (node (lf 59926672416781) (lf 1071965574978715718) (lf 59926672416781) (lf 59926672416781)) (node (lf 46734814781461) (lf 8707745998485074772004) (lf 46734814781461) (lf 46734814781461)) (lf 2056437)) (node (node (lf 3288457229) (lf 11678081070) (lf 3288457229) (lf 3288457229)) (node (lf 1564857) (lf 10737762336) (lf 1564857) (lf 1564857)) (lf 6376087579) (lf 70926889492573)) (node (node (lf 14832378011) (lf 16913031292) (lf 14832378011) (lf 14832378011)) (node (lf 70922862534705) (lf 129757136912476) (lf 70922862534705) (lf 70922862534705)) (lf 15101304993) (lf 3260675)) (node (node (lf 1351717) (lf 136353804124246) (lf 1351717) (lf 1351717)) (node (lf 128106595147973) (lf 8560081961807954444302) (lf 128106595147973) (lf 128106595147973)) (lf 66527500509225) (lf 3547567))) (node (node (node (lf 1597587) (lf 3441023) (lf 1597587) (lf 1597587)) (node (lf 131403519221903) (lf 122055186694156) (lf 131403519221903) (lf 131403519221903)) (node (lf 16443416773) (lf 130849266335786) (lf 16443416773) (lf 16443416773)) (lf 8389566549)) (node (node (lf 14161240211) (lf 900825487919087680) (lf 14161240211) (lf 14161240211)) (node (lf 4362543129) (lf 120957285662756) (lf 4362543129) (lf 4362543129)) (lf 68725718605909) (lf 9445872513900345131228)) (node (node (lf 990879889287708812) (lf 117659019165736) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 17248559281) (lf 666609716033650700) (lf 17248559281) (lf 17248559281)) (lf 64328208785445) (lf 3326223)) (node (node (lf 8412526037914533249156) (lf 9396215820) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1925327) (lf 81369229508628) (lf 1925327) (lf 1925327)) (lf 1117020816129196200) (lf 3293515))) (node (node (node (lf 882795696851353733) (lf 86865915248670) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 4362477609) (lf 127552879132686) (lf 4362477609) (lf 4362477609)) (node (lf 122609976631495) (lf 1044942872669454404) (lf 122609976631495) (lf 122609976631495)) (lf 974951)) (node (node (lf 10268893319) (lf 1135017066589290568) (lf 10268893319) (lf 10268893319)) (node (lf 34638576050203) (lf 107763951239216) (lf 34638576050203) (lf 34638576050203)) (lf 105785658228184424664186958) (lf 1153061709118423230)) (node (node (lf 105014032031887) (lf 15301640236) (lf 105014032031887) (lf 105014032031887)) (node (lf 55531042054213) (lf 999876089398771724) (lf 55531042054213) (lf 55531042054213)) (lf 134705543946405) (lf 3359007)) (node (node (lf 89464347826477860678582308) (lf 12013928496) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 6376005711) (lf 999883785980477466) (lf 6376005711) (lf 6376005711)) (lf 1941613) (lf 3490139))) (node (node (node (lf 1171595) (lf 963877533915988008) (lf 1171595) (lf 1171595)) (node (lf 11363716797751741530148) (lf 130851816718356) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 15101239449) (lf 9445732885811436437596) (lf 15101239449) (lf 15101239449)) (lf 8523849851)) (node (node (lf 10805780631) (lf 15033171979) (lf 10805780631) (lf 10805780631)) (node (lf 1564735) (lf 140750642741316) (lf 1564735) (lf 1564735)) (lf 53332690051153) (lf 141304359002361)) (node (node (lf 6509830169) (lf 123158187999296) (lf 6509830169) (lf 6509830169)) (node (lf 98531217785703672605851654) (lf 1044912086343876620) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 131407143526599) (lf 3424565)) (node (node (lf 1044936280432255142) (lf 17181335680) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 6510223439) (lf 1044923081460154400) (lf 6510223439) (lf 6510223439)) (lf 13503584176538450182222) (lf 3178861)))) (node (node (node (node (lf 1138821) (lf 3375481) (lf 1138821) (lf 1138821)) (node (lf 26941189349391) (lf 130853897093200) (lf 26941189349391) (lf 26941189349391)) (node (lf 64327135043605) (lf 8560280132286187012132) (lf 64327135043605) (lf 64327135043605)) (lf 2056419)) (node (node (lf 5436219407) (lf 954862086377865268) (lf 5436219407) (lf 5436219407)) (node (lf 1466535) (lf 10738073632) (lf 1466535) (lf 1466535)) (lf 14967087323) (lf 139105067180253)) (node (node (lf 1269901) (lf 17047249022) (lf 1269901) (lf 1269901)) (node (lf 11806492703664705568816) (lf 129757271130206) (lf 11806492703664705568816) (lf 11806492703664705568816)) (lf 15504023779) (lf 3416479)) (node (node (lf 55528894308389) (lf 139653010145376) (lf 55528894308389) (lf 55528894308389)) (node (lf 647235) (lf 8707745986390446866446) (lf 647235) (lf 647235)) (lf 136904835916005) (lf 3260741))) (node (node (node (lf 1409392645) (lf 83567380365336) (lf 1409392645) (lf 1409392645)) (node (lf 1071961176731410598) (lf 140746884644876) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 9003002017000365523092) (lf 891809488611885104) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16980582645)) (node (node (lf 10182836929063844724740) (lf 12886040640) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 8120639513) (lf 130852890460196) (lf 8120639513) (lf 8120639513)) (lf 1567320846489067610) (lf 115457138711704186634747966)) (node (node (lf 52229017165847) (lf 136350717116456) (lf 52229017165847) (lf 52229017165847)) (node (lf 141300197695649) (lf 7231844329804901122060) (lf 141300197695649) (lf 141300197695649)) (lf 130307497681093) (lf 3326229)) (node (node (lf 3154452519) (lf 12013699092) (lf 3154452519) (lf 3154452519)) (node (lf 1925339) (lf 1044916484390387732) (lf 1925339) (lf 1925339)) (lf 7315742819) (lf 3244369))) (node (node (node (lf 4765048839) (lf 954849991749959710) (lf 4765048839) (lf 4765048839)) (node (lf 105564995961000) (lf 84672327663636) (lf 105564995961000) (lf 105564995961000)) (node (lf 15101255893) (lf 990900775847329862) (lf 15101255893) (lf 15101255893)) (lf 113643749955258445950943288)) (node (node (lf 10671546503) (lf 1008922874092453972) (lf 10671546503) (lf 10671546503)) (node (lf 12819325083) (lf 122057602613296) (lf 12819325083) (lf 12819325083)) (lf 123710025195735) (lf 70927023841401)) (node (node (lf 7010483411371519295630) (lf 17046683692) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 112713432342661) (lf 792710505600253964) (lf 112713432342661) (lf 112713432342661)) (lf 9003056068993060733092) (lf 3375401)) (node (node (lf 10920940896786848227364) (lf 13289021510) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 7449731143) (lf 87966299275296) (lf 7449731143) (lf 7449731143)) (lf 1639378441399517228) (lf 3277149))) (node (node (node (lf 112159649513604) (lf 1116999921246863400) (lf 112159649513604) (lf 112159649513604)) (node (lf 12416622741) (lf 10335109146) (lf 12416622741) (lf 12416622741)) (lf 15101141145) (lf 17114833147)) (node (node (lf 828750302635278484) (lf 1135030260728823904) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 8523358271) (lf 127556637229126) (lf 8523358271) (lf 8523358271)) (lf 53332689952801) (lf 141304358772929)) (node (node (lf 12953329823) (lf 116561655005256) (lf 12953329823) (lf 12953329823)) (node (lf 8486466157489772093634) (lf 8191345237617185357836) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 1044962122311188646) (lf 3359031)) (node (node (lf 58827831877675) (lf 98415686582284) (lf 58827831877675) (lf 58827831877675)) (node (lf 5839167571) (lf 9445723845626832846880) (lf 5839167571) (lf 5839167571)) (lf 140203773485287) (lf 3309933))))) (node (node (node (node (node (lf 286725) (lf 3260783) (lf 286725) (lf 286725)) (node (lf 26941055131661) (lf 108863664209962) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698602707) (lf 1062939679261016100) (lf 14698602707) (lf 14698602707)) (lf 1144045712696983758)) (node (node (lf 96217938911367) (lf 125357412614188) (lf 96217938911367) (lf 96217938911367)) (node (lf 9002839869819446395028) (lf 120956614574106) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1117015867253227672) (lf 17114816699)) (node (node (lf 10671579283) (lf 1144039662764933220) (lf 10671579283) (lf 10671579283)) (node (lf 17114341567) (lf 14898937936) (lf 17114341567) (lf 17114341567)) (lf 70925010214945) (lf 1157564759124410560)) (node (node (lf 15101075617) (lf 136352864600136) (lf 15101075617) (lf 15101075617)) (node (lf 1646665) (lf 9445732841830971326476) (lf 1646665) (lf 1646665)) (lf 57731273498697) (lf 3391803))) (node (node (node (lf 1204359) (lf 3506553) (lf 1204359) (lf 1204359)) (node (lf 61027123585067) (lf 90169349013516) (lf 61027123585067) (lf 61027123585067)) (node (lf 14295916741) (lf 1062946276330831914) (lf 14295916741) (lf 14295916741)) (lf 1728691)) (node (node (lf 1812111379) (lf 12080734260) (lf 1812111379) (lf 1812111379)) (node (lf 855785096216887446) (lf 130852622024736) (lf 855785096216887446) (lf 855785096216887446)) (lf 14967070875) (lf 141304224653533)) (node (node (lf 1319053) (lf 123155503644696) (lf 1319053) (lf 1319053)) (node (lf 12953575585) (lf 140753058660456) (lf 12953575585) (lf 12953575585)) (lf 57731139264581) (lf 3178765)) (node (node (lf 125906229436579) (lf 138553901154406) (lf 125906229436579) (lf 125906229436579)) (node (lf 1695949) (lf 1062927584633421838) (lf 1695949) (lf 1695949)) (lf 136904835899593) (lf 3227975))) (node (node (node (lf 4630814725) (lf 1008889888743620632) (lf 4630814725) (lf 4630814725)) (node (lf 26941189365801) (lf 9529802766) (lf 26941189365801) (lf 26941189365801)) (node (lf 12618104419007622332438) (lf 1062946276331094064) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 16980549845)) (node (node (lf 7822230218758660702340) (lf 954873081494143048) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12953526425) (lf 655402) (lf 12953526425) (lf 12953526425)) (lf 16980386013) (lf 141304358887615)) (node (node (lf 122606352326811) (lf 1135012667535654956) (lf 122606352326811) (lf 122606352326811)) (node (lf 680003) (lf 6493992581253686394892) (lf 680003) (lf 680003)) (lf 130307766132901) (lf 3490073)) (node (node (lf 11745419427) (lf 11006271524) (lf 11745419427) (lf 11745419427)) (node (lf 15906480325) (lf 792718200034115610) (lf 15906480325) (lf 15906480325)) (lf 7449960491) (lf 3490133))) (node (node (node (lf 13356032135) (lf 1144001176099864606) (lf 13356032135) (lf 13356032135)) (node (lf 434227) (lf 107762072190996) (lf 434227) (lf 434227)) (node (lf 16711950551) (lf 8781650087062056714310) (lf 16711950551) (lf 16711950551)) (lf 16712114409)) (node (node (lf 18143619768341) (lf 1144030862913814612) (lf 18143619768341) (lf 18143619768341)) (node (lf 1532085) (lf 108864805060676) (lf 1532085) (lf 1532085)) (lf 9371954918371161194702) (lf 70927023611969)) (node (node (lf 1318945) (lf 109963242962996) (lf 1318945) (lf 1318945)) (node (lf 8412670170696942895236) (lf 891789697402585100) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 61029808365639) (lf 3309867)) (node (node (lf 128104984289445) (lf 14764703795) (lf 128104984289445) (lf 128104984289445)) (node (lf 14966972615) (lf 882793493264105504) (lf 14966972615) (lf 14966972615)) (lf 1135037413930598604) (lf 3277151)))) (node (node (node (node (lf 286727) (lf 3482023) (lf 286727) (lf 286727)) (node (lf 59926403964941) (lf 882803945067020336) (lf 59926403964941) (lf 59926403964941)) (node (lf 1744981) (lf 882795692287361060) (lf 1744981) (lf 1744981)) (lf 1144045712428351662)) (node (node (lf 927837191354310794) (lf 136347495456812) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 319511) (lf 130852219371546) (lf 319511) (lf 319511)) (lf 1794139) (lf 70926889607261)) (node (node (lf 10805797013) (lf 16644137080) (lf 10805797013) (lf 10805797013)) (node (lf 17114325167) (lf 17180917840) (lf 17114325167) (lf 17114325167)) (lf 15101321377) (lf 1157563659344150720)) (node (node (lf 11208532131) (lf 138552693194836) (lf 11208532131) (lf 11208532131)) (node (lf 57729796874309) (lf 78070694625294) (lf 57729796874309) (lf 57729796874309)) (lf 66527500738633) (lf 3408193))) (node (node (node (lf 1335435) (lf 3416479) (lf 1335435) (lf 1335435)) (node (lf 131403519221927) (lf 108861046964236) (lf 131403519221927) (lf 131403519221927)) (node (lf 14832804037) (lf 108857020432426) (lf 14832804037) (lf 14832804037)) (lf 8121131093)) (node (node (lf 14161191059) (lf 1144021519816441908) (lf 14161191059) (lf 14161191059)) (node (lf 3825639449) (lf 107763145932836) (lf 3825639449) (lf 3825639449)) (lf 1810525) (lf 16980549869)) (node (node (lf 14832279693) (lf 11274649640) (lf 14832279693) (lf 14832279693)) (node (lf 12953526449) (lf 7231763265011608305676) (lf 12953526449) (lf 12953526449)) (lf 57731139018789) (lf 3293453)) (node (node (lf 810740302977712260) (lf 139654889193596) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1679499) (lf 738671708118220820) (lf 1679499) (lf 1679499)) (lf 1117020816129425576) (lf 3195211))) (node (node (node (lf 11074183301) (lf 1134990678310223896) (lf 11074183301) (lf 11074183301)) (node (lf 35737416605737) (lf 9530114062) (lf 35737416605737) (lf 35737416605737)) (node (lf 14967038151) (lf 8560181070686570725444) (lf 14967038151) (lf 14967038151)) (lf 16443416757)) (node (node (lf 5838725143) (lf 1035937878545055816) (lf 5838725143) (lf 5838725143)) (node (lf 16711622809) (lf 15838576682) (lf 16711622809) (lf 16711622809)) (lf 69825498701911) (lf 140203773386943)) (node (node (lf 122606352326799) (lf 14227767340) (lf 122606352326799) (lf 122606352326799)) (node (lf 1728707) (lf 792710503452721164) (lf 1728707) (lf 1728707)) (lf 134706081079493) (lf 3277083)) (node (node (lf 8486285992611741450374) (lf 1466410) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15906480269) (lf 891797393983979546) (lf 15906480269) (lf 15906480269)) (lf 16040943843) (lf 3473751))) (node (node (node (lf 221195) (lf 900812293779554344) (lf 221195) (lf 221195)) (node (lf 1466531) (lf 122055723565076) (lf 1466531) (lf 1466531)) (node (lf 16711868569) (lf 1153042459476590672) (lf 16711868569) (lf 16711868569)) (lf 16712016057)) (node (node (lf 1261038684137005078) (lf 1144031966183538774) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 2072769) (lf 127556503011396) (lf 2072769) (lf 2072769)) (lf 9371954918370892693662) (lf 70926620958785)) (node (node (lf 4362346527) (lf 123157785346106) (lf 4362346527) (lf 4362346527)) (node (lf 56630687899719) (lf 9445624755439914237964) (lf 56630687899719) (lf 56630687899719)) (lf 131407277777095) (lf 3309873)) (node (node (lf 8560118009301034123428) (lf 15570722920) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14966972559) (lf 8781541979780278698016) (lf 14966972559) (lf 14966972559)) (lf 1135037413930598604) (lf 3514795)))) (node (node (node (node (lf 548899) (lf 3506547) (lf 548899) (lf 548899)) (node (lf 59926403915789) (lf 122057803939920) (lf 59926403915789) (lf 59926403915789)) (node (lf 64327672045637) (lf 990882084149657636) (lf 64327672045637) (lf 64327672045637)) (lf 2007267)) (node (node (lf 5435940877) (lf 13087653934) (lf 5435940877) (lf 5435940877)) (node (lf 1515687) (lf 96767761055776) (lf 1515687) (lf 1515687)) (lf 6107586587) (lf 68727329366109)) (node (node (lf 10403094669) (lf 17046683659) (lf 10403094669) (lf 10403094669)) (node (lf 70922862534689) (lf 130856648556636) (lf 70922862534689) (lf 70922862534689)) (lf 17248821409) (lf 3293443)) (node (node (lf 55528894275619) (lf 126458870415456) (lf 55528894275619) (lf 55528894275619)) (node (lf 15638012103) (lf 8707655914397899292686) (lf 15638012103) (lf 15638012103)) (lf 13282196222757368004680) (lf 3178821))) (node (node (node (lf 1597603) (lf 3178881) (lf 1597603) (lf 1597603)) (node (lf 131403384938639) (lf 127552744914956) (lf 131403384938639) (lf 131403384938639)) (node (lf 14295802005) (lf 882802289357127728) (lf 14295802005) (lf 14295802005)) (lf 8389566517)) (node (node (lf 7748434236364146507923) (lf 954868683447631936) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8120705081) (lf 122056797306916) (lf 8120705081) (lf 8120705081)) (lf 68725987057749) (lf 2089087)) (node (node (lf 1302559) (lf 123156577386536) (lf 1302559) (lf 1302559)) (node (lf 17248559265) (lf 8559955859918876213260) (lf 17248559265) (lf 17248559265)) (lf 130307766132963) (lf 3178773)) (node (node (lf 1026919682161262724) (lf 9529876494) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1695883) (lf 882786896194338836) (lf 1695883) (lf 1695883)) (lf 1117020815994978472) (lf 3342667))) (node (node (node (lf 1105927) (lf 810734803673841694) (lf 1105927) (lf 1105927)) (node (lf 11215908654132681343016) (lf 129751902421006) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 122609976631447) (lf 1062957271447371844) (lf 122609976631447) (lf 122609976631447)) (lf 974935)) (node (node (lf 14429659287) (lf 1144024265844047944) (lf 14429659287) (lf 14429659287)) (node (lf 67623924883483) (lf 108863462883376) (lf 67623924883483) (lf 67623924883483)) (lf 105784551419033653416149022) (lf 1153061708313116862)) (node (node (lf 122606218076303) (lf 15435874348) (lf 122606218076303) (lf 122606218076303)) (node (lf 11953868501719538221060) (lf 1062926485121482764) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 9003074085041039229124) (lf 3227941)) (node (node (lf 10920940892388331929636) (lf 11812134960) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 7449747535) (lf 1071941381092147226) (lf 7449747535) (lf 7449747535)) (lf 68726792429613) (lf 3178845))) (node (node (node (lf 1269899) (lf 11275427880) (lf 1269899) (lf 1269899)) (node (lf 11363716797751741530132) (lf 140747421515796) (lf 11363716797751741530132) (lf 11363716797751741530132)) (lf 16711852233) (lf 8389615675)) (node (node (lf 10805780629) (lf 15033524320) (lf 10805780629) (lf 10805780629)) (node (lf 4362592315) (lf 13288210502) (lf 4362592315) (lf 4362592315)) (lf 70925010329693) (lf 141304359002337)) (node (node (lf 53330676293657) (lf 136352327729216) (lf 53330676293657) (lf 53330676293657)) (node (lf 98531217821735768159698950) (lf 1062926485121794060) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 131407143297191) (lf 3473717)) (node (node (lf 1044936280432255140) (lf 806234502648332300) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 6510223433) (lf 1153009474127659040) (lf 6510223433) (lf 6510223433)) (lf 13503516619794991923246) (lf 3195245)))) (node (node (node (node (lf 1204357) (lf 3408249) (lf 1204357) (lf 1204357)) (node (lf 61026184060971) (lf 78074720927756) (lf 61026184060971) (lf 61026184060971)) (node (lf 12544308438262509879364) (lf 8781695104366632828964) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 2056403)) (node (node (lf 3288604685) (lf 963869285632622644) (lf 3288604685) (lf 3288604685)) (node (lf 1466519) (lf 120957017227296) (lf 1466519) (lf 1466519)) (lf 14832853203) (lf 16980599021)) (node (node (lf 14832328845) (lf 1144052853146370172) (lf 14832328845) (lf 14832328845)) (node (lf 11806492703664705568800) (lf 130856782774366) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 15772475619) (lf 3482023)) (node (node (lf 55528894341157) (lf 126459138850916) (lf 55528894341157) (lf 55528894341157)) (node (lf 745551) (lf 8781532962685419290638) (lf 745551) (lf 745551)) (lf 128108608659657) (lf 3293509))) (node (node (node (lf 2483134469) (lf 810731505138958360) (lf 2483134469) (lf 2483134469)) (node (lf 1071953480082833550) (lf 81373390077966) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1761367) (lf 8560181059691454447664) (lf 1761367) (lf 1761367)) (lf 16712114405)) (node (node (lf 10182981044251920580612) (lf 12885450816) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12953526453) (lf 140748495257636) (lf 12953526453) (lf 12953526453)) (lf 1567320846287716436) (lf 115457138711704186634616894)) (node (node (lf 52229017165839) (lf 139649252048936) (lf 52229017165839) (lf 52229017165839)) (node (lf 141300197630113) (lf 8191075021639542636556) (lf 141300197630113) (lf 141300197630113)) (lf 130307497681061) (lf 3375385)) (node (node (lf 6912548903) (lf 12013748250) (lf 6912548903) (lf 6912548903)) (node (lf 1794187) (lf 1062930883168305172) (lf 1794187) (lf 1794187)) (lf 8255283307) (lf 3260753))) (node (node (node (lf 10134610055) (lf 1008893187278503966) (lf 10134610055) (lf 10134610055)) (node (lf 11879694504) (lf 87970862596116) (lf 11879694504) (lf 11879694504)) (node (lf 14430150857) (lf 999907975236288582) (lf 14430150857) (lf 14430150857)) (lf 13872528070710259515448)) (node (node (lf 14429708439) (lf 1026937272601968724) (lf 14429708439) (lf 14429708439)) (node (lf 16845889723) (lf 127555160834096) (lf 16845889723) (lf 16845889723)) (lf 140202833862815) (lf 70927023841377)) (node (node (lf 8191075032088930599054) (lf 1135043453861691436) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 125908377247941) (lf 8707655913298387664908) (lf 125908377247941) (lf 125908377247941)) (lf 9003074083391570215076) (lf 3457321)) (node (node (lf 97318121824421) (lf 13288529990) (lf 97318121824421) (lf 97318121824421)) (node (lf 5302181903) (lf 1071944679626719264) (lf 5302181903) (lf 5302181903)) (lf 13429788191944845590572) (lf 3293533))) (node (node (node (lf 1171471) (lf 1144006673658003496) (lf 1171471) (lf 1171471)) (node (lf 101716973625493) (lf 96767358402586) (lf 101716973625493) (lf 101716973625493)) (lf 16711950489) (lf 16980599019)) (node (node (lf 1269787) (lf 15301959780) (lf 1269787) (lf 1269787)) (node (lf 4228341791) (lf 129755660517446) (lf 4228341791) (lf 4228341791)) (lf 70925010329633) (lf 141304224751841)) (node (node (lf 15100813471) (lf 117661166649416) (lf 15100813471) (lf 15100813471)) (node (lf 7896134315035445444742) (lf 8560280119092047478796) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1071984270166769830) (lf 3408183)) (node (node (lf 90068884478223274941366282) (lf 1071955127001006092) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6107603027) (lf 9445732852826087604256) (lf 6107603027) (lf 6107603027)) (lf 131407411994799) (lf 3342701))))))
set_option maxRecDepth 524288 in
private def p28747 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10fc43b80f1076e00c4012837f11a221041db802500620dfc14b8844909f14742be484584e600bc00e89090afa14740da8d0d11fd21062c6836f15f91e3e3c7883f905e1dca3bec6870da911be392877d0521059607883b7075e00c40168025003a11bc33882cf05860594239846708f6031c1b188db113e21141bf88c9055302ec682416582ca11ac475416581e211bc33882a91a1219c416182cf05320a541d7807700ea00c4016801d018e12141b1883f1142237442388cb0176032c5388a6702ca217a41fc671059e121416182c905320a5403b8075109e210444c883f0dce032c4568ce510ad210600e83af00620d8c016867105860b3c06382c905320a5403b807510ba22dc42088b50176032c60e885882cb247c0b2485d803a0ebc0188363005a19c416182cf018e0a6414a807700ea1b9c68380cb10ce217467288e690cf01dc03a80cb0176239446b8867183b05945388a67123f113c68148e58cfa1b542728860909f00b400e80c7077e0ebc03b8075184e1324065884f115602ec60e88c310ca1b9c0b284e5123d22ae47286ed116d213e45586ed113111be43b80f1077e0ebc31f863d0c82190c237889d113e228c455846b08ce226c45084c90b2612dc589446f805e190c00e863f036a190431e887701e20efc1d7802d11d611ac233846f0992031c676884f11bf237c4638d0d833a164c55c484f909e067442489050176307625b8a6c909f342c424884f108612dc2c98c1c9a1702ec53042a98552342623088ea8553342415488e09a130b0c45342a991d60b2445e84671a0e02ec31d82a911ee099c0bb80eb0e8f1d1c13b87210ef1341e167884a9a0b29c45338d03871629a2650cca1191d34063a188230f2133fe31e867099fb2ba467dcaf707162c2267cc3070cfa06060c086d499ef2a9c0508a3a85730ae40ed80ef0ebe203c3a24cc38cfa18a20c0c3bf076e01dc03a8031005e009400e84e9198606040ae4cf599d605a45128cf3812e290a678c14114f133be18786d50dae188411782a699db0ebc00e803106ca237447888a111960d540ce8aae99d701d40398a9d149e024c518451b95b22b5c1c48ad481e3146c078825e99d31c843a34ce795660e245574ce589ca0592671c26d0d0e18a2606c29b0c510a1e13582868a3703c443b851b112a17cc1258c0c984f211c42786ed1081303603a8a49158208a45714b4f9802309c10b8b4e9803082c1068b5e973b19dc16cc26905b12d1e6068b47041e30023aec07500e61d7467180a31739338e03a80731492090604b8a2a81e309042f980f10a352e7604e8a1e8fe30dbc573451b90ee243c28d88d1076e0ebc03a80730062009400e875d07ee23dc239846706c60dfc66a8097014629223aec07500e6293c2d1ca31012a2b6228dc58308f6168c2d3848108d623dc48488ff109623ac32a81bf057203340ba851b01de1fc4419873e81e309044878877048a17cc2c180f111a2168c2d38481121223fc4258655037e0ae428d81db0fe220cc3ae40f1848a160c1db8025070e2e742ce8909070203c25cec3870b6215bc5ce4ce18dce22f25cec3af070e00740188365078222242f58b9c99b3083c2e085dc84830efc1db83af00ea00c400e8241070e33840e6824306060c3c186890f117a2464430859d19b20d9447f88f708e6119c47088eb09e20d542698aec84830f041d7802f003a21dc48788d10b4e23fc44481b30bd6066c1204ce180ea08fc1228583076e00941c38381121e03c44844cdd90661f2a66cc6ed0dce244c48c830f0e3f19f436940f190ee06fc1c383af00ea01cc018801d19ba0d8c4708cd519b20dbc475846708de23dc42583f7057205d457481db153a1d7c38f874501e2106466fc12b16093376230847311d623dc1b783f715ed336e1068a28973b01d40398cd519b22e74563820f16152e7603a8073012e0e245ce4cd995ee335e04b8a4c99a701cc66a8cd3048133565188a2d071228ba669c21704162b3a120c073144e2aac1078aba847f08fc1508240999f333c05f4cd1831e073a667c79d0e77202439d4561839214842bd455b8ab6185c2b04c99874a01ec64c87ac999b0a5415081f2935725dc4d586e113592e765ce8b2f041e2e3237ec6fd19970c1c36a4cc986760cac1534cc7889e0dfa3f9c79f0b321c6638c87f2990701cc1e7804b00f91fe63fc879b90361e6a3b6c04d190508ae11582910eda208c3c04381869a0e02662c073009a0f2403e41f7838a15fa0f8c1f1052e07da661c0d301a213a41df8038998301d40464cbf839a32f628e857a83ff01c40ff4cbb90561d8265cc52b0bb532de25e872d196b20243ee4cb3868614cc02383588ecf1c643b34cb18b920f0a657c79f0eb31fac3ac4cad894618a2655c5c90bd51d8e41687629953129c1e14ca78b8e087c0ff4ca5808e074c29781a2994712d42ef4445888a328630987cd193f20bc40947a390561e8a64ec5c10bb5326e3b08c9990561c9a646c3110cfa323264bc82b0e9132563a5882d0e65324e3fe87eb0e5d1d5e0d1872b10361d5a648c52d0bb5323e1fe8444991b137c37b86d499170fb43074c89838a0a9a643c3f1012132160d281ab0071320e1e483649903180c63fc1cd0b0131f62c3898698f707142bd4c7988b6035c2464c7783d6078c153456985560c7228dc51b0ad1) (q (ReplayFast.packedGroup 6 0x1cc43c587c28f8b20b43fb42db84d20b6a3ccc83310611e3e3c7831c8eeb0b343384721892a0504081471d905a1e62269c103192e1c9a23ac7310f161e82234c7e310561ee2211c8230ee90a3605d824884570c3411d40f1988a30fc1c48c38818b07142be402f805e03141e083af00ee01cc17788bd045611cc3238475098611c422e890f109623ac15e86e5019a246433e8c8d0d6a21840b582f1114e17ac318828d0a1e04d405c80f0851b19f436a84d305360a842d087c4845700bc26388e1005e0bbc45e807700e608ac09a816702fe061417888611096229c15a80cb0c7602ec078422b805e0bbc45e80b911c208ac178847f08fa11a4453890f11a223ac155863b0492194437283fd051a1de448c871d0e4232343e6881f0f8e21843e586610716108a3bdc3030ef51f4e29b86288f97033c1fe84468f8b0edc01880250a3a213c314844b06fd1e4e2f586b48e4b0b3467f44d38cfa0f041db84d281e32264124402f85de03c401283b7018a0bbc0ae82cd0c7a19c42d585a5070200c41e0802f0ee6148c03a87250c160c3c0e1823b03ce0ebc1e085eb003a00c41b2888919a623423bdc1c304b208ea3b9c5a90ce11d0e21286288e83194415887928e4b19f43698c0d0cfa0efc1db887f116e1b4a391c1c30485134e36a887f051f0c3c305415d91ee211c48740f191ee338448c40c581e20314423828e818b0314078815d10ee0bb4433888888db19443178c8f0cc205a646187ca818b03c414786ef0dc605740628169117a21dc48c889508da33e2147c0c511ed09de4f782a682bb03143a180f0818b05a407883b7075e01dc0398031004a007423a847d08d20dfc1b18185018a04d4263815d05d621920aec07300ea05743a0889a82bb21dc44a88431111031603b818500ea05740af846908fa11d405c80c504ee18bc318889c84ef0a3c00e83af00620d8c328807704ee21c4437887310d2214c1fe80cf051a1c743e6881f191e111c330838b150204ec54c428d84ce217213bc28f076e0094018837f0ca209dc42b889d1136227c067859507fa198440e881f0e4a1c743e587c5191e111c21184d306de0d5445688a5114614746408893037a092c42f42778ca2099c13b87730e3a207c44a866082bb0614234847d08ea194403b80730a1204d405c80c501e60a3c0ae8871118e22742ca82670c6219843a3827682bb0a3c328862f0e461dec14685950cc2207439287cb02ba092444f477b8e4618bc14786510ee21dcc392871d0f96207c0ae86610b2a2322391c62f051e21cc434815d04ce1f4c13b84438e461dea147c2bb056221a2146c86f11360aec124c26704ed05761fe84cb0ca201dc03a8c8f08860a3414780cf10d6216c26f815d11ae0c14124486b8c5e194403b807511560574182886b0b2a198440f871d0f8a108c1c48cea9157214c2ca875d048a217a43fc67d0da121ae429886b09be1b9443f42498dca22d20b4c16904922462450c8a101d9092607882490dba244a124c2ef049122562ca88d0849322f40b480f10dca2462115c02d003a0bc4063416981e222ac0b4822b0a1e137c466422b8cfa1bf436a86d105ea0c2c188830f0be6218443b884b01960af4328807704ba22f44588895111209a40de824903f208ac5e381411849230e419881c82d322ac46581690a2a230c466c8cd10c10b6638e878705b12336425807500e633d2465c0f110cb244c37588bc90bf0aec328885e909321240ed475f901e1d7a0b4c889109622ac1e083af0bda061c461886510c205a454f869515492196039886502d22a54512820f1549230e03b807509be057a45cc26d0d0e0b82455c8ab117223da45dc7911043208c41048b9908e03c245bc311089213a2455c0f105de1d0a450cce9104d219e42188a690bf076c33088498ebe203c41248478dde22f2421c2bb0ca2099c31881990f27198413a8747907e207a3a1c9130dd223da3a0cceb19aa058e0508cf282bf057c15181628c571c8c3c942a9812e29aa0cecd0101dd0596411874281e3243c078816502ee229a0c0c63f109e0a5c33841778c860b0c338416582ca10fc43b80f1076e0ebc018802f005a009400e82730e8e19c431f864106d206d40bb847f08f6031c1bf88df0302212415488cc830306744508d0b108505de07887470ce2190447080f110ee05943a386710c5618fc31e8641005e09cc00e81b50e8205dc1d7803106d2185447f83af077e132421f819d1142211c24088d50dbe235c1838180908f06741568273005a0074063884b04ce195c06680bb04f22ec43b884f70e4a217a3a0c3af077e1324018801d06d20ab413982670cae00b446e88f111fa0ff40ce88a1119612040638847017609e45d88bb3175a1dc43478527102105de01883af003a0da4156826702ee2374478819d04ea1dcc38e87411142232c2408c27019a02ec076417790ce00c41d7801d06d20ab437688ab120a06740bb8c2709022354450c59306aa304a0bbc267019a02ec0bb8279113321640754867875e0efc2648031003a0da4139802d116e22e445d88c3033a12dc6088355116a12040638c2701762ec2408c7251022184a42fc7cb191d210666e873e8e8f05944208477059e21dc42582ad11c20334133863b01761d1c076485d8ee609da42cc83f0e81211614b82950da618742bd484182ca) (ReplayFast.packedGroup 6 0x171c0c68c109a9b226431485cd0785352e2e387ac9a9314941ac4d478f5a1f926a2c34b078e0f0a2cdc3dd0b35350e427860a9a83112c2064d39878e34e269fc5c90fe534f60c8856d0a4534ee01981b29a73154c1cf4d37887e0dca69ac4a90c5134ce4228235011a05340a4883118ee0ce41314d318796179c461c6ad0d3a226446186289a5f1f9426b4d2d87d63302695c38b1a4534a600783749a4f1a8c3144d2587961a9c2f34d238a5e0d62690c41906ad347e3348d1d8a2e1c3a68dc0530aa60da268cc5171a2f1c3c3868d158cfa1b62689c30b0d0e1b623e9c5430fa534461d383b50bd5343e045805f054d343621b83689a171a941d24d098a4a17aa683c3ef09d9334e24a8cd29a0b1734681c5cb1a03109c21a862899f3124c0824cf5892212ea2cdc52f0716166a676c45301c5166e1ac85650f2e1e8c1ba419b8b36066c2cb4ceb881e02fa672c3c70a8a17aa653cca7198d1fe602287f8913b1b1444e4ce18d8a139a463c517118d334e1d286a50205036615380d901ba00e2663c0a7020532a6325843c994f1d245d84c9f831a07fa1bec56f06f932563cb84930f01323e1f68ca8990f192c2ac4c7d992a0212633c6950bb9318e227837c98bf17040c68c458e361eda613cc2703fd30fe3eb84ba8ff3176c3fc8bb0987321a42ed4c278ed21eda41ac6530f1620d2612c397070130761de8606909706444254c138a2e122a608c22903fd30360c7803898030cfc1314bc7807a01ea5d9c05106d115062a085550c512ec620c835a975b18ac3094ba18d8a1c2a5bcc80b0bed247e64b8493123e040a3bfc77f1069247e00a87809233124c0538104922715941ba490f8ac61adc2fa4909846a330245ecc7704c522560a582a68fe70fa43f94889892a134a43bc3e906fd212e29d856b0a45211611a883987e2023a0cbc1970e2120ce1f58063012120be2b78380905b018c3d8482b87d6018c045482383ce09923a7c3430e9d1ff603587fc89a700f426947418c621d0240dc3f1117920663378844902f0fb443b481587da2222390c06f0e41204e1028c00901f0f9c663420380e2080a1abc34306ad08060388200900301c4653435b86860d6a1acc34306b11afe32b8c8e8cbf194432f46638ca2198a32ec6510cb919863288660888f195c22346538ca61afa35ec6530d790dde1a28376820301bc080410580de04121b8c34506e10dd61a283748fdf161463e410380de040a13ac26704e909e61338278810b01b40424373868a0dca2b4c2f70ad101ee035807a8f2b1e541e988948f630fa4425478b90461ec23bfc8230efd1c6e3c5871a8ed31e2c3b4475b8f161d6a3a9c78b0ea51cf63c5873c8e6b1e2c39a47ad905a1eb224dc7ef09351f463f787d08f8f1fbc3e3476b901e1daa3d5c80f0f551fae41788128f0f20bc3c3475590661d523f1c7eb10711c4e40d87128f4f206c3d3478190561e02388c82b0e211f5641588008f6b20ac3f146139032184a3d9c8170c251ec640a861289371f5424d43a58f660e923d7c7b107491eb63d783a48f071ed41d247818f5a0e92148c78305211dfe3c082908e2b1dfc14840198e2a006238dc71b00311c5e38b80188e271c4c00c47118e2200623b9c2cd0ee513be1a584ee830316740c0410d80ee04321c2c34d07090df61a6837c811301d4044490580ea321a048c07501210b8613682e0881b0d3c206436386960d8a05bc271016d0e0e1a6838286ff0d341bf452386a2148a1b0c34b06c10da61a5836886cf0d2c1b3436586960d920c9c26f0325022e03a808a80fb01cc03e408d87e2023221dc34b087500be36d802e8edb0d2c3b648ff8bf21364404c8070fcf20243f344d380d6029c269807a839f15dc0e748fd87d20f0a44cc4a1113123de1a68393087523c611682a690171fac40548eb8a72152431448e7878a0d2c217836891cb01ac2e0820f0ff9238635c85f8908f0fbc24e850b108d237e1f882350c15237610d85f691b70ca4119826291af16ec2fc48d586b223363fc85da91970a443098c9f0efd06e60f482a6836306e401081b0811b01d40308237011923260a982a69133127c314479591320f6c1ee8c708f0b0a443ca8784918f19a4246474b905a1d2a394c82d0e51230e1a783c2873f0d2c0298364873b01141cf839d083212fc1ab87dd8fba20243ce489f8d0a1b523b0c89f0ec122f636382390c1922de30e85d10afa184245ac505097922c62008628915b143444e48139026184a455c0290365229e04f8b78914b12ec451c7d90f751ce640d87388e931d2444fc82b0f2d22763348704913717442e78628811f01d40474899912a318c1f08c5e912b0f5c1ea8c6691272d9c04a8ba091131b3c27648778d8a1832439c3510c5121c627b84bc90df0c3c11e486b867a0622434ccbb0fe91cc63c587308fb320b43ec4867893a13b2432c29d0c4a15ea422c66d10891fce2b7860a8e9f1fcc1ac46a590121d3a140c28103691a6e34d86a50c512186336848a90bb19a4387485b8fee1f7a19ec32d067a0a9a42bc27104de00e2429cc930bb9212e2b7839507011dbe3f5876e908f053c274443b80a20f1421d8362906305240a682a68ffb00f403d8c930bb51fde3f587fc89df014c1b344eb89de0ecc27547cd876a0ef4274477d86161df23dbc7b707491f2e38e87ba8f87))) (q (q (ReplayFast.packedGroup 6 0xe2760c27b03d206ba75fc4530aee0a9a72ac34d1ca908062e382009d7b04dc0474ebb87d6018c415837f026e10fc26b4ea580c61f04752880b074617d2631c3e718c53ae62278e769d6f01644644eb5846a34b2759c20b00f537e66fc83f8859f0b3c67f48ab803622aa758c0290ac20e02406c5f70ed22032757c51d0af130ae1058c2a9d5b039427981889d570a0c0d74ea980c620ba73cc5c71cf13a9e2a8853f0c5123fe0458cc1026e086c47f4ea587d61f043dc880b0f6a136426a8137087e02441c2821b0ac617ea751c17f105538361d58e0c9d430f5c74fcd211d3b1f2c70a4e9b8136295a3c2c26905fe1e1274cc547079e32aa74bc04106ad3a561cc842f1cdd3a4e118822d1c0e20c40c44e9186ae12e63ee84b89d1f022c0c4805f00c20cf2746ce0703113a2e2a385e89d1305144154e87829e20aa742c34d0726203a741c6a90bd13a0619781e504c939fe24e8df5879637d21cfc395073d03ae15780ea8cbf0ac432f4c138cd2304a6b2c0651ac939f61e483629cf70c440864e798d7217d273bc49d07ce139a73ac04d06d131e663c8482804300cc01080c69ce70ff421048fd869a23f2738c06307d60dfa1bec3e906f9391e1ef8e469cdf0f141b044c38986191c35a4e6d8a8239ae02983689cd3254c1fb894a9b8f01c46e340d594d6134c54240d181aa034401c4e6793de0e3c4ec4e659cb62ba249cc1d31271398e35287be9c6314ac1c78358965f2d8404e8b2e988f1d64397807a974f14dc44c4b9781b600e25bbce310b4709042d14b5f8aea0e12599cb9716be2ccc04e8b76972f2e9c6238097172d2e9e0518095174d3986525809d15a9397e22186129cb70e3c1c68ae6848302741204b99812a2e622c9c5931cb536ae3188daa9cbb01941c045939cba24f42c989a09cbb16542c789389cb724cc4c18591130d39662dd83d70f01395e09b843f09b53956031880e9ca7124c0814e5189220f543d64db980e236e2727c05906e9393665a84c09c971ae426c485390a601ea724c33304c1391e02c83729c8b129c0a384e89c87083c4444e418926331a71fc7dd097d1f863a987e09c7b1c9c03d4e3b86ae1f7425d4e398b82080a2f8c3cf00f917a62f483ad0be138de0e6857a90bf165442f41c78072215c0e382a69c6b032c0b680ee9c6719fc34083c29ad301441c98d689c63287c52480a3149d38be00d8029036d38b611c814d011d080610f82009c5712443c14e2986960f141e14e278c621982696c0631a591d5631a82b505190c7e17d831e81d702ec0754143812e03bc0a187550e7d11a61ea83f908d21352712c2fb0dd60adc32f88bb063d388e2e485ec9c4319f436a4871892221c270fc49d1c3b0fb41e14e1b91321a742644df380a637ca6dec3451b79386627a83f899171b146454e1786221b6270ac50107f137d62898df4896712cc2ec4e13809601f2708c75f0eed383e0a781889c1b0ef42f54e0b80be3322704c4250862354a703c0fb01ea0a9a670c3ed19c138161d28cb5097135462f885eb0cfe3542701c06b0416063403d87130e5538062a28caa9bff0fbc0a7808a9bfb086c0474dfb867e09926fcc7810f71317e053849318bd1d6e3ad87fe9b7b23242dd8dbc9bef1b142754df58d4e13226f9c55311cd37be2a98dee834706340d14df187f21e9c3de4d438b9208d41f8808d1a8617aa6f7c3691bdb34142f54deb914613026f3cde7121137a61f784e89bcf01846f04de58a1e13a2669c0a719a5378e0a788449a0f053c6834de1908a08d4418833903ca096a6efc4b307f123561a188d49bbb17243064761831a0d643b081fe9bb72de43c14dd99a8e135a6ebc43707320d8a6d9c06f0b821edc3a987691b6532be65781a29bab08246c44dd383a2097a6a5c3dd1a9537464788dcf82b2022a6e6c51d0c51372e3a587631b6736cc0814dc9894a128c6ce4dc78b8208242ed87f70f0537161f7808a9b8712941e14dc1808e14cc1ad4dbf8b821e026dec7a70f5d36ee229837e9b7317043d64d99886e36626dbc5c1041207fa6dac5c103fd36ce00981fe9b63106469087dd19e936be34a8dad8a0a13026d5c2b10cb9235629588d49b531d841ac4da7889e368c2bd83849b4b0e5c41745fd893a113c28483850bfa139a6d1c34d072e203a6d0c0a71ae534860228d209b3f12ac2548d9d8a7a153c3144d2f8e9634ba6cdc42f1b330e4c1b14d978a9a06d26cac3e10bed364e28484c89b231cc403d4d8f8b76176a6c6c4931ae613e464b8c3e9b1719142ac4d898b8232e26c3c3e10f0123c604588f1198136166aa807a9b0705b405f4d81846e08e41534d7f8e4e1e8c39787671192003c4004d7d82b2056c15348f1861a23c26bdc137011533d627c8cf488af115c2064d7986c60d9429c8d009aef19bc2db4d75834e00e26b9c13b092a040a6b8c513099135be22982a69adb171c0ff4d5f80be01841534913878e357a464c3dd122505560aa88c89ad701446b4c3c7086e0d8a6b3c0f901e60a9a6adc34d1ab5359603382a69ac7029c05f4d6188921032647c5c900ee323a6afc553195520be1f4882e9abb13dc25c4d5b8b9223f20cbc197018135660a084d292af15944ab490987e224226abc3dd0aca0dc26aac47506b1354e2e68d518b9618a26a7c5ed07861a2c24784be8e43029c3904c118416) (ReplayFast.packedGroup 6 0x80610485c100e21d9c57b8b0d07ba08043c082d3091e32947d9ca8509263e62652c3ef02ae32940864fb196161e5456385c100e20d0c5838f6f1e7e047c5424faf9f5e2b1c67d8b0b0412170454e8fa9150a3e642498d830bbe3eb61aa84be9f5308242e083f102ae129c7d48133160a360c7d64faf96163e7e57b8b07158e01c42e08ee71f3304cc5824f83961237545634c9d841232727c0ca311ef70e247cc8f831ef53df67be8aa286db02944e140f181e23e247cf836d146136ce2e081a30eb6177a673c21f0bf10db65858f8115b20d4c57b8a9d06da339c6e08133160a10647bf4d838d161a544568b0e86db2bdc5858133160a04745428f7f00960d0c02284191762149456380a7092601bc10485c106da12fc25d868b0d2a13cc587889d161a0f7410f87811b661cdc6c1436d8fae1f6c65a87810e720db4060801904e6062c0db4fad9f5a13043ef87f718ce3e8c5874fad89e6141427686c5161d3ea67d684191f513eae14182f29f030d0c7d58af7153a2c1c5638a8507b6170424a8f3f0fae04cc7c08b0506aa13e425d4fab95ee3eac7d6c11714d53eae56385c100e22c1c54e8fa11f53047c5824fa780de12546854fa58472056c4824fa38d8a14342764fa19dce30fe24884f9083230fa7cfcf8907123e627cece590f713e6e13d81ae915b1b1445641b983c206e27cccf4f1f2f029456b4f958b763e4a668c57119a1135e09d849509ad3e4e03784951a1636823c3c7870e293e4633487089f1f12441d28cb51f1b106467a4dd9892213e46ec4f3f80de3cfa7c5c3eb00c60e042b98efa9f133e0c0784f87814a2a927c1c3eb070e018c1c085731d523bee4158efb1a592fb610f85f681e33e0c1f58cfb06a60e3c5f680a501e13e0e7c18f8599f60e3c1c48afc9f070e1c031837f105634b406f830d1ef63cec518811d02c13e060998b0517623dfe0968a6a9ef70e3c7bd8f7d814a2b7a7bdca9d071e2a8a7bccac7071e2b327bbc231011e0c141304d75835a35d269dc01f1a753dd6135826f036d3dce0868271016a354a6e7c05f1b9d3dc624984bc9edf3ce45824f6d804e04327b5c3ab077a17b27b4c063105605244784f678a8e079c0d8826b1eb53d9603d847506ad3d8e118814d01113d86249849115111d2669087491c813d7e1eb83d316012c8627a850116413d6e6888f5b045a08c446f8f5d867207ac1324f5b9982023c12f805f029a31da7acc3d307aa2bea06ec2351e6238b42e483f10c1a03741308621067e1b527abc6b30bd13d5652f8a9f1ea7348423a8bc69ea32aa42808a9e97df0f5c1e98bee9e9f0e2454d44e589be139424340f380be056422880ab01e6038a5ffc4f50a022ffa7a6c52f1e9706346574bed871e0e245f64d6d831a35b26a6c3cb1a993d265888e5515f13d1e1e585e7077a132278cc3a71e313d161eb83f89e8729ac5428da1160d3d061ea8f3f892a1e0279ec11915093cee1c38b090716395457b4f39958e2c1c5868d878922171c6c34f3783ca3cb279ac49309222f5263ac4fd0a0e31d2799c3ef02ae022a652c0270115311e0208211188e329269ac4ab1a693cc61f7814f011d3cbe0118037035d3cb613d81b0876b0e9c1da85ee9e570bcc794c11305c1343e30a861d0ab9237e4188d0e81bb08d41f885c911be242412f8261011e0374162832519113c9e06f82a69e4b151c41181e70bd20bb40d84f238f820fe2470c3e111c13c8635c895c9e3f0cbc1324e03850606c2657c047195d35e601f8e02994f0e646bc491f808a329a0cec06f123d05ae0b5819c9cf30f8473c4d59892a3562712c62d1c4938ae1ea8e2a9a9701c46a54f1d87ae38522cdc0470b35369e1f38da68bfb0f9c2fe4c0d85623032695c0471a552ec60228bb08e83099c3a04631856218c2727c3df1c9d2d7e1f48b5e9baf01446eb4e278562389a716c3f11c5935862518d609b3301446cc48cd919a0d6278dc3ef02b60c3c0484e7d809a39f273ac3c91ce9212e2e7884a8ee718fc3b94f19876a17b278bc8030bf13c562e382029d9b0f2c7664f1386660992788c38b11913c3e3e583589e1b12d42ec4f0b8922135a784c20b184d3c1e3268556901f0d34407428f851e181a782c51d0b4231ea755c04f1d553c0e2a684ee9e030f2c359812102c2364e24e8d929dff0f5c6958efd8f960fe277dc30d04793be638e88029def15943a74ef5871232ca779c3e11bb53bc6227839706f93bbe0318da49ddb124425e4eeb80c6368a439c34f10e535ee02b8d7a9dd3018c7424dd38436374a773c34509220f6c3c04d0d80a23432772c5451d293b8e2a283649dc3124425f4d1b878e346a6cdc3c51b3532be65783589dbf01342178e7c9dbb113c2424edb8922361a76cc38d1191183e1f383ed0af1182630783b50c11303631887471b5518161a68067181915662ae83c70ab10d7e1af8557079610f2300c6010c0a0f0a76bc2bb0cb90c7e2f986bc833b032c15a819d063d3b563ac871683ab06f40ea42498c6e0922318c63104e92e2e1078b8a8cbf18c432f4677812e2b1a16dc67705b53b4e18786d69da30c241704c5f8086317a767c2c10c9a06a41434c458d5217b20fec1fb03fa3112766c6b30bd93b2e107807a9d9322ec18d47af8f361eba404c5fb10121352763c18d10013b1622784e68d631ac43144ec380c6)) (q (ReplayFast.packedGroup 6 0x404c57b8b0d1c7a0a061ee85bb0faa105c2478281160e3b6c7ee8b05022a2a12140c3ef029e143c7f18f30810f03c4806837300d60fc480a80871c5a02344f18e0711be2acc57b83431f6a2b1c3cf85c1196637041c38cfb081e19bc24685150a1e2c14583849107b61e0a043d015024a40541f880f1201a08541b98e2d011a278c53588df1c0e0a6480d9019010e21ac5878281202f1704563428185322bdc4f182150082405c1c38cfb0cde0a0458290078d2a214a140c01b0a2a0a0480350199e6240640475017842a01041a18f5311aa2c1458490171c79406e6ff808b20332c1c09b814501aa1254542501793c6006c08a8281150a3cfc583501581e20dcc8094f3f87b63cfa809c09f153940361b98b0aa00f1234806848a9fd30d440c88038983714cc2958c1a9bef14346fb437381e20d0c1b98387071e0e247f48ad715c22b7c03183eb0702203c777856315ba2b8c2dd90071ffd4046405885aa01f19142af500d8802116a804c27b05a1216e1eb885aa00719a47e144b589f626021b9c0f11fd2400c5708373200a12d457185bb00c601041a188d515be3bac6128add0ac6401e4158d2d028a086c7798a7e896b3bbc8038ade86e73fa4078900315c22b5c8048adf06e62b8c802804106863d942dd806b00f6214c3938417096a402e0958ada86e7401402087a11d2e32cc1ac840f155a14941b947a19b221e821b9ce2d13aa0fc404688df053206e43378e0707a6010403d87270e521e8c3dd83f909e6121c21f837306e2015c2b18dff1fde2b7427d8ae4a0133fa40788ae1200f010471887a10e6201ec802c20f1581400e7f480f11fff028454b4ffb857e0a9a7f8c43d09113fa605180f09df719bc2454c078422081c603491f8926247a779c06f092a3bca423c06307d60e0469681cd1df503c60788127108d3f761f08f3e9f231adc28b83371f2122761f7814f0121211e44e8a30902b19bc2da428180c2017c014850f029e212c1f88847093a112427688150d960a9c0dc86290a960a022d7c6030b5d3f5e2dd8dda9f673e2c3f08e4090b716ec2fb45e190b617827d4cafb1dde2c6a7cfcd210fba3e2a7ccc13710553e2e2498f7f883212ea435c51710d52276078812711393dbe10f85c7031a309a7a5c3310311386610f85c71bb5375629782051e95227644e838f1baa0e1c70c8f8b146d3a363d688029c330d4c66a4dd5870e0d4c66a8ea9146d36fe0388dbe984b0fac612489d81e222745198dd5144204940784dd5936634843cb879b0f461ef46c18a3507de053c2878dff1b9e3a1c798805700c228bc1e983f906e6140421f8a3d09d60cf41878e8c9b070f5470c4b799b7228a244ec12b01e111162e08a28840313341fc41179dfa3482078c0f1022e080444e44178b760f743c044118b760f743d6439d882e104422242019efe3e643cf87f70f2e2b645858201073a2c341f083dd160e2bdc7758f82873b1fdc5858f9f0fee2c2c0968ac714d637545848133160a360c1ce42019f321e7c3cb8b0b15b20d0c7d48201158e2c342dd8b071e7e2a14038811f1edd0806586834316f22c247758201158d2de61f78fd716f23fa457b4fa99f321e5c3cf87f716162b647d48f9f958e37545848eef1f3d3ea67cc879f0fee1e5c5858ad9153a0d0c56380710b8237543c08b091f523eca7bfc0451efd3e9e5838a851f4e3d0a7cccf7f1a423e6244ec11714611ece18386d68bfb10a47f8411781e23f7444e8ffb0bfa045a24dc49b0f65045e54b8ae3022e3ff60998ada822f0f5c1a1850307f21eec3dc871d1faa348408b45fd9ff622747fe8a970bfa2b741ea8ac10b8201c41a18fff1f7117f603180750bfa2b6c415813702ae29fc3a490028bfb0f342fe4ffd913a3fec54b8ad71ffa0f4c0998adb0a060fe2801c12d14c9400669084191c9b39343ce4ffd95822b5c1e983430f763ff46dc4fff8f721eec7288f3f15b6047c53f4ffd8e3a04cc56d8d210926045e532811714fd3fee44e8ae09ff315dc1c24ff78ac63f9a7fac4b50f593fce05681609fe302bc6b04fef8cd216ba7f6c39706fd17f61a685fc8bbb170410485dc9b0f01c46c34c678892338244ec0a5154a0d0c0998a9f113a2a9c7f68d2118cd3fb62dd83d70f3e1e5c3cd880b0f7a0fe427984f515420fbc7ea8a79094e055c0478fe39fc613b27eac06f1fa922765528a950b82082444e8c67825a297a44eca9f008a348420c88d50f3e2a8c3fb85dd18ce1a2c554894f129611c444e89531fd713d45504fe98ac6018c7f3c44f07093f962dd85dc9fc71adc10d85f88bfb17f470f4fe1806606da7eecfdd14553f7e0378f409fbb02945124fdb82ae20aa7ecc06f092a351c26b4fd78aca2de629585bb06b223343a7879f048e2de27eac4931cb13f4e09b87489f3b3e741fc4fd18f3e1fdc2f04cd380de334a7e7c533195d3f362998fba9f9709ac13781b49f93140c6254fc38d8a3f0a7e3c0471a453f163a58e529f8714343864ca180b63282069c0d3054d3f062b289849f7f3abc4c24fbd8b82083464f47478e8e197a7ddc5bb11993ee61ea84fd07f13ebe184823c97db171c5f64f89806606ba7c0c23910653dee18783030e1103c67c08f7b01e21e7465a87970f3e3e247d78ad89f6f055c0474fb5956614cc7d8cac70fee32727d7cb0b0fee3ebc7d88ac70686) (ReplayFast.packedGroup 6 0x1f8e3e5901485f3023417c85c111aa27bc6f042f9811a0be2379cad1011a2aac17cc9cf1bc10a061b9828105f22c344f18d3285f30a0417c83870b060dcc1c48b8b0de60f545e283eb1dde20ac696900d0fc627cc0a6822d1e4e079c70383390cde40225e2c3891602277469947e386e61f8c03583431dde20ac6968ad1157a051410d85c1031a2a3c24a8c269717143c5e246f39f522c7a140d0350b760be41b9804100d60d0c80d8f211e922c1c5c586f30a66176c3fa87d51fba238410d8d2d05022f3c08a8c5c9e93278c707cf310462143c6ff806107de383a790c5bb06e601047908b8b1c7a0e241a187d51fba238410d8d2d15f204545414f21871216ec1c38373008204ac8038f48978b0e246ff8eeb07de3cc46e7806113ba08c41538e0717890be681a82f89c1f381c46f8bc58672383a17cc2f90d2a2f147e8837305f22f14827904b15792f1617c837300d60d0c10b820f178a16ec7908ab71db61ee478e8c049e43085c6ff814f0a1e3cc403082310666414217cc6db06e6010417c8bc51e420fc482685b9204214cc46650219e42412c1b94f2185f23b265e29020982f1e846594bc586e61f8e10b8db315790be67908041068617cc2dd90530f2a0be47dd8533156e1bcc80a8ab50f7204547ee8a7a8de7305c08a8ef717890be679085f320a61e542dd858302ce09140208217041e2adc35c8c05202a13ec3dd87c10e3a202c3f1835911c214c42eb86f30de20be415b8ec90cc1414e1b980411bfe053c28783ef1e620184118901b1f7614cc82883391392237a828c1891392381a790c3731dde406c790902195a21704810504f8d2a0104828504d846a3cc4716860d1a66188436a504b939234ca810c041119a14cc55e4f2180823eec29986db06e63a1c415814d0dae3c8455b501589f60fe2465c35911961e5a6d9c2351c9136262958b2688eb2f1c23a8bb0828f051c80f4c1f8a6614ac60f4cdf87c61e025c5c3e11b11236e34a8fe486e70dcc80a804111b62c243ff8b8e91b740d466f43739716414c5c5838719be0e241b981e719ae15bc6d285b50cde025c4dc88db1ac9337e8108db3161e4054810904d20961cbc3fb8ac70b82177c34a8cdea0974054020807aa043412c04b90211715412e04b8b8b07120dcc80a806b0686291452685331de2291c52985c10bb61fd43fb8f411c56290408a8a5086e7413c586904f1b662c3c5c5904f209616ec80a8387161233ec2958373066625543fa8f1304c21f54782821b11c2318c583504ba06a412a827d047202a36cc020904ea0a7025c810504f812e413c828c5bb10a5413e52d869502562942825d04b161a40540209049209641362998ab2a097411c80a8041208a14cc824c7ff1b1d411e04b8a58a08b025c5225043874a410665a84bea07b01ac24a8d0b0e41362634a85bb00d60d0c27b84911db638143fa8355207532e630f86b49717010481e852b06b21e7c3fb90151716025c5c7d01719712e2e81e9015008214ac1ac879f0fee2e2c6c48b8ea07b40f45c5903f812e2c2280ad0372029325664a8d20a07b2e2c52a503b8b761762604c20f181140e6299852b15712e3e5c785daa05b14047b84b8b971640b481bc20f0ced40b65c59035012e2acc563818d205a07447e7503394d63d4c5824b8ba06a2e2c81a8041148a14cc81988cc9fa314cc7e88cb2a06b079c78950338b82291a818c76303fd40be04b8ab2a05b32cc3cf87671f7a086c80ec33304c536ce80e8db31612405c8148cb900821ffa815c3e90e1e1c2c33686c71d7f35941bf8ebf070140a61078ac69b0b01046c250279aca203a812c20f15992e3e2e08b8ea03b025c80e4b8b842e2e2a810c38f14a912ce2dd8f450966396280ecdb31b1240561078a469b1340543cf87f714aa36245235015808238c452a4db3a04236cc812901b0a2e40541c38ab319be14cc02087a117623704535840f0cd2407280ad015156632cc3cf8767161a30445635015a02a406e10b820f1555405619f85d506a6409c1c389e30a2e19a480a870d03c61b1c63b8e070916037c0c4501987d215bc80d8e5d203231da813c041156614cc659879f0eb21d9c56385c1193e068c10d81d1180140965278db3812e36ca80ac5170cd240543874db3a04a0e1c810833f0baa01041a98a450a66085c28b86690e1e1a2c80a81d11b66291a812c097204a07448108a45042e3f3c0c68a46a04b408419f8097148a32cc3cf82630ece086c7de8a46a04734d40864c9989263262810c1e71bf5407e22783e709d1405680a86450b6d407607b848ca0370fa42b7882f0b6a3974033866b054e406611986c70c1140562db85b50a3a157a3a1c4310e854036031837e916b1a5445a4f65808213242078f649fe719a42db4f8394ea106458b46c98d921c32465cacb1fba29f2113c7cb1e89089611382251195355603d85251aa93bde7ee8e3c9ddb158c2d94c2589f23bb21b9c5bb1971021e1b9808715b103c6295804107163bda043c37301e201ac1a1808720263a1c4158d2d16162c1c0a2821b042a2a1424a8f830b760f847ee87ad0fea200c6124f83842a01047c187ff9b221ffa7f1c5170e15365633485170e19309665c80631612309477585631b2a2c1a7dac0ab1fe53e0e5868eef1f051e0e2b18c24810f0dcc078804100d60d0c8068215010e)))) (q (q (q (ReplayFast.packedGroup 6 0x36a60238da91ad92e163cd835a8ec3011c7668f570b7214943b04b4387ae0f545c24b3f87f22cfc7dc8507170d2cfe5a19015167d3f46020872900f53f3e35c84fb1f9714544ce4fbb819a11b27b2c3cb093a1acc2848f649f53085c7bcc5bb0ff91ac603d8c9b1ad91a8635086b09e930434172826498eb140c63a4f218a0a31a276ec987130a162c4994ead8b8e2b3a60fc49d203d28660f281df054d2176690879d196a1cec20c8749014e3e2c09b8ead017d024e42e8093207d21760498a548cef1aa442e41cb838e072c15340939bc219dc50c8c1f012640cc0958a9c983f293c50cc09702c604ac50c46779836307c7928676983f3c9460f4de19bc204941404ec996422c4427d8b188503025c1404e938a4a32ba101c1050026080a6a8c5e90d5e35426f0c1251bc1392e2878edc9bc3058c5274d899716182a617c4290819306e06a8c2f18353556549820b152934662a38e0299a3141c58c4c398d660f2c2f74c3584162b1a619c21b04bd19de817820b0ced30be04b8b0a983f29141058a469837035452b4c1787ca12540a08e4a98130c1c3064b8b845e2e2a42ec33510b92f3e19a8264978b09ac13781ae971f0cd44114b8b84660a9a0dac05f060a06d250cca511ea628fa3f5c505200114c663b825e882b07941e8c32f04c506d60da826b1ff5035602080d507a22c2429583590f3e1fdc8148b8e87a303545c580f1008206ec46a80a10b822a520ddc0a1154505662868ce081ab035450c8bc5179e2acc0f3825e81ab28640788a9d178a405c06a8b0707a201041a18235161a0f840ac903302423e9a0acc06b00f62c3458387271e723f74582811b150903561e883ef1812023c50c83d101e22a745e28bcf1566079c4f089e513c6010409b815902b6055c542807b0e4e1cac64b87390f360d641ab85250a6214a45638f371c0606c41538a6b01aa09cc0dd80a7082a126408080bd0fd60b5407380e90e29302650c83d1178a2f3c55981e707de278c11682311812373c04582a704f600a400d81ae981308b44f180411afa01ec3958f370f3635225e7c041182d2f168148a1981420f445c580f114322f140e881e715263f3c0c68a94978b0fc411a80f113862424046808f04c6017c182832f054d28660788b8b00822a9c7dd85250a662a4c50c81e703620bac12d4a1981e20f440208b8b1f7614942998a9303ce16ec1a1822d178a3d5479b88ab1432022c1f78aa11dee048453c4bc583ce380a5c5c0a1041e03c454a4a19938605546be8a791dee2a82504c06119a1255619a825c919b1c746a448cb88a23382379c33504c10f4637983d08fc702845544709812e296a379c0f102c50f460788373949e0a060498a9c81e30dcc1e88d2d050203c44f7866b961e0e2458143d187a20dcc1188235045a0a04078866b070e1bcc79d8cfb07d620ac0318381029221942bd82a71c0e187419c81e50db22c3c28b866d0e120bc4168466b87a20dcc1188235045a086c140838701e2406c335833f0de63cec67d851707d620ac031838102922194153866d1a2d0f4681a83731e260f4480d87e30baa0d4c30d86251392157c29989548fc707ac3f143d181e20f4410d80f10cd72b4c55f85c10a6630e47de43d1842e302217cc14502190a061b98db300820a0417c83d115a2170446a8b2487a30be4078866b07a2079c6008b2c8cd70be414080f106e608c41e88b2d067e232c33589f306e60be407887e316590f4676482f987a20be414080f113de23321e8c2f907a2079c80e43d185f20a041e889ef867e09821e8c0f100823f3455f42f985f20a041a983d11411268e2dd88d487a30a0417c8373134601d42ea807906a60d341f58e87105605147408f690c4e1884312812b0ba60f4425683c2919b16ec0208d891199268e2dd80412072233217cd03505f1232e0f380411bfe006c7078d551f9519ae3358d1885f30a040208fcd06e603c417c8299053e2afc3f1c33f0a2e3a4a17cc373046208b44e48f5d054d0a061078ad11c920dcc10d8281041e010417c90250a560d643cf880b158a2b1c2b2885a85f316ec02083431d0e20ac0a28acd0a56232a140c3331046406a078c0f1070e0be414086db06e63cec5838cfb07d620ac69680630702053411a8cbf0dae1f8c29589ef18351f8e4d186b9161903c614082f901e21f8c1b982351a5a2e2c0208a190a56405c4664a19811a28646f04b8b86a62f123f1c2f9161a0a0417c80f10fc60dcc02083531f7614ac4f78a098736252a4f7ca1907d63da40f28f128fc7010460d8fbb161903c617c8373042e083c078808d180a28246f040f185f20ccc107821705020dcc1308265045a08c40e88c33186a301450480f103ca30bc1f588de85f30a041b982f90de70e241c7838706a60d0c7338afd1ef2383c1f5882b1a5a018c1c085c11636051410d82350ac62a2c7798b2485f31bcc5c582f913de0a041b9804113e62c9470788d51c622c7c1d087e297170a041b98353171608d46968bc587362f3a5c5c2810baa0d4c2ad86f313de010460f88cd13060e842e08bc5073527be140837300820d0c2dd88d5209e27bc5898e0f1636045477b8a8a8de7083c10b83730de6083c140837307ae2e2c4e78e0e979f17541a9855b2072260a5e2c28106e63a1c5c542f986e60a0402082f8971701045668acb1c62) (ReplayFast.packedGroup 6 0x3de24d3c38d0b760f741a289a7167f083c54a49a7807a01ac5e388530e4e1ca43c087bb1bbd26362dd8a5f152a083c0f3803d05ce2a7c8038aa90cd2054a4b5c05313861d861e38dee8e273d143458dea85cf153474a41538a9a0e642db410d85ce04341a98759021a054c3b087130712011c51b852f0aca3bfc3a7850703a22f3c51e47138ec2054c08683890e2628e466d8fcc8e270e2402383dd0be628843898a3d0a0e3a841fc8a330f761c741ac85251ead1c4e33487128ec3054c51247139d061aa45e783351d9e0bcc38787070a1a344a353ce83179e14940e88cae8d33144c35383cb1e8e38242f34153814204341c4804706a60dac52f815307362a8c297859b0aca3bfc7e3800d09e61e7c3cb879d0e321e8c39d85971aae196421f848b0906039467541539aaa0e241a28f5501aa2a9454a85c71386011c7b286b31eae3b343b08aa11e32150c6a9821b1dee023c7bb842514f2054c780410d821a0b9e5598a930142289a163c13b1b4212547fd41bb9132144c33484c9091a120c34c80d70c5203f46b08295058e345a086cd29021a1c4c4b589c303761d445518a9f05ce13cc7a886a9066a1bcc5e7870f045a0b340f9496b837602844d98a330a061d4451b8565071a16667a287bb0f821ee440587a31aae10fc51483dd068a171c6a58d870bea123c2498a350d6e288c1f7815709e10b9e1c68f450f721e8c6ab843f1192002c3e087190f7615943a883c707ba0d141b585f3131a0b9c6a88427134d0b9e1c6856506d617cc03a85250a9e3abc2cc8957132e066428c813512d60fbc6e4815705ce3dcc6a249a7878e35441b48e0d003e10324c6c751078e1aa474185ed1d5e16e468289a71fea26323d0c01f1ac11c4e694810d03760f1c1ee836b0be61c4c512842f0e9a28dc2b2838d0d6604846c98a23146a13f478a87a10f722cfa3d0cc03077a37d2389cd29021a06ec1e38345014210bc3a68aa3071a1acc0908d9314f22a8424a87130f76352c54a47139e8a13cc7b584c8837706ec6518a25147228cc66d850307ba1c4c1fc87bb0f821f146c7852d146e0e643d047138a0616ec1ee8345070e0e3451b87a10fbe37b451a83ef1c5628f446d88b50fea123c2498cbb0e26288a715c50d12a537b6715807114511e862dd87f710163f946c788db0d16149451e83350cd21e843834ca3893200fc03583450b76085c0508a5f153e2f1c80388531cb21c9c554868b15463b6c19a86691542143438741bb837628945108a3919b60d141ee83c50b7610bc71c8ca31bd938e66c98121146a3e4c5114ded8d161aac7f28a3d0fee141c7914ca3885e26cc1e28387071a39bc1b18a370a4a14e400f8d8f0fea325c6518d6d9b2635843504ca3946a36845a4c12114451c4e0ab8e39145106ee24c803f042e01ec39787f71b1e14942968e95037512660508aa4821b34a451890210e2630d44f1902116161d445848a31160a2a74535806b07ba0d142f98bc70e4e1cb43d18cb5093204341c388c900ae2b1c79c85c716920fbc3c0821b0122124c0ab8a8489330f1c4f1834b00ea103c6828cf5160e0fbc6a7410d946229ac5828bc70e5e1d9c393902116160f1c03583450be60d8c00f8135158e3ce4253815709320b4c0864751878e15146f6874d878e0e642a283608e272c2c1e38a6b153a0d1421786b302422a146c98c35160e2b1c0c680a7007e01ac6d087510e9a1d9c3898d6d00ae328a810ca3114d601ac1a28217178e1c9c20b9025204239641cc8b08a04b123c5358a31042e2f1c39787670e4e16ec0358b051db63db62498b07150a0fbc0ab8ac71c7306347de8e3904360b4c7b68090a04329ac10b85bb085e39bc79ec5250ff934a65748a99121f028451647a1921e16b23acc7a115d234a43ac4d2f98ee3c7a694c3dd068a2a745858ac7079e01c42e3807d003601245358133160a3e8458383ef1e66022c54281371a511d6657487591a5e011c5188b051ba72b1c03583dd068a171c105807b0e4e1e046d6c4931e7934be098875995d21e843ac8a9d161629ac5188b0508322b1c1058bc708ea1cb42928cb51d0617a4587868b1b591d6657487a1008e0f741a28a9d161629ac51883cb00d61acc56385c704162f1c393872b0f021e6c2478f570a4a0d6c2078121099214247d341a1831a1d643b381a11ba635b2651c21b1e3233023d0cab315d234bc0968533008e16ec1a28a3100d6085c0988b050f4201ec6e0872f0e4e1fdc65184169a5f34bc574501b8d2a40ea697cab31a5e29ac29985bb158e083409987f9160934be53585330b7628c410b87fc9a53124c685cd0b1c81317e0388c5e900b361c3eb8c248f4f16ec1ee85f7100620143b187a71a5236d2358c20b0d61331e24a8d2f198d3ea60a2808b0766043278acc970f463c546b94f0980e2171c0c68f088fdb1d4c3f64b498b8e1cbc39387670f462d2278ac00d1191300e35385130bce3abc4cb420187ae1cbc393872910161e043dd82010be920362e3880d1ad92d260ff800f119120d641a8b49041e300a41ac217106939662968fa8906b08345a84499831a3c5224bc20d0345071e03a8231038d0b56053807107ae1e7c3cb879d0f36202c64b8e590e761ef446b885b0202126424b80bd017e0fe42b382d50c76141c41a4dcf87de373a7e6c0471f993fee3a587e509b1)) (q (ReplayFast.packedGroup 6 0x2bb47158af4844f331453341f9998a2aba0e3c38903f229840e38a6283f30e241ee8117156a2b240e3c20d1f990406085800b1906384c66283cd0202071c52f81f907122a620fccaa5068a2a7c5518a95153227144e0852b00e21074690879f0f2e1fdc25941c78202297c005804b03ce2f140808e13079a33140858345152a2a7c54c83891a423a843cb8aa91b0e13c46e78aa08203002c70983cd198a320c085810107ba0d145338a7314da0e2428183f90f723f5408e8a5c8203002c70983cd198a320c08581c7020205c61c4838d15dd04060808af1044e2c52080c3dd068a0474080850307f21eec3dc871d1a421c4a080c5bb07ba0d145758b131592279c4f58a87008a268c20e80a71f2638c47a2879702ea05c464b82d503f204020e3c00b1c260f346628c8302160d140e3838915d62bc408e8a810e262e3c24987d7116a2bd20e3c00b0216320c70983cd0096079c5e28cc5038e2bc458a8ea11b622cac33a8b1c838f002c0858e13079a012c0f383a9074e33141ee8345023a2e3c34c83f90f761ee438e87131a42071c5648dcf00e21a4a389caeb1faa2a020e3c0451a92071a34cc5070a062c620e3c8ab1a763cdc0e38cc08d2716ec1ee834518ea0fe43dd84111ec22c447c98a86822f140c08b46759b9e13c2329c1330015042e085800b0ca6331433a468d885e0e6473e46758eb2303a329c10b06a607fe3ac8ab28217002c6418e13198a0f3408585b303fe29aa2d9c36b19f907fe5748b0b068a2b1c58280711a421e5c20b811d09262a12085ca6b153a042c292800b0096079c5e28e13079a331464183450b66315c6148c5100e207fc6e784f118b6406c3fa8417092604745e645b38096079c5e28e13079a320c5638b0b160a01c42e38bb11f421e7c58387f71b9e406c58784f183ce269a0ffc11d09e1042e005804b03ce2f1470983cd074e320c1a2836b0be601d44558d3b1fd2330463f8fef03fe2f0c5d48bb9176a2efc34a880502162eea0ffca9d06d6002c0f3804b00ea34ec4558fe90be6384c1d38cc118fe3fbc0d9818f01162f141ee834503fe0e1c2d9866f1afa055456385c71f4d13c61ee834518ae314c7ca8bcc83ff002c70983cd198a320c5858ae9160a2c3c34a87ea82173cdc4b5400b8016042c518410d85da0972085c00b021a0f741a2836b0216278c54e8a6b161200f40ff8ae919f603545858ac70b8e13c47ab852506b21e5c3d18f110242015c7d38e8112d513c6535806b07ba0d145828fa11a422c1c3cb87a30f023c4424980571e662a120ffca6b09e22c146f981ff01d22c2a278cb090aca00f41128b0b0ca60e1c074805300d60d9427783a7075614a42dd83dd068a1cbc393880b082e3b6c2fa8493160e1adc542815709da11742784653807a01ac17385299d962b1a173c5bb068a1c9c1738edb09a30fbc58342e78b7615941ee83450e5e1c9c40587a3082e3b6c2fb88c909262c1c10d8057150a055c048422580a6278c3b041ff80a6239a085c00b021a0b9c54e8a6b0216134458580a9815203a629280e791ca2b1a061cb850e5502a606a838714d6079c7f98b0f01aa27844f28041036209cc5638ecb0e561ce439787670fee16ec020820f19b22394349868d06aa14a406180c101ce03a400980a9044a07fa268c5471ead042e535804100d62c1420c8f25161616ec7d08b07021614941ad879f0fee406c5c78b0e8217278c0f3810a85cf04340058ae91e4a2c2c1738a6b158e00f4765872f0fee083c2a681e7160a236c58783991fe50c0602983c506c9042e79b88ab12d5002e1ee836b00160d4c1c4871302160e6c5128a21136226d451b80450aca134451c85bb0a5638c43a7879f0f2e1e6c3fb880b0e321e8c3de903b0bea17dc2cb8f111f721b7418086750ca606f415d805b0efd13461c48a37044e28cc2b289b513620dac2f98a29083a3d147df8698883b171c2b2804507120f741a287bb0f821ee438e8d4b10161e8c1ab835907fe17d47888d57083a149c33c84d119411a664d985070d3228f2113c503044e3482085c71300160e2408683dd03ce289451089b3008a042c7928a39131a14941ac879b0f7a0fe47dc8507146a28f46e789a79046097c1168cc8931b16ec0f383dd068a22ac4d98f370242288c7c9896b1469042e510804503ce28cc20c85031b6238ec7cf8a35091e288c652815702163d224b5c3ef1ba1237625381571bd11c4e005835306d61c4c1cd80a1071203541ee8aa51546159446e8f57154615941c4836b0be63efa46eca950b8e297c54f8ea11a422aa43cf880b11ba1bca389c00b0712043405080d51e4a2a92005c10d12d626344d38a2d146e0e343898a39071a28840058f451f72141c2818a35147a28cc1e2842f0d56364a005c5bb0aca0f741a287bb0f821ee43a5880b0f4617d44648d570d6e002c21f8411091e134451a83ef09ce13c4284813702ae28cc7208a228e2726cc2a98d1b078e103c2178d05146617bc2818712934f26344b5810d07ba0d140f38a2d00a615347928a29147201c42e389a7070e0d941b383c5081e3fcc5198a3d0a061a544028e05146a124c51188ab1e65269e5168f251472153402981e707320b9c1b38ff31466103c51e85031e3a1a546f5498d944a25ae050810d1532297c4b58aa5131a2a8c4d38a9f078a10bc7358525167e) (ReplayFast.packedGroup 6 0x2c57b839501ce2acc10b8a6b0b763cf474a41ff89220f842dd86b9116a17d43ea87d683770e641e28e95085e14e42a48363003e06ea0fbcc6f09f231ca073c54d060102a600580a901ce243c0fb8a2114e20e3c06a41f782e201141eb85bb07d6018c0508a37071e38c43cf879b10161ef46968fb9043628d47fb85f681cf02a400580e7121d071e0508a2081cf039c0b8c0a1145d039e1eb85bb00c602840738d2d043605c43e0880b0f0617da0b8cfb91dd628d2073c9b300c60fac1a183d70b7617cc1c3900d070210fc2b18eeb146a13f44158d2d026e086c51485f700e2200c4038e510ec61f9c5198fbd09b6289c35c8171147902a60548a6b14622ba4584852b01cd02a605485bb14d628c45748ab3042e14cc3fe40a9946202a457441a1807a14a2054c0a914d505c603183eb070215b42b9900d1dd6114c22581e719923fcc33485130a961c3468b86c30c5102f66648d168017002c096800100160dac2f98a25017a2a8c0b881a11526071c55283c71a1a3abc6aa8956838f00fc10b852d209106860b8800100160684000836b001605c42f98051017a07dc5518a25167e255a0d0c179154905c60008a9d017a2a8c1c68565144a002c1b58a99073601040b88a931dfe34ac29784f30f3e1e5c3a787190f4607442cb8d57179e196421f8f510866120a0b8c00106d62a7400580bd07362a8c1c685650be6013c20e40bd8002289454e800b06d602f454c810b153e0dac05e8a9902d22a4c4e181c7154a085c1a281f90a4a363c3fa8fd5023229e205ecf4f01aa2a9409880bd1526355454f8a9501aa2a940c68fd10f763c743538aa8822f0f1c6eb4001801604b400041059faa1ee2000c00b020a00041c38117071a05c40508a3682e30d14050843b146635ac0fc8a390a9a289c66d85bb03f214942ed859b0fe9045e1c3843b00a228c45828117161215946b5843716160d8c1b383a70a4a40a42dd806b07ba0d142ed87f50faa105c77385f709262c1c10d8fb71509045e028811716160f1c7714117822e085c0b48ab2822f10ec582806b068a07e42a68ab3007e01ec3938dad082d0006082800b0002045c0508a370aca04c40ff8a32822f02841ee810b1466140c1fc87bb056228a2000c105001628c408b8b0902622c140008b0b044a2acc518803f160a374c0054001a05201ac17385bb0aca0f7403d8001119236f43d484910926202c5838a850bee0fbc0ab8dfc822f28c44f181050016045c5828171156606840e38b0a834300fc03583450b76085c03d872f0e4e1d9c20b8ee7091e3db20b8c54d03f1045e08b8105834204140b885b2820b06841138105014228dc519856503ff140c2cc41058342089c00583dd068a28c44f289e1160a2ba4584806b00822b1c2e38119150a124c6a587810f6e1e943cb87531e22355c74b8359001a016c2938d73020a0b5c1ce41a186d6068466a80a106d6068466a8227001607fc574804105aa2b1c107842c85ab002c035807b0e622c141ee8345158e171c6d687b6834312cc48784b30142089c259800b0ca6289c51981a11452011c4d98345041a28e415887bb1e3a28f474186f3179e1494118835918ee1e5c6e78d8714690ac61a28d4b092613c20d0c227096628cc281800b0ca6289c2c1834505aa28e45148047146601c42e3818d0d4e28f478e895312961eec3e0847d08ca11c423d8e51034224944a8894f12b20ac47dd465387ba0d140508a330a0602f451c83f90f72166e7ea84f18232288a259c00b146207fc57480d5085b079c68c8b0a883b07dc4c243cd8a862e9a16aca2d1f9a289a113c131001507de0fb8eaf0ac206ca0fcc051086e0e641b341c7878e01442a28369085a35420bcc553078e34320b4c1e70a9a380a08bc00b02170e6421d410183ce15347f940bd83ce3462005c3dd068a002c08580bd152a297c03885c7198a2a641c48133023a2a7c64a8a78817b0404085800b022e071c0bc80bd044e0e34662816882eb39443dd8d8282d30f741a28ac315e201c42e383cf00fa006c0998aeb0a063d143dd8e510f5a2bb42498f33150102f61ee8389008e02f45318a710b8e15942978d2b0e9e1e7c0e8880b186617da05ec047071207e42b2859b0a5e34ac77f8175001a016c3cf87970f3a141c27e87190f461cec2cb8d57017a02fc32f81690d7d07e659183cf00fa006c0998b130a0636c47cf8b1b1e662a2a0bcc3dd06d62ae44e489cb138e29845558abb03f20e3420e83cf06a60fe47dc807d0736141c55b817900362afc4b5833b12e1089e6628aee822f002c0e38117044e0f741a28cc515e22b0c4ec83cf0b8e01f400d82d515da3e4c08e8a8085ab0fbc6e7896b1eee34ba08bc1c70ca6042c00583450712045c5398a6d14c60f3c03885c700fa006c16a8a771e3a1eec6a58e51092629bc7998a5c85ab26f42f986a9179e0cd474185ed1e3207ac2d485cd011625ac70b8706822f042c1c483dd022e002c0858653038e0e2402283dd159227a458a85c7079e01f400d82d50a0e0fe43dd87c10e3a202c1ac85251a223ddc660821b11c22c446e78d2f12d50b5600583cf16322f3c741811d0d521bcc19a8ecf0bda08c417985cd05c1071e32981010216002c0e3822700160404329810b038e07e46628ac3041a047457585030b760f741a28a810e26124c7c987d7116a))) (q (q (ReplayFast.packedGroup 6 0x3bea00bc7631b72087c00b8db693d71a0c36849c38a66270a4f3c3431b0d279603a83f1196127865788aef0a5a2aba4e5c6230c3a12b23adc6150c3a157a2d2c5a50189125e24b875b1939271e2e483ed1a89051e28784a7028d1fb672087ed1e15270e10b80c2936b10c46c949b180b2317a482c3ab0696370c653424b847224120edc1bd0496076a4d5c59d19790c8e13582c1054d0c861878d1485ff0bfc5ce428986460a2419048bb863a22ec6d5465f969e2d1a32cc65f135619644bd49af869614f46a6465f8d6e197a000c1670001269e0f08a0893470d1479f498f8146404a4c6c0a31ffd25e62818bfe92e704144f1495b868a352a4abc2051d8d064629f8190844b320c11242798c7609e24a8c3cf0b31253e0828a0091ff03fc50d41fd87c223fa0cbc043032d050e03881fc8197032c0a1494d80e2309a404c3e1101125061f08ea492470f746de48e78fca3aea464c4a702ae0b5a40cc563087e1b1467083ed183920161f887fd811a38b446f47eb8e4e1ed475d4417868a105a3f4c33f1fc502a629b80a88a470d643ee84bc85cf01341734191832215d429147d58cd20e642da47a9872e4062298c90900be08d47bb85308f0724240318d428eff24240468e0a8eb31ec400d82e68e9f1064260474d8c0e0a3c44f472b81063902389c04510b91a9e4c789730dc22642351c215180d1a6665b8bc68d271adc26a467586060c340c4465f9356197c32cc6e50cb1197e36e89788cb31bac4d746539286256c370895c81870104061807a8bff17fc0e681fe8b9708d460045b38a222e822cdc4a3094a0ef41f686c51c4617ac30386a31b9916663548e228b2f0724290857c8a9708147b741d984ea38440ec4279855e02ec13c4529809e0a0c0db45238b96148a278c46108ee0dfa26bc34b078a387a21dccc1061a022a219c3eb1ed10b5e1f68fa281b7102406d80b684071d4c3b482028377014c0f381ba8563025c4dc40ff8876025c4dc843b0146275421d810513e2273c15889c9041603fc21942b193e20ac44ec810504d610b473384d70736018c137882b05ae013c09b89bf137a1d2409589e889af037443289f305260a7c14d829d04ee12cc7e089dc8967018c1f5838085630ac40828433824a26f2158c43b014627c44ea89cf01fe082c11389c881ff04140958105178e1cb465a80ff022626fa07fc10504da09ac07f833305e60ac434584328877041409389b2886727a44df902d13e910b60f38547036110761cb856f0b690e760e98dd486db0f5c50a426f80ea09bc138834d1d850c062e483cb1c3d0ac6136826b05610b9e1e38545072a0d9216bc26d04e23ea2113c053044d04161b681051372026c4e1410593aa0b9c16b8625053a0a6c14f89c313e217c400d8909020a20ac08e8da702c10b9e4e180a113650b5e2ea89d505ae2724112c6250c3609bc135804b198a08942ab81b685af273c2ea86250c3606541068cc513b2157c2998133025a09ac4a0861b0526189c14f80fd137a10f449180bb12990b56039834b009a215a112c04b04490ac635482f2844f09bc1358553036d08960f38bc4837709bc1358d968343103c3a6411b8796356a082c9f30002277207cc0490be103a611a83f10b92182a073c4a7194902a62a18d4c8007000c0748015801605c2001c0e90152018c00a800301ce3a1451b8a2d06860e3c07c8a330232140c51181051e8903e64d9806307d617cc227850908660e1473b896b01f2206424340e7814203a2001c01501d202a42f980a101ce16ec5168a35146e0d0c1c78fb90f761ee438e8fdd1c62288c001811b1ca228ca085caed071e2c6a00ac06307d603a41eb80a90b76042c1ca843b0702158c05081a11fb628cc511849300de20ac69681370436216c6ed8803002a3f120d0c0a901d2042c050806307d60e541c085730ada403421f843b069a01d402883d70b7628d451981bb0342288a085c0631b4602a407480a1145a28d41a1810b14660e5c1f583d70b76403421f882b026e28a40388dd8821728d427e83d70b7628b41a18a3507d60e5c806843f1fb2046c51140e980162bdc0548063146203a42dd85f3160e0f84112810b01cf014403183eb069a01d421b839306ce039c1c0410b80a2018c1f5834d00ea0e54085900d07022c1421f856d0ae606ec54281a1815a068401c4225960e0fac2dd8ae901aa0e1c806843f044a04c4582422586860f840358f991bb103a60748e8515d103a60318da301d1071e3fa87d70bb612ec292840f06cd06ee27c813b1fb2135c00a8fc50fc906860b4819281d33cec06a40e79d6232f465f803905423ed441940a98016039c0b880a900c63a1407380a9038e018c1f583930702158c1eb80a1146a13f40748a33092234b475d821b20221fa2074ca3507d60e4c806844b08a6018c1c085f300ea10bc73780e9197a32fc150883302420582074c51d085e0f144d9834b0b7617cc0dd8549147a226431486b91c5238cc341891b1c71039e53580e70152002c5188af700c63a140058af703421cb465a8b091cb22acc5838225160a33d4207839301d213ba112c0531b3507fe28f857a81cf02a40058a6b14622bdc1ca83eb00c6068480683810e4e1cb421f85630f6a32d40738b0503fe3a1458341ff87c2309427c849103fe1a2c26a8b0f0d6e0cd4334870681cf) (ReplayFast.packedGroup 6 0x3872498c253126122864df83c706c915fe2be857f0a3e1b3c1f6860c8c5f24dc2ca8998849302ec12442bd857a2284317459f8b3e3aba4ffc3050606023a317c62f0cc10e46066839101dd27ee18182590681075631b819904ea38440ea476584b21d924fccd4709b127de1eb8f9c81d7033407549f38a2e05da123c7730bd1075612381d493df35941c249ed9abe0242124c2af049107360e682a69293181c0e6860c91ab0f1c2a985ea9197165c2be835100710cee36290030a1a205c304832b06760ef42b888cb054d204e2e486068d47011c2e0820d11a9088e10e82231859197e32f86a316ae204c5a6465f8d46197a4a2c945129127764e389e493ab1494741486781ee10dc43349c99332266c37589748b670cdc2d94963900623824b0c3370d52347a475c8eb1d2910ae44c842b113638a24afc2cb059a122a4a3c5e30bca0f0a084c295053205fc0848160928b257c4a386dd1289257e37286e112bd25264b189490dd625824e3c49f077e0ecc05449bf9b92271a4dcc9850bd9176e2e0820d0bb526a61d4802300f9261634f86af10e525ce24886951ab9126e102849a91ff0a8414a81f48a4717b42f5868b0a4a148a452c49107c2381242cc38f11a9203620c834309761f5c3ed87810f3616e46848bb08f5712443d545e18d2a178450446fb8df61b4a3b2c2c5038607b23b1c98d145519e62a6839909dd07ee0fd8918847b10ec11e4577872634e22b3c43b02c114d603385770701133645283f88963159424dc21f10190ffe2b2821f0f4d0d5e1c483d7008e0d0c038821f12ae171c406854b1b521d943b387630ace14d43cd87c110060d5c1fc85f907fe12c42668679093514c61f8853090af172476641b5846a269c1f881e71212023c131801b005206d2420ccc100be097c7bb8a188f5701b466f46f58dea38823a2c2c90ce1036618680d88e7f18dc13a40eb84f221640754625894a139a1c8c73f0e8a33743d5844707220fec1a9843c8587190c161828681c303845cb40ed819a0ff405d8447108203b22c6c9eb10fe17b22c4c5830be61b6c35c887f131226a42c4858d135a1dd449f4621837609c44ec45d3867e16ca17cc0710b8e0f743db427184e230ca14fc5bb07ca1eda13bc1e7036109c64f18105024e27546138104844b082c7a641bb85f20a7414d8293053e09dc4ea89e301fe089403c81bb04e2085c501427193aa06ec13889c88563158c42d427193aa089415889e30376215c08280ff04e226fc03d872f0ece202c2e989dd00c60fac696839512120e0410d8a0517c6158c1eb85f68ba70f4c1a280ff0baa041403a822500d61894310872f0e4e1d9c47f83ef1bc63cc42e98be304361e047de848f092638a450548ff939e1c9c1a280ff00d617047a089ec84e301ac1368e8901ce09c40a283b3091e21140478795043601ec5f1872f0e4e1d9c3c08fbd068a281a158c2b113a9219e1cc88c685f3275417c82b090cb14347624857807e2722158c2250562278a17cc58313aa1894310829d05360be411a89731bc634b42be860913de1b521b6c47708e21c3a17cc9d505f204142c18865143a002c60342f998ae27544338583181e215c112838711fe278c4f482f906da27cc4ee85bb00d60d144918df900ae13d46ff89ec86db0f4c1b642f9891e124c4df827184da09c417c48678b06303c4f1858310ca30944c289dd0aca27ca42bc12b12e50b5609b8e42844b089466289fc844b0414093822501fe04144fd89b904de018c4848dff1a5a27e402989ff181e2d0c10d89f7072a083443384b2844b089402689b2844b089416a89b3069601d442b8057020a0f4c1a280ff022204a409189bd139e26fc4f48c5f13910b561b582d4844b08944d94c578baa30ce07f89e2940727dc1078a0290cf158c406450b87de142c0a78866984f03c44d94c25871a277260ec5251b1d303e4328c02980f284c601c39309650b5614e829f00d20b544dc4a0d80b23b62502c26f1a5a2834029821b1f7a28125f2c4f91e1507660df81d897c717042dd8a0c93630d141ef89b0937326e404b89b28f6327544f180a313650df63d8801b072a0df41d685d106c60d9420088ea96b3182c369498397ca260c5f14b5196a230841078b5896a3082410a8b5098030d2c1d485ed0abd15662ae855906c524f60b1893c97ff0c1c37d834097c31a146564bcd87de2e825dfc08716ed2d160518a3c965f2cbc7c28e648cbf197c1098b44931b26344c78ad8968b08245a246a38d46197a5dcc08b16ed2ece0a08fb297530f8c81e440581b602dc2028482974f0f1c1b44ba180c2022a5ceca25131e26345f04b99878e2eca4c1c4f909ea2f822c7c58f13052e161e785e6969f294404e8b04968f2a1404e8a40934b0e9c1d584ec8a4314842b083970b010dce03383e91ff1063e0c781b282c7058c1b9499f80162a6a49eca1f1462026c51245b798ee16da3f7c7ef1dba16242ca893a8fdf3b744d2858d1279163e3f7858f130916462c889109307260c4cf89a18b1226822c7c58f134916462c8887a967f295404b8a36965f3e1457747158e2a2cbc0518b988e2b2d6461b809717210b6616c8714957f10fc3f64a01892213d450041a3831a3b540d14a1b8f7a360a50ac5d10785282634a887089c313843034a01807a0e2420c8e3a93eb0a3c71049f19c0e)) (q (ReplayFast.packedGroup 6 0x1e3e43d82c511811c5604587148e9f0eec1d485ec8b17162c488473f81fe284238fc67d10e51c0e155873e8dd71dcc0d746e99222242c2c5c58b10f51b361dc83a908f211fc264463b922a244437588c08c5f23e448a86e91221183e33e891d0dca2442260c91d0dc2245225cc34b15ea26a451e84c1097218bc57244b9848a09c425c85e3165512e625c860f0c760d3433580d48d033e2c6b1816d1c8118ee2608ae50c1e18be04f8aa88c4f11f4426460f935228f226ec7e3147913061a58af5024e28f430784dd09822c9c1a683510af20d2c1cd88cf1606159459644c1961e1304572802b12121c22307c1270c1e160c2608ae509ba024c51e460f89822b9401583b1011605243108f5d11e1178e1dd83a9137113062608127147913761a5834d0cd62bd2268ce631b0513060518b0e89730d2c57a436187de01d42528a1484eb0f14217839306c1093e2a38a3684971b346ee401d8d52007412583870d66013c01d85530a8e1a2c5898aef14e22c9c20c824f04ea2c6a127c49109ee3a4200ec553003a2bd42a98ae904ea154c1258387049e1eec1c18aec849f154c35987d915da2bac025c68b10e1007613a824b070e1acc027804b00761a2c29283590f361ef400e824f098212e46c18a3489832dcc5b88b35092213dc20c8e9089732df41c1c3d52029093e5c38b7b167213445c0401d84960e1c292803b0d660d643ce8cb504ea013c345801d1d922c1412784191415093e5e184f71775007612583870a4a00ec35983590f361ef43ce8cb504ea154c0278023003a006c2a385e30bca1a2c1c1809701463d141278391962e29444848ada87070e6c1c38b050a461304247849108320f0c1f38bba84eb092c359801b0aa6151c292871f14060e6c1f38fe6849706ac011801d003614fc2a385e30bca092c13a83830d520e44149829d19fe1fbc307884f078613741bf43918d3e06ac12582750706007c7538a030fde11cc6b0438389720e4435985530d1614945838ae907062c1225cc3910c4d12d64a4884f0c0d0e4613a824b009e06ac01d801b0a7e154c2a385e50c8a14941c884b909e61a2c12780970146292c25a8ad4849f0e3c1ac879d0f3632d43de8f45049e1d3c537424f87aa093c04b80a314ea29944848a3e89730e4413a824b09e6013c025803b0aa61a2c51a8a21145a124420c838f1d2112d612f823504ca38dc38187450fdd0e46359804b146609d412584f30d6606ac01d85530a4a2c4457583d5071e0d643cd87bd014240547a28a9f1632025c0518b1714a2172c56d4275849613cc359804f0096154c2a385e50d16149425a827507222c4c5778a7116360f541274275896a012c00d854704e912d6125804f0aa6151c3458525096a13cc5de8c55083239345d844b58d66151c635439196fe2cdc5b18b830922106425c8bb0849f1244035880c8497151c125824f16110e0e20c8491099d093e12586b3009e012c00d85530a8e17941278275946e028404b8aa31bfe2952127cb13146e2bbc5388b1b00d6124427a83d51019092e02781ab009600ec2a985e30bca1a2c2ea839101fe0e0c127824b0d02396c13a8a2d15da028404b80a3096a2a645258ad50b962bd213ac275144228d4268c419092213d47484275812e028c13a849109ea148a13acadd14a608d412f424b8496178c50184d0849f0e0c1c881ab0036154c2a38645049e2cbc1c7880f15da13d44a9862f126e1c04128826515a9093e1c18391049606b40d5804b003614fc2a381950c8a39a413a8eaf0fde2604380850112e20994499824f0d522b9213ac2751c6e34b412f8b7687070e44359824b035a06ac025801b0a7e154c2a381950c8a1e3c47e8a3315d60e3c13a80971c6e34b452842758fde0e0c4c0870108c209d44be863b12cd23f672d8eaf15f23f0458b478f8baa0e4407f86b3049606ac025853f0a8e178c322878f0d0215f44a483f11466025c528478f8fde181c38083f114111a0600e85e30bca281447e86811d4d0e461c886b316090e461c88627809e29aa268c3ed0c0d0e46359804f0356012c011801d0036154c2a385e30bca1914503843d08060f0c1c884d107da2c1a268c4d10c4e203c58346278c8a3abc50e87ee87230e442a98a070a4a1244207868b130213dc3548c5b099f38fc5d84391809e19142a986b3140e10f43138401049606b40d5804b0036151c3c78a03165e0dac7388b0707222874317439189f224d42ca893f099e26b44b68479055a0e44494493f943a265249ac93f099e24d250ec70114111e3e1c18b2e84eb259c4a58933131225c4156824f0dce0bf43c78274940f006c2a985470d161494503841917621e7465a897d08322cbc4078a0b9dc22c1a1d9c01b003e112c20683b306fd1c063808744940f154c5744a038046007429f85470bc6179430783c31c6627a62518ea693b330ec1118b9e939f2e540498b9a937b11ac206471f93b2013c02582711366273c4de871f13d1092e354824a8e3f081c23a424b8e3e19f40d5853f0bc6179432286d50536092a38fc67d0a7e178c2f286450baa1c7c36786c51866280a38fc1ab0096006c354871f060e0c3c78d8a06941309945bb424b84961aa443f424b80961aa433e801b1406332c188830f0496281e12e8b76940b007400d83e906fe101c6ad4a039c42008c00e86d317c2) (ReplayFast.packedGroup 6 0x244448582b30c5a3b5c0df884888f3245405d866908dd03be48a80bb08de11e407784810e1d03be48a80bb08de11e4131866910da160c05d86db06a20d3443e87070c5a0adc640865d0b6a209c2328ce908fa21d441d80cd02e603ba240c669017511e619a80ba88df0d2c1a6846b965e0e6c46942278bda155a0eac22703a9110e1c786a285f30d1417c44218b0e2682208c04106b10e7e29d8d3c86bf15341cf4341860e1bea0e4c1c90a410bde2848c1e85c70f1c70042c9846e269a15fc63d0e010aee1f48534855b09c450740bb8d1602ea133c03d1ded032e05080ca84930eac2cd422380e2152a0edc03d200d075602987608007059c00141bd868a10420c3c64b06bd03b61a8834d0b4902ee25c80ed0c5e0a3423581bd0c4e076c0de84b9050a247423288ed030e00dc1228271051a178c316865106a20d2c06681d50ee21de441f8cdd0f8e207c713858308e2238c1fe80bb0d7e1084265868f1996099c30a855712010756124874e830f0a3414280ed123a0c1c0c3809106820afc3c788a903aa160c43841bd81da06f448841db81da24420dec28501da247401b8351069a18b446981bd10f60aec2ca8661104a1d7c0ed8897190216d47c241bd851a061c142891d012218b446982ad048a088c1a8834d0f1e217c0de81bf112e320448542ad851a0a1448e8307030e02441a082bf0f1e22a42ca81d590862232076c1d508f60754239828d050a00dc1a682c905c6262426388e9115e1dcc0c0846708fe220448688ef10a20ab407642c99352061c14681d505922ffc01b824504e2178c17b835100560d342218c8108de16c43a2893d0c2a25ac37e446f851a18fc1758714888700ac1d885d685ef0b24111c02b0762088a0eac28d0592061c01583b103aa088e4fd8cc10445075614682f70c821d142c184790886061c1648285123a2ffc01b824504e2178c1a8834d05d622a444687150b623204426887b112e0abc0ea42f78886234c0c3828d05920a1448e8bff006e091413885e308de0bdc2af446f851600da221c481051a11dc221846b85d622a2221c8f90c6e238c42684b7049202ec3bc87c708d639cc476441f80fa175a0c3c09111820ccc0c389a9111a0eec1d485ed0cbe0bde1758442830f12e431d84b9030e18ba142c4b90d6e0bdc14243b993522dda17bc6b7051a0bdc171c26b05c50bde25c82f708e6238c01b834d1152119c23d847f11da234c426828b055e0604076890a85ef245436f88f881db0dbc07642e387760ee4321887305c61a22133c2670a5e149c72f8278851b2304048c9150972024420f8473051a00dc148c28b09890a3625c831306a20d3c1a687730c7e060423f84c111c621ec426890b08ce338c31a82b30caa06fc47688b307fa033413482f708de0a443b887d1051a111c454836f0b4e05da263c8d9120e0d5447444c588f6234a20fc4b9062618ea161c0370ee60a2e480835511c5076631988c08123245437688f8806f00dc3bd860f012212e40ec863b0dde131c47c41d9806e1dec30784b903b2131c3aa88fa83b300dc49a41b386a20d2c7834037883e1dec41a82c3051624540ca860f0e7e0d441a5803700460d340d9863f0302155c3668583109a22a443d890b056a18dc0ec441f8ee61dec25c883505860a2c48a86ed032a183c25788a911f2240431c8703098a119c3bc88e311da1f1c1fe841e888700dc01186eb036d0a2e30781330586024439f817710460d2c145888c8587183c22188cf02620b0a467c443012212e4178863a8887024425c84430c76110c3bd860f0972131c3e4c8f90eab1bbc4884443906a110a319c91d0dce23e2221c915119e18cc3bd84b90dda183c25788a911f2119c26288ed11c60ff420f87c908861d5423f884c919f1dec30780910e7e12e447988cf0c7523ce1a8834b098e233c80788f30dde240a467c55f12011dee04888c08c1f0244460860f0696233a307c73f097200dc01188fd126e0bc43bd81b70c8a183c35a477b8e7e1dea49bc8fd126b024431d84b88abf0d441a5855e91fb20d448a455f8c7e157a41ac73f05e200dc011863d0e2a06dc3bdc88d07520d2c011807d10691c561a8834b0aae157c2d48f2e850b244448e86dd12290246048833313520d2c01583b102fa1c52048c2850e7e0244446834b05d61dea443c60d046a24f23bdc9a9106a079c797430386063022182c34b15e1088e4d4893c81230eec1a5802b07621dec1a08303060e0c1430680910446225a3bdc2850e7e00dc0118ec11352197c44645d7998224f2145cb5115e10a1617783bb05d6221c4d4873f09720d441a5802b07620d3448a89110bae0a2c36e8557050a022c48e8615018a1dec1838b5885170bac25c88870c5e26a439f83510696245448885d70dba155c48e86150515175e2eb888c919f1cfc25c8af10d2a2baa443c7450c7e05dc4d4873f069600dc01181b7110e20d641a8af08baf24544808037004606dc1a585d716ca30ac60a488782ee1d1431f8037004606dc443873f0696278245cc9010bae24522c8c59112010a161a8834b006e008c2ad8557050a06ba438c351069a0a5c162857d0dd10a2e26f8cca83bb191c21e41d783ba0a2c0eb45a78c76169c46947e3861622e23a7c47111c5088e4ec874f044608a4610474f971a087c5c8473f8e9e17541a5873f1309))))) (q (q (q (q (ReplayFast.packedGroup 6 0x124426642559486027454b425387123e7a124c2ab049207644228137020a04b4662853114be2a64597811d04a909266628023055a041454b8a9b1532021c1c483cf190627945498a95008e0e745518253153e123c2e481050a4613d47a8824915410b0e24884f509790ade1c381c6855b331415685d5010e2a62158c209071a0ffa156ccc5055907b60f68222855b2fbc54b89c5154e270454d8aa5152a2a641a28c831526088c102835709260aae0998a9e8523200c5f6428d83d60f42129c0230b920f3c4f283f100e60c0412989c70ad62e1469289f510250a2e08e8a7884e335f44f6410d885a3a2c0f38235021909b611a83f1108109563a48a7884a7008c2e483f100ea0f2c4ee8d30849b14a40df8eaa844f28647cd41ef891a06cc24541ed892629e20ecc99f154d075e30183208397193c1608286837f07142d0884e8367192c458419980460c3c0e541818b26213c3f7417382c227b2084c097172503be0318d2d07d6086c15883848123070c30540379d362a92015caff07122c2a011c25511820244077802312220424015803709721b9448e871f04a609c2084c58306a20d3430d8645021207ba011c0ef0b0600ac01b802308f6089c46940ef805612e412a8091118205cc48886e5123a03bc322871f04a61882077c25511820244011802b097205cc48886e5123a323443182fb02de19f407788a9055600dc0c088e30516234c23288ed019e11b471384cb10521b54315830f049a0c6a0c0c02b004602441dd83a90bd6130a0b9c02b006e008c2398291004611fc426802b08e6238c07788a904aa1dcc0d9887b0332075a077c02b006e12e4011825501220d3413586490e3e230448e86e5122211cc23f846708f6213447688d305160b0c0c0887b121606fc0d981728057024401186ff005607b432482e9055a03bc13682b70db60a3417e81d906390ba62b183510696160c2c58479035215720ecc791104203bc0ec826c855b094c077428d8046024437b891c83db008c04886f7123a0244011828d04aa06cc12283b107761bdc01585630c0e07b4126428d851a024417488b2851b03bc17e826d0056158c01180910dfe1b6c45482b706a20d2c2b488bb0f22160c23c84230c8a15740ca863084db008c04886ff122100ae01180910dfe2444077802301221bdc36d8351069a242c48e802b05fa160c14688a91b5620743cc82ad04da0a7445985810cf60c7a156c30501210a3604880230dee00ac2c180ef123a0bf415b86db04aa0d441a7834d04d6192431486730cc6207441487990c561af418e85f318fe09320ecc2b70db6198a011c02301df0954460402381de1b6c01b8023063209c40ec402381de0764011812b129d03be25c80230d560242011c3a9004601f407741ed838607b2077c0ef048a02441a8834f0c42076434d84b883b3095404881d9051a0ee2077c0ef04aa0ab41dcc7c911810ab636d825501220eec1d4863d055a1dcc0ec867d0f250ab612a81b3012218f412a834b055a1c7c0ec40ef81220d441a780ef0971094e129888c860b0d441a7869a851b18f438f4279812e28fa0ccc8a90332223212ac2ef0121075e13c87770ebe075a0f7c351069e1ba42c8802b0c8a330a015c351069a00ac2bc40ef8f621a6a05dc0a5153100d604380348123095414680bb01220c14387866901de07ba182c255051a02ec04883a90046145c03e8762850b107c54b425587520eec2f682551352024419b8bbf006d095604889a90ec602ee05d887b04a2223211ecad707122b620f7c46b15b100d65858031813a295a015c3bb004600c401583b1006a0d344a488cb0c0d06ce43d825511810426062846e81770ee40f782c5021206542408305122a02ec36d81c301220a140d988a9122230342c181f483df04240ca8481060a245405d86db050a06cc46088a912221d1c38141ed80560ec411e410987721d9448a80bb0772070c0488109059a19a40f7410983da042424082f28213245405d87070e1e02441d4802300560ec403e8109177107b61dc81c3012207b2240c30507760d4414281a90c9a3002084c4df02110c161d483bb0bda008c03e80911666021c1824479922211be4858585120106ce2d481b288d723e41fb88d2877302441d8802b19820ee220fc09b1491093644b824d118108fe14c82a503e908f611e823e8573021c56a4227869a3e120d9c3bb07520d441a5863f044d02461a680910b060d2c23540ef86960d341cd409183660a14077802b076226a40488259198203b6199893c812303b415c81b3083e16b446086690121107e4d480ef05720eec1d481b30bce16ac31d84b90e1e145c5528a3901422c2a076c9a901de0ae40f1835100560d3407685810c76242425c8d1f12790ae60d983bb0752179c5918285917222320d9c0ef07760ea41a8834b07620d340d986db012202ec14288c51242096418385ed057203142ab860b0c2a1b4a15cc3bb06960ec40f385a10eb62d620d9c4b907760ea41a8834b057217b42ad85570366065433288a90e82244215cc4b90752008c01583b10566107c1dd83a90bda008c1d480ef00fa09641a581e70b520acc3ad87070e1e24f4187850d046a1b62159c33f1a3d03be48a80bb066a03ba0b9c173019a0ae2077c915017611bc13180ef0b061b6c1228351069a11e43838c811182) (ReplayFast.packedGroup 6 0x68e1c5812706d6008c00c8b2f15aa2ab45158adf1582010e10582e2803304940938019146200641ab83f10716044c56c8a6b068a04ac2ae40198716049c1ab83f100460d141e986310226130c0518a27146e288c514838d003204ac5194019803204dc0a78e4109a228d200cc205031a029c03781d30086023c045821b0036015c38b87110032068c3b787370f721a9429282571c2a39045d3816b19d5130e09383f10b9201d46a2848f068a29fc5158ac1155a029c105862e88df028c55643b18bc628da1c5c0dd06af172c092812700460dac1d88b2f048a172476683331c922824119822f03a207cc160848106ae08942378ae9012614bc5594225812e29144e78a47044a292a1abc36b165e289c261835716ea044c1c544c387a628dc5198a2d147a3a74695448186663a0c3548d0f1e550ec60928cc5078e091431085c91d9a0ccc6228a091956388c0e88525076228c4237c61b15662b1c535820b031a1d5c5e343b1804617541d8838d146e025c26343b187a60ec404b8a45147e291c5288a5b1c2a082c3e18bc687630f4c3458a33147a00bc70a89bf0f7628d43ec82c287172cec5b08b7107161c4a1abcbbd175e2edc59a8bb507160892171c52f1b09090635485b28047008c641854704820d5c31b42418046151c641824107e23d9c716808d0f62237c156c1e91e5909260518a2c8483008c64182410b062ddc489846f149d008e120836b0b92175401182450c420ec431e807307860f3c2f882e3195601242a1853707763b344a8811d055a092463a8a4b147e120412984c2855b008c31e82450c420f0c156463d8762008c31dc93d048a188429843b1824e008c12286211a6609042c183b105c611be2378639943e024c52543b1804609143108d33055b0904527402384820dac1d886370be203e4099811d009a008c15680a515b6140c5328a7f04a62b52011c637149e29ac582802315d118de4c68b9d0ec6029451843b1824a044c1d8463194ca028c510447594622c1423a8ae88763049c2e583f1011a38b41a287b10762237c318863714ca28ac53f8ac1155a2b6c053820b092618be3178d788c6f028c5138a21144628cc02183310c660b8c516463387122172318cad90b960fc43d883b1068a29ac518855d80d6186c2ae8ab3150a2b1c5828bc7031a029c24987270e2218be6bd84d28b97049c5bb455b840e3d4a120c241190601fc5bb9035127909061b585cb0136076409385cb06d6026c0ec81130482172c1b5809b03b2025c2e48ecd066628cc1718a23145a156c389860b824a2882120c5cb06d6026c0ec81270482172e2e485cb0c4e0914766862105c618bc03983cf01f232ac7118a6b023a150c29b83d1160a3cd43058ae88c5f172c03f893c8b972acc09381130b9618ae0928a6a8b9728c402c83450b962a12313cad901322a72312cb4f1881065e39c81968c3700fc01e8bae8c33123c1f682e88c1f11b43e98caa827f04fc67844a19566278c1e585c9093f0d3c24f84a11d4e30e21ddc46d0775182e20c8e2319561a2c29284ce8c0313dc5bd40238b920f3c1a7841913c62a1454e80a71b1a2c1c01184a30fa617aa2e5c0a71af22b1a025c5c9188a388c0258b0e8b2f29ac2cb829d09222fca2cbcdb1160d05ce1f882351bba17241e3834f01d201d44df85a70b2a06fc427889f054a0a5c2e58172849b165c126455d8422081c60244ad9a1e272c25686190ab9178e0e98a268baf00bc71145d1815e02b425645b193960ba22d5c6f71c4116a62ca889e8b4f01dc6cf82e88b4b2c2456c81d3156516865848ad915d22b1c1ce8ab2853b10641c58e3f1a410a4e149829d03ea2f122cdc34f004627a22cac2a1109e0a3a080c399020116467738aec86ef10fc23083768b17109473f45878d9622da2bccd010ad31b2c312455f946628b451489e71469156e1b58cd488e7173423945578b8e339a2a5c3991a7114ee24988b48a6b0e64246452794aa383c58d432b86561b22290c27d018d10e6729813709d510ae1e283f100ea0d8c1b284390a7210aa264c43f0d250dde7768376898f295c2a28a54898b116c60944c3951a29041e1800b151d13062e0820d192112e628b83f1011a38b47038e8e896f140c0ec448194a2002c58a83c3162d11e63e285c11e1a36e2236c3ed08d911ce25282e888df0e245254159894e0562236c4a50ba20ba2235cbcd1f5d0f3630c843118f10ec61e585c9069e0f341d84467947e002c532442d9c121322211c6ad1369107e207897287ff295c0058b2887a30fb418d83ba87870f3c298878287770fb465682e887730e3c69143b18d66179a1d4c5c1041e00fc3ff8c9086c31a7c7114357836a24f2011c02306c10d46011894681b3008c06c40e180460382068c02301a10d3e01189e4869b008c64740a9804602a21a5c0231ae90c7e0118d4c863b008c300431b804638ca182c0231a9d0bee0118c8485d3008c1e14039804600e212fc5c11f7a21a464841d985d20bec124810503b224f411a83f1011a14c412f826110820cbc0f9430192f22ff217ec0b31d4d07660ec8cf285f7092451242e9973a092654d8cc504922a640998389068a0f640368a9f05d22a9454a812d14be170464a828a85d304b452f8a9f07120d141e7811d14f2325412985b9188a3d42124c24914850ab612482548557)) (q (ReplayFast.packedGroup 6 0x8e2ea80ff00960f3c00c80f912a2008c1a6848109862be45348b03150614046628b2f1f3e2b9a261c04b0baa03fc01185f100360f3c2e4807307da0ba471186af07a215d42708b5e895b140c7a84481879e172403983ed05d2128c30743c3870e203a011c5d501fe012c00c81270902008c0ec83c31f2d1206025811d198a25441e780730b92356c09184ad0bd50a165328a971b4229fa091c3e90b9215bc3a64023879e008c57c8a4d15f601b404d849109ea0764662812315ce20345344255850a029412a446580c612cc232838488eb2b541c78ade873b054436784ea83e7140c7f5417387d208d412088331bba0c44710404b82e62acc025817300322bda025c39d16ee07cc0b9804b13fa0fa42e4856f08df0a3c032439d9dde012a0f9c04b1dde2ddc77781f2844b34d46ad41f3848a18841f485c90ade0a3c3ac858302e618ec5748093070e20bc7ae8d648097215c0b98a3100962ddc0f983c7009605cc1a7848f044a2b641ce8a85131e20ac09b84d30c550e760b9804b15b23a244c742258416084461141f382e607cc574404b82e628c4122862103e605cc01f8ae9186a012c2408b0680970f1c582807b0e5a32d402541f390ae05cc5188173161207cc56c855d158d07ce0b98b090a5e0d4c61a847514d63ad4092893c82e7215c00c81731562289c2378a271d6a41120b9c17303e608941ce424187d209021cec5f30146025c1c8806314a1090611a834f1066138c6ee4225873a2ddc0f980970a6e0e740f98173044a292c2ea80ff07261562112c2450b0600fc1a9838f07721e6c3de824114a60e0c52d822503a22f3a120c0a11486130c280824114b5130e01f83b90142290c3ce8cb507d2113c2878e4514823e2c2614537873a2ddc1ce81f302e6025c1f485d501fe295469f87590ade08cc31c8387105e39746b28c7710290e760f98173073a124475a80a30ec620ac09b8145158229fc10584d30a6d10760518ade873b07cc0b98eb5073a028c7438762873b028c56e41f383e628ca117c43f09a907ce0b981f3045e3bbc51b422f82e607cc03189090c6e3a1c51a84f507aa20ac0a28a23145604dc1ce8a2d078e0e4c6cc8e71157e18c20f9c1f316ed01966d28065045d07ce0b981f3146a24f42e485d501fe287c2cb8a2d083a0f642d98ef1146d16ce02383b90f361ef470a82411479165e2ea80ff09033a141c9801b004a22820f9c1730baa03fc2e48597145a07cc20ec3e9070e0e3c51b87f30ade20bc1198e5d045f359463b866f083907ce49e8a1f09960fa42e485d503e628dc3f9856f0466204c11786db1c421df419985e914120bcc0928ece845f28dc07f87a9147907ce516804707b2160c1dc879b0f7a385451e86f3179e0ca411781f3058212022cbc173143e175407f8597070e15663ac83c706c232ac6ce853d0a9e109c1d985588b2f05cc1e383d907d217242ea80ff1956169c51181410b3228f470a87bb0e9639046cc8a2082e7006457c85b30b2e05cc00c85cb81462b5a0b9c01902e62bec6f182e282e7175407f801902e62bf469982e3814207620b9c49109ea175407f80190b062b14105817315ce396c1714173803217241e381730bce3434345869914d116ce00c8a2e8b4309145bb45978032159e66b8a2e8abb0634623408b8ace022a267c3d5098f13d43f6439d871e3f1c1ce879b14362d52250c09b03b10e2e5d887dd1efd0dd620c84ce853b0dcc15341098212224c61e410982122cc404e8b5a8213028c084402387aa0f645d1401980320a741f88023190618dc12282350c422102011c02306ea12841c5836b165e16821c5c38b09430a7404683f1048a08d44848621011e377402f8311054e0cbc13043758032008c1b583d303b202941ba8637155a2b7c1c6838b15aa34ac3cd87bd1ffa38544a88ae487170064662863686eb00641b581d90142175407f83d3053a023401180e912120f0c5138563109e15f402b8a370c460e341ba87a50e3a0e2c7e38a2c87170f1c6a843578c4e293a14ec5c91d9a006449e83cf1c461a2c2e480230be20134024835700e60dac5978b0514d62c24574829d0c32165a1abc36b03b2026c2f88049009a28fc5258133023a2944520850304a5006600c819506ae1574250855d01ba0d5c011836b098e0e2c59781250ab72b1c5748b0514d6156c56c455d8b923b3400c8c8306ae2ddc4898ae900460dac597854386662c14315871302262a12263c01919060d5c518449f86663a0c35481a91e321342194c233065209821abc0190b92175407f8357093e008c263801906ae03740518adf071a0fc42ea80ff011a38b464188df07a60dac56d838b15aa0cc413d84d115ca38543dd871d1a4214da263c3570baa03fc00c85c9098e127e1e5849e898f008c00c8c8306ae03741f885d501fe023471688df07a60dac1c58b2f145a0cc413d84d1098e14de092863089a3172474186a9096a0bcc3608f28898f28cc74f8a3c8717244c00c43578b923b3400c8c8316ee244c1ab809714a2292c199838b0987049451f438b808218cc0898a4086af00646418b770666244c6418a2d1466182c02286330226288a12bc4f70922068a0e9c7cb0705068e20c80451c750066011836b071600640f88b2f0736068c2d289328347008c00c836b165e049c0d180a3145228dc513839d1459) (ReplayFast.packedGroup 6 0x842cc85c90aa605cc027869f003a0a4c2eb8ea71ab6102c20384030c0a06bc03186010696034c6b380c681a70a4c0ca8c8301a503ae27f84f717e1034e09a81671c0e034c4c9898b12d203ac49341af804600742f88b7682e7008c01780210b32013c34f801d05263a9c2eb8d5b080e100c1c381c3059e1212027c0211c4500be01180210b320644122891306c232ac71181730c423a9c2a88225009e1464093844b035e00b41df802f185e02d605a815c835f0fa42e48cab06c23a9c71185991ab61d342058403035e0dec17d8264835f3a9c225801d10ee00a41788185035e1c94244404f8046320c02740af8a0e25e427d8bf8809f008c0c882450c4200846558551044a0d847538e230b3205cc489804f016a057405782450c42008c180826503ea28641df8459185d057649e81cf16322ba45e1871317b1013e0278023048a18840108cab06c23a9c0ae8d5b081607d6122862100460c0412541c3870e120a027c021195616643b982648043008c1f485c9009e1a7c2f286a900420bb466581b112921834162825903e9008602786a9079e17240108e210c020c045bb41a795d22c1c582825714d5061e62884f718a500861f485c9009e179434f86af079e0eac01181911292061c3d886290042112c0d3823f11fe0c8c717837f08e2186420641a7875634ec45585970819008602783e90b92008c1e781870f62179401080b105e206c2010c04f0d5e1a7c0118191079e00840c387b10c521aa42f283c71e5a1c940d3844b12be0e1c06941a784fe08ea0c3c5c9009e0fa430689490d52179434f86af078e0f3c1d580230322091479b8233046a188467f8d650a5e0a9c314845901660dfc2068471127a08d4068827f1d92150c57440d1839e2c3a058c8ff047e07d464481c30c21024605884f70a02310a027c04f05d60242058cc4b09f63102048c0230bd2013c0d681a704f609ac1e783af012202c40c380d10c6d061e36086c71d4e359401c80b308120a72068c5c900460f3c01085e9009e09ec0d381ad012202c4135819102ee044c30d80d10c022dda068c3af1aca1b5401c861f01b6061c05b80d1090d02c631b80b10e1627cc38340b182ee0942048c0230bd214dc027c3e90b920f3c02787b1016218cc47f809105e60b34128877d1a3a18da128c7070cb208ea058c3cf009e02c431b4123930613f47e440b1879e013c3d883e901620c9c198862a8163008c31c85e90aa20eac0c882f30162048c1b685170e161c3c4de8ce282470f1c058802305e6013c2f4855107d2172401083cf0efa2524306860706f208ec32c867108f61ec417983091c0e1df41c3819505a211dc069812304772b940dbcb45161d048e0b386a712d2249c07589928163044c179804f079e02c43f1861b0e1502c615d82f3079e008402783e90b920f1c3be860d05e60c240588ea3047502c6179877d01622604069cec90ab61562058c0b501620fdc3298ad904a224c205ac1b7161d02c64ce899b0dc225d2027c0230bd20fa401083cf075e0914310804f01a60c0405a80b10269034e011804f03be07942f481a503560914310852507d2172401083c7079e0ebc06e83330226035c3068b8b01b2034c06881890fd213cc23d86591632073c79a8bc30716316a06bc33305e60c2c34380aa81a70fa41198b8b1aca03841bf404f8bd20fa42e48021078e0f3c182804f1952187c0558265066a332c44340ab86663caa027c0230c720fa418282450c4217a42a885c900420f3c0c8804f1e26099419783350e8a146405582450c42035c1b980d3090d035e1f480df06f23622055c13505ca408a027c2bb07d2008c18282450c423a04019cd651b760a9a010c023009e0eac0c880210d5e1a7c2f285291eea00cc314844b185d008609283cf0c6e035c01185e907d2172409283af07560464141804f048a0c0431080ab0c0a02d46b38eab04ca008401482e5065e10a422f82a70d1227bc07186031082057a06bc3cf024a17a431b82bb00460fa41d782450602188405580b51d5600a41bf8265065e048c15380d719d90d462a8819107d217241dd83bf1d4e115427440c78046013c1f485c90aa206442f2835107a20c6c2e88429018d18e600f8f888c6723fc16280908c5f1b744ce422580ee0892315c5e316ed048e15d81228c373a8c5bb4619803e3f82307c0db007118061f4830d1f0106de0db8b268903120425945e3811a237a2aec14f16ed10061f486030aba10041c2441d883a28da2d9c70f0d82349a048c23f012207d2186c311061a18322cbc47106fd024664480908abb191c661417d82fa09922accb710c022dca180c3e9060110a62148ea68a6f06a4132452f9aca0e1c15d8d6f10ed09fe4ce89990dca25d20e7c709147902ae0278027006602ac50c81af04fe0a9c5c581ce849702d413241b7871e2bd205ac1e51aca0bea058c01f006602c405a81af036e3a9c0f28a191716092a182c2330609138e75a893c89c313f454f43059bba0c1c12e430184663774183826082473c9c6b28876809731d418040238046006457b804b0266012c03983cf1ab60c144a88ef102450c161f4802300960c146628ae8860b008c02580f914d62c245828ab30a5e10645d8879d196a012c0118b05079e01cc2e48304898702dc01c4023809604cc011448188be0e121a6c6af0bdd))) (q (q (ReplayFast.packedGroup 6 0x2be25180ae81bb011434040c989961622062c343192902c6036829e815f02cc22b40698032008400e80231d3200b200ec5d50032008407e80af0d520072016c56715ed00760118c830046244c01185d50032008407e80af005a01d40588069003902c601085d5003203f4057802d0162008c00ec01d04da0fc415f85c9073605cc319859281631794064402d80320084016810880d3172429f85510bca0eea016c0ed003b008c6418023122600b400c8021073604240b980230baa006401080fd015e007405880690b26163c11f88ff038a0c8c7068e2f0c6e227430181b880d333fc3928f2c805b02c41f680230baa006401080fd005a08d40748265038a15fc0f28270805b008400c81810042008c00e839b003204d401680c50baa03f40578725016201a4287893c80d3163c034860304c103160d881770b2502c60118c8301d6007405883cb195502c62ea8019004203f4057811b032a0fc406e85c9047e23fc71080b1059600841cd80230baa006407e80af0d5e1c942e48607018a0934311817c832b006401081090237008401181350736046c01080dd00460e6c09a801d03be175400c80fd015e1c94016858f018a188c30b824d087a31e427985190baa006401080fd0652381c0c08489087e2bdc66b8971130e1b940d740dd81ba03ae489802281bb007400c802101ba0e6c2c98afc81bb00742ea8019004203f405780231e5a33fa00ec5d50032008407e80af0046172429f85530aa2179400e83bb026a0e6c46840d98efa0c243044069931201a413f401d804600842ea801901fa02bc00e85e5038603262e483f1069e16a425a40698dce25c200ec5d50032008407e80af004604d42a9839b003a1acc075401d8baa006401080fd015e00741948e20803b007427985d50032008407e80af0d3e215c01181a9037e03742f285c90c1208cc09a85530736320c12285d501fa065450c8ea7019211341fd8113024a25fc22387cf0ed601a45748c5d1e6a013c291406999ae08644a5401d804606a40ef85d50032008407e80af0e4a03742a9839b0b920074710812505461654089840500d20edc17d401d8046077c01081bf034a079400c85d501fa02bc00e85c9096a18241db82331c0e03640c441a98046320c06e8a0881fb03fc50940af8042172405783ed01fa1b1425a8e8281fb388c0fb81a9015e17a42e483ed060600841e3839b079e0eac0118551096a1d143658ea70bfa112407e8637029e379207ec3ed01ba08d4074884f054a0a5c07e89ed09be122a0fbc021079e06a400c80ed021107d60ec8bea835306a42f441b98a1e341a0d4c0230aa214fc05781a900ea17241dd83cf037218dc0d485c9004602bc1f68021096a1b2c2ca8f2b04f61ff20dcc02101d206fc13241a98bd202bc1f685c90372008c0108019035212d471183cf0212035c49e41c3990604220dcce23079e2822071c44d01c502be0dc80af1c460f3c0e183370c6d070e0dc8e23079e18dc0578023003200840dc8e231e320f3c0e1827b0ffa04220e1c0210bd2172478c859509a106e605785e91c460f3c0dc81c304ca1dfc49e41c3804206fc074893c837300842e48023015e388c1e780dd067e3c642f48595093e28220d7cb6b16ce2da4248846883231a143148407080612220c0cc6516de025c5d240af815e17a20bec45b1fe105ce20e8c60826b0e1c69c8b2e815f008c6418019004202bc011855315fa04d41cd85c902120fc40b98633011a06020b9c0210b923c642ca84b50efa0064057802302120bcc13d85e30c6d04d601185510e8a05dc01085c91e3212d43be82f2815f008c4898021165e0e6c78c85c90bd212d471183cb079e02bc08dc0dd01d714640258980815f1df4076826503520bca016cb6d0126313a010c0230baa00840168c331de20fa42e4856f051e204c2a38d3f032238842d586f50df216bc2d981e9037211644f7402d80423a2c01140218042172461c80210baa30cc01680230aa2064444c875d023500b60118551079606441f485c9048a388c310869d118622647538743005a3502025c04b015e03ac7908bf281a71a7c16f82f280ef2664317899a8043172401080d30bd5008603b80210046034c0be813481a70f3c03b863701a6143c01040d38b92034c2f5817302fb320c01141738046034c03b8021026b1ec42cd8b7681a70f3c03b86370046034c03b83cf0f6200841d5819107d217a4357869f0c52115409a40d3879e01dc31b8023004201dc1e787b101a61b2c753845507d20eac09ac55d09d1034e1d583e90b9225244d2860d1a0e08aa03bc0230042091431080d300ee143c27140d380e60f3c6ad846d13d232aa03bc02107d2172412286210046064403b83611956388c1208ea70aa20d4422a84a307760c34273802d004a1034200893d0666052c063ca1904b501de0118021048a188427183ab07d2064403b85e91e6e1abc34f862908aa0dcc274839d112901de2e481910aa217941d583e900ee25244d284e7061a3a04793407787d21b2c06b8629035211540be84e8809f01140208a20805f0fa475f4021805e00841778e22805f008c017804f0042166428c8c830c35012e02581f717ed013e0118c83004200bc03b804f0b3208ea03bc0230322172403b811d1ab612a425587b11a6a3a9c1a6404f804217242f5802f0046) (ReplayFast.packedGroup 6 0x642e3804f15da0d0c02080cf066639240558ed3019625741058ab681971aec06540cf80d6312c6058bcb04163262065c6e50dce2adc105895912a611fc0bf892512560ad406540ab956e082c4a1404f8baa03fc00e818115b9011e00e8019163d0076095804f003a011c055812716e22d84248834316a601c4067404f81560074023804f02260d0c035814d158e033e1f085c7043e033a027c04718a2061c0238023015600742488c29009e3134048c5c7043e256c4b1404f87d6018c35c85c703f900760958047003a013c0938b5c809f011c027801d1882024405580231846124461b8c3d07c21ae42e389e712b61e5c3f2880309aa136473c85f906de04dc10d8411011e1494688414d9e6a12545e940cf9d1a238200ec0230156188402786b90db60064724801d1da60e6c5978988809f188402380ab0d72008c03183eb009e0244620849103fa171c611404f80c61b6c00c84331ec61b5c19c8f1f059a3a8c027401d9c9208c41168f5d1062007415340cd9f323eca064cf5d0865011e05586b900461b6c00c84fb008e033406486d71a261b4476982a305ea053430f86731066116c28a80ce8193032406640eb87d6018c27d83e10d721f043dc894110161ed42b188e1070a0e8c11740cd808e02ac01186db0032033436b8ed3029a20cc051812719aa157c3dc8382819f1b6c071896f12ca24b44c9831504d2087c1108657019e0b62066c1a5008e02ac01186b909f62674075812701463354519898909223a8423e847b08e20e6c2348929135a26442c180cc81d70f8403183eb01d6067c660856307f2086c1c385fb10560dfc4038137087e1f9c26d40c99f9e02aa023c0ab00461b6c00c815d034a011c06483cb032a3f3c36b89eb10fe3b4c0a685e71066149411e81a8832b032405584fb0d72008c36d80191f961ecc43f8ed3032a098c3b98515139106a67878382819305740d2804700461b6c00c80c903521b5c769814d106608f41c187bb119a06520d4c0c902ba069405580230d722b6c48b812714562b04248834307c2171c7848175043634b411e40c98db600640648ed31c910326011815d034a02ac27d86b90191033606682bc8193245c1a183e1024e39244ae821b0352032451941a9933a082c5648ea3024a044c5628a6304a629f20d2c12b0156008c00c86b90db62b0c57581a5068a246c57381a79da634b20d2c4910b8e01c427d83e10d7202cc0ba8e5104361f944018d2d09aa1fc473c419f9282158c07541958dae21fc769814d076a023a0aec15d0046049c51381270baa03fc07e8a2a830303f4011415d825606040ae834300d602ac35c8aad07c22ad47248aab0436171c05941818256057405585d501fe008c00c80fd024a299456d8ea102fb0e1c423823c82bb2abc2ea80ff004603f456a40ab81a200640558127021b028c51d40ab803202ac58640fd9c9208c4116833304ca01d47408a1911be017c6888f1905f61a7c17e40ab8256008c310801901fa2bcc02380ab15c6049c00c83331c9209941168231021a2e247ae8c771062007646f805f1e32344434f801d0fa5043613281d115a22c940c6820b1eba10cc46f8b011a220e2474940fd8046006407e8ae3024e0064086838f07061eec38e8a3b00323a5c0928f82821b2af47b38b2481fb00645794023824e008a071c99d0f6625d2011cb77024e008a070cb1714ea035e248880c81a3006458640238256008a055c38f03a60ee2011c0ab146202ac5838b0501562ba41a186db048a1884011801909222acc58683e11c92086c7848ac6815702ac5168a33146a0d0c00c8a3b0d72287c036801914762d0c724821b019302cc05ac5c7145102ce7288f1681571b6c7648019012e296452986b90666025c5288a4b048a18840118a45003239245048ed312ba049451f80ab0832067c4c881cb12d9008e6418022809f09fc02786ef0dce26b2027c27f12f61b8c4bb402396ee008c81a86b30046013c68d88d50cfe340a027c1250666008c00c804f04c20994392821b01a2044c0598a3101662ba4584806b06862c1c5828b0d158e069c7b083e10b8e10846ed40b3816a28b45198a37144202cc51d40b5812e29645288a55147e292c059c38f1d41013e0118333009d02ae04b8a5314a228fc52584910715013e00c80d104ca3c1409281130aa61544292868b003202ac0598b43009d02ae58481a7070e2c1c0648b0c809f154c2928ec90166093c027838f1459013e1fc87bb0fb21c74055804f06b102ce04b8a511ec228fc1ba8a4a81572bb41618aea80473a2c01140698dae1b4414a86150ce1008e0958023024e2ddc2f48019024e15442a9812506662cbc03486d701561dd432c811302b902ae1998a088047049c0958b77016617342f485511aa60f0429f85531e320064092833300d2008c055825b035a09ec71b82431aca0e14204860481672ddc2f683af0bd2154429f85531e320064092833300d2008c5044069866617a414a867100d2097476780d705e6196416e80b480d30a54151833319de196408980b4804706940f28c7b143206ac07089ee80431434633401d8166381c07140198046007403480210baa006407e810d1d32151c31b82ad100905de25784ac82e70fb42c3411b840a12c2062c06f018904261f3886481db083412f40eb87d61192074c3cb0845)) (q (ReplayFast.packedGroup 6 0x21c312808706ae021c5278089027a021c1a18ac707c612442e082091b720874399894d001e02140a08111168d043638783070e090226044803101462efc516408980622efc5744031835a06a40d6811501122cac1c98e7d0eda192c02683c900e6043401841ad811204540d5c0a3147106a604481a5814a049c0ec41818eda39d420783870999045666281150c6d05be27a84e0822b06dc044813d0a2e04540b783990146289c1098e6882df04540f880a30762289c109892e822b145c029816f022a15341cc86790cd20d9421381530b5a0e9c0d281e116ee1ec446f8831065a0644047411583020f1408a842f1cd614941ea80a3145e288c1a284951b8e28a20d3cd8311460b0a0c0c51707aa06041c380a3145e28cc1a284f5092223d40c1c4451bf106060518a2f083a28cc1c684f5130105be28b839302de15341af86790cd205741d383ad086a109c0a985ad073e07a40f0856f03020a6c19b8d1682df2ddc029839307d6018c13784b3030605bc21b84ef197e33020cfc0750726014c1b283630aaa04320c8c70f03ae1c320c1ce7108a6112c28b83370306044c05b41839ce2112c259826f00c601d43028fe9033e15ea0b7c3e90726145c6cc843701ee0aec1d6848d103619b401940899616060c0938088821b09bc0864089830604ac0448183032205ba0cfc69b205506465878a31042a06445bb401787c2005c1484191824a29ac5e38c93024a29ac28b8393066e39c45638cd911ca1a2c292870f08c213ba0b7c13d030604945188af7160a29ac0358215178e1c9c80b8ee68113060c093808903e216940b7892e830718dc0c88182821b0fac0318e71096613c422e84630a3a04340f74191872639f43b683c9009a01cc1ab843507260fac031826f1ce212cc27884630a3a34040868b0e830718dc044813d02660f2470981f1032214945848183156506462d2887915ee2c141ed84911b8e2b1a0c1c52d127104ee026826f02750226044813d024e0e6473e840f0eda14943468a9d160a33d47d887de8113060c04441818a2e18a40c0803283070e545bb817b905a211a044c6370112219c0db4089873218dc04480530a9a19e41b28427074e2ddc3d881b70cd2145c0d281530b5a078441888df011e27fc7bd81d71b2902261cc8637027a2ddc3d881b70cd2145c0c883c5085e3a541e68363118e14e400d80fb113220146b8817b030602241908d94832306dc3d88b7714d605bc1cc819f084e06440d2c29901f613120cfc7b116ee05bc46380fb032320145188af7160a064458641959a02231a0c0c33d03010646248806b082e061e3938bc683031b0c386416f842608545a5413d95ba2c1c09e81270299058e3b68e7d09661474643415d872e03d42298c12829b028c51a413d960e0294550413b80e60f241f583951cfa1db403183810ada39c40d984630a9215cc41689ab021b0c6c22e87050d06064417440e3848a06ec3a840e18b9628ba068c10d15c5033e8238a3a815b124c4064013815604cc009401d87961acc7668f6b0859004e00e80130db60064025851901562c1c08e80f9079e2bb458f88f516220f5c7b0880d14dd02ae00e8b07003a28d405080131542007606780ab003a02b476685b907961b6c00c858d09fe034435c83e10242245c1a18a85092a04ec4fc40cf803a02ac00986db0a32038400c80e3027a1ae427f80ce827b00646368c49114e006407c8bc11f1a1f5c64b8da1023a2f5a071c4ff0db630dc62c83190d72038a070c0130db6146405584ff003a006407086b901a1038636d80e3133a0c4c43f8ed31392091c12e40d3841638f2056c01d15d102ae009801d1539011e4f586d10d0a0ba200ec013008e0074054c1330c6d00760238133015a02ac023801d002602a41ea84fb003228ec35c813114420b1c5a440a9803202a45a040ad808e04cc009893c8157007402381331459011e00e80130db6006428c8047015a13ec36d80ab01a613ec47a83d514760f3c2f8804901c102ae1ea84fb0db6076405586b9034e2672056c4fb0db602b457980d38d72033e4ce80e30dae0c440b7892c815b1b6c5f48b3d0d720f3c2c6899c808f13ec36d80230d72267407186d71a261ecc368887f06222724496806902de3a2c49681051486011c09f402380462a9a055cb4117f60f3c2f88bdf009201c406b8baa8047026c52c401d802601e401180ab019e18dc00c801d014202a603a810503b2018c1f580ad07060e1c1c78aa31ce212cc4158d2d0876037c22581cd18ee02a46bb40ad87d6018c35c83d509f602b2067c0130197028454c40ad8f7203ac4a087b50436158c4198e57070902ae0098162804713ec00986db0032146401186b9133a038c36b8d130f661b4443f8ed305460a8417a831112de272430f861d13362594496826900d202ac41981d908b6160418b813d0276264c4cb82db0cae07043c340ab89f61ae44ce8311125a04147458047027e013e0508a42808f187430a8295204602b414380d28047004c00c801d81422a9a009c12b02260074011804718a631a45ea8f3518d20d0c0938b73008230c400c8c71024e2dcc0278c4300de081c2e3807b0e5e1c9c3b38c970f0220043ca80131f32394a027c12716e600646388a171c9203f4618821b0d623062023c01d024e28d4051801d1596011c1eb801d0db6) (ReplayFast.packedGroup 6 0x754071821280d328bc50f806901c628da041c38d1e8901a6506838d1be100be06c8cc501b200bc75a80d9005e1884041806882d328e40018a2480d301a41c981e88107036401780631e6600bc310806919ee01a40f9811907ae05a41c98083000628945508a5f152a124401e87eb1d9505a61f583931ce2112c0ff40c9946a02845504083893228e2034c4af1d0e10cc7448d2d10560a6409b8125016e10fc0348a75163e133c54740699d0e3a244158137095e10cc0928d2d053202dc21f83d700d2020c2dd821b1ec20e4c259856310b6200c40387e7032a28d45658a89041e372a041cb1d151a131c5394069895e3a1c0648c02805f33140348621127a033c0b4802f012e295c0fe8a410926291c2e0820f038a020c1ea83f514a614444a941c5812e295c49e81cf024a076c51f4083841e222c6df81250e4e2f1c51f402f927a071450f8a39146e044c5118a290106289c7408329072600ba041c5c107b2130407687f5010606720efc09b154500960ef802482d300640674069998a188449e80690be60092034c219012e26dc4dd893d066607f4520806901c6295c10e8a4502d219e40808a3f148e103c0e7819f841e067a10ec5bb014200fc10b885300f6084634a86970d221c9c1088fd480d3086404b81fd1482294c27a893d00d2295c2dd8125147e291c10781db04ce073c28b888480d3025c0fe8a411ad228fc1c98d39012e291c2e38a53092213d449e8333014217cc5228213039e082c35c826711121a6444888831c4a01a444742198c4217cc49e8025127a287c51a81fd1446182c0a0849109ea0f5c0d78e410d161d2c3f284d9182e1adc3f48a3c84230d241a3821083fb044c49e406790560fac031807500cd03266968e8907d601d40648e370bfe07f20ffc3c702a23542033c067011502de1f5806300ea39c41c283951c6e15842ff862313960ba405b835d007107f64e58d4482a30f1c2a781fc80cf0a9406f83850af607fc2d84025804a0e4c1f38e85089e143c631801b00ce32f42bd83650c3a0eac80f84e702a21b4c8138e0710c1084e6fd86f3199a1c8a012c39507ce3a14227850f00ce00940a889f10065084640888bf0f1a0a22102c20d0d2a236c3fd8cb5058507f66a985a683df0e4c738419587aa13d4785402587ce143c742844f203e006c01287cd120903d628b833f073219a46ca86c70d82065429c81ef01ea381c63b85710fa9065619f8d950d821b1c33483990b6e16b407a856b0329054e1f681e7109619e40a98d0108c215a20efc39305760fa4287844f18c60e742ba8e070af2392a0e2c3e90ade0df423740659de2019206cc1c503be049c1eb8a990a0603640058ac315ce171c4158137023a2a040ce87b903c239c40fbc3871e8907a60f08e7083cb13d441581371c821fb4352843f0f7e06b473841e187d6018c229844f0115077e31081c503be049c06cca4b01362a62032c56f07d2369403287a9004e08cc06c828f0c120ef473d41df95e62b0c00c884512123ad4578805715ce0d141e9826d155e077c57681571502317c0968a6683bf00645788ac304da2abc1068eb515ce17040388ee70fea32442988aee83bb19a41cb8707099239c20e2c1c51459075e1cb8da3089e019c0e9c50f0cd2304c1958e06838b071431080a1012e2a645578a4b0666074c57983d703ae0324724826515ce2b0c10d823118ee0d142e3820b031a373c4a6849115d9075e0e98af3007e2bbc0eb807b04162b0a0ebc3d70e4e1ca43da87bb1c1e2bb427a84911b060e1c75d8e5a83a700646998af115de0ea456141d184361bca0e6c68b056507160e28a2d0142049454c41c5921e28b404b8a9914ce2b0c3108a4b1bce2bcc0e280fd15e1072e35c81fc838b171c01e806b1d96239439385251e6e10cc5738e0f0b2105b6053804509260e2c5d8891f02da333a0e1c6db0069070610b8fd51c7906fe6df81bb8e4e3b2a0dcc4f5055506de64d8bc6836300fc24b41af828239043f082c283530f4c1c48efd1de9067e34a8bc703b61cb41d19040830336fc3fa85dc82cb07743238cb882c7393c40c8e46827b124c0538e41123212fc05f80c105fe0abc3c481651c6904be1988327054d04a61bf8eb10c1d048e1de80211135047e249849117a1022601f821100f500d60078ae1001e04f40448129035200d4091812f009a047c6cd8edf03b20e1c14286a50f7e3ee2091c035027a06a40448129001e2b94091816304a9048e09183d503b22b6c7cb8491068a060456f83991cfa103c67a87d71b7e2b020c0c34509220f541c68fb9030213343dd852508f22b020b1c3c902760e4c0cf81628353003c15c800f0252095461b808706ad04a609380898c6e04ac0078129027a00d41ea8089072604943188b77105639c456d8137028a10fc27a8cc714fd022600780888253003c515813d006a003c095806b15ca0cdc0b3851701c2049456d89d713a618c424884f50252107468f868b200a1a62094c4f509220d141ea838d12ea05d426682890b7e16f420d8413175902265df8ad4806b003c56c40318726211a007c00f0062022405d803115d2003e01a8087001e2efc0948254806b021c1ab8087001e04a45bb400f8062003c5788035001f003c0d48031017602260938088835b0e1c6c141a9810e003c0448115824e0952007c03115d2)))) (q (q (q (ReplayFast.packedGroup 6 0x34e1e583eb00ea127407482f701a611cc1748d5302b6162c36940d38a123ae205bcd9b072609d421783b30a9e26ba02ecd1305e500262178d9b072609d428a83b30011016e35487e88077354c2f740098a7a153c21783c71c363672003c00915aa3314004805b00322b84515805d14fe124c5bb863700763a1c7988ad704360d141e98ac1041e17046df8006807700245158ad500b6017453f849300d600645708add07aa13d405b8ad7068a2b0410785c11b7e37e4393838700f600ec0e340b780122b745bb863700ba29fc0068083824a2992003c94d0e4e001c03d405b80122b54662800915c60f5c56a8a2b00d62ddc02d8ae10b76017453f84930c6e020c6ff8e871e62053c00d8ad704360d140de8ddb023e200c2b28aad11ae2b7c35b854d0a1e0e644d2836481072b8c5158b7715c2017453f84930c6e01ac56e84f5024a18c40068ad7068a105c08f89f70fae2ab41c3838d09762b7c2078f0280bb044c31b405b80122b545bb8a2b00d62b8c1eb863700b60fbc6ff8e87029e3cc45d0805715ae0d1402e8a7f0926020c318803d014e2b0417c87310ea61c6c0fd8bc6810729fc2498e8715ae0d14798821b15823c240bc8aac80bb3ebc073405b80122b5431b8b7714562b8c1eb8add09ea124402d8a7f00ba2b5c1a281250c622b042e38d8704ce1f5c10584bb155a103c68d405d89ea18dc2578d2d105604dc0a48d690c622afc05b405b892213d431b814510562b5c1a28ac112b6361c3dd87d7010612ec0d08ade80b3014c736854108be0d92017cf3108d6039a006c3d503c9002606c802f198a0164310800907a6003400c83f1046a023c09b8db303b2028451c8a290b82016c511819d0fae14ec37984dc80b700640508a3914521704038823507e2023c046815702aa032477387b9051a00fe0508a37071a3ee2006c00900b200340058cf6801b00241e9834500b2188408980f5001a2a3c249803f16522b440928dbf041e061c53a403f807e03f455e403f868a00fc6ff805715a204946bc80a714e900fe01f83c700d60f4c58f8ad1041601ec39387291dce1eec2dc8c4519ca2cb4592838d1c29003602c8621001a383c1a28f6100b62a2458e8fd50e4e2b2c1078bc7024a29ba02dc34500ba014c09280d300b60e640f3854d203a063c79b836504620e9c46f405b89ea01ac1a2805b071a2b34591820f0329034e53e8a8d14ba361c107818680bb13d4035805d01a62aac55d8d87041e1c9c0ca803b00f5034e01f811f01a62b3a08fc03f0381017653d8a7d151a00fc6c381ba80b713d44fb8ead02e9003602c86211c1e01ac1e9834500b201fc3108f61001a038c2938565071a2b2c2e38df91bb60744590400d9ec20f1c1e980e3001a04d468d840f0371003627a8345001a361c39387b901062ae401f8eb2801b13d403583d3068a27444e68a7d159a2aac2b2838d010600fc6fc87bb0f821ee42dc85c30b8a1ca43ec874b0e321e8c622807b1ee23b646ab8ad3033618b4006805b00ba110432d86131ca61e1467c40d39b0e034a07aca3b1446047c51c8153068a28ec7ea87d70f721fd427a8083146e28a407a8a27171e19e420f8a3c81eb083410280f51fc9047e511811f02a7383c51a411f80de0d143a88a37071a02d605a817481eb073451e400980b228bc00482e300322bfc4228de3026e051408f8a83158a083c269812514d100265178b0101ea2a0c17180590c42059c199815315fe2b140b18ab100a6002427a8e0f15f5002610785bb00d606540048883110a214c0bf81850d2a21540b5883c832b16ec2498fd5056e27da0b1c20f0b76277c4ed803f10a608447654153958a171c07e8ab1007e082c03d872f0ece327c10d8e4881eb28bc08982e280b333143108059003207f42b3834507a624f407a84f30a020fdc27a81cf02a6025c5208a5714a6124c2e98a470d1636fc3fa8cd882a70d1450f8a23147228d40b1849316f21e9207ac93d07a60d1400c80f500d6025c5208a5709260ccc523820f0b8236fc3db87270fae080c5e38ecb1ee20b4c51f803f0d163eac52240f5927a006450f8a23147201b407a81951452143c0928153144226c451341958926006451c83d3068a28dc1c6818281eb006451c8a23143e24f451a819501ea073c34a81af0c15065650f806d14720d1451b838d088a05d2034c7d71b7e291a02cc6211ebe07f402c80cf00d224f40168097068a290452b8fd50e4e0654279850107ee13d40e78a53038a29544338101147e291410b8bc6838b0d14249806b0b760e9435281bd10061e942b289231aae17d4006843f0d6e10e20cac3451faa1f5c3dc8097127a020c7b88a55010b1a2c34a82b3039d01a602c8f5f127a00b404b8a410926021452a80690a02073c0ea8212810b3c945238a4505f2082c01f8d9080d3124c4db89bb068a01ac2b2838d010637e426687bb0f72170c2e285c70fb21d2c3d18f711db20dc431a800d07fa1e2c7298cf90f120bfa02ccf5f1476287c5178a2300da124c49e8069147206f43d28a0d146e016428083f709ea073c7278e47146a19a42b1843f0732074c0f185b480b3287c0368493037a1e945068a3710060d1405887690e6a16ec49e805913ee0e1c51482291f7a02142fc8a27026e050435b81e70cf2153451a83770a1e13aa034c93d14763d7c0348501039e) (ReplayFast.packedGroup 6 0x138c05e893d00fe018c06383c302a102f6069893c805b00ac03080070c4200b41c38152812f2a9c53c8fd5154900b601684e300ab0544512809b018d00b601681630032113c1f38353127a01d40318e551dd6025c1c281c91a5a373c4788e371d02188c02a84c2812f006422783e700c63bac07983850ac633dc69688f107ae086c71b8cbf065e09f430e8e831da213740bb82f31e3a1a2c3dd87c10fb2202c25e83a30bed00b67ed893c8057049c004c00900c2001c310812b005600b419980db00560ccc04b812502260652015c3331c1e00ac07580cf02920e2406d8125017900ae70783530032036401580ab0cd5036e089818480570d4c00c80d91c1e0494089833306a602ac01540d99c1e258402d8e830de60c3c07e8d0f0db1033e51780f115fd02f60788a7314022bfa004c061000e18840938008816f01bc0388a7c810b0f640c7402b96322a443898a76801304ac05e83f707e60e3c1a9834301b2002459f802b01d6052405b8a39143e01b4092811f08322ecc5118065019e16ec04288a480572cfc4b080e680130d4c05e838f07e60fdc06c838706d6051c407812500ae047c00480eb0056073c05b8a39146e288c34a8ef101ea033a004c34301b628cc50f8a37144610647c5806d0011036e1a1806b012e294452a8a4108323e2c004c0090926029c3eb87db0252065c1c540d9870e0ccc03a8e871d12018c696882b0866049473884b3045a04dc07d843f01b603640f5866f0ada40240c98055007103660858b1314e21fb454540bd825602f41a180eb030e05241ea84f50922036460d8a39143e01b40c140d986663a2409280d8830f0ccc743814718360616092819081b306140788190817b04ac0898333033a066c00c833300c634b42198f63024a086c05e81871d9206840d38b1101b22c620d3cf610345068653780d914ed06761998e87033704940c88097032b29445208713147d06465198a230e2628820c7c3d514a5061e5478b170e2629d20c2ca8d162a1c4c539416b952a2a4c2218aa281af07cc1e780d7013605ac51f40d794862a8452f806d01ad05fe53a800b14d105f61ff8afe82d7291c529807101ad05a64f38c3e82c72a7c0508a3282bb29e404d8a4082af0e1c72a8b0082a7395449e415181aa12620a4ca3501e22c72094d045144d00b61c4802c823f09e451040f58b760d0c2498fd50fea1f5c7d685d8816f03c405b40eb946603c458a402b805603c451781d7146d00ae01581d71645039e05581ce80c3039c099806081cf018400380e7010e0452074cfd50fae3e2a073c061022a0064003817d01d229940738add000e018456d81271b622a5a074c0f900c1039e030811500c2001c08e8a7f0be2039c00d8387101e08f2073cadb00c2001c2f8801b009237147e98a6480c318dc0038bbf025600645718a2b000e2b6c5bb806115ba13d424880e715ca1ae40748387047a12cc7388d2d0ac610fc10d880881d32b6c00c8ae3000e01ac1a181750b8e2b02073c01915c62b6c0308b77000e0d4c31080e7070e08f423a84b31a5a19a40ae85170ae60cf40c840e795b60064571806115ba28ac00380411b06069c3dd868b0e3a0d64041c5250bd101865bb83d7000e0d4c743851b00c22b94750808280c32ddc6ff806100ae001c1a98e870a362b5c6e7814f07de1884288833d1d1e03dc3188d210e261e5c53f87a31a6e2372069c01901a50366075838281971a5470a83a10bb102f614b82990a2e19b405e400983ce368c2a388aa800f00240038adb0266002431b8007201502be0a88128807f19bc29a401f80ea1274798831d0a150026004800715d604cc004800715d628b409580ca802b13ec0e54009800e00240578133000e00240578621002a006409581d901d2028451c80d9145217041a280e70242288c00f80c9007e3f7c3dc40e9825605c40ec40e781b2242400d8399085500560038009015e036407381d9002a33da073c007001204ac05740b7812e295a057c0af198a006458a8a33012e02845288a9f108a378c09b814516222a1c5648495041e134c05b40af998a2c5c57c83d3068a1884519806b012e02845288a9f015e2c5456485c701ce2c4c1c6856502262a1c7078b11092a3bcc6fc821b0de63b22073c5451eb502be57c8a3301422a7c04b8a5100d62c5c1a285bb015e2c4c1c685651592083c3d3821b1e622c441008bc7016f049453640af962e16ec57c8a3301422a7c04b8a51068a1884564820f1c1e2c440898a8704ce268c53687f5183a07e2004ccc50011013e54f809b14a1002600380091d6a039a004c621000e02bc074811f0012013c03a83eb016d013e02780f48013002408fc0f5025624f413a852511ee047c5948a7511ca2b4208fc4990006297c4728a9481eb287c03a83eb01ea02dc51c40f594761754095816881d301fc00380e7815e0366095893c818f287c0b48a3a815f031c0578eb514a1031e51980c7162a036453680af14a22b24050882b153e04dc0a7814516222a1c444820b0aee2ad206cc0c71ad22c52063cb171466031c536809714a2000c54f8e871d122c44564882b05aa2a1a063cb17015e29440018125153d02be04b8a32803f0f1403a846d01b2135c2e7842f1b2608d43508d6d05de02bc00f802706d23e940638d8a81b310bc1e28ca70f4223aa00ec5130039)) (q (ReplayFast.packedGroup 6 0xac576800700322bcc1eb8aaf1586255c24d87670ac61f040d684b2805700040038e870175008e00080070356008c00c8001000e091401840298146001a011c0010492001a007c245024e0f241f58075072a1db42598e711cfa14e42ce81b30276003c18d845d0096011c03b4009872639c42258d69078e018c1f58075015e0d92000c029013a00a401584a1000204cc0164001805201fc02a804f00520274004838f00aa00a40ef80610052000404d8055004601cc0048387020a00a403f81d915424064032851902be04fc496402380120e3c02a8029006e077a004c055001200a41ec809b025a297c690879b0f7a008c03983f8804700a404d8055001204b452f8d210f361ef43cf87f703b200040198037154614ac0658aa90d8a042401183ab1c2500de014809b00aa07647788000804701540198029013605aa000c055005201fc0008022806700a403f8033006e0156014809d00550026014807f001224f2014c029048a00cc0438255024e00cc02a8029805204cc045807d005200ac03080330686017c52b8a4314a202145298491025a28fc0348f8c80bf0fc4484884500be04747bb8160811701f4014802b000200cc1a18b1f154e2ca41ea812d02662b4453a8b1700e217047c7407d80c200a4310802b025a04cc045809700fa29345288a3f071212dc050407d87da04cc096803306a6047411a8909108a14c4046801b02b605cc03e82e1075a205c6be832f04b60b0416582cd05e6059435a86170afa13943084097811601840148133025a00ac75a8a4314a2025c51f850301433e7c08e8a40811700a4099812d005600040458a75162e04741b584b704a62a3a04bc38f1de22952045cb0114b2055c031811d1b8a04b40998a8f026e29d43a48b16805318840158061000200cc1a98343005a076467b80291eb224f406480a1011a0fc411a84fd147228bc66a808f145201c42e081a91bf2289c24a8a23082a0552014c02b00c200040168cf703b2188401983ed127a0284484808d1b9e08d451c801b0052023c0ad8d7d14520cbc45e8a370886089c51340018066022c122808704aa049c000408b800204740008133025a00ac1eb85f300660d0c045807f013600dc027815d012e297c2dd8493018a1f5c1fb8f7e811700040308133025a00ac1eb85f3068602ac2dd80b5001602b4039808b03b22a0c0bf8f9315f5022e1eb882b07d6018c04580df01de39c440583871e4502b605a80ad015502d60558001026604b40158343009e05745218a3f0a0603a2056c00100c204cc096802b0be60d0c00580ad070e0fdc72a8af9150603a40bf40ad80c200ac00585bb000204cc09683d70be602dc2dd800100c204cc096862107ae02d422780ad01de3be465940b795f22a0c062817e816b34b44158e81045a35f2056cab514f6031453040ab80020184099812d005617cc0198aa514ae05f45398b15151a140c066407382de07cc5884001806600245df8001048a00b2004c033001201561228bbe8067006402a8067006604cc58b4033803200cc02a806716020e2403984b701f229d408e8f9f151d01ce00c8055024e019e0688245005633da02ac05502660154019812b0001015602a811d00aa0f3c019806703b2026c052806101f201cc005838908ce29440ae84b71f3d01ce00c80331ebe2be45418a69096e01bc0564067824e015600c803306a600040048055048a028c5bb80e119aa28cc0178a350922360c3dd895b145100be0a2802e8003076431b893d000205c202ac0330baa03fc1a98343001209140518b7719aa28cc511806f00aa02d451a405587de053c6e780db174204ba019c01900aa00cc52c809d0056008a019c0550066006403f806301f2049c53a8aa7014a04cc4158391026e04742818fb3151d0156019813300aa01cc033807300aa0f5c0198343014a320c08e8a9303da2a52039c1270065019e0528a9e80ab00cc00c802b00aa019c07c83d701ae013a033c3cf07d6018c08e81e11fda019a02ac03301f200ac1e785f1023a006c40783870156026c02a815d009e28fc24985030345015601985f10036203c1c383e7089e0e146d1811d01f200ac1eb83cf00e60d0c69680b70bfe31141748055091e0fe46fc87bb0b8e1f645648a631f1629f2055c3d7153e297c53c8ea1018a2aa42dc8c44806700b412280330c6d01567a8817719a100ce016824500320344095802d048a028c5bb8d2d105628cc743821b028a28d47b084f500aa0e1c1c78e710966107421f856312c200ca02ac02d048a028c5bb8e87146a28cc4158145144601bc1a180b48067202435c8b44805b00ac03080070c4200b402a80ab018e24f402080ab07d6018c0508eb51a5a10ec54a8aa5045a170410780d510b20e1c5518e71096600cc2b6844b065e19bc35080bd15523b4c4a240bd866a19a4289810d1a2d02ae1a9801d0156137202ac02d005601840038621017a0154063c93d00fe3ad40634055805624f4310800700c200ac01680bd068602840648eb5152a2a7c55283d509ea124402a8db9070e239a05ec0bd146624f451a849103e600645a18a3b068628a403885c713ce39443dc87e503ee3aea05ec93d017a0e3c1c383eb00c639c422980a1087623c46978aa2817b01ac00c834319ee02840648a95153e171c0ba402d805601840038621005a) (ReplayFast.packedGroup 6 0xa0400880810032018403481d5012d00460648091012e020404e807700d200441cc8f0302020134207819f005900460408091013a01dc03485bb048a18841f28093004a01cc0898057002208a40264093812201dc02a80370aca024c089805681270d141f2806d092602c47eb87530e55024605d8060810302740788077019201fc04e80810126024469087970f463adc1f2834300da00dc06387810b8e0132063c4930922015c0a380728103032420c80c706a62cbc048803d0196015c0268493014e0f941a1803d017201b42e387810f6e1c9c3a980cf19f23904040814281970d4c1a1814700e6004c016804d1b0e1e5c4ea835a819304ac01940c7813a02447928097803e025c02640bd8a1e0a9c703814b08a2122c242818909d6199c21e861f06810286009802d0a2e0cfc33480a104c102461a9809100c1000e03b800300c1002e030800b006d02264ab8c9b011102ee00c8077017a024409280c90196033405d807d006601940128493007a00dc063804c819702f409280ca8193032402b40cb8176032402b82a9017640dc06580ba819f2f1c15440cd825602f2065cd5900e5032608980bc818f0d141ef81be817b0a0405dc091198a003204ac3551b5d024600c809500f201fc5bb809501220a0404a40ab9b8e013204ac00d025a006404a40999de21a2c34a88ad0cd5025603480770132025404c80bb0051026600680c70156026401440ab815602f4063c127005502f6026806d006e01940998033017a01cc1ef807d0686170405a8057094e031c016850d19c2114406481230cca0cd47e140c98d8a0fb43068949171633243368fc2818f019420c85050d2a36bc80087db1f0a1e6c5d88dc10a4a007c0f3827705d6099205ec0b31f4102d603684930272342a055c0ab00f202d42d140ab816a0034032813300660134014806900ee170410480ab1de2015429587f8815701a41a18077005201cc1f18491030202ac34a802c816b02d405dc091050102d605d807700d2019402685c1017a01cc778844f00aa14ac5d8879f0fee02d40168df702b204dc48f8056817b10641a182450c421eac3cb87d7176234844b9852b070e00b480c8054817700cc099800c816f083c02640b58d2a1762059c5c1009902be048800c802305045d48721002231f2056ccc500d102ae00c81c2814b0fbc13840a38832037204dc34307ca01b42dd809a81431c34190870e813b0254014409b8f5e370204bc20b036e3042048c07701e201a2000c0010b49022e0008626810b00047a1407d8002278a03bc001161501ce0008b0680d30004574406780022f9a032c00114d501860008b0c80bf00045e4405780022a1202ac0011611013e0008bf4809b0004563404b800230a2023c00117b900de0008af680670004582402d80022c3a015c001153900a60008ad8803f0004559401580022f6a007c001149d00360008a30801310640b640078a523c147554001801200040068007024e0922006c009000202ec00340098002001c0518015001228cc0068001000e029409581d8801300544d98001000e09145bb800d014a076400f8a3b100a003c51a849109ea28bc1988a2907a60d140048001000e091403885c1030237e43458695071a28f468f841c803f00540078a350002001c0068a2f014a076451480090b7612441e983450002001c1228071043e02441588181016628f420e868b1f21003e00680150002001c1228b77014a07640a78f3107de2e840078a33078a142c00f886e801f00340008007014a0764122801516ee37fc02b801b004e0fbc0a78ba11e62373c51783d3068a26cc3ae8009005213cc2808a3d10d612e407d80f7005e06643188a23145226940078c5f144d00a60068001000e02940ec8245002a2ddc6ff801b145e0f4c1a280090226288c0378493145208242e08dbf056e37e200ac00d00020694003400f89da13ac2518028801b00040038245001a2ddc0008007048a0452006c0091a5a086c015800f002a20b451b8a2901da289c029800d1b3628ca006c02b001e000400382450c6e20ac0a28a23146a003430540158056003c51a882b0002001c1228637028a288c24a83eb00c600242ea8a3b0b76005401a400f8792000400380a51a5a086c0078e130012049c54980ed1529003e0078001000e09140938f7c805734b410d8001000e029412280091d0e28941e4802b1efa2a540768e13152500ae1ca817a8053129402c4023885e0f1403a83ef093a364c714868b0b72214a010c4a30041003e1cc868d009a002400080070baa3aa4137800e8013000400380090046029405181d9024e28e2011c0090002001c05281d9024e000400380a3145a00ac0118df31465008e00080070046028c01580090032019c05281d9068a3d7c014802d146e159451480711c3100b600080070146152c516402b8002001c01180a3001200640338f5f144e00ac51b811b145100ae0008007014600ac7728a2c8057000400380230146289c004801900ce02940ec83451ebe28cc0148223145100a60008007048a2ddc05180190922124c0a6802f1445008e000800915ce33140048001005228ba004c023198a00240008007048a3982011c009000216840034009801200040118007024e3e1a004c02301fe00ac00c804d05ce0022015c0230266008c641800115d6))) (q (q (ReplayFast.packedGroup 6 0x1342e08071001e00040348087006601f4003812d001a02bc06a8041041e00ac1c38003046a3aa403d80370e5e1c9c3968ee70fee32d4039833b013200b404a85de800f004403b8069000e00ac0078087025a003406a8b2f0022003c75a8002800f00440078069010e049c0574005800e009c008800500e6003c00c807d000e383c009802f00ad004e008801900c200040348033000a01cc0038013006e0f7403f8387002e029c2498045083202e4007814f0a1e01f47988bcd002a02f433a804d01ca0be439e80be802b03ec7a5401380223a1c0074007800a01cc00c806100660004034802b000e004c02b80090a4a01342e380150a0a3a0c016401780d200dc59783dd00fd0056008849300de0d0c0078f8b1f3e1f5c1c387811caa0f7401b4013802200cc007800100d20014039802b000e004c08e8636802700640058e55070e34843cb879d192e1cec65a80a31fb6015a003c011001e001403983ef003200040348065009a004c005844f00c639547758385070e01540e480f9001a001c021801e802703e431b4005800200cc0028065009a004c07c800c8027005c008806906860064030807107c212442e383a50fce279c3cb800f002600b474186a9066a1494208801512c219dc00584f303b900561c38b2f096632fc78289548027132c0094005803201841f0803309220004034834308320014006806b009a279c2e3879720862ec43458082800b320c00080690066006403083e109220d0c00f8005002a022c01440158022006403083e1099601a4007800b009a044405085c700ae2cbc06240058022006403083e10686003c415804d026e05a42e3802b19a60202000c01b0022009402b800500ee00040328033002a01cc248800f198a0034026803110560e4c09b8d3909a6082c00f40318022001403b8019002a01cc0308033001e013407180550002124401b800b12b6159402388031cf200b2012c00500ee00540398033003601340088019001e0094089800a804b004400c80610b8e331400683e1001e34b4415839303de3a2410d81371a7210fc015801f17ca063410590310fc9006e008800500ee00640008065001e00c400c804a800b0004019801500220194662800d007a01ac0398491001e01d402685c1041e3b2c39787270ece3b9c01b80631a5a20ac10d81371f7a36d4269801f0316015c02981070071000600a8033009a04940088001001e001403b80191ad2002a002c011005601cc000812d001a10dc0288491001e17541078003046a001401b839303de3664229883306ce0eb429281190bc2058440d802c800b1704035834507b606fc1d280050d4a35cc08c8056800310dc03984910052000400c8077002e00341e48e751b32149401b834507b602aa00bc079024a18da000c011005201cc248800f00c2000403183eb072635a41c080770ac6005c026400180e601841f08437092200dc1a2800100ee16ec01285251cea07e4006803500aa01ac27b86b90d2a006a012c3e1005212440554001806e018421b8d6b02f2045c5cc805503e200042cf856512750056008800f00fa0054774803f009200a4096800d013e0092024c01100fa003c00a8ee9007e00a401b806100660194662800d009e01dc2dd821503b600b428680490c6d013e008806500fa003c00a8ee9007e012e662800d005201840268037040e02245e3801f0a9604d46bf80548093004403583dd001e08545e3872f0e4e202c20b848f1a0e1adc2ab804c807f383c0054021811a0fbc11a8c8b1d6a1dfc04788170a3e098c6be81eb0af90056019801900ee3314006801500520854024804d0b8200844c6802d03b6009e09280648043004400c8077009a015c0068029042a003c03e850d004e086c11b82390096019421b80f31ace3604336803f090e00840a78636804300a400c807700421b14286807d05ae26942528d0d00b2149400f80010361012e01086c50a1a124c00c807700fa2f1c269872f026e1d9c16b8df7134a3ef42528059003d009e008801900ee015c249800d0052085400783ef004e019475e84d2804f004400783ef00fa10dc0288839011a33040ad8d7d1ace009c29040498022003400c807700520854007803311922634016810f00ca02cc0ed40158022003c1f782351f6e0134008803300ae003c6f1802b198a003400c8077046a01f400a802d0d2a14ec3ef87f719b1005619a88171f8619940914011802204cc00a803280371e043d688371006006a023c33f1bf63a0c02d86a91d9e017200dc5f50b0a1bc200ac011024e012c00a8cc500cd005604880470096006c2dd8093023a29e4053849300920f940368343008a1064058878101361cf43cb801501822ec413985250a5609dc027404b8126011c048809d0926029c09c81030ea6006c05883430159011e09680650056011c048807302d202b2023c04700e6047427c8cc500be2ecc0254093825a0192045c22300990126093808a803701dc02680bb012e0184008809307ca171c2f8801b0092019406380c900d20d0c05a40c98b8e0f94008809300ce07d44078387018a0a2a063c02b068a171c1f280b5816a027608e8056812f33140084093824e0046008800c8103044402b407f9a421e7465a873b0f2e325c02284191f3e03142e3813c804b04940154011802201fc6f080648023) (ReplayFast.packedGroup 3 0x59c005806307d600041e586b300ea01f42128431063e00ec28e8480800f000403e800f000204c400083cb0d66048402b801900c201940038d9300e5003e00e802c8013004400740078d720f8427f82c6800b1fdc29985da800300440028077001e0004034808700fa00cc026800700ca1064009801517621e7465a8127005600247c68daf00ae01cc0168fdb0042002a00ac011001e00040348005010e00cc026800700ca004c03b85250a5614cc02a801f036a049c0088061001e00ac00581691dd601ca009c01100d2106403b800f010e0034057820f0056030c4e180030a4a14ac00f81b500a9001e008800500ee)) (q (ReplayFast.packedGroup 2 0x1a406a8387002201945e3872f0e4e325c00980851caa3e1400a801f000a013200ac2350592079c12d832f064a0292009c121000100460988000801f00040988001026600340038077001202dc0328bc70e4e325c01e800100460484042400b82ce18dc0048007010e02b2003c167000202a400380090032) (ReplayFast.packedGroup 0 0xc0958000800700ac0058009000e0004099800300ee003405b807d001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28747 : (runProg 6 (evenMask 217) (s28747,get4 s28747 0) p28747).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [58] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 20] [58] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [58] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h4 h8 h38 h56 h68 h78 h85 h86 h94 h104 h108 h120 h123
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s28747 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3818,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1066,(R Z6318 u104 104),Z1066,Z1066⟩,⟨(R u121 Z2093 121),(R Z7489 u85 85),(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z2847⟩,⟨⟨(R u8 Z305 8),Z4312,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1348,(R (R Z6769 u4 4) u68 68),Z1348,Z1348⟩,(R u108 Z2269 108),(R u121 Z3137 121)⟩,⟨⟨(R Z639 u14 14),(R (R Z4680 u56 56) u120 120),(R Z639 u14 14),(R Z639 u14 14)⟩,⟨(R u27 Z1571 27),(R (R Z6854 u4 4) u68 68),(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2449,Z3303⟩,⟨⟨Z809,(R (R Z5770 u56 56) u120 120),Z809,Z809⟩,⟨Z1814,Z7026,Z1814,Z1814⟩,(R Z2646 u123 123),Z3575⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3860,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1155,(R (R Z6714 u4 4) u68 68),Z1155,Z1155⟩,⟨(R Z2140 u44 44),(R Z7568 u85 85),(R Z2140 u44 44),(R Z2140 u44 44)⟩,(R u121 Z2941 121)⟩,⟨⟨(R u8 Z368 8),Z4442,(R u8 Z368 8),(R u8 Z368 8)⟩,⟨(R u91 Z1387 91),(R (R Z6788 u4 4) u68 68),(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u101 Z2310 101),(R u94 Z3194 94)⟩,⟨⟨(R u94 (R u78 Z707 78) 94),Z4732,(R u94 (R u78 Z707 78) 94),(R u94 (R u78 Z707 78) 94)⟩,⟨(R Z1630 u30 30),(R (R Z6877 u4 4) u68 68),(R Z1630 u30 30),(R Z1630 u30 30)⟩,(R u121 Z2529 121),Z3337⟩,⟨⟨Z904,(R (R Z5857 u56 56) u120 120),Z904,Z904⟩,⟨(R u37 Z1880 37),(R Z7137 u104 104),(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2677,Z3641⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4078,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1198 u85 85),(R (R Z6732 u4 4) u68 68),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2181,(R Z7661 u104 104),Z2181,Z2181⟩,(R u121 Z2975 121)⟩,⟨⟨(R Z484 u14 14),(R (R Z4540 u56 56) u120 120),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R u91 Z1422 91),(R (R (R Z6806 u4 4) u68 68) u85 85),(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R (R Z2355 u14 14) u38 38),Z3239⟩,⟨⟨Z739,(R Z5437 u86 86),Z739,Z739⟩,⟨Z1657,Z6944,Z1657,Z1657⟩,Z2577,Z3433⟩,⟨⟨(R u27 Z954 27),(R (R Z5969 u4 4) u68 68),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1903 101),(R Z7270 u104 104),(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u37 Z2710 37),Z3694⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4238 u56 56) u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R (R Z1251 u72 72) u86 86) u120 120),(R (R Z6750 u4 4) u68 68),(R (R (R Z1251 u72 72) u86 86) u120 120),(R (R (R Z1251 u72 72) u86 86) u120 120)⟩,⟨(R u108 Z2252 108),(R Z7772 u104 104),(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R Z3076 u44 44)⟩,⟨⟨(R u91 Z558 91),(R (R Z4606 u56 56) u120 120),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1499 u85 85),(R (R Z6826 u4 4) u68 68),(R Z1499 u85 85),(R Z1499 u85 85)⟩,Z2420,Z3268⟩,⟨⟨Z773,(R Z5507 u86 86),Z773,Z773⟩,⟨Z1759,(R Z6993 u104 104),Z1759,Z1759⟩,Z2593,Z3517⟩,⟨⟨Z1019,(R (R (R Z5997 u4 4) u68 68) u104 104),Z1019,Z1019⟩,⟨(R u37 Z1972 37),(R Z7426 u104 104),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R (R Z2779 u38 38) u56 56),Z3749⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3823,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1099,(R (R Z6418 u85 85) u104 104),Z1099,Z1099⟩,⟨(R u121 Z2106 121),(R Z7500 u85 85),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R Z2854 u120 120)⟩,⟨⟨(R Z347 u72 72),(R (R (R Z4354 u56 56) u86 86) u120 120),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u27 Z1363 27),(R (R Z6774 u4 4) u68 68),(R u27 Z1363 27),(R u27 Z1363 27)⟩,(R u108 Z2273 108),Z3155⟩,⟨⟨(R u78 Z647 78),(R (R Z4694 u56 56) u120 120),(R u78 Z647 78),(R u78 Z647 78)⟩,⟨(R u91 Z1590 91),(R (R (R Z6859 u4 4) u68 68) u104 104),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u108 Z2462 108),Z3313⟩,⟨⟨(R Z828 u72 72),(R (R Z5785 u56 56) u120 120),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1819,Z7032,Z1819,Z1819⟩,Z2655,Z3593⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3864,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1164,(R (R (R Z6718 u4 4) u68 68) u85 85),Z1164,Z1164⟩,⟨(R u108 Z2147 108),(R (R Z7589 u85 85) u104 104),(R u108 Z2147 108),(R u108 Z2147 108)⟩,(R (R u121 Z2945 121) u123 123)⟩,⟨⟨(R u1 Z415 1),(R (R Z4456 u56 56) u120 120),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1394,(R (R Z6792 u4 4) u68 68),Z1394,Z1394⟩,(R u101 Z2320 101),(R u94 Z3199 94)⟩,⟨⟨(R u78 Z712 78),(R (R Z5053 u56 56) u120 120),(R u78 Z712 78),(R u78 Z712 78)⟩,⟨Z1640,(R (R Z6881 u4 4) u68 68),Z1640,Z1640⟩,Z2547,Z3373⟩,⟨⟨Z924,(R (R Z5865 u56 56) u120 120),Z924,Z924⟩,⟨(R u101 Z1890 101),(R Z7194 u104 104),(R u101 Z1890 101),(R u101 Z1890 101)⟩,Z2688,Z3649⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4098,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1206,(R (R Z6736 u4 4) u68 68),Z1206,Z1206⟩,⟨(R u108 Z2197 108),(R Z7665 u104 104),(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R u121 Z2979 121)⟩,⟨⟨Z512,Z4558,Z512,Z512⟩,⟨(R u91 Z1427 91),(R (R (R Z6812 u4 4) u68 68) u85 85),(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2376,Z3247⟩,⟨⟨Z755,(R Z5463 u86 86),Z755,Z755⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6949,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,Z2581,Z3441⟩,⟨⟨(R u91 Z977 91),(R (R Z5974 u4 4) u68 68),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1938 101),(R (R Z7324 u85 85) u104 104),(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R u101 Z2729 101),Z3715⟩⟩,⟨⟨⟨(R Z139 u68 68),Z4262,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z6755 u4 4) u68 68),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2256 108),(R Z7803 u104 104),(R u108 Z2256 108),(R u108 Z2256 108)⟩,(R u108 Z3095 108)⟩,⟨⟨Z577,Z4620,Z577,Z577⟩,⟨(R u94 (R u78 Z1536 78) 94),(R (R (R Z6840 u4 4) u68 68) u104 104),(R u94 (R u78 Z1536 78) 94),(R u94 (R u78 Z1536 78) 94)⟩,Z2430,Z3276⟩,⟨⟨(R u8 Z782 8),(R (R Z5634 u56 56) u120 120),(R u8 Z782 8),(R u8 Z782 8)⟩,⟨Z1763,Z7003,Z1763,Z1763⟩,Z2616,Z3525⟩,⟨⟨Z1030,(R (R Z6006 u4 4) u68 68),Z1030,Z1030⟩,⟨(R u101 Z1996 101),Z7451,(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R (R Z2801 u86 86) u120 120),Z3755⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3833,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1107,(R Z6538 u104 104),Z1107,Z1107⟩,⟨Z2122,Z7525,Z2122,Z2122⟩,Z2858⟩,⟨⟨Z352,(R Z4367 u86 86),Z352,Z352⟩,⟨(R u27 Z1377 27),(R (R Z6778 u4 4) u68 68),(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u37 Z2278 37),Z3166⟩,⟨⟨(R u78 Z699 78),(R (R Z4712 u56 56) u120 120),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u91 Z1598 91),(R (R Z6869 u4 4) u68 68),(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2471,Z3317⟩,⟨⟨(R u65 Z866 65),(R (R Z5813 u56 56) u120 120),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R (R Z1840 u4 4) u44 44),Z7108,(R (R Z1840 u4 4) u44 44),(R (R Z1840 u4 4) u44 44)⟩,Z2662,Z3616⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3880,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1182,(R (R (R Z6723 u4 4) u68 68) u104 104),Z1182,Z1182⟩,⟨(R u108 Z2155 108),(R (R Z7607 u85 85) u104 104),(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u65 Z443 65),(R (R Z4498 u56 56) u120 120),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u27 Z1398 27),(R (R Z6797 u4 4) u68 68),(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2330,(R u94 Z3203 94)⟩,⟨⟨(R u94 (R u78 Z716 78) 94),(R (R Z5369 u56 56) u120 120),(R u94 (R u78 Z716 78) 94),(R u94 (R u78 Z716 78) 94)⟩,⟨(R u94 Z1644 94),Z6892,(R u94 Z1644 94),(R u94 Z1644 94)⟩,Z2558,Z3380⟩,⟨⟨(R Z931 u86 86),(R (R Z5953 u4 4) u68 68),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨(R u101 Z1894 101),Z7209,(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R Z2696 u120 120),Z3665⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4120,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u8 Z1213 8),(R (R Z6742 u4 4) u68 68),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u108 Z2203 108),(R Z7742 u104 104),(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u91 Z541 91),(R (R Z4574 u56 56) u120 120),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1446,(R (R (R Z6816 u4 4) u68 68) u85 85),Z1446,Z1446⟩,Z2394,(R Z3258 u123 123)⟩,⟨⟨Z760,(R (R (R Z5484 u56 56) u86 86) u120 120),Z760,Z760⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z6961 u85 85),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2585,Z3447⟩,⟨⟨Z989,(R (R (R Z5979 u4 4) u68 68) u85 85),Z989,Z989⟩,⟨(R Z1957 u104 104),Z7365,(R Z1957 u104 104),(R Z1957 u104 104)⟩,(R u101 Z2740 101),Z3722⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),Z4278,(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z6760 u4 4) u68 68),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2260 108),(R Z7810 u104 104),(R u108 Z2260 108),(R u108 Z2260 108)⟩,(R Z3100 u123 123)⟩,⟨⟨(R (R Z591 u4 4) u44 44),Z4650,(R (R Z591 u4 4) u44 44),(R (R Z591 u4 4) u44 44)⟩,⟨(R u94 (R u78 Z1545 78) 94),(R (R Z6845 u4 4) u68 68),(R u94 (R u78 Z1545 78) 94),(R u94 (R u78 Z1545 78) 94)⟩,Z2434,(R Z3285 u56 56)⟩,⟨⟨(R u8 Z786 8),(R (R Z5713 u56 56) u120 120),(R u8 Z786 8),(R u8 Z786 8)⟩,⟨Z1786,(R Z7010 u104 104),Z1786,Z1786⟩,Z2627,Z3563⟩,⟨⟨(R Z1038 u68 68),(R (R Z6018 u4 4) u68 68),(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R u101 Z2000 101),(R Z7462 u104 104),(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R (R Z2805 u86 86) u120 120),Z3784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3841,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1121 u30 30),(R Z6614 u104 104),(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨Z2135,(R Z7541 u104 104),Z2135,Z2135⟩,(R u121 Z2933 121)⟩,⟨⟨(R u8 Z361 8),Z4426,(R u8 Z361 8),(R u8 Z361 8)⟩,⟨(R u91 Z1381 91),(R (R Z6783 u4 4) u68 68),(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R u37 Z2296 37),Z3187⟩,⟨⟨(R u94 (R u78 Z703 78) 94),(R (R Z4718 u56 56) u120 120),(R u94 (R u78 Z703 78) 94),(R u94 (R u78 Z703 78) 94)⟩,⟨Z1626,(R (R Z6873 u4 4) u68 68),Z1626,Z1626⟩,(R Z2485 u104 104),Z3326⟩,⟨⟨Z894,(R (R Z5847 u56 56) u120 120),Z894,Z894⟩,⟨(R u108 Z1858 108),(R Z7129 u104 104),(R u108 Z1858 108),(R u108 Z1858 108)⟩,(R Z2670 u56 56),Z3633⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3891,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1194,(R (R Z6728 u4 4) u68 68),Z1194,Z1194⟩,⟨Z2160,Z7648,Z2160,Z2160⟩,(R u57 Z2955 57)⟩,⟨⟨Z459,Z4526,Z459,Z459⟩,⟨(R u27 Z1402 27),(R (R Z6802 u4 4) u68 68),(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R Z2350 u38 38),Z3219⟩,⟨⟨Z726,(R (R Z5404 u56 56) u120 120),Z726,Z726⟩,⟨Z1649,Z6916,Z1649,Z1649⟩,Z2570,Z3415⟩,⟨⟨(R Z935 u86 86),(R (R Z5958 u4 4) u68 68),(R Z935 u86 86),(R Z935 u86 86)⟩,⟨(R u101 Z1898 101),(R Z7266 u104 104),(R u101 Z1898 101),(R u101 Z1898 101)⟩,Z2700,Z3689⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4210,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1232,(R (R Z6746 u4 4) u68 68),Z1232,Z1232⟩,⟨Z2211,(R Z7746 u104 104),Z2211,Z2211⟩,Z3052⟩,⟨⟨(R u91 Z550 91),Z4588,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1469 u30 30),(R (R (R Z6821 u4 4) u68 68) u104 104),(R Z1469 u30 30),(R Z1469 u30 30)⟩,Z2406,(R Z3263 u123 123)⟩,⟨⟨Z768,(R (R (R Z5503 u56 56) u86 86) u120 120),Z768,Z768⟩,⟨(R Z1735 u38 38),Z6972,(R Z1735 u38 38),(R Z1735 u38 38)⟩,Z2589,Z3495⟩,⟨⟨(R Z1013 u4 4),(R (R Z5990 u4 4) u68 68),(R Z1013 u4 4),(R Z1013 u4 4)⟩,⟨(R u37 Z1962 37),(R Z7376 u104 104),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R (R Z2774 u38 38) u56 56),Z3743⟩⟩,⟨⟨⟨Z247,(R (R Z4299 u56 56) u120 120),Z247,Z247⟩,⟨Z1331,(R (R Z6764 u4 4) u68 68),Z1331,Z1331⟩,(R u108 Z2265 108),(R u57 Z3117 57)⟩,⟨⟨(R u108 Z607 108),(R (R Z4660 u56 56) u120 120),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u27 Z1558 27),(R (R Z6850 u4 4) u68 68),(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2439,Z3294⟩,⟨⟨(R u8 Z797 8),(R (R Z5748 u56 56) u120 120),(R u8 Z797 8),(R u8 Z797 8)⟩,⟨Z1799,(R Z7014 u104 104),Z1799,Z1799⟩,(R Z2641 u123 123),Z3569⟩,⟨⟨Z1044,(R Z6050 u85 85),Z1044,Z1044⟩,⟨(R (R Z2032 u38 38) u56 56),Z7474,(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,(R Z2830 u56 56),Z3813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3820,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1067,(R Z6350 u85 85),Z1067,Z1067⟩,⟨(R u121 Z2096 121),(R Z7491 u85 85),(R u121 Z2096 121),(R u121 Z2096 121)⟩,Z2850⟩,⟨⟨(R u8 Z308 8),(R Z4327 u86 86),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u94 Z1350 94),(R (R Z6770 u4 4) u68 68),(R u94 Z1350 94),(R u94 Z1350 94)⟩,(R u108 Z2270 108),(R u121 Z3142 121)⟩,⟨⟨(R Z640 u14 14),Z4684,(R Z640 u14 14),(R Z640 u14 14)⟩,⟨(R u91 Z1584 91),(R (R Z6855 u4 4) u68 68),(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2450,Z3306⟩,⟨⟨(R u78 Z815 78),(R (R Z5775 u56 56) u120 120),(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1815,Z7027,Z1815,Z1815⟩,Z2647,Z3578⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3861,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1158,(R (R Z6715 u4 4) u68 68),Z1158,Z1158⟩,⟨(R Z2141 u44 44),(R (R Z7570 u85 85) u104 104),(R Z2141 u44 44),(R Z2141 u44 44)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u8 Z369 8),Z4446,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u91 Z1388 91),(R (R Z6789 u4 4) u68 68),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u101 Z2313 101),Z3195⟩,⟨⟨(R u78 Z708 78),(R Z4960 u86 86),(R u78 Z708 78),(R u78 Z708 78)⟩,⟨(R Z1632 u30 30),(R (R Z6878 u4 4) u68 68),(R Z1632 u30 30),(R Z1632 u30 30)⟩,Z2537,Z3339⟩,⟨⟨Z906,(R (R Z5859 u56 56) u120 120),Z906,Z906⟩,⟨(R u37 Z1885 37),Z7140,(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2681,Z3642⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4082,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1200 u85 85),(R (R Z6733 u4 4) u68 68),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R Z2191 u44 44),(R Z7662 u104 104),(R Z2191 u44 44),(R Z2191 u44 44)⟩,(R u121 Z2976 121)⟩,⟨⟨(R Z485 u14 14),Z4546,(R Z485 u14 14),(R Z485 u14 14)⟩,⟨(R u91 Z1424 91),(R (R (R Z6808 u4 4) u68 68) u85 85),(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2367,Z3241⟩,⟨⟨Z749,(R (R (R Z5460 u56 56) u86 86) u120 120),Z749,Z749⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6945,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z2578,Z3434⟩,⟨⟨(R u91 Z967 91),(R (R Z5970 u4 4) u68 68),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1904 101),(R Z7271 u104 104),(R u101 Z1904 101),(R u101 Z1904 101)⟩,(R u37 Z2712 37),Z3696⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4240 u56 56) u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1252 u72 72) u120 120),(R (R (R Z6751 u4 4) u68 68) u85 85),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R u108 Z2253 108),(R Z7774 u104 104),(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R Z3077 u44 44)⟩,⟨⟨Z560,(R (R Z4608 u56 56) u120 120),Z560,Z560⟩,⟨(R u94 Z1527 94),(R (R Z6827 u4 4) u68 68),(R u94 Z1527 94),(R u94 Z1527 94)⟩,Z2424,Z3270⟩,⟨⟨Z774,(R Z5508 u86 86),Z774,Z774⟩,⟨Z1760,Z6997,Z1760,Z1760⟩,Z2594,Z3519⟩,⟨⟨Z1022,(R (R (R Z5998 u4 4) u68 68) u104 104),Z1022,Z1022⟩,⟨(R u37 Z1973 37),Z7428,(R u37 Z1973 37),(R u37 Z1973 37)⟩,Z2784,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3824,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1101,(R Z6426 u85 85),Z1101,Z1101⟩,⟨(R u121 Z2109 121),Z7507,(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R Z2855 u120 120)⟩,⟨⟨(R Z348 u72 72),(R (R (R Z4355 u56 56) u86 86) u120 120),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u27 Z1364 27),(R (R Z6775 u4 4) u68 68),(R u27 Z1364 27),(R u27 Z1364 27)⟩,(R u108 Z2274 108),Z3158⟩,⟨⟨(R u78 Z650 78),(R (R Z4696 u56 56) u120 120),(R u78 Z650 78),(R u78 Z650 78)⟩,⟨(R u91 Z1592 91),(R (R (R Z6860 u4 4) u68 68) u104 104),(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2465,(R Z3314 u120 120)⟩,⟨⟨Z830,(R (R Z5798 u56 56) u120 120),Z830,Z830⟩,⟨Z1821,(R Z7082 u85 85),Z1821,Z1821⟩,Z2656,Z3613⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3866,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1173,(R (R Z6719 u4 4) u68 68),Z1173,Z1173⟩,⟨Z2148,(R Z7594 u85 85),Z2148,Z2148⟩,Z2946⟩,⟨⟨(R u65 Z434 65),Z4462,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u27 Z1395 27),(R (R (R Z6793 u4 4) u68 68) u85 85),(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R u101 Z2322 101),(R u94 Z3200 94)⟩,⟨⟨(R u94 (R u78 Z713 78) 94),(R (R (R Z5218 u56 56) u86 86) u120 120),(R u94 (R u78 Z713 78) 94),(R u94 (R u78 Z713 78) 94)⟩,⟨Z1641,(R (R Z6882 u4 4) u68 68),Z1641,Z1641⟩,Z2553,Z3375⟩,⟨⟨Z925,(R (R Z5869 u56 56) u120 120),Z925,Z925⟩,⟨(R u101 Z1891 101),Z7200,(R u101 Z1891 101),(R u101 Z1891 101)⟩,Z2693,Z3656⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4106 u56 56) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u8 Z1207 8),(R (R Z6738 u4 4) u68 68),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u108 Z2198 108),Z7673,(R u108 Z2198 108),(R u108 Z2198 108)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u27 Z518 27),Z4562,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1428 91),(R (R (R Z6813 u4 4) u68 68) u85 85),(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2382,Z3251⟩,⟨⟨Z757,(R (R (R Z5469 u56 56) u86 86) u120 120),Z757,Z757⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z6951 u104 104),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,Z2582,Z3443⟩,⟨⟨(R u91 Z979 91),(R (R Z5975 u4 4) u68 68),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1939 101),Z7338,(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R u101 Z2732 101),Z3716⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z4270,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R (R Z6756 u4 4) u68 68) u104 104),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2257 108),(R Z7804 u104 104),(R u108 Z2257 108),(R u108 Z2257 108)⟩,Z3096⟩,⟨⟨(R Z588 u44 44),(R (R Z4634 u56 56) u120 120),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u94 (R u78 Z1538 78) 94),(R (R Z6842 u4 4) u68 68),(R u94 (R u78 Z1538 78) 94),(R u94 (R u78 Z1538 78) 94)⟩,Z2431,Z3277⟩,⟨⟨Z783,(R (R Z5643 u56 56) u120 120),Z783,Z783⟩,⟨Z1765,Z7004,Z1765,Z1765⟩,Z2621,Z3531⟩,⟨⟨Z1033,(R (R Z6007 u4 4) u68 68),Z1033,Z1033⟩,⟨(R u101 Z1997 101),(R Z7453 u104 104),(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R (R Z2802 u86 86) u120 120),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3835,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1108,(R Z6570 u104 104),Z1108,Z1108⟩,⟨Z2124,Z7527,Z2124,Z2124⟩,(R u57 Z2929 57)⟩,⟨⟨(R u8 Z355 8),Z4370,(R u8 Z355 8),(R u8 Z355 8)⟩,⟨(R u91 Z1378 91),(R (R Z6779 u4 4) u68 68),(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R u37 Z2285 37),Z3169⟩,⟨⟨(R u94 (R u78 Z700 78) 94),(R (R Z4714 u56 56) u120 120),(R u94 (R u78 Z700 78) 94),(R u94 (R u78 Z700 78) 94)⟩,⟨Z1606,(R (R Z6870 u4 4) u68 68),Z1606,Z1606⟩,(R u108 Z2473 108),Z3321⟩,⟨⟨(R Z878 u85 85),(R (R Z5819 u56 56) u120 120),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u108 Z1846 108),Z7109,(R u108 Z1846 108),(R u108 Z1846 108)⟩,Z2663,Z3619⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3881,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1183,(R (R Z6725 u4 4) u68 68),Z1183,Z1183⟩,⟨(R u108 Z2156 108),(R (R Z7608 u85 85) u104 104),(R u108 Z2156 108),(R u108 Z2156 108)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u65 Z447 65),(R (R Z4500 u56 56) u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u27 Z1399 27),(R (R (R Z6798 u4 4) u68 68) u104 104),(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2332,(R u94 Z3204 94)⟩,⟨⟨(R u94 (R u78 Z717 78) 94),(R (R Z5378 u56 56) u120 120),(R u94 (R u78 Z717 78) 94),(R u94 (R u78 Z717 78) 94)⟩,⟨(R u94 Z1646 94),Z6898,(R u94 Z1646 94),(R u94 Z1646 94)⟩,Z2560,Z3384⟩,⟨⟨(R Z932 u86 86),(R (R Z5954 u4 4) u68 68),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R u101 Z1895 101),Z7211,(R u101 Z1895 101),(R u101 Z1895 101)⟩,Z2697,Z3666⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4190,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u8 Z1215 8),(R (R Z6743 u4 4) u68 68),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u108 Z2205 108),(R Z7743 u104 104),(R u108 Z2205 108),(R u108 Z2205 108)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u91 Z544 91),(R (R Z4576 u56 56) u120 120),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1447,(R (R (R Z6817 u4 4) u68 68) u85 85),Z1447,Z1447⟩,Z2401,(R Z3259 u123 123)⟩,⟨⟨Z761,(R (R (R Z5490 u56 56) u86 86) u120 120),Z761,Z761⟩,⟨Z1712,(R (R Z6963 u85 85) u104 104),Z1712,Z1712⟩,Z2586,Z3449⟩,⟨⟨Z1002,(R (R Z5981 u4 4) u68 68),Z1002,Z1002⟩,⟨(R u37 Z1959 37),(R Z7371 u104 104),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R Z2748 u85 85),Z3724⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z4282,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1307,(R (R Z6761 u4 4) u68 68),Z1307,Z1307⟩,⟨(R u108 Z2261 108),(R Z7811 u104 104),(R u108 Z2261 108),(R u108 Z2261 108)⟩,Z3105⟩,⟨⟨(R u108 Z595 108),Z4652,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u94 (R Z1548 u86 86) 94),(R (R Z6846 u4 4) u68 68),(R u94 (R Z1548 u86 86) 94),(R u94 (R Z1548 u86 86) 94)⟩,Z2435,(R Z3288 u56 56)⟩,⟨⟨(R u8 Z794 8),(R (R Z5721 u56 56) u120 120),(R u8 Z794 8),(R u8 Z794 8)⟩,⟨Z1787,(R Z7011 u104 104),Z1787,Z1787⟩,Z2630,Z3564⟩,⟨⟨(R Z1039 u68 68),(R (R Z6022 u4 4) u68 68),(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R u8 Z2018 8),(R Z7463 u104 104),(R u8 Z2018 8),(R u8 Z2018 8)⟩,Z2806,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3854,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1148,(R Z6618 u104 104),Z1148,Z1148⟩,⟨Z2136,(R Z7542 u104 104),Z2136,Z2136⟩,(R u121 Z2934 121)⟩,⟨⟨(R u8 Z362 8),Z4430,(R u8 Z362 8),(R u8 Z362 8)⟩,⟨(R u91 Z1383 91),(R (R Z6784 u4 4) u68 68),(R u91 Z1383 91),(R u91 Z1383 91)⟩,Z2299,(R u94 Z3188 94)⟩,⟨⟨(R u78 Z704 78),(R (R Z4719 u56 56) u120 120),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R Z1627 u30 30),(R (R Z6874 u4 4) u68 68),(R Z1627 u30 30),(R Z1627 u30 30)⟩,(R u57 Z2490 57),Z3327⟩,⟨⟨Z896,(R (R Z5848 u56 56) u120 120),Z896,Z896⟩,⟨(R (R Z1867 u68 68) u104 104),Z7133,(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,(R Z2672 u56 56),Z3635⟩⟩,⟨⟨⟨Z35,Z4060,Z35,Z35⟩,⟨(R Z1195 u85 85),(R (R Z6729 u4 4) u68 68),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2161,Z7650,Z2161,Z2161⟩,(R u57 Z2956 57)⟩,⟨⟨Z475,Z4530,Z475,Z475⟩,⟨(R u27 Z1403 27),(R (R Z6803 u4 4) u68 68),(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R (R Z2351 u14 14) u38 38),Z3220⟩,⟨⟨Z728,(R (R Z5408 u56 56) u120 120),Z728,Z728⟩,⟨Z1650,(R Z6924 u104 104),Z1650,Z1650⟩,Z2571,Z3417⟩,⟨⟨Z936,(R (R Z5959 u4 4) u68 68),Z936,Z936⟩,⟨(R u101 Z1899 101),(R Z7267 u104 104),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u37 Z2703 37),Z3690⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4214,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z1248 u72 72) u86 86),(R (R Z6747 u4 4) u68 68),(R (R Z1248 u72 72) u86 86),(R (R Z1248 u72 72) u86 86)⟩,⟨(R Z2222 u123 123),(R Z7747 u104 104),(R Z2222 u123 123),(R Z2222 u123 123)⟩,Z3070⟩,⟨⟨(R u91 Z554 91),Z4590,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1470 u30 30),(R (R Z6823 u4 4) u68 68),(R Z1470 u30 30),(R Z1470 u30 30)⟩,Z2407,Z3264⟩,⟨⟨Z770,(R (R (R Z5504 u56 56) u86 86) u120 120),Z770,Z770⟩,⟨(R Z1737 u38 38),Z6973,(R Z1737 u38 38),(R Z1737 u38 38)⟩,Z2590,Z3496⟩,⟨⟨(R Z1014 u4 4),(R (R Z5993 u4 4) u68 68),(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R u37 Z1969 37),(R Z7403 u104 104),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R (R Z2776 u38 38) u56 56),Z3745⟩⟩,⟨⟨⟨(R (R Z272 u14 14) u38 38),(R (R Z4300 u56 56) u120 120),(R (R Z272 u14 14) u38 38),(R (R Z272 u14 14) u38 38)⟩,⟨(R u94 Z1344 94),(R (R Z6765 u4 4) u68 68),(R u94 Z1344 94),(R u94 Z1344 94)⟩,(R u108 Z2266 108),(R u57 Z3118 57)⟩,⟨⟨(R u108 Z610 108),Z4664,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u27 Z1559 27),(R (R Z6851 u4 4) u68 68),(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2443,Z3297⟩,⟨⟨(R u78 Z804 78),(R (R Z5749 u56 56) u120 120),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1801,(R Z7015 u104 104),Z1801,Z1801⟩,(R Z2642 u123 123),Z3570⟩,⟨⟨Z1047,Z6066,Z1047,Z1047⟩,⟨Z2064,Z7477,Z2064,Z2064⟩,(R Z2831 u56 56),Z3814⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3821,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1096,Z6394,Z1096,Z1096⟩,⟨(R u121 Z2100 121),(R (R Z7493 u85 85) u104 104),(R u121 Z2100 121),(R u121 Z2100 121)⟩,Z2852⟩,⟨⟨Z326,(R Z4343 u86 86),Z326,Z326⟩,⟨(R u94 Z1351 94),(R (R (R Z6771 u4 4) u68 68) u104 104),(R u94 Z1351 94),(R u94 Z1351 94)⟩,(R u108 Z2271 108),(R u121 Z3143 121)⟩,⟨⟨(R Z643 u14 14),Z4686,(R Z643 u14 14),(R Z643 u14 14)⟩,⟨(R u91 Z1585 91),(R (R (R Z6857 u4 4) u68 68) u104 104),(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2451,(R Z3311 u120 120)⟩,⟨⟨(R u78 Z816 78),(R (R Z5779 u56 56) u120 120),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1817,Z7029,Z1817,Z1817⟩,Z2649,Z3579⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3862,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1161,(R (R Z6716 u4 4) u68 68),Z1161,Z1161⟩,⟨(R u108 Z2144 108),(R Z7573 u85 85),(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u8 Z373 8),Z4450,(R u8 Z373 8),(R u8 Z373 8)⟩,⟨(R u91 Z1390 91),(R (R Z6790 u4 4) u68 68),(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u101 Z2316 101),(R u94 Z3197 94)⟩,⟨⟨(R u94 (R u78 Z709 78) 94),(R (R (R Z4962 u56 56) u86 86) u120 120),(R u94 (R u78 Z709 78) 94),(R u94 (R u78 Z709 78) 94)⟩,⟨(R u94 Z1634 94),(R (R Z6879 u4 4) u68 68),(R u94 Z1634 94),(R u94 Z1634 94)⟩,Z2541,Z3341⟩,⟨⟨Z913,(R (R Z5863 u56 56) u120 120),Z913,Z913⟩,⟨(R (R u37 Z1888 37) u38 38),Z7144,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,Z2682,Z3644⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4090,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1201,(R (R Z6734 u4 4) u68 68),Z1201,Z1201⟩,⟨(R Z2193 u44 44),(R Z7663 u104 104),(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u78 Z497 78),Z4548,(R u78 Z497 78),(R u78 Z497 78)⟩,⟨(R u91 Z1425 91),(R (R (R Z6809 u4 4) u68 68) u85 85),(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R u78 Z2368 78),Z3245⟩,⟨⟨Z752,(R Z5461 u86 86),Z752,Z752⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6946 u85 85),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2579,Z3436⟩,⟨⟨(R u91 Z971 91),(R (R Z5971 u4 4) u68 68),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1936 101),(R Z7312 u104 104),(R u101 Z1936 101),(R u101 Z1936 101)⟩,(R u37 Z2714 37),Z3708⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4246,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R (R Z1253 u72 72) u86 86) u120 120),(R (R Z6752 u4 4) u68 68),(R (R (R Z1253 u72 72) u86 86) u120 120),(R (R (R Z1253 u72 72) u86 86) u120 120)⟩,⟨(R u108 Z2254 108),(R Z7775 u104 104),(R u108 Z2254 108),(R u108 Z2254 108)⟩,(R u108 Z3090 108)⟩,⟨⟨Z565,Z4614,Z565,Z565⟩,⟨(R u94 (R u78 Z1529 78) 94),(R (R Z6828 u4 4) u68 68),(R u94 (R u78 Z1529 78) 94),(R u94 (R u78 Z1529 78) 94)⟩,Z2427,Z3271⟩,⟨⟨Z776,(R (R Z5568 u56 56) u120 120),Z776,Z776⟩,⟨Z1761,Z6998,Z1761,Z1761⟩,Z2600,Z3521⟩,⟨⟨Z1026,(R (R (R Z5999 u4 4) u68 68) u104 104),Z1026,Z1026⟩,⟨(R u37 Z1974 37),Z7429,(R u37 Z1974 37),(R u37 Z1974 37)⟩,Z2796,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3825,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1102,(R Z6442 u85 85),Z1102,Z1102⟩,⟨Z2112,Z7509,Z2112,Z2112⟩,(R Z2856 u120 120)⟩,⟨⟨(R Z349 u72 72),(R (R (R Z4356 u56 56) u86 86) u120 120),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u27 Z1365 27),(R (R Z6776 u4 4) u68 68),(R u27 Z1365 27),(R u27 Z1365 27)⟩,(R u108 Z2275 108),Z3160⟩,⟨⟨Z670,Z4708,Z670,Z670⟩,⟨(R u91 Z1596 91),(R (R (R Z6861 u4 4) u68 68) u104 104),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u108 Z2467 108),(R Z3315 u120 120)⟩,⟨⟨(R u1 Z836 1),(R (R Z5807 u56 56) u120 120),(R u1 Z836 1),(R u1 Z836 1)⟩,⟨Z1824,(R Z7097 u85 85),Z1824,Z1824⟩,Z2657,Z3614⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3868,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1180,(R (R Z6721 u4 4) u68 68),Z1180,Z1180⟩,⟨Z2152,(R Z7595 u85 85),Z2152,Z2152⟩,(R u57 Z2947 57)⟩,⟨⟨(R u65 Z437 65),Z4466,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u27 Z1396 27),(R (R Z6794 u4 4) u68 68),(R u27 Z1396 27),(R u27 Z1396 27)⟩,Z2325,Z3201⟩,⟨⟨(R u94 (R u78 Z714 78) 94),(R (R Z5294 u56 56) u120 120),(R u94 (R u78 Z714 78) 94),(R u94 (R u78 Z714 78) 94)⟩,⟨Z1642,(R (R Z6883 u4 4) u68 68),Z1642,Z1642⟩,Z2554,Z3376⟩,⟨⟨Z929,(R (R Z5870 u56 56) u120 120),Z929,Z929⟩,⟨(R u101 Z1892 101),Z7205,(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R Z2694 u120 120),Z3661⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4108 u56 56) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u8 Z1209 8),(R (R Z6739 u4 4) u68 68),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u108 Z2200 108),(R Z7733 u104 104),(R u108 Z2200 108),(R u108 Z2200 108)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u27 Z522 27),Z4566,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1429 91),(R (R (R Z6814 u4 4) u68 68) u85 85),(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2385,Z3252⟩,⟨⟨Z758,(R Z5475 u86 86),Z758,Z758⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6956,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2583,Z3445⟩,⟨⟨(R u91 Z980 91),(R (R (R Z5977 u4 4) u68 68) u85 85),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1940 101),(R Z7354 u104 104),(R u101 Z1940 101),(R u101 Z1940 101)⟩,(R u101 Z2734 101),Z3718⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z4272,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z6758 u4 4) u68 68),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2258 108),(R Z7806 u104 104),(R u108 Z2258 108),(R u108 Z2258 108)⟩,(R u108 Z3097 108)⟩,⟨⟨(R (R Z589 u4 4) u44 44),(R (R Z4636 u56 56) u120 120),(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨(R u94 Z1539 94),(R (R Z6843 u4 4) u68 68),(R u94 Z1539 94),(R u94 Z1539 94)⟩,Z2432,Z3280⟩,⟨⟨Z784,(R (R Z5649 u56 56) u120 120),Z784,Z784⟩,⟨Z1772,Z7005,Z1772,Z1772⟩,Z2623,Z3539⟩,⟨⟨(R Z1036 u68 68),(R (R Z6010 u4 4) u68 68),(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R u101 Z1998 101),Z7457,(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R (R Z2803 u86 86) u120 120),Z3757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3837,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1111,Z6594,Z1111,Z1111⟩,⟨Z2126,Z7528,Z2126,Z2126⟩,(R u121 Z2931 121)⟩,⟨⟨(R u8 Z356 8),(R (R Z4406 u56 56) u120 120),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u91 Z1379 91),(R (R (R Z6780 u4 4) u68 68) u85 85),(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u37 Z2291 37),Z3172⟩,⟨⟨(R u78 Z701 78),(R (R Z4716 u56 56) u120 120),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1624,(R (R Z6871 u4 4) u68 68),Z1624,Z1624⟩,(R u108 Z2474 108),Z3323⟩,⟨⟨Z883,(R (R Z5832 u56 56) u120 120),Z883,Z883⟩,⟨Z1847,Z7114,Z1847,Z1847⟩,Z2667,Z3620⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3883,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1184,(R (R Z6726 u4 4) u68 68),Z1184,Z1184⟩,⟨(R u108 Z2157 108),(R (R Z7610 u85 85) u104 104),(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u57 Z2952 57)⟩,⟨⟨(R u65 Z450 65),Z4514,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1400 27),(R (R Z6800 u4 4) u68 68),(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2335,Z3205⟩,⟨⟨(R u78 Z719 78),(R (R Z5393 u56 56) u120 120),(R u78 Z719 78),(R u78 Z719 78)⟩,⟨(R u94 Z1647 94),(R Z6909 u104 104),(R u94 Z1647 94),(R u94 Z1647 94)⟩,Z2561,Z3390⟩,⟨⟨Z933,(R (R Z5955 u4 4) u68 68),Z933,Z933⟩,⟨(R u101 Z1896 101),(R (R Z7219 u85 85) u104 104),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R Z2698 u120 120),Z3668⟩⟩,⟨⟨⟨(R Z87 u68 68),(R Z4195 u86 86),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u8 Z1218 8),(R (R Z6744 u4 4) u68 68),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2207,(R Z7744 u104 104),Z2207,Z2207⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u91 Z546 91),Z4582,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1461,(R (R Z6819 u4 4) u68 68),Z1461,Z1461⟩,Z2403,(R Z3260 u123 123)⟩,⟨⟨Z764,(R (R (R Z5495 u56 56) u86 86) u120 120),Z764,Z764⟩,⟨Z1726,(R Z6966 u85 85),Z1726,Z1726⟩,Z2587,Z3460⟩,⟨⟨Z1011,(R (R Z5982 u4 4) u68 68),Z1011,Z1011⟩,⟨(R u37 Z1960 37),(R Z7372 u104 104),(R u37 Z1960 37),(R u37 Z1960 37)⟩,Z2753,Z3739⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z4284,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R Z1329 u30 30),(R (R Z6762 u4 4) u68 68),(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R u108 Z2262 108),Z7836,(R u108 Z2262 108),(R u108 Z2262 108)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u108 Z598 108),(R (R Z4657 u56 56) u120 120),(R u108 Z598 108),(R u108 Z598 108)⟩,⟨Z1553,(R (R Z6847 u4 4) u68 68),Z1553,Z1553⟩,Z2437,Z3291⟩,⟨⟨(R u8 Z795 8),(R (R Z5734 u56 56) u120 120),(R u8 Z795 8),(R u8 Z795 8)⟩,⟨Z1788,(R Z7012 u104 104),Z1788,Z1788⟩,Z2632,Z3566⟩,⟨⟨(R Z1040 u68 68),(R (R Z6026 u4 4) u68 68),(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R u8 Z2020 8),(R Z7464 u104 104),(R u8 Z2020 8),(R u8 Z2020 8)⟩,(R Z2827 u56 56),Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3858,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1151,(R Z6622 u104 104),Z1151,Z1151⟩,⟨Z2137,Z7553,Z2137,Z2137⟩,(R u121 Z2939 121)⟩,⟨⟨(R u8 Z363 8),Z4434,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u91 Z1384 91),(R (R (R Z6785 u4 4) u68 68) u104 104),(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u101 Z2304 101),Z3192⟩,⟨⟨(R u94 (R u78 Z705 78) 94),(R (R Z4720 u56 56) u120 120),(R u94 (R u78 Z705 78) 94),(R u94 (R u78 Z705 78) 94)⟩,⟨(R Z1628 u30 30),(R (R Z6875 u4 4) u68 68),(R Z1628 u30 30),(R Z1628 u30 30)⟩,(R u121 Z2516 121),Z3331⟩,⟨⟨Z898,(R (R Z5849 u56 56) u120 120),Z898,Z898⟩,⟨(R u37 Z1878 37),Z7134,(R u37 Z1878 37),(R u37 Z1878 37)⟩,Z2675,Z3637⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4063 u86 86),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1196 u85 85),(R (R Z6730 u4 4) u68 68),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2168,(R Z7652 u104 104),Z2168,Z2168⟩,(R u121 Z2973 121)⟩,⟨⟨(R Z480 u14 14),(R (R Z4538 u56 56) u120 120),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨(R u27 Z1404 27),(R (R Z6804 u4 4) u68 68),(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R (R Z2353 u14 14) u38 38),Z3233⟩,⟨⟨Z731,(R (R Z5412 u56 56) u120 120),Z731,Z731⟩,⟨Z1651,Z6936,Z1651,Z1651⟩,Z2573,Z3420⟩,⟨⟨(R u27 Z941 27),(R (R Z5962 u4 4) u68 68),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1901 101),(R Z7268 u104 104),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u37 Z2706 37),Z3691⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4218,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1249 u86 86) u120 120),(R (R Z6748 u4 4) u68 68),(R (R Z1249 u86 86) u120 120),(R (R Z1249 u86 86) u120 120)⟩,⟨(R u108 Z2250 108),(R Z7770 u104 104),(R u108 Z2250 108),(R u108 Z2250 108)⟩,Z3074⟩,⟨⟨(R u91 Z555 91),Z4594,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u94 Z1476 94),(R (R Z6824 u4 4) u68 68),(R u94 Z1476 94),(R u94 Z1476 94)⟩,Z2409,Z3265⟩,⟨⟨Z771,(R (R (R Z5505 u56 56) u86 86) u120 120),Z771,Z771⟩,⟨Z1751,(R Z6974 u104 104),Z1751,Z1751⟩,Z2591,Z3508⟩,⟨⟨(R Z1015 u4 4),(R (R Z5994 u4 4) u68 68),(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R u37 Z1970 37),(R (R Z7415 u85 85) u104 104),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R (R Z2777 u38 38) u56 56),Z3746⟩⟩,⟨⟨⟨(R (R Z296 u72 72) u86 86),Z4304,(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨(R u94 Z1345 94),(R (R (R Z6766 u4 4) u68 68) u85 85),(R u94 Z1345 94),(R u94 Z1345 94)⟩,(R u108 Z2267 108),(R u121 Z3132 121)⟩,⟨⟨(R Z612 u68 68),Z4666,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨(R u27 Z1560 27),(R (R Z6852 u4 4) u68 68),(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2444,Z3300⟩,⟨⟨(R u78 Z806 78),(R (R Z5757 u56 56) u120 120),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1812,Z7022,Z1812,Z1812⟩,(R Z2644 u123 123),Z3572⟩,⟨⟨Z1051,(R Z6070 u104 104),Z1051,Z1051⟩,⟨(R u57 Z2067 57),Z7478,(R u57 Z2067 57),(R u57 Z2067 57)⟩,Z2843,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3822,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1098,(R Z6414 u85 85),Z1098,Z1098⟩,⟨(R u121 Z2102 121),(R Z7498 u85 85),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R Z2853 u120 120)⟩,⟨⟨Z343,(R Z4348 u86 86),Z343,Z343⟩,⟨Z1357,(R (R Z6773 u4 4) u68 68),Z1357,Z1357⟩,(R u108 Z2272 108),(R u121 Z3144 121)⟩,⟨⟨(R u78 Z645 78),Z4692,(R u78 Z645 78),(R u78 Z645 78)⟩,⟨(R u91 Z1586 91),(R (R (R Z6858 u4 4) u68 68) u104 104),(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2455,(R Z3312 u120 120)⟩,⟨⟨(R u78 Z819 78),(R (R Z5783 u56 56) u120 120),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1818,Z7030,Z1818,Z1818⟩,Z2650,Z3591⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3863,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1163,(R (R Z6717 u4 4) u68 68),Z1163,Z1163⟩,⟨(R u108 Z2145 108),(R Z7575 u85 85),(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u1 Z411 1),(R (R Z4454 u56 56) u120 120),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R (R u91 Z1393 91) u123 123),(R (R Z6791 u4 4) u68 68),(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,(R u101 Z2317 101),Z3198⟩,⟨⟨(R u94 (R u78 Z711 78) 94),(R (R Z5038 u56 56) u120 120),(R u94 (R u78 Z711 78) 94),(R u94 (R u78 Z711 78) 94)⟩,⟨(R u94 Z1635 94),(R (R Z6880 u4 4) u68 68),(R u94 Z1635 94),(R u94 Z1635 94)⟩,Z2544,Z3372⟩,⟨⟨Z918,(R (R Z5864 u56 56) u120 120),Z918,Z918⟩,⟨(R u101 Z1889 101),(R Z7149 u104 104),(R u101 Z1889 101),(R u101 Z1889 101)⟩,Z2687,Z3645⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4094,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1202,(R (R (R Z6735 u4 4) u68 68) u85 85),Z1202,Z1202⟩,⟨(R Z2194 u44 44),(R Z7664 u104 104),(R Z2194 u44 44),(R Z2194 u44 44)⟩,(R u121 Z2978 121)⟩,⟨⟨Z509,Z4554,Z509,Z509⟩,⟨(R u91 Z1426 91),(R (R (R (R Z6810 u4 4) u68 68) u85 85) u104 104),(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R u78 Z2371 78),Z3246⟩,⟨⟨Z754,(R Z5462 u86 86),Z754,Z754⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6947,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,Z2580,Z3437⟩,⟨⟨(R u91 Z973 91),(R (R Z5973 u4 4) u68 68),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1937 101),(R Z7320 u85 85),(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R u37 Z2716 37),Z3713⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4250,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z6754 u4 4) u68 68),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2255 108),Z7789,(R u108 Z2255 108),(R u108 Z2255 108)⟩,(R u108 Z3092 108)⟩,⟨⟨Z566,Z4618,Z566,Z566⟩,⟨(R u94 (R u78 Z1532 78) 94),(R (R Z6839 u4 4) u68 68),(R u94 (R u78 Z1532 78) 94),(R u94 (R u78 Z1532 78) 94)⟩,Z2429,Z3274⟩,⟨⟨Z777,(R (R Z5613 u56 56) u120 120),Z777,Z777⟩,⟨Z1762,(R Z7001 u104 104),Z1762,Z1762⟩,Z2606,Z3524⟩,⟨⟨Z1028,(R (R Z6005 u4 4) u68 68),Z1028,Z1028⟩,⟨(R u101 Z1995 101),(R Z7445 u104 104),(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R Z2800 u120 120),Z3754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3830,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1105,Z6454,Z1105,Z1105⟩,⟨Z2117,(R Z7523 u104 104),Z2117,Z2117⟩,(R Z2857 u120 120)⟩,⟨⟨(R Z350 u72 72),(R Z4359 u86 86),(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R u27 Z1374 27),(R (R Z6777 u4 4) u68 68),(R u27 Z1374 27),(R u27 Z1374 27)⟩,Z2276,Z3161⟩,⟨⟨(R u78 Z698 78),(R (R Z4710 u56 56) u120 120),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u91 Z1597 91),(R (R (R Z6862 u4 4) u68 68) u104 104),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u108 Z2468 108),(R Z3316 u120 120)⟩,⟨⟨(R u65 Z859 65),(R (R Z5812 u56 56) u120 120),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1830,(R (R Z7099 u85 85) u104 104),Z1830,Z1830⟩,Z2661,Z3615⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3875,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1181,(R (R Z6722 u4 4) u68 68),Z1181,Z1181⟩,⟨(R u108 Z2154 108),(R (R Z7597 u85 85) u104 104),(R u108 Z2154 108),(R u108 Z2154 108)⟩,(R u57 Z2949 57)⟩,⟨⟨(R u65 Z441 65),Z4468,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u27 Z1397 27),(R (R Z6796 u4 4) u68 68),(R u27 Z1397 27),(R u27 Z1397 27)⟩,Z2329,(R u94 Z3202 94)⟩,⟨⟨(R u78 Z715 78),(R (R (R Z5323 u56 56) u86 86) u120 120),(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R u94 Z1643 94),Z6891,(R u94 Z1643 94),(R u94 Z1643 94)⟩,Z2557,Z3378⟩,⟨⟨(R Z930 u86 86),(R (R Z5871 u56 56) u120 120),(R Z930 u86 86),(R Z930 u86 86)⟩,⟨(R u101 Z1893 101),(R Z7207 u104 104),(R u101 Z1893 101),(R u101 Z1893 101)⟩,(R Z2695 u120 120),Z3663⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4114,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1212,(R (R (R Z6740 u4 4) u68 68) u104 104),Z1212,Z1212⟩,⟨(R u108 Z2201 108),Z7737,(R u108 Z2201 108),(R u108 Z2201 108)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u27 Z531 27),Z4572,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1430 91),(R (R (R Z6815 u4 4) u68 68) u85 85),(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2388,Z3257⟩,⟨⟨Z759,(R (R (R Z5477 u56 56) u86 86) u120 120),Z759,Z759⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z6959 u85 85),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2584,Z3446⟩,⟨⟨Z985,(R (R (R Z5978 u4 4) u68 68) u85 85),Z985,Z985⟩,⟨(R u101 Z1941 101),(R Z7362 u104 104),(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u101 Z2738 101),Z3721⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z4274,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z6759 u4 4) u68 68),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2259 108),(R Z7807 u104 104),(R u108 Z2259 108),(R u108 Z2259 108)⟩,(R u108 Z3098 108)⟩,⟨⟨(R (R Z590 u4 4) u44 44),Z4648,(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨(R u94 (R u78 Z1542 78) 94),(R (R Z6844 u4 4) u68 68),(R u94 (R u78 Z1542 78) 94),(R u94 (R u78 Z1542 78) 94)⟩,Z2433,Z3283⟩,⟨⟨(R u8 Z785 8),(R (R Z5689 u56 56) u120 120),(R u8 Z785 8),(R u8 Z785 8)⟩,⟨Z1773,Z7008,Z1773,Z1773⟩,Z2626,Z3550⟩,⟨⟨Z1037,(R (R Z6014 u4 4) u68 68),Z1037,Z1037⟩,⟨(R u101 Z1999 101),Z7459,(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R Z2804 u86 86),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3840,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1114,(R Z6610 u104 104),Z1114,Z1114⟩,⟨Z2134,(R Z7540 u104 104),Z2134,Z2134⟩,(R u121 Z2932 121)⟩,⟨⟨(R u8 Z357 8),(R (R Z4408 u56 56) u120 120),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u91 Z1380 91),(R (R Z6781 u4 4) u68 68),(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R u37 Z2294 37),Z3175⟩,⟨⟨(R u78 Z702 78),(R (R Z4717 u56 56) u120 120),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1625,(R (R Z6872 u4 4) u68 68),Z1625,Z1625⟩,(R u108 Z2480 108),Z3325⟩,⟨⟨Z892,(R (R Z5843 u56 56) u120 120),Z892,Z892⟩,⟨(R u108 Z1852 108),Z7115,(R u108 Z1852 108),(R u108 Z1852 108)⟩,(R Z2668 u56 56),Z3632⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3887,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1193,(R (R Z6727 u4 4) u68 68),Z1193,Z1193⟩,⟨(R u108 Z2158 108),(R Z7644 u104 104),(R u108 Z2158 108),(R u108 Z2158 108)⟩,(R u57 Z2953 57)⟩,⟨⟨Z455,Z4518,Z455,Z455⟩,⟨(R u27 Z1401 27),(R (R Z6801 u4 4) u68 68),(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2341,Z3211⟩,⟨⟨Z724,(R (R Z5399 u56 56) u120 120),Z724,Z724⟩,⟨(R u94 Z1648 94),Z6913,(R u94 Z1648 94),(R u94 Z1648 94)⟩,Z2568,Z3412⟩,⟨⟨(R Z934 u86 86),(R (R Z5957 u4 4) u68 68),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R u101 Z1897 101),(R Z7249 u104 104),(R u101 Z1897 101),(R u101 Z1897 101)⟩,(R Z2699 u120 120),Z3670⟩⟩,⟨⟨⟨Z88,Z4202,Z88,Z88⟩,⟨(R Z1223 u56 56),(R (R Z6745 u4 4) u68 68),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z2209,(R Z7745 u104 104),Z2209,Z2209⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u91 Z548 91),Z4586,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1467,(R (R Z6820 u4 4) u68 68),Z1467,Z1467⟩,Z2404,(R Z3262 u123 123)⟩,⟨⟨Z765,(R (R (R Z5499 u56 56) u86 86) u120 120),Z765,Z765⟩,⟨(R Z1734 u38 38),(R Z6968 u85 85),(R Z1734 u38 38),(R Z1734 u38 38)⟩,Z2588,Z3491⟩,⟨⟨(R Z1012 u4 4),(R (R Z5983 u4 4) u68 68),(R Z1012 u4 4),(R Z1012 u4 4)⟩,⟨(R u37 Z1961 37),(R Z7375 u104 104),(R u37 Z1961 37),(R u37 Z1961 37)⟩,Z2771,Z3742⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),(R (R Z4298 u56 56) u120 120),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1330 u30 30),(R (R Z6763 u4 4) u68 68),(R Z1330 u30 30),(R Z1330 u30 30)⟩,(R u108 Z2263 108),(R u57 Z3112 57)⟩,⟨⟨(R u108 Z604 108),(R (R Z4658 u56 56) u120 120),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u27 Z1554 27),(R (R (R Z6848 u4 4) u68 68) u104 104),(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2438,Z3293⟩,⟨⟨Z796,(R (R Z5747 u56 56) u120 120),Z796,Z796⟩,⟨Z1791,(R Z7013 u104 104),Z1791,Z1791⟩,Z2639,Z3568⟩,⟨⟨(R Z1041 u68 68),Z6046,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R u8 Z2029 8),(R Z7467 u104 104),(R u8 Z2029 8),(R u8 Z2029 8)⟩,(R Z2829 u56 56),Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3859,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1152,(R (R Z6713 u4 4) u68 68),Z1152,Z1152⟩,⟨(R Z2138 u44 44),Z7562,(R Z2138 u44 44),(R Z2138 u44 44)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u8 Z367 8),Z4438,(R u8 Z367 8),(R u8 Z367 8)⟩,⟨(R u91 Z1385 91),(R (R Z6787 u4 4) u68 68),(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R u101 Z2307 101),(R u94 Z3193 94)⟩,⟨⟨(R u78 Z706 78),Z4730,(R u78 Z706 78),(R u78 Z706 78)⟩,⟨(R Z1629 u30 30),(R (R Z6876 u4 4) u68 68),(R Z1629 u30 30),(R Z1629 u30 30)⟩,(R u121 Z2525 121),Z3335⟩,⟨⟨Z901,(R (R Z5853 u56 56) u120 120),Z901,Z901⟩,⟨(R u37 Z1879 37),Z7135,(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z2676,Z3639⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4070,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1197 u85 85),(R (R Z6731 u4 4) u68 68),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2170,Z7656,Z2170,Z2170⟩,(R u121 Z2974 121)⟩,⟨⟨(R Z481 u14 14),(R (R Z4539 u56 56) u120 120),(R Z481 u14 14),(R Z481 u14 14)⟩,⟨(R u91 Z1421 91),(R (R Z6805 u4 4) u68 68),(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R (R Z2354 u14 14) u38 38),Z3234⟩,⟨⟨Z733,(R (R Z5414 u56 56) u120 120),Z733,Z733⟩,⟨Z1652,Z6941,Z1652,Z1652⟩,Z2574,Z3432⟩,⟨⟨(R u27 Z945 27),(R (R Z5966 u4 4) u68 68),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1902 101),(R Z7269 u104 104),(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u37 Z2708 37),Z3692⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4226,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R (R Z1250 u72 72) u86 86) u120 120),(R (R Z6749 u4 4) u68 68),(R (R (R Z1250 u72 72) u86 86) u120 120),(R (R (R Z1250 u72 72) u86 86) u120 120)⟩,⟨(R u108 Z2251 108),(R Z7771 u104 104),(R u108 Z2251 108),(R u108 Z2251 108)⟩,(R Z3075 u44 44)⟩,⟨⟨(R u91 Z557 91),Z4598,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u94 Z1477 94),(R (R Z6825 u4 4) u68 68),(R u94 Z1477 94),(R u94 Z1477 94)⟩,Z2418,Z3267⟩,⟨⟨Z772,(R Z5506 u86 86),Z772,Z772⟩,⟨Z1755,Z6979,Z1755,Z1755⟩,Z2592,Z3512⟩,⟨⟨Z1016,(R (R Z5995 u4 4) u68 68),Z1016,Z1016⟩,⟨(R u37 Z1971 37),(R Z7421 u85 85),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R Z2778 u38 38),Z3747⟩⟩,⟨⟨⟨Z300,Z4310,Z300,Z300⟩,⟨Z1347,(R (R Z6767 u4 4) u68 68),Z1347,Z1347⟩,(R u108 Z2268 108),(R u121 Z3136 121)⟩,⟨⟨Z618,(R (R Z4678 u56 56) u120 120),Z618,Z618⟩,⟨(R u27 Z1565 27),(R (R Z6853 u4 4) u68 68),(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2445,Z3302⟩,⟨⟨(R u78 Z807 78),(R (R Z5764 u56 56) u120 120),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1813,Z7023,Z1813,Z1813⟩,(R Z2645 u123 123),Z3574⟩,⟨⟨Z1065,Z6094,Z1065,Z1065⟩,⟨(R u57 Z2070 57),Z7482,(R u57 Z2070 57),(R u57 Z2070 57)⟩,Z2845,Z3817⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28747 ok28747)
