import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s23065 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1035937878545055816) (lf 57349) (lf 57349)) (node (lf 11879702697) (lf 130852219617390) (lf 11879702697) (lf 11879702697)) (node (lf 16711852233) (lf 8781650074967428808752) (lf 16711852233) (lf 16711852233)) (lf 2089087)) (node (node (lf 918828891447050372) (lf 7084387488397454164012) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1531963) (lf 90169483231246) (lf 1531963) (lf 1531963)) (lf 17248821471) (lf 3211535)) (node (node (lf 87421577519247) (lf 108861046964275) (lf 87421577519247) (lf 87421577519247)) (node (lf 1859779) (lf 1071964473386713156) (lf 1859779) (lf 1859779)) (lf 1639370194860933164) (lf 3391845)) (node (node (lf 26940786647049) (lf 792718205939744776) (lf 26940786647049) (lf 26940786647049)) (node (lf 6375989263) (lf 15838953580) (lf 6375989263) (lf 6375989263)) (lf 8121131061) (lf 1135014319085289502))) (node (node (node (lf 1597587) (lf 1117010368419266646) (lf 1597587) (lf 1597587)) (node (lf 417827) (lf 999895883695505456) (lf 417827) (lf 417827)) (node (lf 14967087323) (lf 130855037943876) (lf 14967087323) (lf 14967087323)) (lf 70927023841401)) (node (node (lf 11812323464) (lf 9297996781644673400884) (lf 11812323464) (lf 11812323464)) (node (lf 532533) (lf 891790796914212878) (lf 532533) (lf 532533)) (lf 13134604257418382426180) (lf 3195179)) (node (node (lf 794649) (lf 96767358984240) (lf 794649) (lf 794649)) (node (lf 98531217785703672605851654) (lf 1062971567783116894) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 9298226494919463764140) (lf 3285391)) (node (node (lf 90067113590792198824411146) (lf 9127149576) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14430150867) (lf 8781541981979301953572) (lf 14430150867) (lf 14430150867)) (lf 1040503) (lf 878304193461829676))) (node (node (node (lf 1105927) (lf 136355549569144) (lf 1105927) (lf 1105927)) (node (lf 93696104730989123072213014) (lf 129751768203344) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1008927827197329612) (lf 9445732873716808532038) (lf 1008927827197329612) (lf 1008927827197329612)) (lf 141304358969585)) (node (node (lf 954862087250813060) (lf 1080973874617188416) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 8523341871) (lf 9445795893325266255886) (lf 8523341871) (lf 8523341871)) (lf 9003074083391570215076) (lf 3547567)) (node (node (lf 88255274414894044227608610) (lf 120959567585350) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 647235) (lf 1261610) (lf 647235) (lf 647235)) (lf 9372026984762366017742) (lf 3219847)) (node (node (lf 130304007577765) (lf 122054918258696) (lf 130304007577765) (lf 130304007577765)) (node (lf 14832803989) (lf 1071964470836232234) (lf 14832803989) (lf 14832803989)) (lf 8523849851) (lf 878304193998700596))) (node (node (node (lf 9740205143286557491204) (lf 1080969474288910366) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 4362543145) (lf 81373390569486) (lf 4362543145) (lf 4362543145)) (node (lf 123710025097375) (lf 14899970142) (lf 123710025097375) (lf 123710025097375)) (lf 9482770506747171569856)) (node (node (lf 10268893321) (lf 1117024664016584800) (lf 10268893321) (lf 10268893321)) (node (lf 8657575985) (lf 14765162538) (lf 8657575985) (lf 8657575985)) (lf 1925227) (lf 3293521)) (node (node (lf 8412490009117514285188) (lf 891789701160681480) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8634058124478226382986) (lf 108861986570310) (lf 8634058124478226382986) (lf 8634058124478226382986)) (lf 111830139851395718072385586) (lf 954870333587488792)) (node (node (lf 131404458745999) (lf 108861584408646) (lf 131404458745999) (lf 131404458745999)) (node (lf 14967038103) (lf 17180917802) (lf 14967038103) (lf 14967038103)) (lf 70926889607277) (lf 1144021520219095098)))) (node (node (node (node (lf 286727) (lf 1144024269602144328) (lf 286727) (lf 286727)) (node (lf 16174686383) (lf 11007000612) (lf 16174686383) (lf 16174686383)) (node (lf 15101141145) (lf 990900782826569796) (lf 15101141145) (lf 15101141145)) (lf 115457138711704186634616894)) (node (node (lf 9961593105864873598986) (lf 1080969475228434476) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 137451504287898) (lf 999877188910399502) (lf 137451504287898) (lf 137451504287898)) (lf 7181492323) (lf 3375385)) (node (node (lf 855771350710796430) (lf 135804585345118) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 11953940559313576148996) (lf 1062958373643583558) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 139104396091627) (lf 3408231)) (node (node (lf 10920724715757726105608) (lf 10335879176) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 13893165199) (lf 891802890870800420) (lf 13893165199) (lf 13893165199)) (lf 7852564565) (lf 878300894658461736))) (node (node (node (lf 4630585349) (lf 131956429316192) (lf 4630585349) (lf 4630585349)) (node (lf 1466531) (lf 999906878811783236) (lf 1466531) (lf 1466531)) (node (lf 14967070931) (lf 120959567265862) (lf 14967070931) (lf 14967070931)) (lf 70927023808577)) (node (node (lf 10403094675) (lf 9150449850652492824628) (lf 10403094675) (lf 10403094675)) (node (lf 1024065) (lf 8707754993589701623822) (lf 1024065) (lf 1024065)) (lf 13134604257418382180388) (lf 3178801)) (node (node (lf 2885984291) (lf 135802974158890) (lf 2885984291) (lf 2885984291)) (node (lf 8486466154191170060422) (lf 17181081728) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 13503584176538450182222) (lf 3391859)) (node (node (lf 1417261) (lf 96766150443016) (lf 1417261) (lf 1417261)) (node (lf 14430134419) (lf 14765293604) (lf 14430134419) (lf 14430134419)) (lf 2089207) (lf 1035935128222482476))) (node (node (node (lf 2617368583) (lf 1144050657881211000) (lf 2617368583) (lf 2617368583)) (node (lf 1515671) (lf 130856648802414) (lf 1515671) (lf 1515671)) (node (lf 1135030266232471756) (lf 8781713137456840015942) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 141304224751857)) (node (node (lf 10671562903) (lf 9298113881832055013440) (lf 10671562903) (lf 10671562903)) (node (lf 12953575583) (lf 108861987127366) (lf 12953575583) (lf 12953575583)) (lf 61029808136231) (lf 3293509)) (node (node (lf 125905424130211) (lf 1112519963132674118) (lf 125905424130211) (lf 125905424130211)) (node (lf 1695949) (lf 882802294323183664) (lf 1695949) (lf 1695949)) (lf 141303419363565) (lf 3383707)) (node (node (lf 129754184655012) (lf 130851011411976) (lf 129754184655012) (lf 129754184655012)) (node (lf 121510330671253) (lf 13288128554) (lf 121510330671253) (lf 121510330671253)) (lf 8523833403) (lf 1008913530995081268))) (node (node (node (lf 10268778631) (lf 1080987066475216926) (lf 10268778631) (lf 10268778631)) (node (lf 8120639529) (lf 1062930885450235918) (lf 8120639529) (lf 8120639529)) (node (lf 8265145767599913156766) (lf 15973711982) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3162371)) (node (node (lf 828746454143238280) (lf 1144050660901109880) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 141300197695665) (lf 882802293920530480) (lf 141300197695665) (lf 141300197695665)) (lf 7449960547) (lf 3490133)) (node (node (lf 3154452519) (lf 1071933686255829000) (lf 3154452519) (lf 3154452519)) (node (lf 15906611405) (lf 1062958374046236742) (lf 15906611405) (lf 15906611405)) (lf 2007251) (lf 1035935126880305176)) (node (node (lf 1071961176731410574) (lf 129752305336428) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14430150857) (lf 8707746005082144538672) (lf 14430150857) (lf 14430150857)) (lf 141304224768237) (lf 1008913531800387648)))) (node (node (node (node (lf 1335429) (lf 1035944475614822484) (lf 1335429) (lf 1335429)) (node (lf 132504104607917) (lf 107761535320106) (lf 132504104607917) (lf 132504104607917)) (node (lf 1008923978503880856) (lf 9445624786226239815748) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 141304358887615)) (node (node (lf 7600842271574514024582) (lf 1080987067414741036) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 8389140539) (lf 96766553096206) (lf 8389140539) (lf 8389140539)) (lf 15772442787) (lf 3326241)) (node (node (lf 999903581552427150) (lf 2023564) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 7822338331541218279556) (lf 122055723565136) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 132507057823917) (lf 3178861)) (node (node (lf 97318121808009) (lf 8191093033839028895752) (lf 97318121808009) (lf 97318121808009)) (node (lf 1513262256791076936) (lf 7305703376888051138596) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 16712114357) (lf 1026927928699289640))) (node (node (node (lf 11074084997) (lf 1035953271707844708) (lf 11074084997) (lf 11074084997)) (node (lf 101716973625493) (lf 108861047046214) (lf 101716973625493) (lf 101716973625493)) (node (lf 16846119067) (lf 1071965570347958342) (lf 16846119067) (lf 16846119067)) (lf 70926889394241)) (node (node (lf 99516071190675) (lf 1080969476167958586) (lf 99516071190675) (lf 99516071190675)) (node (lf 1024045) (lf 999877188910710798) (lf 1024045) (lf 1024045)) (lf 134706081079493) (lf 3391797)) (node (node (lf 15235080355) (lf 1112518862144634928) (lf 15235080355) (lf 15235080355)) (node (lf 40136939708425) (lf 1071946881603321892) (lf 40136939708425) (lf 40136939708425)) (lf 132507192090855) (lf 3375481)) (node (node (lf 3020251173) (lf 8781532959386884407304) (lf 3020251173) (lf 3020251173)) (node (lf 186924762046546) (lf 891809487940616234) (lf 186924762046546) (lf 186924762046546)) (lf 1693423836756623476) (lf 1144021519279570988))) (node (node (node (lf 11208302727) (lf 9298023787849274884120) (lf 11208302727) (lf 11208302727)) (node (lf 1564823) (lf 1153043559793819742) (lf 1564823) (lf 1564823)) (node (lf 69825498701855) (lf 1802320) (lf 69825498701855) (lf 69825498701855)) (lf 141304224686273)) (node (node (lf 10671546503) (lf 8412724209487914467392) (lf 10671546503) (lf 10671546503)) (node (lf 17114325179) (lf 1261716) (lf 17114325179) (lf 17114325179)) (lf 131407143526599) (lf 3162443)) (node (node (lf 99517413531813) (lf 2023504) (lf 99517413531813) (lf 99517413531813)) (node (lf 1679499) (lf 891820488694218820) (lf 1679499) (lf 1679499)) (lf 140753663541484) (lf 3211649)) (node (node (lf 61026184060971) (lf 882783601685987342) (lf 61026184060971) (lf 61026184060971)) (node (lf 52232641470535) (lf 122060555403306) (lf 52232641470535) (lf 52232641470535)) (lf 16980598971) (lf 1135014320561684532))) (node (node (node (lf 13490266249) (lf 1080969474959999016) (lf 13490266249) (lf 13490266249)) (node (lf 12416622745) (lf 792718206342397966) (lf 12416622745) (lf 12416622745)) (node (lf 9371950412022486253726) (lf 140752387571806) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3326211)) (node (node (lf 981871590588432522) (lf 120955406278664) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 140750441922736) (lf 999895884232376368) (lf 140750441922736) (lf 140750441922736)) (lf 15906726115) (lf 3490135)) (node (node (lf 15503532199) (lf 8707502788712033533960) (lf 15503532199) (lf 15503532199)) (node (lf 5436465223) (lf 122056126218320) (lf 5436465223) (lf 5436465223)) (lf 2056403) (lf 1144021517937393688)) (node (node (lf 35737416622121) (lf 96767359156272) (lf 35737416622121) (lf 35737416622121)) (node (lf 16711950551) (lf 108863462883376) (lf 16711950551) (lf 16711950551)) (lf 141304224719069) (lf 131954483134528)))) (node (node (node (node (lf 1597575) (lf 1144030866671910996) (lf 1597575) (lf 1597575)) (node (lf 16174686377) (lf 1146922) (lf 16174686377) (lf 16174686377)) (node (lf 1117015867118911640) (lf 1153042464040288324) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 9445881521099733975230)) (node (node (lf 11879424137) (lf 1144046258425413678) (lf 11879424137) (lf 11879424137)) (node (lf 483373) (lf 107761669537806) (lf 483373) (lf 483373)) (lf 55531981545509) (lf 3375401)) (node (node (lf 4362330137) (lf 16577052686) (lf 4362330137) (lf 4362330137)) (node (lf 1630279) (lf 122060555845726) (lf 1630279) (lf 1630279)) (lf 9298240007368016167116) (lf 3309933)) (node (node (lf 792726454291169416) (lf 792708304429465608) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 184724396580936) (lf 8707745998485074772004) (lf 184724396580936) (lf 184724396580936)) (lf 16443547861) (lf 1135014319756378152))) (node (node (node (lf 13221601413) (lf 1144039662764933220) (lf 13221601413) (lf 13221601413)) (node (lf 1098979476296319124) (lf 1062958373106712646) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 123709890928845) (lf 1153042464174506054) (lf 123709890928845) (lf 123709890928845)) (lf 14167680481138641207360)) (node (node (lf 954846693886673028) (lf 1144046259230720058) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 8523358271) (lf 8707863079980758712334) (lf 8523358271) (lf 8523358271)) (lf 1099008066820260036) (lf 3506487)) (node (node (lf 55528357437477) (lf 13154312260) (lf 55528357437477) (lf 55528357437477)) (node (lf 110514274869385) (lf 108861986488362) (lf 110514274869385) (lf 110514274869385)) (lf 140203907735759) (lf 3473785)) (node (node (lf 59926672416805) (lf 108860778528776) (lf 59926672416805) (lf 59926672416805)) (node (lf 121510330785989) (lf 891820483057057834) (lf 121510330785989) (lf 121510330785989)) (lf 17249018101) (lf 1026927929101942830))) (node (node (node (lf 13355901063) (lf 7379562407478526738462) (lf 13355901063) (lf 13355901063)) (node (lf 2023575) (lf 1071986463082397804) (lf 2023575) (lf 2023575)) (node (lf 105784551419033653416149022) (lf 15972810832) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 141303956119745)) (node (node (lf 1677910025) (lf 1080989267780206656) (lf 1677910025) (lf 1677910025)) (node (lf 1581121) (lf 11007066148) (lf 1581121) (lf 1581121)) (lf 1108016365720846502) (lf 3178833)) (node (node (lf 125906229502117) (lf 2023644) (lf 125906229502117) (lf 125906229502117)) (node (lf 1794243) (lf 13154598980) (lf 1794243) (lf 1794243)) (lf 140753663541424) (lf 878300893584719896)) (node (node (lf 61026049777679) (lf 9530605582) (lf 61026049777679) (lf 61026049777679)) (node (lf 12618104422856248573974) (lf 1071978764487606314) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 16846250171) (lf 1026927929907249210))) (node (node (node (lf 1155211) (lf 6862999537914772619308) (lf 1155211) (lf 1155211)) (node (lf 16711688377) (lf 10335928334) (lf 16711688377) (lf 16711688377)) (node (lf 8657838175) (lf 140753461313646) (lf 8657838175) (lf 8657838175)) (lf 3211529)) (node (node (lf 1302559) (lf 135799216635918) (lf 1302559) (lf 1302559)) (node (lf 581699) (lf 120959433605188) (lf 581699) (lf 581699)) (lf 1126030764565946594) (lf 3318163)) (node (node (lf 15503515783) (lf 9933225992) (lf 15503515783) (lf 15503515783)) (node (lf 6375989319) (lf 1802394) (lf 6375989319) (lf 6375989319)) (lf 2007157) (lf 954870333990141982)) (node (node (lf 1369129474381414440) (lf 14765211788) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 16711868569) (lf 14765391920) (lf 16711868569) (lf 16711868569)) (lf 1153060609606975708) (lf 954873085252239432))))) (node (node (node (node (node (lf 90117) (lf 131954818703432) (lf 90117) (lf 90117)) (node (lf 132503030849705) (lf 90169349062692) (lf 132503030849705) (lf 132503030849705)) (node (lf 14295834777) (lf 129754184122416) (lf 14295834777) (lf 14295834777)) (lf 70927023726687)) (node (node (lf 1171471) (lf 8264979109117012951084) (lf 1171471) (lf 1171471)) (node (lf 104466155454618) (lf 9445471634152094990350) (lf 104466155454618) (lf 104466155454618)) (lf 17248821469) (lf 3244303)) (node (node (lf 105014032031887) (lf 108861047365702) (lf 105014032031887) (lf 105014032031887)) (node (lf 1613893) (lf 1153029266679529540) (lf 1613893) (lf 1613893)) (lf 1639378441399517228) (lf 3457381)) (node (node (lf 31338833158153) (lf 882790198487318536) (lf 31338833158153) (lf 31338833158153)) (node (lf 7449731087) (lf 15973171310) (lf 7449731087) (lf 7449731087)) (lf 8389566565) (lf 1144021518340046878))) (node (node (node (lf 1597603) (lf 1135024766928781398) (lf 1597603) (lf 1597603)) (node (lf 417811) (lf 11812306992) (lf 417811) (lf 417811)) (node (lf 14832853203) (lf 140750642741316) (lf 14832853203) (lf 14832853203)) (lf 70927023841377)) (node (node (lf 11812307080) (lf 7379562419573154644020) (lf 11812307080) (lf 11812307080)) (node (lf 8389140533) (lf 990900779202691086) (lf 8389140533) (lf 8389140533)) (lf 13134604257418382426148) (lf 3244331)) (node (node (lf 794689) (lf 1466522) (lf 794689) (lf 794689)) (node (lf 8486466157489772093634) (lf 1071978767037874270) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 9298240007367613317292) (lf 3309935)) (node (node (lf 90068884478223274941366282) (lf 1062924286098227208) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14698586323) (lf 9445624768634053771300) (lf 14698586323) (lf 14698586323)) (lf 974951) (lf 878307491996762156))) (node (node (node (lf 1006706695) (lf 138554572824700) (lf 1006706695) (lf 1006706695)) (node (lf 1515699) (lf 130851279847504) (lf 1515699) (lf 1515699)) (node (lf 1135030266232520916) (lf 129755660517446) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 141304358904033)) (node (node (lf 2080579607) (lf 9150485886046581620800) (lf 2080579607) (lf 2080579607)) (node (lf 8523341855) (lf 9445804900524521013262) (lf 8523341855) (lf 8523341855)) (lf 1099008066820014244) (lf 3178821)) (node (node (lf 88255274378863047984037892) (lf 135804451602502) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 876623) (lf 129752707727402) (lf 876623) (lf 876623)) (lf 8855513644349823500462) (lf 3391869)) (node (node (lf 130304007577741) (lf 8707863076682223829000) (lf 130304007577741) (lf 130304007577741)) (node (lf 16443416773) (lf 1153029265336860714) (lf 16443416773) (lf 16443416773)) (lf 8389615707) (lf 878307492533633076))) (node (node (node (lf 9740205152082650513412) (lf 9150449838557864919070) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 4362543129) (lf 120956212330510) (lf 4362543129) (lf 4362543129)) (node (lf 140202833862815) (lf 1071978771869712478) (lf 140202833862815) (lf 140202833862815)) (lf 9482770506746634698944)) (node (node (lf 101715094446217) (lf 1135039062526099552) (lf 101715094446217) (lf 101715094446217)) (node (lf 1056833) (lf 122055723565098) (lf 1056833) (lf 1056833)) (lf 7449976939) (lf 3342673)) (node (node (lf 8412526037914533249156) (lf 999876092217769992) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14832738501) (lf 120959567872070) (lf 14832738501) (lf 14832738501)) (lf 2023669) (lf 963877532842246168)) (node (node (lf 855780697969049742) (lf 9933258832) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14430036119) (lf 1153052355081388074) (lf 14430036119) (lf 14430036119)) (lf 8389615725) (lf 900827140743299136)))) (node (node (node (node (lf 77978150488493595035746308) (lf 963886881576763476) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 106114751766697) (lf 1062939681409040420) (lf 106114751766697) (lf 106114751766697)) (node (lf 16711950489) (lf 8191246189211708604484) (lf 16711950489) (lf 16711950489)) (lf 115457138711701987074490430)) (node (node (lf 81605370723245044522893318) (lf 9371810775139363586092) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 4362559541) (lf 9529802766) (lf 4362559541) (lf 4362559541)) (lf 15504023779) (lf 3490073)) (node (node (lf 999886538786652302) (lf 1146931) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 11953940565910645915652) (lf 1071965572898340934) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 139104127639781) (lf 3457383)) (node (node (lf 10920724719606218145800) (lf 1062934183582466056) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 16040845519) (lf 90165322530852) (lf 16040845519) (lf 16040845519)) (lf 16980582645) (lf 878307491728326696))) (node (node (node (lf 4630814725) (lf 1117015865977405536) (lf 4630814725) (lf 4630814725)) (node (lf 1466515) (lf 13154484292) (lf 1466515) (lf 1466515)) (node (lf 16846151899) (lf 999907975236288582) (lf 16846151899) (lf 16846151899)) (lf 70927023611969)) (node (node (lf 14161191059) (lf 9371810779537410097204) (lf 14161191059) (lf 14161191059)) (node (lf 434221) (lf 8781541969884674048014) (lf 434221) (lf 434221)) (lf 130307497681093) (lf 3211569)) (node (node (lf 2886000675) (lf 16577691690) (lf 2886000675) (lf 2886000675)) (node (lf 8486466157489704943750) (lf 1153052356423712878) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 13503516619794991923246) (lf 3473779)) (node (node (lf 26941055131685) (lf 8191237149027105013768) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698569875) (lf 122056797306916) (lf 14698569875) (lf 14698569875)) (lf 2023655) (lf 131954482970668))) (node (node (node (lf 4764852231) (lf 1144052856904466556) (lf 4764852231) (lf 4764852231)) (node (lf 2023609) (lf 14899314782) (lf 2023609) (lf 2023609)) (node (lf 1826911) (lf 9445795924111591833670) (lf 1826911) (lf 1826911)) (lf 141304224751841)) (node (node (lf 14429659287) (lf 8265105220901695832128) (lf 14429659287) (lf 14429659287)) (node (lf 17114341567) (lf 10335977552) (lf 17114341567) (lf 17114341567)) (lf 13208400242012121219110) (lf 3342661)) (node (node (lf 99517413499043) (lf 1153030368271532102) (lf 99517413499043) (lf 99517413499043)) (node (lf 1679555) (lf 96767358664752) (lf 1679555) (lf 1679555)) (lf 132507192107185) (lf 3408255)) (node (node (lf 129754184654988) (lf 8781713103371979554824) (lf 129754184654988) (lf 129754184654988)) (node (lf 134705007206549) (lf 1062958370958917674) (lf 134705007206549) (lf 134705007206549)) (lf 17114833147) (lf 1026927929504596020))) (node (node (node (lf 10268778629) (lf 1144046257351671838) (lf 10268778629) (lf 10268778629)) (node (lf 8120639513) (lf 1071938084704993294) (lf 8120639513) (lf 8120639513)) (node (lf 9371954918371161194654) (lf 17181671552) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3195139)) (node (node (lf 102815008776339) (lf 1144052859924365436) (lf 102815008776339) (lf 102815008776339)) (node (lf 106115624272048) (lf 891809493175287856) (lf 106115624272048) (lf 106115624272048)) (lf 8255299691) (lf 3359063)) (node (node (lf 6912548903) (lf 6051171642093026263048) (lf 6912548903) (lf 6912548903)) (node (lf 14832738445) (lf 1071965573300994118) (lf 14832738445) (lf 14832738445)) (lf 2007219) (lf 131954482806808)) (node (node (lf 8781505959783715618958) (lf 130851816964206) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16711868629) (lf 8781532981377116962864) (lf 16711868629) (lf 16711868629)) (lf 141304224768221) (lf 1026927930309902400)))) (node (node (node (node (lf 1597573) (lf 131955624009812) (lf 1597573) (lf 1597573)) (node (lf 16174686381) (lf 108861046964266) (lf 16174686381) (lf 16174686381)) (node (lf 1117015867253227672) (lf 13153992772) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 140203773386943)) (node (node (lf 9597722761) (lf 1144046258291195948) (lf 9597722761) (lf 9597722761)) (node (lf 3959857197) (lf 8707655914397899292686) (lf 3959857197) (lf 3959857197)) (lf 8634112179769926238370) (lf 3195173)) (node (node (lf 253977) (lf 135805524869228) (lf 253977) (lf 253977)) (node (lf 8412634141899923931268) (lf 1212496) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 139104396091565) (lf 3195245)) (node (node (lf 101716168319113) (lf 90169080578056) (lf 101716168319113) (lf 101716168319113)) (node (lf 1513262256791076936) (lf 8191147092427720228900) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 16980549861) (lf 1035935127954047016))) (node (node (node (lf 13221568645) (lf 131956697751652) (lf 13221568645) (lf 13221568645)) (node (lf 134702322458773) (lf 120959567757382) (lf 134702322458773) (lf 134702322458773)) (node (lf 9224371956933029675162) (lf 1153030364848586822) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 70926620958785)) (node (node (lf 99516071190661) (lf 9150449853951027707962) (lf 99516071190661) (lf 99516071190661)) (node (lf 11658900736126495391788) (lf 14765113358) (lf 11658900736126495391788) (lf 11658900736126495391788)) (lf 134706081079461) (lf 3359031)) (node (node (lf 1017911383462019235) (lf 1112497972765573188) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 44535120453641) (lf 1153011674896138276) (lf 44535120453641) (lf 44535120453641)) (lf 140203907735787) (lf 3408249)) (node (node (lf 59926403964965) (lf 9445615746041636225032) (lf 59926403964965) (lf 59926403964965)) (node (lf 14832804051) (lf 120958090608682) (lf 14832804051) (lf 14832804051)) (lf 13872528070710259515448) (lf 878307492130979886))) (node (node (node (lf 13355786375) (lf 1144046256949018648) (lf 13355786375) (lf 13355786375)) (node (lf 2023615) (lf 15838838892) (lf 2023615) (lf 2023615)) (node (lf 69825364451415) (lf 14898937936) (lf 69825364451415) (lf 69825364451415)) (lf 141304224555201)) (node (node (lf 14429708439) (lf 1080987068756918336) (lf 14429708439) (lf 14429708439)) (node (lf 12819226783) (lf 129752708055148) (lf 12819226783) (lf 12819226783)) (lf 127008828350631) (lf 3195211)) (node (node (lf 125905692598437) (lf 1802291) (lf 125905692598437) (lf 125905692598437)) (node (lf 1695939) (lf 107762474942532) (lf 1695939) (lf 1695939)) (lf 1153054011731837104) (lf 3309953)) (node (node (lf 61026184060943) (lf 891790800940744718) (lf 61026184060943) (lf 61026184060943)) (node (lf 52232641372183) (lf 1802282) (lf 52232641372183) (lf 52232641372183)) (lf 17114816747) (lf 878307492936286266))) (node (node (node (lf 7379454317793297612932) (lf 1144046258022760488) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 16711622837) (lf 882790198889971726) (lf 16711622837) (lf 16711622837)) (node (lf 1843297) (lf 9445804944504986124382) (lf 1843297) (lf 1843297)) (lf 3514795)) (node (node (lf 981886983952621706) (lf 120955406835720) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1153027620231119024) (lf 11812372528) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 16846266603) (lf 3539287)) (node (node (lf 15503515811) (lf 81372987605000) (lf 15503515811) (lf 15503515811)) (node (lf 6376005711) (lf 1261648) (lf 6376005711) (lf 6376005711)) (lf 2056371) (lf 878304192522305566)) (node (node (lf 1369121227842879528) (lf 107762475434052) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 15101255833) (lf 8781541988576371720240) (lf 15101255833) (lf 15101255833)) (lf 141304224653533) (lf 1116999922857476160)))) (node (node (node (node (lf 1204363) (lf 1008923977362178134) (lf 1204363) (lf 1204363)) (node (lf 16174817457) (lf 129751768203306) (lf 16174817457) (lf 16174817457)) (node (lf 1794139) (lf 122058944790596) (lf 1794139) (lf 1794139)) (lf 9445881518900173848766)) (node (node (lf 96766553849992) (lf 7084387492795500675124) (lf 96766553849992) (lf 96766553849992)) (node (lf 8389091373) (lf 8707745986390446866446) (lf 8389091373) (lf 8389091373)) (lf 64328745918533) (lf 3457321)) (node (node (lf 6509813785) (lf 135802840580164) (lf 6509813785) (lf 6509813785)) (node (lf 56630687899719) (lf 1802388) (lf 56630687899719) (lf 56630687899719)) (lf 9298240007368016167084) (lf 3342701)) (node (node (lf 828759099802173576) (lf 882780298319052808) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 5839167571) (lf 9445615761434799013924) (lf 5839167571) (lf 5839167571)) (lf 16443547829) (lf 1144021519011135528))) (node (node (node (lf 11074183301) (lf 131956831969382) (lf 11074183301) (lf 11074183301)) (node (lf 9002839869819446395028) (lf 1071965572361470022) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 139103322218709) (lf 122059079008326) (lf 139103322218709) (lf 139103322218709)) (lf 141304359002361)) (node (node (lf 954862087250813074) (lf 7822320312737077985344) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 4228341791) (lf 8781650056275731136526) (lf 4228341791) (lf 4228341791)) (lf 1099008066820260004) (lf 3522871)) (node (node (lf 55528894308389) (lf 16577495108) (lf 55528894308389) (lf 55528894308389)) (node (lf 13490512009) (lf 10335420458) (lf 13490512009) (lf 13490512009)) (lf 140203907735727) (lf 3506553)) (node (node (lf 7315267629) (lf 9127460872) (lf 7315267629) (lf 7315267629)) (node (lf 121510330785941) (lf 999906875724562474) (lf 121510330785941) (lf 121510330785941)) (lf 16712114361) (lf 131954482987054))) (node (node (node (lf 13356032135) (lf 7822284265248361283614) (lf 13356032135) (lf 13356032135)) (node (lf 9076653869361316282518) (lf 738671712278970382) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 105785658228184424664121374) (lf 17180917840) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 141303419248833)) (node (node (lf 3825410057) (lf 1117024661869101120) (lf 3825410057) (lf 3825410057)) (node (lf 4362592305) (lf 1071946881200668708) (lf 4362592305) (lf 4362592305)) (lf 1108012517094375590) (lf 3211601)) (node (node (lf 125906229436549) (lf 16577708126) (lf 125906229436549) (lf 125906229436549)) (node (lf 1925315) (lf 1062957274534608964) (lf 1925315) (lf 1925315)) (lf 140753663525040) (lf 878304192119652376)) (node (node (lf 61027123585039) (lf 1071934786035892238) (lf 61027123585039) (lf 61027123585039)) (node (lf 14967038163) (lf 1153043558988234794) (lf 14967038163) (lf 14967038163)) (lf 16846119099) (lf 131954483085370))) (node (node (node (lf 1171595) (lf 7084360466799689891884) (lf 1171595) (lf 1171595)) (node (lf 12416524441) (lf 1062934183985119246) (lf 12416524441) (lf 12416524441)) (lf 8657838161) (lf 3227913)) (node (node (lf 2080563215) (lf 135800693030948) (lf 2080563215) (lf 2080563215)) (node (lf 1614019) (lf 999906879348654148) (lf 1614019) (lf 1614019)) (lf 1941613) (lf 3342687)) (node (node (lf 8486285992611741450374) (lf 1071938084302340104) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7449731143) (lf 129757137289324) (lf 7449731143) (lf 7449731143)) (lf 8389599349) (lf 963877533244899358)) (node (node (lf 106114751783085) (lf 122056126595166) (lf 106114751783085) (lf 106114751783085)) (node (lf 15101239497) (lf 1071977669405294640) (lf 15101239497) (lf 15101239497)) (lf 1153060609606910172) (lf 963880284506996808))))) (node (node (node (node (node (lf 286725) (lf 1117002671837872200) (lf 286725) (lf 286725)) (node (lf 12953460911) (lf 882795696313892900) (lf 12953460911) (lf 12953460911)) (node (lf 16711852185) (lf 130853695766576) (lf 16711852185) (lf 16711852185)) (lf 115457138711704186634747998)) (node (node (lf 9961593097067773902854) (lf 9150422824656682041388) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 137451705688242) (lf 882783596853936142) (lf 137451705688242) (lf 137451705688242)) (lf 140752589668572) (lf 3293455)) (node (node (lf 122606218076303) (lf 135802974732358) (lf 122606218076303) (lf 122606218076303)) (node (lf 55531042054213) (lf 108861583917126) (lf 55531042054213) (lf 55531042054213)) (lf 13429788191944845590572) (lf 3539301)) (node (node (lf 31339370061833) (lf 891797397742075912) (lf 31339370061833) (lf 31339370061833)) (node (lf 14966972615) (lf 1153051257314738284) (lf 14966972615) (lf 14966972615)) (lf 8389566549) (lf 878296496611885096))) (node (node (node (lf 7158066364012550996100) (lf 1144031966183538774) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1482931) (lf 1071953477733564464) (lf 1482931) (lf 1482931)) (node (lf 16846135515) (lf 8781713136357328388164) (lf 16846135515) (lf 16846135515)) (lf 70927023841345)) (node (node (lf 1204243) (lf 8265006135112823734324) (lf 1204243) (lf 1204243)) (node (lf 532525) (lf 8191246159524894654478) (lf 532525) (lf 532525)) (lf 13134568224772871192612) (lf 3309867)) (node (node (lf 6510092313) (lf 135805524983916) (lf 6510092313) (lf 6510092313)) (node (lf 7896134315035445444742) (lf 15838904428) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1957999) (lf 3342703)) (node (node (lf 90068884532267570048622602) (lf 1071931485487185928) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14295916691) (lf 11006509092) (lf 14295916691) (lf 14295916691)) (lf 974935) (lf 900827139401121836))) (node (node (node (lf 4764803079) (lf 139654084452478) (lf 4764803079) (lf 4764803079)) (node (lf 1564857) (lf 122060555780190) (lf 1564857) (lf 1564857)) (node (lf 1135030266232520908) (lf 130855172161606) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 141304358904001)) (node (node (lf 5838675991) (lf 8265096213702441074752) (lf 5838675991) (lf 5838675991)) (node (lf 12953575611) (lf 96767359221808) (lf 12953575611) (lf 12953575611)) (lf 1892455) (lf 3195205)) (node (node (lf 88255274414894044026257412) (lf 13289021510) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 876635) (lf 130852219371562) (lf 876635) (lf 876635)) (lf 9372026984762365821102) (lf 3416479)) (node (node (lf 130303739076749) (lf 9445732839631948070920) (lf 130303739076749) (lf 130303739076749)) (node (lf 14295802005) (lf 108857020432426) (lf 14295802005) (lf 14295802005)) (lf 8389615675) (lf 900827139937992756))) (node (node (node (lf 9740205152083657170950) (lf 9298023791147809767454) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 8120705081) (lf 999880490666934286) (lf 8120705081) (lf 8120705081)) (node (lf 140202699579551) (lf 1153043565162528862) (lf 140202699579551) (lf 140202699579551)) (lf 9482770504547611443392)) (node (node (lf 10268876937) (lf 1144046261780856928) (lf 10268876937) (lf 10268876937)) (node (lf 8657575985) (lf 1212458) (lf 8657575985) (lf 8657575985)) (lf 8255283307) (lf 3391829)) (node (node (lf 8412526040113757855876) (lf 9396355080) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 15906480325) (lf 999907979262935110) (lf 15906480325) (lf 15906480325)) (lf 2056437) (lf 1008913529116033048)) (node (node (lf 1071961176731410598) (lf 122055723941982) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 9076798001593970114710) (lf 7305793455477668479024) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 8658067565) (lf 954870336271843392)))) (node (node (node (node (lf 1106053) (lf 1008922877850550356) (lf 1106053) (lf 1106053)) (node (lf 11879686313) (lf 1071946880663797796) (lf 11879686313) (lf 11879686313)) (node (lf 16711753881) (lf 108864805060676) (lf 16711753881) (lf 16711753881)) (lf 141304358985951)) (node (node (lf 11745353871) (lf 8412616112101741101100) (lf 11745353871) (lf 11745353871)) (node (lf 4362559533) (lf 7231916388498450808846) (lf 4362559533) (lf 4362559533)) (lf 15772475619) (lf 3211553)) (node (node (lf 999903581552459926) (lf 1466508) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 125908377215173) (lf 1153030366191157318) (lf 125908377215173) (lf 125908377215173)) (lf 139104127639725) (lf 3506535)) (node (node (lf 97318121824421) (lf 1071941382837223432) (lf 97318121824421) (lf 97318121824421)) (node (lf 14966972559) (lf 120957285253156) (lf 14966972559) (lf 14966972559)) (lf 16712114405) (lf 900827139132686376))) (node (node (node (lf 9463472261) (lf 1135030264486920288) (lf 9463472261) (lf 9463472261)) (node (lf 1482805) (lf 1062957273595084868) (lf 1482805) (lf 1482805)) (node (lf 14967070875) (lf 13288210502) (lf 14967070875) (lf 14967070875)) (lf 70926889590881)) (node (node (lf 14161240211) (lf 1144046258828066868) (lf 14161240211) (lf 14161240211)) (node (lf 8389042221) (lf 9445624756539425865742) (lf 8389042221) (lf 8389042221)) (lf 130307497681061) (lf 3309873)) (node (node (lf 11208532131) (lf 1112497971423395888) (lf 11208532131) (lf 11208532131)) (node (lf 1646665) (lf 90170288898084) (lf 1646665) (lf 1646665)) (lf 13503584176538449985582) (lf 3506547)) (node (node (lf 3288703019) (lf 107761266884616) (lf 3288703019) (lf 3288703019)) (node (lf 8043744303020015894674) (lf 130852890460196) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 2023639) (lf 1116999921515298860))) (node (node (node (lf 9597689991) (lf 8265006119719660945432) (lf 9597689991) (lf 9597689991)) (node (lf 1564851) (lf 1062971567246245982) (lf 1564851) (lf 1564851)) (node (lf 69825498701911) (lf 9445804931310846591046) (lf 69825498701911) (lf 69825498701911)) (lf 141304224751809)) (node (node (lf 10671546515) (lf 1080981571198697536) (lf 10671546515) (lf 10671546515)) (node (lf 12819325103) (lf 14765211796) (lf 12819325103) (lf 12819325103)) (lf 13208400238163494748198) (lf 3162439)) (node (node (lf 125905692565667) (lf 1153057307581481030) (lf 125905692565667) (lf 125905692565667)) (node (lf 1794253) (lf 999895884635029552) (lf 1794253) (lf 1794253)) (lf 141303419363505) (lf 3441023)) (node (node (lf 1433647) (lf 9445804897225986129928) (lf 1433647) (lf 1433647)) (node (lf 9003002017000365523092) (lf 1071965570347876394) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16980599019) (lf 131954483036212))) (node (node (node (lf 11342651529) (lf 8412490009113151242280) (lf 11342651529) (lf 11342651529)) (node (lf 12953526453) (lf 1153002877997809678) (lf 12953526453) (lf 12953526453)) (node (lf 9371954918371161129118) (lf 129757271130206) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3227907)) (node (node (lf 120409073901723) (lf 1112497968739041288) (lf 120409073901723) (lf 120409073901723)) (node (lf 1153027620231119024) (lf 96766956011568) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 7449960491) (lf 3408215)) (node (node (lf 6912598055) (lf 8190993954647226564616) (lf 6912598055) (lf 6912598055)) (node (lf 15906480269) (lf 1153030366593810502) (lf 15906480269) (lf 15906480269)) (lf 2056439) (lf 1116999920173121560)) (node (node (lf 1450033) (lf 90170289389604) (lf 1450033) (lf 1450033)) (node (lf 14430150809) (lf 990900781484392496) (lf 14430150809) (lf 14430150809)) (lf 139105067180253) (lf 1035935129564659776)))) (node (node (node (node (lf 1204359) (lf 1117009268907638868) (lf 1204359) (lf 1204359)) (node (lf 12953460905) (lf 14765097002) (lf 12953460905) (lf 12953460905)) (node (lf 1117010369560772760) (lf 14765555780) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 9445881521099734106334)) (node (node (lf 11879440525) (lf 1080969475362652206) (lf 11879440525) (lf 11879440525)) (node (lf 483381) (lf 7305793436785970806798) (lf 483381) (lf 483381)) (lf 1876069) (lf 3309861)) (node (node (lf 532511) (lf 135805659086958) (lf 532511) (lf 532511)) (node (lf 8412670170696942895236) (lf 129752305074256) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 139104127590605) (lf 3244397)) (node (node (lf 6789194545579406164104) (lf 8707601867903835865096) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 184723389923400) (lf 7305793448880598712356) (lf 184723389923400) (lf 184723389923400)) (lf 16980549845) (lf 131954482937896))) (node (node (node (lf 10000375941) (lf 1117018065000661092) (lf 10000375941) (lf 10000375941)) (node (lf 828761849185206420) (lf 999907978323411014) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 123709890978005) (lf 14765572166) (lf 123709890978005) (lf 123709890978005)) (lf 14167680482238421270592)) (node (node (lf 117110136316053) (lf 9371810782835944980538) (lf 117110136316053) (lf 117110136316053)) (node (lf 4362592315) (lf 1071977667123593230) (lf 4362592315) (lf 4362592315)) (lf 130307497435301) (lf 3408183)) (node (node (lf 1351717) (lf 13153894451) (lf 1351717) (lf 1351717)) (node (lf 44535120437257) (lf 96767358402602) (lf 44535120437257) (lf 44535120437257)) (lf 140203907735783) (lf 3424633)) (node (node (lf 7315234859) (lf 990900778800037896) (lf 7315234859) (lf 7315234859)) (node (lf 14295916741) (lf 999895880608120874) (lf 14295916741) (lf 14295916741)) (lf 1693419988264583224) (lf 900827139535339566))) (node (node (node (lf 11208351879) (lf 7084360459103108497438) (lf 11208351879) (lf 11208351879)) (node (lf 1368215) (lf 15973056622) (lf 1368215) (lf 1368215)) (node (lf 69825364418591) (lf 1071978764487606352) (lf 69825364418591) (lf 69825364418591)) (lf 141303956250849)) (node (node (lf 7895918115861830975622) (lf 9298167925027583557696) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 17114325167) (lf 90169885933604) (lf 17114325167) (lf 17114325167)) (lf 131407143297191) (lf 3293515)) (node (node (lf 125906229469349) (lf 1802419) (lf 125906229469349) (lf 125906229469349)) (node (lf 1794255) (lf 120959433654340) (lf 1794255) (lf 1794255)) (lf 132507124990128) (lf 878288798956634136)) (node (node (lf 25841409253391) (lf 78074721468430) (lf 25841409253391) (lf 25841409253391)) (node (lf 12618104422856248672278) (lf 130856648556586) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 17114816731) (lf 900827140340645946))) (node (node (node (lf 122891) (lf 8264925065921484406828) (lf 122891) (lf 122891)) (node (lf 12953526441) (lf 891797398144729102) (lf 12953526441) (lf 12953526441)) (node (lf 70925010329681) (lf 130857722298476) (lf 70925010329681) (lf 70925010329681)) (lf 3383707)) (node (node (lf 981886983751221386) (lf 12013600776) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 140750441873584) (lf 891820488291565636) (lf 140750441873584) (lf 140750441873584)) (lf 16040943843) (lf 3162463)) (node (node (lf 11745419399) (lf 882786899952435208) (lf 11745419399) (lf 11745419399)) (node (lf 7449747535) (lf 129752707727440) (lf 7449747535) (lf 7449747535)) (lf 1859795) (lf 878307491057238046)) (node (node (lf 1369129474381430828) (lf 108861987061830) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 16711868617) (lf 11811815472) (lf 16711868617) (lf 16711868617)) (lf 139104664527069) (lf 1135014321366990912)))) (node (node (node (node (lf 1597579) (lf 1026938375871692886) (lf 1597579) (lf 1597579)) (node (lf 434227) (lf 140746884644906) (lf 434227) (lf 434227)) (node (lf 6376087635) (lf 9445732872617296904260) (lf 6376087635) (lf 6376087635)) (lf 9408965512754617893054)) (node (node (lf 9530605704) (lf 8264979113515059462196) (lf 9530605704) (lf 9530605704)) (node (lf 1024059) (lf 8781532962685419290638) (lf 1024059) (lf 1024059)) (lf 59930162274341) (lf 3522857)) (node (node (lf 6510092319) (lf 16577151018) (lf 6510092319) (lf 6510092319)) (node (lf 98531217821735768226848834) (lf 129757137240172) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 8855504637150434525356) (lf 3162479)) (node (node (lf 828759099802157192) (lf 120955406204936) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 6107603027) (lf 990900780679086116) (lf 6107603027) (lf 6107603027)) (lf 16443416757) (lf 878297596391964716))) (node (node (node (lf 13221666949) (lf 1117019164512288870) (lf 13221666949) (lf 13221666949)) (node (lf 1098977826827436180) (lf 122055186694224) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 139103322218701) (lf 8707863110767084290118) (lf 139103322218701) (lf 139103322218701)) (lf 141304359002353)) (node (node (lf 7822230218758660702340) (lf 7896107289032050409536) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 8523341883) (lf 129751902421006) (lf 8523341883) (lf 8523341883)) (lf 1062975421309026468) (lf 3277117)) (node (node (lf 55528894341157) (lf 135802974240838) (lf 55528894341157) (lf 55528894341157)) (node (lf 13490495625) (lf 14765211690) (lf 13490495625) (lf 13490495625)) (lf 140203773485287) (lf 3539321)) (node (node (lf 7315234853) (lf 14765064200) (lf 7315234853) (lf 7315234853)) (node (lf 14832804037) (lf 13153894442) (lf 14832804037) (lf 14832804037)) (lf 1153058410315284664) (lf 1116999921649516590))) (node (node (node (lf 1122313) (lf 8265006123018195828766) (lf 1122313) (lf 1122313)) (node (lf 3825639449) (lf 882786900355088398) (lf 3825639449) (lf 3825639449)) (node (lf 105785658228184424395685918) (lf 1071986461069115472) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 9482770506747171700960)) (node (node (lf 1261038683667218440) (lf 1135039060378615872) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 4362543153) (lf 107762072191018) (lf 4362543153) (lf 4362543153)) (lf 1108016365720617126) (lf 3244369)) (node (node (lf 6641602578041397330052) (lf 16577822828) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1925339) (lf 1071964473789366340) (lf 1925339) (lf 1925339)) (lf 958563) (lf 878307490654584856)) (node (node (lf 131403519221903) (lf 10335977612) (lf 131403519221903) (lf 131403519221903)) (node (lf 14430134471) (lf 15838576682) (lf 14430134471) (lf 14430134471)) (lf 9372081034554964132026) (lf 1116999922454822970))) (node (node (node (lf 1269899) (lf 8264952087519248678956) (lf 1269899) (lf 1269899)) (node (lf 16711622825) (lf 1071941383239876622) (lf 16711622825) (lf 16711622825)) (lf 15101321437) (lf 3326217)) (node (node (lf 4228112399) (lf 96766418903088) (lf 4228112399) (lf 4228112399)) (node (lf 1630403) (lf 13154549828) (lf 1630403) (lf 1630403)) (lf 68726792429613) (lf 3514795)) (node (node (lf 1384489) (lf 738675010411200520) (lf 1384489) (lf 1384489)) (node (lf 5302181903) (lf 14899429470) (lf 5302181903) (lf 5302181903)) (lf 8121131109) (lf 1008913529518686238)) (node (node (lf 11879702701) (lf 1261708) (lf 11879702701) (lf 11879702701)) (node (lf 16711950549) (lf 122057602613296) (lf 16711950549) (lf 16711950549)) (lf 1139548161054703836) (lf 1008916280780783688))))) (node (node (node (node (node (lf 90119) (lf 1135017070347386952) (lf 90119) (lf 90119)) (node (lf 132504104607919) (lf 891802895568650276) (lf 132504104607919) (lf 132504104607919)) (node (lf 16711950537) (lf 140749300564016) (lf 16711950537) (lf 16711950537)) (lf 115457138711704186634747966)) (node (node (lf 9961593105863866925062) (lf 8265006130714777223212) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1126004372998078618) (lf 891790796242894862) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 6913040483) (lf 3326223)) (node (node (lf 122608365592731) (lf 16577691788) (lf 122608365592731) (lf 122608365592731)) (node (lf 11953868501719538221060) (lf 13288767558) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 1639378441399468076) (lf 3359079)) (node (node (lf 10920724719606218145828) (lf 84671522799624) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 16040714439) (lf 792723697592254500) (lf 16040714439) (lf 16040714439)) (lf 8389566517) (lf 878297596123529256))) (node (node (node (lf 2483101701) (lf 1026943873429831776) (lf 2483101701) (lf 2483101701)) (node (lf 1532083) (lf 891820487754694724) (lf 1532083) (lf 1532083)) (node (lf 14832853147) (lf 9445804930211334963268) (lf 14832853147) (lf 14832853147)) (lf 70927023808609)) (node (node (lf 10134659219) (lf 1080969475765305396) (lf 10134659219) (lf 10134659219)) (node (lf 8389140525) (lf 108861181181966) (lf 8389140525) (lf 8389140525)) (lf 13134604253569890156580) (lf 3326251)) (node (node (lf 1297089473536049176) (lf 135802839924778) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 8486430125394151096454) (lf 15973122158) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 69826438291503) (lf 3482023)) (node (node (lf 90068884532266470469812234) (lf 8191147077034557440008) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 14698602707) (lf 999920074561929252) (lf 14698602707) (lf 14698602707)) (lf 2040055) (lf 1026927928967725100))) (node (node (node (lf 1543626759) (lf 1135043458626453624) (lf 1543626759) (lf 1543626759)) (node (lf 1515687) (lf 1802380) (lf 1515687) (lf 1515687)) (node (lf 1135028616763703500) (lf 140750776959046) (lf 1135028616763703500) (lf 1135028616763703500)) (lf 141304358772929)) (node (node (lf 5838725143) (lf 1080980471687053376) (lf 5838725143) (lf 5838725143)) (node (lf 12953575599) (lf 107762475499588) (lf 12953575599) (lf 12953575599)) (lf 61029808365639) (lf 3227973)) (node (node (lf 88255274414894044227608580) (lf 16577511494) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 12175328519692063621130) (lf 140747824169002) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 9372022478413690945710) (lf 3359103)) (node (node (lf 96768634421388) (lf 129751499767816) (lf 96768634421388) (lf 96768634421388)) (node (lf 134705007206597) (lf 120959567183914) (lf 134705007206597) (lf 134705007206597)) (lf 8523833435) (lf 954870335466537012))) (node (node (node (lf 9740205152083657170948) (lf 9371810767442782191646) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 3825541145) (lf 9933275150) (lf 3825541145) (lf 3825541145)) (node (lf 9371954918371161194702) (lf 15839494252) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 9482761497348356702400)) (node (node (lf 12416393353) (lf 1135043461646352504) (lf 12416393353) (lf 12416393353)) (node (lf 141300197744817) (lf 130851816718378) (lf 141300197744817) (lf 141300197744817)) (lf 7315742763) (lf 3473749)) (node (node (lf 1368103) (lf 1062926487001071624) (lf 1368103) (lf 1368103)) (node (lf 13758931085) (lf 13288816710) (lf 13758931085) (lf 13758931085)) (lf 2007267) (lf 1026927927625547800)) (node (node (lf 1071953480082833550) (lf 1212556) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 15101255893) (lf 107763951239216) (lf 15101255893) (lf 15101255893)) (lf 14020102025499227619436) (lf 963877535526600768)))) (node (node (node (node (lf 1204357) (lf 1026937276360065108) (lf 1204357) (lf 1204357)) (node (lf 12953460909) (lf 96766418878506) (lf 12953460909) (lf 12953460909)) (node (lf 1117015867253227720) (lf 8781541999571487998020) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 141304358887647)) (node (node (lf 13892837519) (lf 1080980470344876076) (lf 13892837519) (lf 13892837519)) (node (lf 532539) (lf 990888684574605326) (lf 532539) (lf 532539)) (lf 15504007331) (lf 3277089)) (node (node (lf 999903581552459918) (lf 1146999) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 8412670172896167502018) (lf 14765162576) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 139104396091621) (lf 3539303)) (node (node (lf 101716705222821) (lf 738665108498317320) (lf 101716705222821) (lf 101716705222821)) (node (lf 16040714383) (lf 11006197796) (lf 16040714383) (lf 16040714383)) (lf 16712114389) (lf 954870334661230632))) (node (node (node (lf 10000343173) (lf 1144037463741677664) (lf 10000343173) (lf 10000343173)) (node (lf 11363716797751741530148) (lf 1071964472849842244) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 14698569883) (lf 1062958370958999622) (lf 14698569883) (lf 14698569883)) (lf 70926889590849)) (node (node (lf 7748434236364146507923) (lf 8265006138411358617658) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1024053) (lf 120955809169422) (lf 1024053) (lf 1024053)) (lf 125909316706469) (lf 3326257)) (node (node (lf 15235063971) (lf 16577331248) (lf 15235063971) (lf 15235063971)) (node (lf 44535120453701) (lf 11007115300) (lf 44535120453701) (lf 44535120453701)) (lf 13503584176538181550126) (lf 3252619)) (node (node (lf 59926672416811) (lf 8707745983091911983112) (lf 59926672416811) (lf 59926672416811)) (node (lf 1744981) (lf 882802288551657514) (lf 1744981) (lf 1744981)) (lf 2039929) (lf 1135014320024813612))) (node (node (node (lf 10134560903) (lf 1080969473886257176) (lf 10134560903) (lf 10134560903)) (node (lf 1564839) (lf 1071978766501003358) (lf 1564839) (lf 1564839)) (node (lf 53332690001951) (lf 122060555403344) (lf 53332690001951) (lf 53332690001951)) (lf 141304224686305)) (node (node (lf 14429642899) (lf 9298122889031309770816) (lf 14429642899) (lf 14429642899)) (node (lf 12819325087) (lf 122056126660702) (lf 12819325087) (lf 12819325087)) (lf 13208400242012120989734) (lf 3227975)) (node (node (lf 125906229436579) (lf 1466448) (lf 125906229436579) (lf 125906229436579)) (node (lf 1925325) (lf 11812421680) (lf 1925325) (lf 1925325)) (lf 141303419347121) (lf 3473791)) (node (node (lf 26941189349391) (lf 738668413609869326) (lf 26941189349391) (lf 26941189349391)) (node (lf 1761367) (lf 655402) (lf 1761367) (lf 1761367)) (lf 16980599003) (lf 1116999922052169780))) (node (node (node (lf 13490135177) (lf 7084360464600666636328) (lf 13490135177) (lf 13490135177)) (node (lf 12416622761) (lf 84671925141518) (lf 12416622761) (lf 12416622761)) (node (lf 9371954918370892693662) (lf 130856782774366) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3318163)) (node (node (lf 837756402512576650) (lf 135798813491208) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 140750441922744) (lf 120958091427888) (lf 140750441922744) (lf 140750441922744)) (lf 16040960235) (lf 3473751)) (node (node (lf 11745435815) (lf 78074452492296) (lf 11745435815) (lf 11745435815)) (node (lf 1695823) (lf 14765211728) (lf 1695823) (lf 1695823)) (lf 2056419) (lf 1135014318682636312)) (node (node (lf 26941189365801) (lf 10335911978) (lf 26941189365801) (lf 26941189365801)) (node (lf 15101255881) (lf 8191246178216592326704) (lf 15101255881) (lf 15101255881)) (lf 141304224719085) (lf 131954280759307)))) (node (node (node (node (lf 1335431) (lf 1135023667417153620) (lf 1335431) (lf 1335431)) (node (lf 132504104607913) (lf 122055186694186) (lf 132504104607913) (lf 132504104607913)) (node (lf 1117015867253129368) (lf 1071977670747471940) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 9445881521099734106302)) (node (node (lf 11879440521) (lf 1080987067548958766) (lf 11879440521) (lf 11879440521)) (node (lf 8389091381) (lf 8191237152325639897102) (lf 8389091381) (lf 8389091381)) (lf 59930162520133) (lf 3326245)) (node (node (lf 794655) (lf 1112497969141694478) (lf 794655) (lf 794655)) (node (lf 8412670172895966150788) (lf 130851816718416) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 139104127590573) (lf 3260781)) (node (node (lf 828759099802173604) (lf 8781388844198808289288) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 184724396580942) (lf 8191237164420267802660) (lf 184724396580942) (lf 184724396580942)) (lf 16980549813) (lf 1116999921246863400))) (node (node (node (lf 11074117765) (lf 1135032463510175844) (lf 11074117765) (lf 11074117765)) (node (lf 1098979476296319140) (lf 13288702022) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 139103322218715) (lf 1062970471626932294) (lf 139103322218715) (lf 139103322218715)) (lf 14167680482238152835136)) (node (node (lf 810731505810817156) (lf 9298185936127558189114) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 4362592287) (lf 122055320911886) (lf 4362592287) (lf 4362592287)) (lf 134705543946405) (lf 3473719)) (node (node (lf 29140078370853) (lf 13154803780) (lf 29140078370853) (lf 29140078370853)) (node (lf 13490512069) (lf 107762474844202) (lf 13490512069) (lf 13490512069)) (lf 132507192058031) (lf 3449251)) (node (node (lf 3288703013) (lf 8191246156226359771144) (lf 3288703013) (lf 3288703013)) (node (lf 14295916693) (lf 11811553322) (lf 14295916693) (lf 14295916693)) (lf 1693423836756623416) (lf 954870335063883822))) (node (node (node (lf 13355835527) (lf 7084387480700872769566) (lf 13355835527) (lf 13355835527)) (node (lf 2023591) (lf 17181016192) (lf 2023591) (lf 2023591)) (node (lf 105785658228184424664186958) (lf 15838576720) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 141303956250817)) (node (node (lf 1253401) (lf 9371954901322555981888) (lf 1253401) (lf 1253401)) (node (lf 17114325151) (lf 999889287162609700) (lf 17114325151) (lf 17114325151)) (lf 1108016365720846534) (lf 3342667)) (node (node (lf 125905424130181) (lf 1802359) (lf 125905424130181) (lf 125905424130181)) (node (lf 1925327) (lf 999906879751307332) (lf 1925327) (lf 1925327)) (lf 1153054011731837104) (lf 878294296514854936)) (node (node (lf 61026049810447) (lf 120955809660942) (lf 61026049810447) (lf 61026049810447)) (node (lf 12618104419007622332438) (lf 14898937898) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 17114816699) (lf 1008913531397734458))) (node (node (node (lf 352267) (lf 1080959579623637036) (lf 352267) (lf 352267)) (node (lf 12953526425) (lf 84671925452814) (lf 12953526425) (lf 12953526425)) (node (lf 6510338129) (lf 140753327095916) (lf 6510338129) (lf 6510338129)) (lf 3178761)) (node (node (lf 8043618172539877081226) (lf 16577003528) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 565315) (lf 107762072289348) (lf 565315) (lf 565315)) (lf 16846282987) (lf 3277151)) (node (node (lf 15503581351) (lf 891794099207192584) (lf 15503581351) (lf 15503581351)) (node (lf 5436465167) (lf 130852219371600) (lf 5436465167) (lf 5436465167)) (lf 9224480056518695862450) (lf 900827138461597726)) (node (node (lf 1369129474381430824) (lf 10335912016) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 14430052505) (lf 999920075367235632) (lf 14430052505) (lf 14430052505)) (lf 1153060609606975724) (lf 1144021520621748288)))) (node (node (node (node (lf 1335443) (lf 131955758227542) (lf 1335443) (lf 1335443)) (node (lf 483379) (lf 891809492638416944) (lf 483379) (lf 483379)) (node (lf 8255168603) (lf 129755526299716) (lf 8255168603) (lf 8255168603)) (lf 2105473)) (node (node (lf 11812323468) (lf 9150422829054728552500) (lf 11812323468) (lf 11812323468)) (node (lf 4362510381) (lf 9445615749340171108366) (lf 4362510381) (lf 4362510381)) (lf 64328208785445) (lf 3162411)) (node (node (lf 532505) (lf 96767358427184) (lf 532505) (lf 532505)) (node (lf 98530627489893313900199942) (lf 14899380318) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 9298240007368015970476) (lf 3211631)) (node (node (lf 32438747504683) (lf 999873890375516168) (lf 32438747504683) (lf 32438747504683)) (node (lf 6107619411) (lf 108862657576996) (lf 6107619411) (lf 6107619411)) (lf 991351) (lf 878300894926897196))) (node (node (node (lf 13221798021) (lf 1135033563021803622) (lf 13221798021) (lf 13221798021)) (node (lf 516135) (lf 1146960) (lf 516135) (lf 516135)) (node (lf 9298167940976811344076) (lf 8781650087062056714310) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 141304359002305)) (node (node (lf 954862087049461892) (lf 8265042170506912530496) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4228243487) (lf 130851414065166) (lf 4228243487) (lf 4228243487)) (lf 1099004218327990436) (lf 3350935)) (node (node (lf 88253503491431971867082756) (lf 120959567183923) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 110514207752328) (lf 122056126218282) (lf 110514207752328) (lf 110514207752328)) (lf 140203773485231) (lf 3187075)) (node (node (lf 97318390243469) (lf 1071977666720940040) (lf 97318390243469) (lf 97318390243469)) (node (lf 16443482325) (lf 1062957271447273514) (lf 16443482325) (lf 16443482325)) (lf 2056315) (lf 1135014320159031342))) (node (node (node (lf 40134926082057) (lf 8412580075608140677150) (lf 40134926082057) (lf 40134926082057)) (node (lf 8120639541) (lf 891794099609845774) (lf 8120639541) (lf 8120639541)) (node (lf 140202833862871) (lf 1153052355081388112) (lf 140202833862871) (lf 140202833862871)) (lf 9482770506747171700928)) (node (node (lf 84122774184073) (lf 1144046259633373248) (lf 84122774184073) (lf 84122774184073)) (node (lf 532529) (lf 9932767274) (lf 532529) (lf 532529)) (lf 9076870067985174806694) (lf 3260753)) (node (node (lf 8412526040113757855906) (lf 792710509358350344) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1794187) (lf 1153029267082182724) (lf 1794187) (lf 1794187)) (lf 811091) (lf 900827138058944536)) (node (node (lf 131403384938639) (lf 107762072780868) (lf 131403384938639) (lf 131403384938639)) (node (lf 14967038151) (lf 15972810794) (lf 14967038151) (lf 14967038151)) (lf 2072701) (lf 1135014320964337722))) (node (node (node (lf 13758734477) (lf 9150395803058917769260) (lf 13758734477) (lf 13758734477)) (node (lf 9150449853405299277976) (lf 8191093037137563779086) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 141302345490653) (lf 3162383)) (node (node (lf 6375596047) (lf 96766419460144) (lf 6375596047) (lf 6375596047)) (node (lf 1728707) (lf 1062957274131955780) (lf 1728707) (lf 1728707)) (lf 1639378441399517284) (lf 3375461)) (node (node (lf 26940786663433) (lf 84671522488328) (lf 26940786663433) (lf 26940786663433)) (node (lf 7449862223) (lf 1071978767440527454) (lf 7449862223) (lf 7449862223)) (lf 8121131093) (lf 1026927928028200990)) (node (node (lf 106114751783081) (lf 129752707989612) (lf 106114751783081) (lf 106114751783081)) (node (lf 15101239449) (lf 8707863098672456384560) (lf 15101239449) (lf 15101239449)) (lf 1153060609204256988) (lf 1026930679290298440))))))
set_option maxRecDepth 524288 in
private def p23065 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd0c30982df13ea28e44f08a330a0602a421387130e2e03d43a0872105021aac35e82b303f208b4087802f007625840c08a06936b06ec617498580f6261408289f4930b27d42168cb313c11a362818c2e8c2706ec51c418586860ddc31c81850c262aa43468502929700a4183468d8e2e1c8435e87130e821a341bb8373154a03e416f8aa30842274c03c8a7514be02a401a88cf01ea2ab4140847b0566049c11680d7016d23561de8440919f10841b5847f1a11184e30988c986e630ea309c18501f218e41a181051192184c16f8b6916da140c23d87130e821a3435586db024e07e402f83988d1f1c8434748c9830a04144fa80931309219635581f48d3f1a7c39f86a88c2706140828b63030a35241b5842108fe041422083c1159106161bb8aa706e630ec61a82df06ea18e40c2886500f60dbc1a1836b084223246268c4b0a061c4c3a086ab03ea0734048801500320d8427b8d3b1296184c14280f716d923261b788510c1e3112432c07b03da0dbc16f88650e821aac0fa81cd110f024402680a290cb0d0c389850314711d46210860f0ea12146210875188fe11b231cc1bb035a2f2a0c2c343110e140c0c282e106ee0dcc55287130e821d441b7847b0c6a180455184211a7506166a18343110e140c38987410c3e07b40c282f100f21aac0f6836f05c207d40e680910126005400c89b508f60dcc4db861f06de11f46a2418583da187c1788343110e140c38987410db6350c03c87510d560dcc1b782e103f207d40c281cd012200540068019181617ec432847b073218e446a805f10a20ffc1f988c919de233a605c6db0c3e0dcc1b7836b08f60e6419683351a8a11f468c8c0a9a8b0dac03c8cb91a8a2d926a1c3771a86274a6a6c07d1a95350e1a188870a061c4c3a086ab06de350a6a5c0a91971350e03d8d47009a350c0484d4980ba351e0f680a29a87073461bc2e503e9221e1bb8aa905c20dbc51c8d4300f60dcc61e861f03da0bc423d87e9110e30dc03f8d45884234fa6a1c373187a11f461b4d41815210b40784d3f88da234c299c5330aad34f61cc81f90d5a1b8269dc47d08d934e62d685a908e134de2d685a908cd34d60298339064d34ce0f185469a6308ac11480249a5f177c28146ad8df21ab200dc01b001e0db40404d2d807a0d8c1e483109a5705ac63d47198df21c62237c367010111ae237835508d514e61ab835d08d114ce29c853306c133262d482d1199118662d48618850717442fb4237844e08e411b82830076052c05480248cff19fc39f86768daf1b5c1a34d298d8a1b6a33dc72f0cf5349e1d7843e9a4b1a04691c7410e25348603e807b0592034c0844d1f882e1044320858f0b793476165864505e51d26124824502111d1e3a487469a37094417946c58e821b1268cc3bd0621345e367872f0d0516de2cf85b699df031c6774d1597ea2fc41978be682e305c426d4d13842a0bc2688c25101d1343e063839b07ad1a2e2d3868a9a1b0f7c234427b84f601b40744d0b876615da684c3c10881341e2d3827d0d15341616a85429a0709d4165821705d9340610b82f099ff093c0cb45bd8b4e09f42de4cfd8b4e16f2677c59f0afe321c2da86eb99de1baa67dc2250b2e09c411b4c8f830e0904647869899f309dc1774cf782d21aca67ac5a90b961852679c3b10e661b963a286e499d333a406e4cf184360bc2665c5ab199533be3a4873099cf167c67746b384d2167c673469b8e4e1a6a33ac2410d6619d4677c7310b691cde13682ec8e6b1cdc39a4ced84360bca675c5930bf133a6339873a847b089411e4cd580fa089c66a4ce7831616d4672c69b0e4e1ce2671c22504da08e2670c2d70211043e1e080be8217042c128810e99bf084c2ad4cdd85960bba66dc403016d336603e8acc99af08942cb823899ab0b1414146ef8dde1c2e393870a99a710fc60a4cd18b4e163466582470b79333e2d3859104e616f2666c43f16351a2665d86889997122c26d46b18e8a1ac2664c5d70c31331e0398cc68e0f1d243834cc780be25e2345c58b0b7915ce2b9825a8477166c11d46738ce61a2a0abc22702ad331611385a90bae15da661c225046d08ee112823a998303940394cbf8272061a65ec7070e921a6265dc7490dd507a62e5861683cf079c12781e89973109c07845ff844e0a142b6825a846b089411a45fb8bfe15942fd4cb7844e1744144486f84ca097c4374cb58ade12ea2b3c2270505130e2ca85fc897b16ac0b9848f09b10bd625e856709850bc617a824505e1239e46d88e70c4a23a2659c0a901e132c62cc84b885d30ba4173825a995f0f7c1924cad8e2a32ae39786c69907093c17643d98b4a0f6226ec03919050c9e17e8326833b05c426e41998332091c0ce4ca982ee122c26c41a380ee068a653c73f0d3d329613682ee8d4b0bdc24e802b061119be33786a4994713bc1b04ca180560bdc1848145193f1b2434ac6f90d291a863a086a0993b074c0434c8999121a8264dc42d06c132660228062992f13b40e881a2810f01d40434c9584ee0bca649c7450e511b3639f86cc9923139c2804c8f8e921aca646c04b010d322e39f867e99131d043404c8787360f52642c5ab02e2096a0abc2d10bae0a1a0a4c14902ae0092641c367062532060bb84de98ff0f94065841898fb121c2514c7b890e132a2d8c59f0b61) (ReplayFast.packedGroup 6 0x32be19e83109953014c0124c2b98560c2236bc1a30d4e1b5a64bc10f0e11324e0eb81a2991b04b40124c87807a0c5a640c4af096e15da63fc7230a5531ee05480f098bf0d8c01e83c9062d2ab60218084919f0e1c19247538712015c0484751815202e23a2c5d705a20a123a1c1d318a91d0627181d30a591cfe2b688ce8e5f16b463f472d86e22ab2308c38f0c211cae2d28d0e8e4f168c695471d870a32ba0d0c0770341069e03b81a68dfb168c63d44cd8b461332267c5a3099d132e2d184ca860f0bdc18341a580ee0692360c077192d0c2e17b830a86130bdc18443d58b4a0f5235ec5a5190d16ce2cf85b28b6b167c2da43d78b4a0f5a304c5a10c11182e2d0860a8c0b168430246078b42181a18ec2f906390c8617c8320811301d4044422f843a08ba045c0750115021603a8084863f0be418f4613844e184a1bcc37906e21af235fc38b0ea11a76360869c8ce31afc33846a78d7e1a9a34bc6bf0d2d1a1e35f8686868f1d041a3400b8e82002a349c7410d251bc637e86f08dd31bf437447038e4e1c0a087c745021d1c063a287428df31d1438046f58df21d4a336c72f0cd91b3e39786ce8d6f1cfc35b46698e7e19a236ac73f0e391b4e39f86f48ac31cb42b046d18e5615821a3c6d3068d1ae636a83468d6f1b441a342418d72090235ac6b7048119ae35a8240801719ac00546718ce2002a336c66d001519a6334800a98bb01f403d810a98ab0df403a8c8c989b00cc189446f80f211ba0b8c5ab02e107a62d481e8988319146814c3d80fa32e2437c26910dd30ce2d58ca8833b16ac0ce40f380fa03ca077c07d01dd03d603e80f481ef01f407b432b85fa0caa191c2fd0645024603d80908c2b16a430a4289844e0a2230ec5a90c39185e2d4861681e301f407843ad85fe0eb2040c07901010c4617d83108c3716a430d40af845602ba11cc2250471136e2d584da986316ac64044df8b56137a26bc5ab09ad13662d584d886530bf4194432585fa0c92249c30109250c3e17d830e862f0bec18b431585f60c52189c2fb062504ce114813287cb16b41f24c2985f630a2617c2fb1a591c863248d0689bb0bec26e46f78e421bda615c6c50cf130a601f8363078e12dc18b4c0b870e0d8238bc4250e2d23561b188d497970e146864bc586920d5422047238df21c8a5b4c36316c70bec1de831696c3180c2964b0580660d8c17d83bd067a0c42028c03b02c1013e027805104b52ac665e8186955f32b4280467d8d7e19f2556c33307292aa62c985f682cb0bec1b183bd007e0c420afc2410ac2324c35a401182ca00440af4aa584da09dc05b474d8202096a38bc4230aed0de638b837906f6315235dc2410d821aea39ac74d0e6a16c253bc2ff06c1297e17d803f0625290e03e8d40930f1fa43fb86270fe5252e2ea86188c2318440f085448e530b243948110850f089c1678286919f15bc27b84db0a8d219611382868e53092417547158aee278418083608e270b7c0fa46af8d7e1aba363c3a10aed0d0623e8d08821f1ca42b04067821e0de41b88c5314be019c087837d06e20d04557468d806a14ce05480be86830d041b8810516dd0d0603c837116de35045874067821e0de41b8834100f20dac299806716e22c4421380a9006a0f0407a8447017e14fe2cb828280cf11f403345338906019a1a0c1ed013e0dc45b08b0500f627dc6a589e280cf043c1be837906e2233c346807906d6019c5588421088a110453b8a610b2a02a42fb85d101e9019e346836b00f20de41b88067155a2dc458884270152110407a85950505019e34681ed05e2019c16f837106f63174210836b06de290c03c846d0a6614ec29f87f106c1019e210868d06d607b4178837106de0d0c1a081bb05be252c28187130e2a1d0439786ab0d8e019c0828acb08820ebc1e4809316a621944c3406783da019c299c46d00f2024400c8d3f0a662d8a4a5c36b0bbe1112432c33112951a361be837116c227541b8842114820dc458281bb05be07b41bd837106de0d0c443846d039a1a342f285030e261d04432468d85e21a3462f4a43820a2dd2467c10f06fa0de41b88a43154a2ac44678a60954b2a941bd837106de2aa45b48751020a233c5654b6985be0dbc5b4810516ed2da6428863d0c7e234c5b1c11710c1290e087837d06e22d8452189d496c30de41b88a3c9487043c521837106de1d44582c10513ed290e1bd837114852ab6222842716e12aa61b58aa094bf297c0874aa586f20dc46294aa18842111252fc371147d28e638987410db5019e0e681f480cb019c0008064930b0f1c1dc89e0919305bc0f24285844e0a12087c10f119226146178c290bca30cc2ef836b14722d824c2cc3511920dcc0878985187a0dcc2f28c4106d6177c5b28a39884e28c62418444940f1b8c348c6bf0d2127d61b089e189ee13d42bb4985884223241b5810f0bbe11f4222488780f6221a464c985119126de13682ea930b28c41bb898513a526d6118825a9193232461647178d7a30c41bf8c2a8d7b0dd41b98c3e8d1b14ec0e588888c73035c05c46138ba20a120c2c3010aed043e31c810f030a184c55081cf1789184e16f834303ea1aac3a087130d190ace13b82ea821f184c03d8185136a0b7c1a18c2f16c22c146148503006a02a4213871701ea1c8414086bd056608b4087461380f6)) (q (ReplayFast.packedGroup 6 0x11ec19a8c7b1b9a03e4526812706e61a3c36f839293d3109c56948a386d627a2035c5970bea1654035867f81762c92299c2fd181510f60218377155a19fc72a406b887a17d42ca85930a6601ac60f4437945a1a345ad406b8812162c2f885930bea165c730843d086e165403583f305c6228c50348c380ae230a503cb75162a1a3452048c387120c9245ec4551177031c37648a38af2228c19a89c69147228c6888cf9059231ec5c048a3917a230c45188bb0736097c6798e168a671024187406b80d6281c2998b150d1a2dd2503c06b08e60b8c503853393d214cc4ff4a0780d601b406b80990126020473980bf15a629a461e837701f20e5c50381269ce7007c0b181c89ce30cdc1874e6f866a0e4a736c3750729344613b8d1105dd39ae1b183169cd31b3c1ca4e67841e0bc2732c37d1c55398e1bb83929cc317d42f88c769cbf118c72ec2d70c352a065408a99093a2af244dc36b010121ee640803f062d0a9615282ab0532226a43cc879051e0a5443d487990f20a844404e5b83762f9272cc9511caf0cbc4a34c2b805230ac72ac33500520182729c377010d394647a8335126d343e112822b1a1d393e36c83949c9b12745154e4b8a923832724c4d10655391e504849d14a539166458e4386ee0222045c04b06fa022a720cd29072938fe4bc8afd066a2c4a6dec5811b7938f61b883949c770d741aa8e398b5616a42a04e378086018a71ac03b016d37960fa80670d5a379204dc2fd1b7e1c7402b809a9c67138c1ba86b69c6303e41e7845c88d303e42344e2d9c5a2ea26e5c0771b9538be1f583249c5b0dac504444980960c82221c443069a1122715c04b063d38a627381a69c4f011418f4e259a520c1a6b8c015084e03d461e8d7108891b4634d86d09c4705ac0c44e21999e0572291c57d0b61146e28d834f0a45387e29b817709b1173e21680f28b9b17342e783609b1700f419b8d8a9c3b02340884e1b8582181a70cc32f0725385e2c085b49c2b0b144324e138b82181a0f4c63d05aa14ec0f44e1186861b741ca4e0f86ee0e546f480869c1b13bc28f4e0b8b961862704c42107160d82703c6cf0e5938162418de69c07177c21f4e018882112420d85df0d6e1c442814dff86ae14e629c846705ae185a6fec12b02da068a6d8cdb118f537ee6b980f09bf3109c2204df786ba11026fac47f1a0d37ce01a80809be30ecc1df8d669bdf19f41c94ded8502342621380f49a0f0e2c68446779a0e19da6b2c5230a3a17346b24deb9a0e1b626f4c6870dc51c6e0df80808d2f1a5c38d467d8cfa1b8a6f3c5f3087d050e09481428d9f1b3c36e4de58dc20e526f1cc8b0d5132760e78c8b194e32746f0c0091b89372617e8dc89bbf00540394ddd885a04426edc1590175376636283069b9b04145214c7f86aa023c63d46cb8b36373235ccc7f0d711a5618486c90d961a5433e81430012018a6ebc2850bb20d826eac5d110c935761bd8d5c9ba7122c2bb4dd1885610a46d6430b805612741854dcf80960df4042463980520c1c03083af0c710d0621083409b9b05646614dcb89ce0d1a6d3c3c51b4d37261c389f49b8f074c0444dc589ce06bc0d14dc389ce068a6e0c0f51ae203c26dfc05305fa0cec38e4c9d870632726dec25f0b6536ee0eb8c549b7309540f24db588420f7c6da83611b6f12341954db587be13641954db3888a11042ca85cd0aed14f621083df08fa0cac29e846685a3175c16886169b630b3c07a4daf886210bc6d64d2b89ee13d46954dad895612c42bb4dab9926322462a4da9877a369e19b83109b4b05cc24781329b4712746ce4da188fa10fa6cfc3bf088d3676271850081c3039c070825a8977164c25d4d9b84e208e21e9c3050fd5057e1e9815e83bf077c0f0825a9b33108423e84409b2f02a407a4d9586c203d42ec8284829f053c0124d93890610fa443c1e1110d364627681a28e9b040c3a64d75815235d463d4d8f8762158637485609aeb03d40818d748dcf0e6c24383b109461c0c37346ed87360f541d886e50dd9363601e8d8b86ca0f141884c9b93c2326a6c4cc89011135ae17e8d6a998300bc6604d87806201cc0c8809e9b0b016c12d4381870203fc0424d83815236060178d7f8782039405c4d7d87b60eb26bdcb05013935e61b485f50796111a6bbc4ef193701f464d4d758c26111a6b9c44701ea35c616786129ab335642bb4d6f80860182681c4951a0535b61b681c5006e02026b5c4ef181535a605b859d0171359e2798d6589e215da6b1c0b7017216746614d6182ba05842598238992713b40948c928183030409f4d5f8e2e15dc27983609abb13b41a34d5b85f60d941b04a5f86ca297a6acc0ab0759355e00f816094bf12d452f405180a208e2060c22d0177030400780ba861b0d9425584b1061a1c5c223850b06c1355621785769aa70da428c8a778bea17b438b8a770aed354616686129a7713bc0e08d3a96d300fc25a8b689a9f10ac2bb4d4b8be614626a4c03f096a0c5a30ec2d10bae18726a2c48b09b1350e25187030da135060e78c549a7f0f1418b4d3b8a961472696c4f309e234ae1da83c30aed346609c8308995f00cc1e28cae9a1f00d405f4d0d866e1372684c60f08cd0a1e2ed82869a0f322c0424d038bbe14125b1c03906d62d8a677c1290345326e1c58c9a99730c44659c5990975) (q (ReplayFast.packedGroup 6 0x386c43a488f91220f9c4474ec586e611dc45f4e3f89ce292c45ec8bd140d22b61b58ec480ff06a41968057064e131403f8ef9012622b419a89c9138e26844d488a906ea07442718e3e915b22b46298bcf17ea316427682df03a20dfc0fa852b1dfb1b543544ef9865a28fc52a8a191446026c1ba81d109da292c71fc52b1d9e281a6cfc093147d01fe1968057064e1344192830300f6072c0e4809300fe367c19a8ef9097232c40ac85931dfa0fcc05d8e3e9dfb110c6284ef987ba134417e8ef90ab614c42998efd18a23bee77b85f10e2d3be677c83af060a3bec77e8bf505be0bc446c4efb98a211042138b729df33bec1f38ef91dfb120c6284ef997ea0b7c77c4efb98a22fd416f8ef70b9a15dc2ca85f11df30bc44634ef7888a110c1df87169b3f26844e381a900ae0cb4192807b065a0bdc1ee84e700ee26ec4548373140e1b6c69183470a0626f420d85df1b3e3722702c4271c093bd62138d9682b701ec02680311a61053e0ad814e9aaf003c6ab4ef3869a0d7428f4ef18b5616b402b832a9ddf0cbc61a4eed88c611942094eeb8b560caa6c8c1291b21357e1b48d5e915322a44e04ee980ae0c9471887529dcf0da428c835d087d3b2e1a48eca9dcb0dec7134ec39d863a82456c32d13760cc44568c2c9dc708ac11380f49dc30dd45934c6588ee11ec6324edf865e0e5271ec32f1c793b7602e80a29a4f11cc6934d5588623552503c477140d34a61838d2907313b6e1a6835d0a41381603d8e051a991a9e35386e29db3004c011815c9daf0d241ab85209dab166c6614ed38aca15bc25f4ed18b5a034c12d4ecf8daa1b625b0c37f16c135c62c984be89670dfc259487986d635c2152c2a510f130ae19a8c2a9abb01dc6ae453d870a14f2743c57d0b6938761698e1c88930ae4743437d86fa11222e4c2bd0b9108be2c0822e9c930e1c7244e1784be385a6bec4291af90d061b583409b4f00f46d34aaf955e0c226f9c36b1be5220601c888090bb0d9c42e4ecd8b1a16f2765c3570a3d3b2610f8221034f13b40d34ec79d860e52028c32d1cd9004602880109d8b109c2994ec39a520c226c4c1d701fe3622760c5df088d3afe2cd84b89b0f03946c34d059a0a1502745c0311d153af619d8cc08ce30ddc17b807504460884021833500520e5433886e288df00e42374ebb8672313275cc0451ca93ade1b883331165368e0dc8da29d6b10846d04eb3884e111a6bfc0e51afd3ac61c283609bc31b6464586db0d42073c6f0887e9d5f02c40124ea186e63a824dacc8d13693ab602183809d570d840c2c2ff030935ce1b580a9084e35cc63d4639815218e2754c1c50a4127d645e872c886b0bec1dc843513e93a9e02b871c9d4b118c30c4d3f807a34fa6a4c3651a913a8e0198339062136a61b18da8850f0dac6fc40ed81da0a1a750c47707253a7e01c83bd11013a7600d8c3c9d370db40404e99815203ba646c2fd00b6323274bc44f113902d62ce80b51b353a562be8e9384d216ca748c3c104713a3e20280b69d1b165c6614e8b83220582744c2d50c353a1e3128e858b8218226c4c3831b12324a741c5ed095917262e486089d030b241774e7f84e608e273ec2730b22330a73dca390a05377e3a386989aff00bc6ef8d7e9cf302246f181f49cef07cc13081f49ceb06dc3894e7382521b02730c057004938ae0db88c49c2b15dc4f083011c11382e1ad85469c0b040c0548d949bdf19f41cc4b15808a0ccc58a872c846b09c411a4a4180ae1b845208723068a14a2431c3df10c519de22383fb0889011e02380fb0109018633b8060802f005c25e83269b0b14ac353872499e7014c1934c0b8916135a5bac37700860e5458ac67d00c52b4e33781a690ff073c04344b389da21fa256c4b3095a15da520c3890dc21b6439186d308b6115c07c83cf01220cac0e684c50a5d281e1b9839693d300cc18a422f84be08ba15dc21f05761aea4b3c16b099b121c26640fd81fa2ab246bc38f00ae134419348d186ea0e5a234c37d08d1232e27184eb1a85231616f81f8917f06bc2738397117b28e428048b980520cd418344698d9a322c0258e2b010a0f3c23448b59bfa1bf2459c045064122be05683ac8e3b0bf419b871c915b015c454c2fd0e392296210889f86d2381244ec0c70d7922162e08604910701646c2488186ce0c4243fc6030a5121f639e85b490cf315c1978c4290c710841c2846690bb00e418b48579bde018242ac72f081d1a3e022833100c119fe0c3843799ca16d2035c06b1cc2165c2fa85950b2617c433f868f0882108421389e918be10dc2cb85950b26159442a885705c622947338e1510fa0a6444e48578aca15e415082950556215c46288d1115e0c141438cc9117e217446b83f7117a232a42bce671c2a220a42ac5970b16159442a885710c6048c45448639cce385443f8299113d215e15082950556215c7338e151109215e4598287022e218a42ac5970aca18cc3138855052a0aac44082f110ae22d4143811710cd215e7058cc905ae045c42b4881915a22e466488b10426220245cc8df0426222a456ccf91c2a086c16588b890ab21541788cf904360b2c45648559156382c16b811710a90ec61cd83b091470b2467c468f8b2a17d42cb8363114610dc2ca85f50b2e398433f88a306d60d3406b80e5013a0b8c4b38a4113fe) (ReplayFast.packedGroup 6 0x125c45c8589075e1b7433d86e10e461ab41b582f7127e0d044ce844306ea0dcc24185e518e524fe691898d0bbe139c03b86c511720ebc17b8ee1068e106c21f80d90906179459548ed91e6000c4c988ed0e5a3a841cc847308f630d46308c6b07be341c2168b7891db264c5e986db0d8a22e41d786e10d5a264c292893f006e0bf403d80571a622c6c0f081cd16f21d4c05488ed0d1924fe36d8d23131a139c03b80290d8a0c2424b88b90b120bdc03383470b860e740bf893f1282363a4d2c3731339264e1b5803700f6264c75083950732019c23d82fd00ae34c429e8c7116fa22b427a86b88a7b0bf429e499385ee1b6c36288b9075e264c4d28ae5111e2d024d2c6db1a4626342ef85e5133a110c1b9848318e12676691807709ce26341a385df083619aa0bfc37102fd264e36d86c511720ebc691836b084211f41a0843f0bbe2b944c6c4e7035e140a4b9c2df0b8923ce4798c66921f0f6c68348f3800623cc7508c6d06822c92479c6db0d8a22e41d78b251ae62e02478c39f192d000e00189c701c2264a2b0c34113850d0e1cd80e78ac20ec2001c9c70686000c73689c88007243c09a86db0dc21b643668003133a26fc47988f101cd000e001890f86ea2722001c6db1a460bdc48789a5000606ec4c68503068e177c20d8973078219aa4d2c6db0d8a0c1c1d789b512e5263627189a492cf10842ef8da0921f1b6c36286a1035e243c1d78307000a1b04714897b05023bd44c6490f89ce1b6c03b82f7068e106c27386db1a4606bc28185df06d610fc37086ad05be17942e2848313990d0e1a18ea1072a26f41b5806700ae0bf403d853d13810d0e4e38967134226f41a186db1a4606bc28183730d8a1a8448783af060e00145e7490f8bbe243c21089c092cf259c0028c7d133a259c0028c7d12e60f044da4c7d8db61a840d78bcf9c5206bc36d8d2309ce0a7428149678db61b1418383af12ce25cc4ce89b59ae625fa4b3c6db00ee0bdc27383470d8a0c1c69181af0a06177c20d83af121f26f4335c36b088d17160e881ad03e914f629e8e08834b3a54095c70b0e71036627186c511721a8469182f700ee06bc0e88ec91b8a06940ad83470a0639dc0fa8dfd0012171415a85a3073a395408780d90cd5039e09580e6916b013405148b38e0e339a0bfc0290e5a2c5436d86d902fe1b143668307061222cc71385890dfa0ec4374c6e90e1908c663e86fd0e0e1bfa026c09312220132095c6c50d4a0bdc0e8812a809b024c02640e381c608c2026c04d147d21b61288db88e2733940c4404d8126013206fc02f01be029c05c4453835a2312026c04d14a504ae39186ad0d42348c03b84e71b8a04ac1a38009179e114c296412b89ce06bc6488dc503e639dc004812b03120c8434c8707116908c61188e3483c306ec38940e78d5a0dd45e7847701cd0136511804d03c201fc5048a370a631a941b88cab0dba3b7a066c0cd10d907860268a3706e23b7c36c86cd0dc21b6c03f85311216243c09a805d14321c8c36286a11a460bdc03b84e719220d1c28181e103a22f3c360852d0012114e229831e8a6306bc50c41e18b8606bc24b849b03c20c1c000831f064210761cf8c97116907862e1839d1b1d0136049804c8327139c0d98cee81c31a94015849d037232ac7088aae8137138c557404d809a026c504404d8126288c20e8389009a01fc19d8dbf064e293426283731d421b8439189ff01c2296450d815b89da14c2070c389009a0cec19384d5064a0f8c17e815b006203840398193190a1d340f0495188ca19820f0c1e10ea524f603d8d4d015202fc476c101020626d220ec41d0dc2259a20ec8ed14320cec1c4804d064e13146df805d083923be16a82c70cc11076487890b1496107452a48ed94320e24026833b064e135435682fd02b600c40d789fd01c201cc0be88c480ff01fc4a88cbd11da23bc198893c91db0cd419788ec997b0e24778495180fe25442d685ab065a01341948e56992306bc6484bcf89c61c8c3568719035e0744281852d0a5607cc0fa8e770892377c71149bb865e28da4b3cdbf140e292a03fc07f129e0c0c1978e51128a013403d82fd1a6200b448648a988e20fcc236489183a214b235cc6b9090617ac2f88d0b050d223e1e08d72910f38cc36c472588fa0dac21084408e3f180429640e7835e074420e88bf03e639dc4b38cbd1c45038607380e10e9a221a368c42701e51ae61b586af89063bda20ec1d1035e01dc27182f706fe1ae4295841d083e1c7c3928d230d421abc6d185010d8239dc0f9849b092e04ac368818890eb36cc1b0453183a214aa03fc07f071214c203fc07f0a6121b616780eb021914c62988a3f01261d2e6168331137514c619a832f1372024c51b407f80fe14c451f8093026a066418182f5179e315c5fa89bb036612740c081c910d914c602b832d066a026c4e389a1135222a424e8ec4813704d40498a1914a6391c6df81b31c7d01fe03f832d00ae0c9c192807b0136028c2988ba5006e226c6284531865a0cd44e389a1115226a40d7837308ee22fc182888f0aaa14c44de88ad1311026e03f832d00ae0c9c262832505ee024c6cf8a191446294c487890b013601dc0d784e71496281c77c837308ee1b6429284d10d6e22fc369841d083e0c1424d8497148e043c3a5888f1c3e156c774861f0906)))) (q (q (ReplayFast.packedGroup 6 0x38238ec71d001a36a26e9c10508d910a6214842b06ba0e2c30785491c9614742a085ef1ba526164c28e569cc30254001448f82e6123c26d46d783561b5a43ec0c3057621f2717c4011c5d395e17d83631c110ea61b485f31c95033e1d480cf015d1c6e01b871a9c0f381c75b4e4d80ae0e241934d9199123642720c3c1017508ae0e084be845301ec114822b05fa39826f1c4ef06d238226e6c09700051a7e34f81f29a63322c36c8ede832732240c9484d83da028208bc113022e2132687cde303c1339e1e48d0e99530a5c71444ff80f213fa557c07905f600e469843c5878a220227fc02d09fd293601a8e9a940b070c2374967807236a24aac3691ad5248e491828112a913fe114822b05fa32a2140c4271dc5089e691896709fd029e053809b146d029e05389e71b9a27f2053ca3f13ce1494053809712ca291c52686db0d8a348c1e089fd197a3bd4113804d140a2abc27d833500520a02502cc7d1b3a177c7268eb319ce28124a0c941064d380e23b8c1a955f39045024a4d940e39b419a8a28814f00f402b838905fa01ec1e28337062a0c9c00b8d451866009412780a70ea5286e210847d11a9282e759810c91e711dc52244d9891a136231cc59b0aed096e1ee825a8137025404d437b85c618d204dc09b1cad06760ce8c0b097a058204dc09501350cc627189f48137026c51f88f30662291c1b28d3f096212ac19983c9121a244438b8e6d0db21b3477283cf1ab10cc604d8a3f11e6291c62f849507920cc450d833309c639b44fa86db037a348c4868911141213fc70185e50906295a198ca5309da06d44fa409b9456025404d8a188503391c184409b812a291c4798a3f0c72026c1bd89fc81370cc404d8a0b036227fc77a8dcd05023a545264639808a0cc44fe803b1cda1b6c36e86c50cf618e204dc1b501350dee1b480e787822aba04dc4ed00ee00a4198837b05f2026c736849b092e1b6c37086d91a461a8436283b70e461b3463e8ec911722cac77285c3073a039a74ac1a70d4e3a82479c09513cd096e056825a8a7309c44794165865a05921abc35708fa0f6c29c441f883e0f5273bc54f1ced380e1b18c29007e39ac24a84af09fe1c5c7014e77890617cc1b48ee71be2146272bc09712c939561998c12830f09a40c34e5188f60e5a6c2c4ed1b0a36423d3c79f02761e9a720c1b31421069e09481a69c7f28e46ce4ba58366050a5cfcb9f174938ce1978c4481b303643524d7186020d2c1ad851f1ae2147222dc34508b526ee4dd8a3e9c5b02645234e2586ea0dcc5274e238a3e146c27884be9c3f03246b14d9986d23662638c5f318e13866210836908fe3842331c4830be6198a70ac3c1113d38462f984448ae715b42b94ddf877602ac05c4ddd9bba03d212dc3b30759063e2108bca831b063c0c6825a9af30dc470c4d5986d235e422385ed1ab137661b48ef51a9a0b3c6e1c2850c2613cc28c4db986ba111a55dc3751575368e07f8dce9b43014c75e4d9f86fa39946e78c5502da1bf43778e969b370b2c2a246ed818a1bb24a1c2251285363e556811b1cc535f620484429aeb1d1c304494f929e0cbc4a24d2f88660d8233fc2690cfd24f649e87231a171b847364cef893a24a2673c49d1c5933962cd8d9a995b014c1944c9789c613fa030c04300c1221e4438e6c83471a840d14b9f865e2e7a642cc8d04b531f62718502979f171c64b4bad9c4a0e525d5c3af1bb12e3e2ef843f17070efc6854b2b8b42168c2944ab1884e1112557c4271ae903661ba8e408183002406040a7814e036235bc2c50c2513ae275841f0d6d26d62c984c0927b0dd449e49a5865e0cd44dc499d81ca0f0420c494384da096a4a0c3f7065524fe0048dc2927b138c29548cb82a202ea36bc1d109da04a436b46e987621ba439344e989d2232a479c0b50472165c22148b5858e0bb20f2c2c703c9000e00188f3116924a61848cad0a0923ce5898c51111e2dca360c6c10d3e1712476c4e306f61ada1dbc4e306f60d1a03fc2cb0c35001e1db8006809b00ec49e4003809a01fc00188b48fdf0dac21387ef0101000e0018bf900062d3c4478af281b71c9c0b580db156105fe2f585f11c29038621f83eb0cb90366054810c800f02ac6be40038006038465e895d000e0364396894281b332f44a180d91255001e00180e1197a2574033839502fe1494003417f997a019c1ca86db0d8a22e41d782f702fe267449440e191da23cc63380e1175123ce47688f301c224fc7368ea1072a019c5d580e100ae0dac03d89408cd737cc33581a91a5d24fe47688f3000603845c786db0d8a22e41d78d2301c20bdc4c685df127e26945d549418a7a2eb206cc0290db61b1418484971172162436e867b0dc21c8c356837101b205fa49fc36b1d6923ce4768b25039237ca476c00311e623b449f894117a5264e0dd88c4928325047368c68928300a427381af155e125c24d86db0dc21b7435687230cf631a41ba80d8927f23b44798003127e39b41cc847317be25045c1412f825e124a4a0c36b084e0a1c22283af0bbe22e4656898c927f23b44798007800624fc36d86c511720ebc36e867b1a461b6417b800715ce223c5a247ef83523b04281400789c62b946f981a90a06177c33584430836120c719855705e2001c3f7811f1ca924fe36d8d23131a177c01486c50612) (q (ReplayFast.packedGroup 6 0x13c008824f05d5051e22882c31d0903b61a98e0a816b09a40b4818880d3000c050401584662f4a008c173059203b4027801104e201a4178865b0ca602d474c80ef01e6173c11c801506aa0d341ae84270b36024428c82e881d30db428c40b5809e01a417880b189062de2034c173059203b40bd804f002202d417880b11d3201a44fc8443028e2f142f986510a8a072c4ff89ef036a28044f881d110ed01a605a8069088603a2034c079002205cc16480b11d32013c178825301da05ec05a82d904e208942cb8e8d0ca235b40748df3028e09ec1b58bc510a21b2c0a58eaf0882321c2a280690e2e124c26280a10ea639841bc8b5316ba2d240c6899b1c0e2ee20c6c15b1dfa1712074c01102e60b240c680b1809e05cc16480ed02f6004413882390b2208d407480310a7233642b480b500de01a420780b10e5e1d4c04f82351ada0ba658c8ae1161e298c58e8aef046711dc77f40b1846a173c11980b113ba02040a5802506a60d64236423386920d34236417384e2013c17540ed809e09c416382ea816309c4058817281670bf417d833e80ab015451f8a4b1dce28da02ac09713b1013e0598315009e0ba4523404f862a03b411980b3002202d4138822501623a6477a80f50bfe0d541ac834d120e025c3a683f7009e01540a7832b190e0cfa18ac0ed01660044138806f012a03a405885ff1d3103b6059827113fa01bc5bc80ed01d10ba6204853884f70d2c1ac8440846702d4059835f06a201f403c8409088227e2059c0b300f201f44fe418782d2061c134857f086d02ce10d80b2819b0d3c6dc40b38022033411a8943016504b622a889c81db083c6f940b3825a166c05a80cd046a02cc18a80b10b2e158c0088225041e146c5bc8e9901ea228c16485ff06b20ba445b8095009e393401d80ed1c8e28aa076c0ed11190336096859b046603341388e2d01d10336138827b041e03a46ab80cd013230f44fe412d825a09c411c8011128528464b28335147d250e77a820f1be627f225eccad064a0e1c25e42e78b4e16a432e412d825a09c400882391146063674c8b78825b09c4661822505ce04b44ac818c825b2564096403b8e9600ec72a8c0c825b09c4661822505d204b41738239016202cc008820f02c222dc4a1809501d62de245bc097013222da4a1c09d13f2015407a8359029d22de07589f88bff0b240bc457385f60a6628784b882f716a41658942819b09c411c8563044a228c174812d019905e6075810882eb06d45084173847215a405740ed85620a6445b40eb9bba03ba027c173009d004613882c500223a2c661404f82f23aba01dc74b135900461628cd504e2089467c82eb174a03b43098745050a15b42b980110032013c02a803b0902086c32e83f908ce0d2438d809c802305d466a8271058a0a142b982eb174a159c0758565047202cc64682250ada06342ec856f0e8a33e42ff8eaf02f631ec108854d1816004263dc3530a8a135a0bac271058a0a142b9856504720894175856d031a17642b786130bfe33540fd8175040e004475782fb0696245628f84b89227244c0538914974b3c1c1628ba518f6159a5d2c35506b22e92783c271058a08e4745c56505090336138823901d2166c745403b858a17fc08880cd05d6015404b8025007603a22ffc12d0bfd053e0a78ed49d5f02cc7574d5982de02346ac4d1f9a3e119a782ce3f1cd93c0e2ef8c7c974b0d345d24f018792110277fc3771bc20e5a77cc4ef06d6109c0e1854b0036370428f4dc781fe371a683c1511a0d3bde2be85b29c231d1c3054df78ba61852569c4e715a534be2108e10994701ec1c78ca299c317cc221405980b233820a3c34f1bed05060a38005028133be0fa81a197f206044de408b811632240d04cb58aca32d22bac5750ade10ca248c02b19dd04ce01181330aea15bc2488d2e9de303fc537410d88c60432755c0ff16f9375e09d81f4974b159c14280a90862365234bcba50d2e3242083c42d18f6365c0838dd68bdb373c6f48d788a1317b428485f51d553ba6277838b1ab50c361aa830c9dcf012c76240bb9cfa02ea771ce3f11a1215e02288569da30f9420b4cbf877e3ad20f7c16903de32fa683c26f1d192ea60b78ba891d7054473e48e79a0e239c47588de8703012c1c08c8b0db20cb47504ec59d4237a41c04d5f85f612ac6af4ec1870239ce6f48a069933009c0c08c989c3b00cc19c805300e535c60c081f49abb12740fa4d078c02341a4d2c2fb1ae11d2e4d2874a915b01f4456474185f235721c1c3830e8136c60d58e72885f02a46d8425b885e096a6f2c0c91c3910e627d8de4886b10e421a4d9580fa3652186c2fb061936d61c28db494830dfc5204db386ba36ca75ec5d306c1367e64586cd1b3d3ac6054842d01f203c26f5c377008637ac73748ed85f223b274bc0270302018a33ec3950cfa35ba68cc0290cf632ac68c8e369d2b060458a485786e20ccc42b41e39a0a078a725c5411a0a252a6e3c3831b8d345e68b8e648c2f14ec16a86169193080c4644d0791ce23ac6834d5985a607aa475c62911d5341e31088dc91d718bc4754ba985a63b4245ac1ff04ea22d2597c3c91ae52b6638b8d58946317cc5184a0990ba11bc28b844687b710b403e82fd1d6107d65d48a09165e223c56c417f8d5a07d2070c47f0842341c30783db02fe) (ReplayFast.packedGroup 6 0x5c43c8419782a6065a5b6c5a90b9606122a3c35b06a6310413a82070a8d1ef617d82fd00e20cfa287c805100e188440441fb8f7a1eca0cfc19f0432067c0fd850f0a22018441f821b05262db45c287a30c5e1eba5c2c30105fe2e6c3ef87f5053e18a43e88b8510952e6e18082ff055a0a9c31087c30fa61fdc5c2c59b19892db65b687ac96bf2d7c3cc4b6d908e0a9c3f9483f86020bec01180131c421a2e2c684be83f7067c0fd82fb0046004c17e8c21181a0864104809b042608ac0b08bbd0f3a06c40fa419f86b60d540cf85bb003a0d4c1808d53095b0bec60a435585f624da0cfc35b069601841aa851f134a16ec17f84ad107e067a2ddc2fb1275067e0308355134a067c01180131995067e03081fb06aa1eac1ad834b0a3e174417e830109ae0bec420883b108a1f6c31487f1033e08143dd419f833e149c5e0435586020bec6d585170b1a083c586422b98422ef40eb8a9883f701841ad82fb06a60bf42a58e39045624dc0fd85bb06aa20fc66e8b0c8b770bec1ad854b069616ea0fdc2fb045624dc1a9835b0a9638e4030834b06020bf412384db0a8615040fd883f0b7714740e18a2a83f70d6c1a5851f03f62c32115c35306b6152c71c834b06020bec17e8ccf048615ac123827d0b76136c0c2868b0a82172c115468b86960c0417d82ff1db212fc6b2456b86b60d2c3458cfd0b1a1462121c2430ad633f241fc35b06960c0400e835314ee172c675483d907a20fa5afc78b0c5e1e5a41ec83d0c5e1fb25a3c7e3100a18bc4034b33908a210431487f082771e5409d87cc961b210c420862f0fe12b0641488430c5a2102541c8450c4a210a4d9c05f0edd22a61ac835311511f5e3eb877d024a1dd23cfc1710f1514262cb816280c3295c0308c5a89231f4c68d82951a0e1f0a1e9c35900420abc61587f485370a5c3e9411587a61f92030c0130a12301c5318509180e0d2c38d834b002602040d48509180e084c0fe820f05361d143f8835306b6151404c809505f60bf4586811f024604542488c1113662e6c54f8371004e0182248c79f0922312c2f68ac08f3f2e8c2f68a828923124406c8be285370d6417d8021053606a407a8b0d170a2d7c5998491168d0a6e1a5801301010a4e149828d05221eba149c7a305361fd2145c28b0f460a4c3e1428b851a0a2c3cf47d7823604643f447738ee61f5c08d875a929b25343d082ad0fbd253614982970f5d142628482fb16be306433bc88f160514265b681ed0a12156a12bc5ab04a6095c2d48d32834b0694393450998d614245b6832f03da0bc416f87e306b20d2c00980810a2619da284cb6d12460d641a5801d06a60bf44a68c390a1235b4223844517462c341d78473005634a261cc2fd18712db60f682f105be1fc2586c2fd161a37741978b6d111e30e26eec2fb16be223c60c4b0d85f60bf4581832f1619346e3e9829d0fe933a6062826b19d216ca124c2491a35374e36c8c8b1c86075c50a4a1186c60ef473849559ae22c52486c07d084e2552003c00713cd0eb60108dc0800f244425a8a2b121a12541d689650052284451f8ec31496001c5234a11875a12d45088a2a99973b3471043ad948e360c4fe400787820da40038e831d690d560bb8ccb0a81003e006800f07ba0eb41aa83249ba32fac54eccd5153936e62d3840e990f321c1b283129b5712fc0e084b883d70914123808d191207ac22585251109228615482a111411efe2e885fc8f7b1efc31787bc9b2309ac67481fe9b0b10b41c68dd283ff15fc2da419583fe06526abc27905dd346632689f0841709d410582ea9107220c1954d0b8b1e27c267cc5a504821bc41ec4ced8e66385a66cc12b09951c563228e668d83030c15d448f80562eb20bbc54102ee15121e5c48f09b60c0401243bb87760f2c38a44a985c206b436044a5894a15742544cd5839e074c5e04cb7897e3b5a656c8e111c618bc4694ca18676134467943b9877221d638b8874864716b42d58322991b152c7064c8984920914088428385060a9228ac50b0a2a0d82643cdd11dd131f6136827502c531ee27381b30a0130ae6e08cb6981717a42f78184913b071473e8745113a1fca5d2c3771bc20e5234ac33500521a5234fc1ab0d3d2c7601a8a6301412b4e2be86b294c7070c74d4a3983ae06cc6d544d583ae394c26a8d90832b09d40b7819493ff1c5c6c944d5866a010c68c86831ca5016e02d84d5064d1bae6518425084636b45b1469f83a2361221ac69f1b610f1e1e38434825b15fc09686eb0b6527c613c8cfc8d130bbc74082c501e50f5e2c88e7e873703141cd83d70d1203724a1cdf719ea147a0d3c1b1034d08ae11585188d9306d4248c129093a139c352849119421b2414b8ad2916f10041fd866691471794603471998fa1c64685489d8c421fda446c69d0e7a3a4a43bc33516e921466488d2510fd1d366448e528cfb28e41cb4193839e064c6a045ff88ca0b5c06986190ae20f920e5c335039517760218c2a8b9f18b42db453988ee314221bc2fb060212fa1afc2ff05f60d2c22283cc86a317740c243499c460bd218bc2c7040a0bca103c2c7040e0bca18ac2c919d90ba654c8eff177908d60518dcd013d08ce09c81f483970ddc33e418d86be0d640124189805a226a0bdc9bb145505ce0168e9a82970d2c1ad8520809f0d9418b401184e2))) (q (ReplayFast.packedGroup 6 0x167c3b78293102e07fc39e841505fa117c2ff8cc90f021b043ef429386020bec17f85991962331428882930fbd1ace15487b1108e01840fb82d9161a212c17d82fd040e0cfc1fd883d00ba205c35987bd16bd1ace2bf816b05ca1aca3d8c2a90f6209bc42147b1855220dc05a87b1105a101c403830507fa205a3d8c2a90f36201c20687a9824a1dba3d3c7d1106e008c00987990f3b058c6eb479b999e20dc05a802300260c1440b858f0b7a058c0cf4779901220e4182881884df09bc28886f88c5f0bec17e803a8bf71ee418287b68bc31dfc182877884e30c0417e880102e21e320bac2d71d4905be182882682af20cc1828812816b055c05a816f02ea09c2115c22b0fee1fd431187e887a71e6c3f840b582ae162c0b780b506b20bec01085f70ba203d4563416f82de055c00980211d1e02fa121c24316d909c617d8af882eb0d641a5844507fa111a0b7cccf02af1e9c138802106b2055c07a8175016a018418082fb05fa1fcc3e9859f043e0f4c58687f5183e081c2bd85e10c5a20f43f4862f0eea05bc16b85ff08c6149429d87e70c3207ec2b2816d09721fac24386fd181a306c38483d1021d0f4e138892316da165c3d4427182ea17ec1e9806102ea17ec3f8879d0fe61fdc31087f504e21eca3cec0b50696004c66f80808bf701840ab87b102ae0a3c3ee41578f4e055a29fc2a10f9d055e030817502ae02d43f987f70c421fd429f83d289431e744c3415782ea018418082ff198a055c2fd81f70fe612843fa45fb816a0d641a58595088217ea0abc21702ad18be1ac834b05f62d54223811307fe1d7210bc359004203d410b80f08337066c317862910951ece17d89de84e302d429f817500c217ec112859716da00841ac80f50bbe0bec00987b30fee189c60f87e9087609c405c467d810228aa138c27106960bec00982fd19861f8404081bf16a62d4459b8b4906e219f44c647e185f627ca3d9c2250b2e2db43d8c629051e1f823d4c1750f4e0f4e3e18175052a0f4c3e947a785c601823d1c30105f63afa37cc30105f61be23cfc8290c6621023cec79d105e18a4415479d8c6618ac424479b908a18ac4144793863620ea3c3c2d50a762322382ce5f0f0113062cd84c08c630c0417d86308df3163425c46318b1a13022c3c2fb183d15ae18082fb0971154e42088450c42210a284c627108113f601180130b26142226dc35b06a60b1c6cd44a58696004c107808084230844178421788c63322103c30105fa2e8a0e3c30105fa05c42a382170aa505d67338cf1016a0bc417d82fd0f5605d404c833f0076200a0bac1751459067e3cc88371bae1f420cbc83309fa210a05ac0b5033e0bc206ac0d5032e20bc310882c832f189c316884a81ab211c4248623105502d610384db016a1e8c17d8196816b067c2b581c7040e161c2b580d5033e13ec09a81590fd61294382869d0c621ecc37c87f31dba02d237ccccf0b0d18c609a84fb040e161c0ac87eb094a1bfc383835b0c620d2c28c80d5033e14dc3f687270a4a156229bc30105fa14dc6184631840e144c3f84587840e03540be80230026161c0b185110fe1161e2b5819f038d15ae10387f1040e03542c3856b0f85161e28887eb038a375a2b5c2070a261fd4030889d1a35136e0cf82ed85f62f9a13ec7a7026e04e43e542799366201a115c22b109618ac416422b8c62189441741f785da211c319882c83372124312884682df01843fa87f30c4218b43fb8e5f0fd1052e6e8814b19aa075c5d7414b950a074454640d5829603540cf82fb17ce0184170879504ea1fc20a5c19f05f62f9c030816f0296144c0cd82e10f45052e0b781f7029608ac137cecd107d08ae030819f05f62f9c06a822b16be09bc17287c3055a1e8a115c2e50fe907de0b780d509b613ec030851103ee09f4137883d04f2211c41b87d10b02121c11544a18c5a1fa2176c62f0c6220aa13cc06102de136c06a851103ee09f441e826f09f6081c3f584870f861fcc2c3822b89421be46764207833e0bec5f382e500c107de0cf82fb17ce0184170878a82df0354030827904ea1e5c0b787990c421e6c38a80d504ea09b40cf82fb17ce008c009878502ba07d40d58bbc82df144c0cd878481ab136c0cf82fb17ce018406a82e102de144c0cd87850f461ea42a388b5188230843ce85270f61066e17d819f17ce065e0d68bbc82df01840cf82fb17ce0b843f882fb033e0d6401082ed05920b1407b8b5881ab136c0cf82fb17ce01841ad834b01aa15ac28f8519161a05bc1278197045505be0cf82f281ab136c10387870a8e081c3c3819f05f62f9c06a853b05f6304c49c82fd181a0184172847b0fea1e7c3d987e902da1ef43f1803b063601b43f3875d07ce0fc422f85ff0fca1fcc66487750b0a09ac43e87d281ab0bec10387871826136c0cf8be7126e24ec0308019004203b40b7819b03ee077c172847b0fee1fd43f4862100da02343f983f101a907de0e682fb05fa30345f38a990096394c34286ad05c207da3c3c19f0ab108ae3c982fb00320d4c16382cb05921e1c3cd80ed0122149c54e420789b6067c17d8be700c200641a982e50f160bcc68e8207059203b43c380910455136e262819f05f62f9c03084db05c21e7a5d1c53509ad136e18082fd09b62e6e1238c828f3f0c0417e879f0fd92e1618082fd1062) (q (ReplayFast.packedGroup 6 0x15ec2e082b90b661cc43a384490c0e0d3c29287b5053a1ddc22a87fb07e604643af42a7854e0a8c3d287c50a2210da2ebc9230c9e164c0308b6d101218a467887e28b3f20544028305106915ce18085728b1f08942cb85768b030a7c3d042ef82fa008c00980970426058417781f48ae336f42d9857f0f8d15763cf87f08aa7004c01080b913b914ee0098021154914d605b83cc8a1f092c12982ea8a130d6401085d10bd603d44fc44eb8a1220a2267c58b16d913062ca8b6c897b32ec35e446386020bf40bb84d68533164c14c445f908a149c41d4179859203240bc418b84d205ac446818a886f056421b444f86b60d2c28c86cb0a3d05de1ad8013003a00641a9802105fa05dc1e58540886f0c0417d84c088530c0417f82250c710f663ae87f319d21f9a1dbc1550b3610da1cdc2ff05fa034c1f2435790921134415435184d616ca1a7c5271c350d3604882ff05fa034c1f2848112a1024604880c70fe9017e063805f1095065e0cb87aa855b210c1ad834b0a3e1eac3d182ad0f990c6e2278824862b0bec17e803b067e1e32177c2fb05fa00ec19f87ff02721e9216cc30105f61a2a12ec42304b90b561ae8dfe83ef0b2c0fb42d180521a3a15fc36d1d510aee02984bc828f188c0a342b7870e32820ffc26b03fd063e23e818e856300d43a8429d8402356214dc58b1a31016e1c3805a818f177c0634293869a3bea13ec53d1b6909be1a6842884bf01dc36b425d8ae20d5a120c34f1b6508be1b18a0884570dd4728421d86d2370a108c37f09d5081e7198c5883f70a0435c419b85f20eda063c0c719e2017c42280c705960bbc063826d0f9a0ab473387aa82eb01cc01d413d84fa1e443c4813d0f0905be0b7880c818f017c04880b506020bfc3fb81750f86031c3f8826f0fd6066c18287e50b1e331414d419b8122031c030819b0fd21fc4103817506b20d2c00980210fc6100421f80bd08f62c3a0cdc0c701221fc41fe87e5033602d2063c09102ea1f0c02f87f7018e332414d40c7812201843f9862d0fd205d43e1825f043a017c3fb844b08be118c3f387750536031c04887f30b3e0184586805f0fee0c0417f85d7198a0b4430b85250a6a07ec41e82bf02da1ad4120870b0de21bf435e87eb0b321f920bac05f01221fdc18082ff02ea331468d41758122333c3f9857b00c218b43f4805f0fee02d41ac834b0aca16742cd81750fca111c3f58775060a2d1c1f784850fce112c45d420784de1fac05a84050fca0c1420687e2840700841ac80f5159904de158829d0f410356288815305e9017e04880610c02017c2a980d50c4233c43f940d580c2017c300855301221fd409b826d01aa081c101835906960d4c223848507de0c5423842078406205c04887f5026e09b4030805f0c02248c05a850f060a20dc2cd81f705dd080e02f80910fea018430085530436180449180910fea04dc2ce873703ef0d6c1ac8253058a0d4209bc1f70fa2017c42380610c02154c17d87990f4e080c09a813705ea14443d742038fa2097c2c085b50e661ac411741f781221fd4030805f0c0234042a9405f80c207dc101805f07fa081a02fc06103ee080c1fe8813016a0bf43e683f1080e102c40f88030ed6055c12e8ecd19a21e5441d805f06360e6a101c8430c4620a20fbc60106b20d2c0098353004207dc101840d080e10041fa882d199e10fc4118467017a113458c420384de07dc3cd880683ef09bc030862303ee209c1fe8207081609bc20383fd0026008405e87670ffe0bf41f8881d04060a4c5c24203802600640be8cc683ef0d641a58013004207dc20684070802333c21f80bd163507de030862303ee080c108822b1a162032115c3fd040e102c1fe83f11016004c01080bd04de0c0417e822b0f1e05c4408829386362c1a115c7c70046004c0be879c84231ff41fe87f88407080c0fb42078026008420580b907ad080e05a8305199e1f1405a8305055a08443d241f78c02024405a806104560ff43f887e5033709bc20387eb060a1f8a048c0b500c20b6404886010c4a08ac0cd8a83080e0ff4137880702cf205c182883681230aa442580610f620b644238265012220dc2be81671166081a0b3c2a9109601843d881f705b2211c1328091106e0a4c5a383ef104615f42cf8e5f05a21e043ef82b7043e031c33a8061161a0c0417e8167099e137c5af883d02da156410181fa8527211c05a8061060a205c74387310e7a1c1c65d82071cbe1e0416887df05260f9c41142938b3e031c15d806106020bf40b384df107a05b418d81fb07b2112c7444207961a149429d853503f620f40b686fc81230aa43d8884704ca01840fb82d9161a212c05a82fd0d662d1c1498b5f099e081c41e82d503f607c404885250aba062c02e874a81230bfc00c835305fa397c04885ff0636208c22f83e504a2186a2ffc2fd188a2a9c0eb8bc885ab018416c87b10552212c5868207107a07dc42382650d660a4c5af84cf168e0b5429d86170c36397c2eb844b08be1e043ef8823056e087c18d80c719f1157634e873d0d321c1c265855d0b69133e586816b02d220f429b81fa85270184586830105fa05c441e829302da1e1c0fd4293908e01845a38b0d06020bf40b8883d0bfe133c1498816899f15fc2da87310e0e32ec1f988230636133c39585250e0917fe4238061161a) (ReplayFast.packedGroup 6 0x17c2c98572838f04f40fa41478aba199403040dd828e07bc2ca8119033e0c0417d82ff00320bf43a5894f00ba39642bb85bf0ba2071c3ec8839106a0af413c83cd198203940be8767170a0b0c13585b70e621cec3a386730c0e0d3c06e85250f72030c14e877e85870bf418081710c3e18a43f58833042a151c2ac4279887617ac413862700c1071e0a381ef0b2a0bf408c894f06020bfc72c8577033e0d6c1a58023002600741a9827908760f0453b85eb10ce01846ae84a119c6058c0e3829f89d6211213cc2fd0232051c0f7859505fe1d2c1a582fb0026006401083cd1982039405b8d07010226ea103c207105e0c6c3c14207840e1df4226877a840f114422a881a823720bc3b8811b0f0507be08c819f00be081c32f8279053e0864317805d05fa07bc30f814705f60f9c68a855705be1fd43f987e70eba160c674429f82320bec009801905fa05d213cc1ef07fe051a103c1ef033e017c0a3835b0696196c28c827907fe081a13cc35b0696067c02f865b04f1081e0cf81190602004c00c82fd00060284039827505d6093c16384db09be081c11fc45f0f7507be08c819f00be1974330821b0c5e0d641a58021088a07bc15982c5042f03d45bc41ef86b2017c32e86610436004c17f801906a60bf4039827505d60944164846d1da1051e2cf811903de059c2bd819f0ef2170402f861f028e13ec2d887330e02179a0a3c119033e1de41af814703de017c2aa83010046004c17e82130432153c104816109ae219c10385fb1aba149c41841ef82320d7c0f780610ca20454327812302dd07be0a3835f033e1de42cf81190c3e18a408a821b0ab1051e1af819f0ef2167c0a381ef0c3e18a467887ea83df07bc2cf8119028e203c2bf852506be067c3bc82ff05fa01843278651022a099415c840f0b661cbc398844b1c2107be2cf8147101e15fc0cf805f0c3e1cd41af819f00be04643bc81670b82187c0a385250c0e386c30282b905861ee422587eb0bc2196c6f28418828f14941af819f0ef2167c08c8305028e017c0b3861f0b82148c39887070e8e181c70d823f0f6e1bf429b8810828f04641af819f0ef2167c0a381150436194417841478afa149417f82fd04ca18a415c85b300c21cc43278747028e182a0cfc119053e07bc0ab819f03de0a7c10b835b0696146408c82fd10ce065c56080610cce0b2c105829f042e0bcc56080610cce0b2c08c801300320bf43a582b300e50bce14f821715820184333834b03de0d6c13cc51902320bf410784ce833f085c0f7829f0b6a031c0488847106e0b2c2be819f05e60c5c0f682150f761e641ff827919ed067e04880c70046004c13a826d18fa067a2dac647053e0ffc2c7c7f1023e1daa2abc7eb023e1d9a267c19710cd0d7e0ab811884930c0417f858e842f07bc14f8119124613040ab41ef83de0d7a0aec15d05e9043632380c70596083c64a8249042e1dbc089810d0f010d7e14f835f10850d361ac834c86bf0abc1af444982421d6221bc59b06020bec21b435f86be0a7c3e6435f853e166c18082fb06be10de0ac84be86bf166c1ad834b06020bec48a42c1924608cc3a2871512990a7e14f864519e10a7e16082df053d0d362cc835e8583248c08c82c10fea130411981148583177c3a28d1a854f1fd415787c2853f046417d82fd1a2a1d2c04c89ba84e30d341f687548467164c5b641e9924619042678090828f112c42a411982321ff40a381230fc5051e08c814703d208cc165863f192a248c5b685950b161062119c14702321ff440488030ca20184313829b100907ae040823483d3086c4014147900e031c0a386451005051e40380c70c3e04641ac801300320d4c40485c104661e340a384670ff607ac4008271100a19742bd821b0b621cc43a3834f03d21ed43bb8de5011a01cc05041eb828e201c063829f10121ff43fd844d100e1704063861f100a197413485370b9e1ed439882c11ae9051e40388090b82031c30f87fd03d6200414f88050cba09a429b85cf0f6a1cc416087470c12051c225839b0eed0a7e32b846283d7201c06381eb04e3195c40141eb900e20242e080c70c3e1ff4402865d0af6086c2d887310e8e0d3c0a387b50eee23bc0f582ea8467201c40485c1018e187c08c87fd02fa09d440189230cae09c4402857b04660a7c3988747069e051c3da8ba90eed0a7e6de83510f8a1d7c0658010846720142bd80c70c3e1fec22687350b82031c30f834f03d222143da87770a4a0a7208cc119100507be2c9892316d907a616184551d09046608c878d03d2201413482330c3e196c32786430fc6201c40482b90af616cc39887390e661d1c34d87011c2607bc15387fe83df14942e088050af6187c3c6826903de155427d85e6846704640f48805018e201c2eb8233051b144c66f42338f1a1ffc011801302c208cc3d241ef8412084c3da81ef0f4907a6491830105fe169c32a80c7100e162c2bb85d10faa33c43f1828d042607a2146c0c7100e169c491830105fe162c2bb85d10faa156c28981e9851a1e9208cc119100a195439080c7100d046610c8119018e201c2eb87ff03d20bc43f141e98afa031c403806102fa09c410c892304ca18a42da88090e6207a45b687070f6a165c0b687c50dfa0a7c29287a50a26155a08cc17d04e2187c32d864f0c861f8c403880904ca))))) (q (q (q (ReplayFast.packedGroup 6 0x3dc06e83590696004c030829f07a6399c20080810882291a00ec15101ee0d4c17e8923003a162c324815519fa15442ad824704121cfa00ec151016203dc1a58013003a01842508e67043607aa00ec0dd06b2008409e80b3003a0924076c5d10bd6085a00ec13d124602c4180801d04f617ac5c1401d81ba01bc32880b10236007416982cd0276045c3ba401d8236093c06e806f01ee1ef4328827f0042004c05b81510046007400c82fd02ce0f2c0b180ed0aaa084c0e3411b81ba02c407b87bd0ca200840a88dcd0c3e0d641a9812d023611b41f08dc10211046e06e80f701620fa4037802106b20e6c078819f024621bc2b887310e8e046c2e48dd50ee5067e29c81798eca05be08f87e8825b037403780b101ee05446e6805d0ca2187c3de835906a6119c010812d021603d42e884c3082504b60108013016e0d64078812d0af215941ec8865027504b617d82ff0f7e0f3409d812c827b03742b18573016215b4125815101ee17f413d8e9106b20d4c69b825304b216b409e8e61022205ba09ec02300261ef40b18235042604f447d41518696004c0bc89230a2602040a885f3120e302a0a8c15102f202c407b806119e212820a8c1790a26248c32481550536333c2e8815082f302c407b8179033e018414d83d2833f169c4918c0a82f302c407b8147053e01842f989231816143c252890682df081c4ad40b186b2008405880dd0b2e0fec2048013017208e412582490ba203d40b781758bd62de202ac32d05f60bf419f848100a905be05880dd07f61024009802102de02e466b416f80c202c406e840702de03dc136828d166505be06e80b10042102400983fb01720d2c040859706b208e412582490ba203d42a9415d8fe61d743f38141818a3642058c0dd0812055c06e82fb0026008417e80b7016227745628099067d02c60a0858f016217440a0864f00c20b943e182950fa502c6491814101ee0554058806116660574146815082cf164c18082fb0046004c25c84bf0a2e3582058c15701610576144815786b20eb20aac5a70b1606120a0c3590042050435b80f48283194c73381410ca6399c178821b042a3b644d241418696004c0408235042a3b640a0813d13d9054614587d30b021f020a0c30105f626d209dc2a1051e1f02091c53f0fe5045609d883281ef00842d485cb0492037417d82fd067e01bc009832d0f7a03dc49184c1017a061427e82330bbe07d409e81a90282373409186a5022a1b0c26286cd160e0df453341418b52172c12481850042004c26080bd0bea2c6a091c021002602f4592411583ea00ac6ae8929101e20d43c887671062138c24481ff02d6336207bc58b0c76090a06ec06d0b4e046418082fb05fe0bf406e80f70b160454324894f0aee302c2f581510972055a08ac92300da03dc14d802106b203dc03685a70b160c0417f85770ba203d45b6811500c2037408c80130032048c1e9840b07fa02dc1af863102823b34039414186960bf4034871b13ee0cbc19a8976824703dc08a806d0b16037401180130b7a1be40b182830426072208ac06d01ee162c06e85a706020bfc4918577053604542e8851305490456030806d01ee162c06e85a702320d6c1ac834b0602004c17f801d06a6008417e857716da29dc2e880f505360f4c20580b716de0cbc56440f780da03dc03685a702320d2c18082fd129e1abc52380dd00da16e42d3834b06020bf408c894f0d5e05440a0835b1ada0b6428c86550cae05bc09181148283037403685a702320d2c18082fb05fa05044a785b90d5e12e40a8816702aa0abc3e34155860a0abc3e5415185f6004c17f8021080a14d20a0c06d01ef017c04882cb1aad037608c82fb05fa00ec06e80f71b9a01b42c882730032330c6c383d681ef01b42d3822506020bfc2c8857704e60d6c1a580f719860f5c0a08155199e17a429041418032330207bc06d00320f5c4758cc081bb01b406e8d6d1cf90376009834b010206a403683d7045a046400c802105fa037403980b902fa05441d78867173e35740a08c9f0615037603680e507ad01b618082fb01ba05d407b80d5053201b206ac2fb042608642a782f50f463b62036c0f701ba046417e806d0c5e14440b989ba80db03540368013003201a4039815d02f20b141594179854e0a8415487d082bb0354034806d002600640398cc10006067c06e817501ee187c1ac802101ea0574330848107fe0fcc085812d051e22820aec2ff00420bf432d8179069a22a442a40d581ba01b408c801300320bf43a5807319823392036c0dd02320bec17e8e5900da10a40aa8ed280db046407b80dd05fa05d472c834b05f603544918359002601b40ae8d930102291a0aec34b06020bec17f85990d5e0f32036c2fd0e9601b40098021016d03de07b80dd055a05d406e811906020bec17e8593097205744a78c0a82bb046417e8e5882a71e8c17d80230026057207bc0dd06020bec07b85930a2e12e2096c7f30fca1f9c3fb877510de04b207bc19f02ea197c10780dd0232004c00c862f02a601cc159824d03ee166407b415384ea082c0a98cfe81ef00841ac865f041e004c00c807305660b2416280f70696364c5bc4175833e01840f78b331a26067c03081ef1666037402f859302320c0417d801300320bf425f84b90a2e3b646528251002205d20f7c0dd033e) (q (ReplayFast.packedGroup 6 0x2c40fe820f041a1eec0a387950b9613041248813022a061a036c0f70bbe13ec0658011065a007405a861f05fa03d403887bd0c7a1944036807300ce10e41ca82dd05b61b6c3708d230d5a140c28381f309ca1c9c383870b0e621d3c77b8607109101c60658011003a02d430f884110661eac243857d0b621cc439c87070e061c9c37e84a70f2a05b409a80711a0e1eec0ca8d5101a903de2ef80cb01ea0376008832d0e31035609d849080e70354039879681ab007405a861f01aa1fac0d2878a81ab05b400e80b50c3e07c413287911dee04ac37e40b18022007405a82fb05fa0cfc60984810162306a065c1a90696004c00e82fb0cf9017e00e85868077007405a835b06960bec2908937003324ec605401181ea0064008801d016a00ec04e80a301aa086417783148077006417d82fd0076017c23b8011003a02d43fe864f0cb6201c15487e280bf007417d893b18363054491801d016a120c1a0805e8033006400e82fb1836304c058c2fd003a0bec6068a070db2322c6d18a99012628aa039c1f10fe5006600e8011016a0d64009801906a6120405880730432347c065846d01ba0b2413a82ea81bb007405a848101620044009801900e60bec10c8be701ba0b7c3f440dd803a02c40088013003201cc17d821917ce0b7c090875c8197007405a848100221914320863d08ca10643eb82710eca04743ae40b1803a0bec05840b986e211a47274091803a02d417d854d184101b600e82ec80bf0d641a5844501ba09ea008c01d016a004424184ac80230bec1a5801d016a02441ac806d00be00446c98c1480db16b46dc4011803a02d417d8011030a17c460a401185fe007405a8c0b06a6200c048835905f6004c00c82fd0b960044420803b02ee118c036841100e6032c11f829d040202e2065c01d05f63082036c2fd05f600741fc806d1819004604882ff05fa16bc2078419028e1cbc06588a904ee004416482eb042a083c08640919006007417e82fb181a007417d809105fa00ec058c0e515f9024617d82fd007602c40488013003201cc07a801d05f603dc1df8c1481ef0bec00e8937016a061407b85eb182903de17e830102e2007405a82fb105201b41f5865d0c1a380a07ac01d05f6304a06ec01d016a0bec17f8595079a17ac0c240b1803a02d424180b105f6007457c40b185f60bf401d83e70602006417e8cc102e201b2048c01d0b7501b63c9881e80bf00741aa405586020bfc15c82b5108a33143ed402386e235e43678320803b0154011805f02320074204858e80c3310c55e8c6d1dce315a00ec06100be046402a801d004602441ac834b116e364c58d40618046007402a80910cce017c08c840d116e02c202fc32d01b9015602f8121003a008c04880550caa05bc02fc01d0046024402a865503d20d641a5835301ba10341fa84010eca1dc423387631b2611346304055803a008c048830105f60bfc17e806d067e01bc030866100be015407a87610eba0a8c3ac859d198a0a443ad40f580c2008c07a81210fd103d603682fb05fa0cfc0378061004604940bc405f80da0bec17e833f00de008c00e80910cc20ebc02f87d700da0bec17e833f00de008c00e80910cc20ebc02f875d0eca04743aa406180da0bec17e833f00de01743de801d0046024430f83010c860fec07a87610eda1d743b787710eae161403082b90e621d1c709852509ae1da416f818a81eb01b401183fb01ea047c3f240f580da0bec17e83ef067e01bc02e8023023e0572063c0290395018600e80230122187c2bd83510b6609943ae4055803a008c3fa87a91059008e07b801d06b20d2c22280f518a2045c06380230c8a03dc32b806d00aa0bec17e83e900c215ec19f805d0806187c23b881b19d21d9207ac0f706b200741a58445022e031c011865700da03dc1ac864506a601541f4846718c1008e02a80f701ba100c00e830105f6004c0108023069a02dc29d844f1961008e1ac80f7003a0d2c222805501ba100c08b80c7023619741ad851900460d6418082ff00420abc5bd80f5198a167422487c8804700740cb820f022e03dc06e80c7023619741658023002626dc10581631aba20ca08dc40100a9045e02a801d022e211c20080dc822f00742d7806d00aa100c3b780f7024220b207bc05507fa0fec036405f88263bb41cd405580aa017c08b864501ed045e02a805f003a008c0098117042a083c3a28153032e05845ee81f5036204dc3d74117803a0154165835906960bc4323843f056602c43a28202821b0bec76c82f5038d03de10d855a80bf007402f835b0696086c107851e80bf015400e835b0696017c28f85210c8a3474063826d05821f4202fc35906960084086843f0e8a085a02ac01d05f60bf402f80f70cb201b419f84830902015452383590042024c39480f116f1015617d82fd067e026402a40f781ba0bec17e80f700de0cfa07bc0b1003a03b61ac834b199902e6236886d07c902c60098021017102060098021017e2c6a030c3571041007605880f701ba0cb41ad835906a6008417e8151003a018407681471246020425282050a8a370428489f913ee17c40c2891311f2241469b8ee71211020605880f7003a03b40a380610a1e03740a8806900e20d2c00982350102248c0ab81c909fa05d40c240ed924601841ac802101da0552030c01d0162) (ReplayFast.packedGroup 6 0x1b3433d8ec31172389c00e849f0762301c37282e30c061ccc0cf41eb80c6071e23d847718e5018e013804506660dc40118d790db61b6436e816f0d8a1b3433d8ec31172389c031849f0dd100461b58923002207c40f781c3038e17cc452854f03d6146a0e3c09906d607c40e3838d12dd07be1b5842114620dac0f8892303de071c1c681f792de2c1454c41f18bea32fa0f7c923065e07bc0f8847b180e39b436d86a103e736c45f041f180560cbc23e836b1af21b6c35086c5060e0ebc75a82870bea071c1c68a711b622a2a0f7c32f03de1b6c6bc847b18f107be01586c5060e0ebc6cc41c788fa10841b580791a6e051c12e8d6680230dac00881c3038e17cc452854f0a360efc0f5c3bd0691071e1a0844b038e07a404d8a05153107a604a8abe838f0ccc1b8816f072611ec0e3809b14d9071e04a8ac2802301740e38011177a2f9c0598c20802310841b5807916c60ef475a8011071a02820eacae9039611ec5e180b3184d072e6f78e96838f112c0dac16f0e5906ae022833306e200a46bc80230db61b6436286cd11720c2418f85890dcd060e0958a028287050c0c18a46833f07fc31b419381322a420c1c183033e07d46338193034b02645fc419383262f4a0cfc183032f024c559418383ea319c4de81831566011e023872c830726f40fa802712aa02545fc40fd8b46169418e40b1815210bc0aa40478666012c762802700ea0dc417c86d90dba322c36680b10cf6315402380fd1d6e389c71b85a302da060c35d870f0de60f542af839f11da132a0cac74303a6343a0c5c1d11b89036e19780450052215c75b806301b60c220c3c04b01ee26820a1c1431c5a050c5238095030b2c7458d416f80520cbc1b886db0db21b7436286cd0cf622e41848e271d72127c376414382de291c0a1836d182a32bc58d4143982a0db40fa89bd19de2fe45e98027003a06dc33c8693028612540bccd3f163505de0498a8a82e3024c55f416f82de05c4523832f06da024c559804b1d8a31840b18b7882e305c44de8cef162905d61588cfb0d1905c601581f482df07d4634832f1cda1b6c3508bf91b622f4a008c0110a2905ae0088874820f0044083414f8022053a0b3c0111945058e0088d7682c300446f1415f802238120aec0110b99055e0088e0882ab00446ca4153802209f20a8c011193505260088148828f00441b04025802200920a2c02b06e20be46d8825f0d4619bc20d8cab0dc20c1c6938390827b06c4649411d86ee0472056c36b015a37ea09dc6af052617ac09bcb83088104b6197812b09ce06d4025837105f238f470786db0db207546918dcb0d9a1404281837d1cca125c24d86fd0bc623c2095cdbb1bd239b2092c1d31c1d048e1978530823f00ac763411d9a621d0a08dc01106ce1baa08ccdb10d4e3b7a08bc6a11b6104560088c2906c60e3c03d8313062212bc1e383b8822312545b1410f8bca39ec396410d86d63c0207bc1b1017903161b8833305f21cb47038ec7175a2c5436d86d90dba121c24d87271b961b3433d87090e1a0e7471382d1021e1bc4062841e81c31084070838b1a6d01ae03585f681eb10846fa40ed9be60f246ed8c5e81bb08441a140d585c221c2068cc2f0792317c186822e81970dc41998e3d1d8e2eb470386d90dba1624243816b0d9a19ec25182311dca0b4437f80c50979032627381291a461a4c35085051952051205ec1d70e9a324a05bce3f072902d620c806d082d02ce0e88181035610d2058c221044619a2048c1d71c85020665c8c4c80e7216442f830510b501c603e84311b9101b62cc86c680bf37cc03c8427002202a401a8d9701e210bc0888c89019203446b48237016d01566f48dc68077004421380a91b8210bc6a6836b006a36542228c7f08c2322470f8110804300444a58ebd0c3100761998c98803316341e189e8802735c45fe401185f60d2c1ac801d016a004400c8013080e192401d4013804215e400984fb0ad620cc01080190022162420088128027004400c80b300de0d6c1a5805500be147c28c82d902b21004203801280ab0bec00e89230032169c05a8c0b183d008600c801d016a0084039864d0c921fc2010c02104c2098c00c801100e210343ab4021803a0bec49b8073003a02d400c801102aa17ac20083f50032007405a863b06b2192c1a984670c9205dc23182fb05fa24e460689351842306c0108080807710046694021844a00642d38591030a16fc41d8055103e132426383d102bd004e0108013017a03b200cc0f50032007417d8a2a8033007417d82fd181a004417d82fd067e0dc400c8011065a007417d8093153239a41be4019803a0bec0368c1f003202440658011003a02d430f830105f60bf405887ad0f5e00ec1db857b0b361e1419f84bf02d609a4749805d026a1c4a058c019003a02d417d80b10a92153c2888c2105da304c00e835b05f603540fa82bf14550356008832d003a0bec73686db0d4236c45de40b181220d2c1ad8019086e146200cc091044a007405a82fb003201b402f409181220044009802119b602fa048c01d05f62bf2036c06d0022007427d82fb060232c401087a300260bf419f806f017a2bf2036c06d00e702c417d801d06b20d2c2228c1480e31ef4008406d8196177c036807101ea0374048407185f600740368937127607b406588410f56))) (q (ReplayFast.packedGroup 6 0x1160a1801114aa026c5118a2b14962c1423b8965008a072a031c01113b2050c00881f5026e046403180dd812e288a031c02b065e00441b882f900c6026c51088ff11fa257c7508ec30db61b6424f84990d8a1b3450788b901ba389a08cc01103ea046452a416f88f611dc528406392d2293c23b8062826f07d409b89d902de2c14515416f94aa259404d8a190166288a09bc13713b2025c52a8a230233046450c4137865e112c52a816f12c904861038a588023050c00e801081a301e406840cd89c237cc1e48c5f019a06a468140c9877619aa05dc4ef1a9500761b58923003a13ec09180c9009607d405d8121084e04dc01c83bd1cd623542238187996a06e209bcec11835048602583711d56373c3418c8b0cf61b645ac8e9f065a3b141c98201004e04846b740c9803a048c49181f5017604dc06481f703fa2c144bc40c9826e13ec0f5818700720ef47358cb5092a13ec1b580c9084e0a1c22381b989062aa2064c1bd004e0ccc5be8ea10db603245724187953202545f3417794ba024c4ba4137878235cc09b8b05131207ac5a7809514f104de1e08d731be613ec0e4809514e502ee1b580790842055c1c5847d1a6e13d427b8136809f055c1c58d37030d007600e80bb02ee2c9403c81611246013c57e83811d3d013e60d895b00720ef402784ab09621c5c11741a78392226a0c3c4f509ee2e0c39241778a4a07d40c380fa82372e0c44f40bb803a020c292811b0176080c1e08d73006a298c05080df960a2d6205dc34100960cbc7628c6d068200d41e0808314c6028407280df1bbe02ec1f2841308e603ec0fa411b81060f046b98df300ba02840e18b80803b05dc00e8203124607dc04988f7023626b200ec1770372007404a8a66803b011419981f502ee06e400e8c03183e0ef43928c6d08ee072a00ec05d1246028403c8161034e11dc00e41b983de06e41e08d7303ee024c4c441ef806a02545318abc837301741e08d73124602845c08d731be600d41b5816716b2046c02785111c75069e4ad811b183505de0fa8177034e06e20eac003157906e64bc809314cd069e29281ef00c505de1e083411ae605dc4c4809314f105de292806308e611ec23b844318e231b2065c02901962c5205bc1a911350046008814303aa02dc0bb81f5008e28e40d3419b8782066a0bbc17700960ccc7628c6f06822c9a05bc20b03ea084405b81f7013607fa0cdcdf30352138c1b5837105f23804239819b072d02de10581f506e206e410b80391d3e0ef4735832d092a02da10bc20b03ea08440fe81f683371b6c691819b083619aa109ca730126260a108c37103d61cb436d820d0136299c69184e305f20f046b9866b0836372c537420d95e60f046f98d7303520cc424a8c5f1691082e0fa8abf012a30140bb81eb804e3a520eac0110247048c0fa416d83da01a2008c143002205b463a81f500962c946f981a9017a2f720dac0f717b9061e1978371091e38f408f8d9f0db105b60a18011036a07d40b68187013228144d6418782ee07fc3a181eb0d0105b60fa892302da02640ea820b0132061a105c0fb08f627320b6c1f502da047402580f7176d05b60fa80fb08f611cc197804b1d8a0dac63c8d2f18dd03ee197804b1d8a00ac2f68d79004603ec36d86d90d8a322c366830706123154732849902da1af437784ca836b00440fa81b5041608340e18df3140a0ccc0958adc841b070c6f98a051601082e02e8209810602820dac33300963b140da42078136000a101c9c7160a307a08cc3710231004600881f5157a024c4e3809518ea2f740598c02803b0ccc6f7801c823f0dc4197811e83e7060471541e985be0b8c603414595162a446d88abe827f0dac03c8421071a051a00ec01d15e5004649181f5002204fc0ea814503d207cc23b820193822c1460d41f3924607540bb81f703fe07cc1968e9f03fb024c4d641f383e60e620f4c92303aa0dc4199804503d207f423b8bfd01662f5a0fec92303aa17cc1b581cb17ce24bc5b183bd095612c44ff41e983aa301474b867b0dba067c1c941d5890617cc1b581c30a9e3bcc28f82e71be210fa0a2c02b065e17cc1b581e903aa07f423b8bfd028a2f5a0fec32f090617cc1b58d790db61b1418383af1b260a1c20d8741168107a6015832f03d207f423b816f82de39b20fec05d065e0c0c24183711af2215c36d86d901ae1b1436688b91c4e0ebc1e7833f082107a6031819f88ee31ba09fc13f038637cc0f4809b14cd037603b80dc827f0044491819f027e07f423d8477183a2c144e241fd82ee07f40ffc9a9160a2f9a0fec8d103e71b6c0f5c6a11b62069e5de8b05134105de4e48b05184104fe0088371027e11ec23b81c7180e04645ed413f924600440cf8d790db61a840ea813f03e6301a09fc02b065e35e436d86c5060e0ebc18486e10dea1c8c350869302ee0b8c09f8093152104fe4d389990c0604a427684b30362069c31b86351bfa2b4c14b813e82ef36c40bb82e506d6267c301863512fe177c75941d582e227220cfc333008a07ac0cf847b08ee301c0598bda833f0ccc022819f03d60dc473681cb0db21b3471383cf03aa2d8c1de8af3125e12ac2588ad883ab075401d8b4883d730140e381ca833f07ac0cf81ef86e211dc0b78ede833f009c199837110ae35e436d86e10db21b740b786c50dea) (q (ReplayFast.packedGroup 6 0x51c27084f500c20334002817712362bfc08781fb160500760308b0500c203340428061019a109c1b5807906e202841c7814709ee0074056842700f20dac1c7814709c211bc0d483950db6348c0888500815b0a04213836b077a02b44ae887a803b018418c801c8047066c0114085884e0ef41174023810a008a079c685039e05fa042c08501e62edc0958c0481e7018404280cd041200b444d81a9084e0dac03c80f302ae0e2c2708371072a1b6c36c8d2308d2140c23f88a281e7012c7628bfd010b01840258ec5019a109c1b88ba5024a0e5436c8c8b0d9a021473280f9079e03cc3a2811d17b211f4235411d83062f5a086c4e10fdd041e0e78ae681db061454440c986d60c6406440cd800a2b4205fcd41166d008e0028b248023299c002c061111e0184002832d065e0ccc18c80111be630bc1e0898301ca232c6bf400580c2223c030836b06320324002806100460d045a6402380c2001401180cd017e065c1b882f91d421b6c5a48b35185e03b46e5840908360432066c06106d60c640648023017e248c002819b00c224c45f48c2f18be065c61480ed095e1c5c204810c817f01740664023817e01840838099063200140088023169102fe08380990126001453881070132001405f8b351242247c0964107800a041c04a8980820f01841b5831901920282066c19b00c20dac18c806901931c6c01e40bf800a066c030836b017e0324657898a819326bc04c8be8817f00140cd80611cc202fc04c8a9300963b141a08bfe817f066c0308e6112e2012c7628560800b018444780611be606a406480bf0e5a1b6c691806f000a30bc1e48c5f01da125428385df1af9001603080c9017e1cb436d8d2306e20be40838005166d02fe002819b00c237cc1b5803500f2248c0cb8b5b185e0f2462f8c2901da12bc0ac80bf081202ac5e2892502d50326002806106e203240668395033a1b6c691806106e20be44bf810789ce372c20d83c10cd50336030819b000a03240cb898b0126008c54d40c9800a07b4030807906e2012c0648ba51c1e0e540e986db1a463b140ca8b3f168a033472b40c983362e02037c3190079008e617806f01d900160cd80611cc20dac03c8005084e017c0548d4d020e37042308444800b01841b5819b1be606a41b882f9019204740d284e71c7a1b6c36c8d230d42372c3668c91131a106c2e184970936177c3358445075e11cc5d680050002062c7148023063e087c2d1841c834b398453d411d80c2066c0258ec5174a0d0463640c983363984537806106d6248c0cd8079009604747628b431c7a1b6c691891d168a2cfc0ab838b01f6108427080c8833b2c14109419b9ada065e18c8010832b2d245d28b3680c30c6403041858d9229fa07dc38b01f5060e1c5847082f310ac0a3413780060dc409b83970e5a11cc23b89ab133626c427381d105be171435489830daa1c7c6c2413780062d6c4478b2481971b8435680cb0006300c4d4820d1809032e00180cb05be04dc56e85c5160104de447813700ee2cda065c2df019504de0cd8b5c8197000c5df85c5026d018601e80610196291a08cc0931531032e06583710232012c0bc8185065a0ccc26e89bd092a060c0d24185819604640bc83670e362fe45d28bd282f3254c4ab8c1502f22f4c0c280991379061629280c482f330541978bf9174a2b840258ec506e20e5436c8c8b17a2373c7588b3c818b00a40624119819604640bc8333032e26f20bcc36700f20dc417c8923156625641c7809517a62fe41ca86db1a46372c648841b092a051c695885c8233032c27d8119156503ee21584f7028d032e6b68c6680c300f407d8061148e032c559817918d1060e4288bd282f30d9c0ca871b17f1032e5598c1518d20cbc0958bd280c300f407d8a4700c2319c52f833d030901860658d6d183e0cbc030412f92e62a2a065c0cb156631a44de8c15013204745fc40cb889604d40658c148243048451640fb807a03ec0978a4681b7036c001414380523b0a09bc003184904be0978179012a050c1b3813682f3060c097c13518ce31841b68477012626f40d58c15096a05e207dc03d148e04bc1b380fb030713ec6348207182904be07d812f0287024c4de412f812a04bc09bcc6917f22c6c2718d3f092a06ec4fa412f89f604667308c1481f703ec491811902470db41b38c1e82330e3403d8c15006e319c4ac81c51a9212d40ce83b51a5a0f0c0978d4f028d03ee049844b026a032c4de40e184b2094c0848d38807b050c008804503ea038408c802714560ef450d8a4b08ee215c06b89e7007a1d444fe404786d2011a070c12301c1036e0f680da81c3248c52981f506d203ec239847b08ee295c525860f0d7e152407a80e11a42198a07dc3690a4a03ec4ec804782ce109c4fe40458022050c023804480c704ac50c404780c607d409b8047023104de0318a5503ea2764053811903d6288a031c32f00c6295406c818280c70cbc27d8a55040e03644e74045828600440318045010635ec5154063808a00440318142823f28046a689ea80c7294c025832f1d8a292c1b4832f00960dc4491842103ea295408e811f092a2444511847d1cee295c23d8e6d0046123c37086d9075e1bd4645843f18aa177c293837a808b018c0a18011026e07d400889d90286004402281b9866604665158b0512c9) (ReplayFast.packedGroup 6 0x3a400f80471aaa16540ba8afd004e0cd45fc818100df2dd4559401f89de012c074807906da35ac00689230046007c2f7819905e22fe40c080d518d5011e1c384d1092604c4037401f870e38e421885f91aaa184426884930c26150c00f808d01dd004e01383350d2a3b0c009400d8096248c03c838709de152c71c836d038635ac779815d0a3a164c2fc8047012a298c237801b001a02bc2c983871c7235542458e491a0a184c07580d301dd032e19b8365070e13bc71c807d00c6356c28c8313061e00342ca832709a23552025c0db009501ce211842516b236b4508406180863b12015c3cf08ad008e01580930045016e0058c2c804727f40158023148d00ae015805b019624345b9405b98a200ae065802b00b6243453c405b956600ae02d80cb09de03cc1b680790a66106c04c80f5121a058408581f51d562df4015805300e60cb446783cf00c21bdc36f8a0680e73a8476186db092a1b1405d830703d20bc41d7833b00e503d65bc80cb09de03cc1b680790a66106c04c805302c62fe463080ff08ee03d4731832d119e0f3c03086fb0d0e390c0e78bd281eb03cc1b681630196318427780790a66106c02986d90da601841e7833b119d037e19d8cf280b7032c02d890d01bd016e07989230196016c60a406186ee03fc23b845880b713bc1b680790a6600b41c380f500b60e1c19c8323190d016e277836d00f214cc016838700a60ce4467805b078a0f8c03040f59d760ce41918dae81e7032c06dca47121a27f2066cc891d01032e0058c2d00162a9c00580cb01160ddc5f88bc9039e0b7c04f8079186a058461d80ff1cf1032e00580c5813228da052c1cf1c8a1b62045c08b172206b45c4408b836206dc5d8404b801628da023c4ef071609bc0a3402386d2109c0b3400b8016011c0e180c51be63be4065400b801635b4023400b818a00141b4800b0096109c0b380a106d2109c0b389d502c6017c011405d86d208f42ce85f5088d012e0028b72801703240418369019a058c0508005160a360c02e81f518a60014005802b15ed002e0258075000a0be407f8dcf0d022b7c09481cf0016022c0528dec819b08241b4800509de03340ab8079147d03360028b71000a2c145a980ff1b9e1a0c0258075000a0be4596802b01963604052866d02522cea065c0051595008e0118a60819300145fa40c5800a314205cc0f310fd02be2ba84330ad212fa055c0ab015210ca037c1e30a85018e03e8daf028d01860998025075602ba02ec1ad036e2e2a023c005147d01160d68a148047024c4f1401d97ce000c5484007876a0c42002c01d000e011c02284e300c2008c1b18303000a259405c89e70e5a317c1e486db092a089a022c0450045011e0118b0500c1008e003801d000a032c0314007800a2764002800700ba00140308023160a028a022c0cd00c1008e00289d90046011407a84fb000e01bc09a8005065e081c0018a4f021e11dc0238ea0808b03d400380050046011402ec09b14a90116003800502420cbc0038061000a38f436d801d018a01141e080e51b06017470a841b0e8227ba02ec05d02de15640f482f1118e234c460884f07de101c466814111b5031600280a2808b00144f3401d800e0072011c007000a008c27d8a5513b2081c5154023800a001c030892313b211f4210807b02420e341b481f11a6e051c6b3825d07662292003c061000a001c1818023008a02e60258a4b03723b12022c00700c201bc0b280051222008c030806f000e30a44918371008a295c72886d90d9a39944fe83cf0171008e0028061000e0d8c4ec838f0222279a003c005063205ec0118005000e012c7628a4a808f1b6c36c86dd0d8a1b3433d80da8047001418c817b0716011c002831902f6001e0118005000e276404b8371072a1b6436680fd0a4a00144858a2b143203144b24007800a276400380050191008e0038022817310841b1807d02a22614457404780c2108423e80b8800f0184037800506d2011c04180071a76027a023c005008e2762088c15f13f9011e0308005008d043e04d806a81eb001451540bb86d2152405d40cd80de00145b48a5281970c640bd40c9800628aa05fc4f302f102b62768890810f1c8c0ad8a1680d725a404b89da808b1afc07a80f9079e345c6e7403d89063382011c00514a5007652a800580c203240024011877a2354241806b088d001618c8005003a004468a401d803a001418c803d00220cbc6b68c1e803b001400e8011065e04640258083000a0044011832f06e2052c68780868023004400240238632007401e80931ada0184002801d160a0cbc60f832f15320184491832f06d601e41b8804b1d82008c5ab842102ae0e2c07d84e109ea02fc3408c8b1a461b641cb804501c211cc5c740458376140a011c04b1d820cbc030842706d6008c14384450b2a0ecc2ef80451a8234944c64045924e05445dd402388e611f477f8bba803b00141978333135a00461968e9f00c10016008800515e5004602280930022008c1b883950dc21ab400e4045808a004403081971ada02840658136808b01840228d6d08de06a4008800506e22d8c24a8b25072a1b6c6918c911b3a2f7a022c01106320112042cb05014100760978abe8023007404980230021007603080cd032e00dc44d81a906d635b400e8023084e01e4050838f0006)))) (q (q (ReplayFast.packedGroup 6 0x37e30f81e906d2002c06f8b770c06034c5a540df86d2187c005894316ee180c46f40d38c3e237c30d861d1bee034a02ec08d0082187c00582e301b6070c06f8603012a0da400581c3128637cc56584270e36006c02e8c3d19123a0444582ab1155037e6f98b1681b7010451f409b879e1314194408d98a2010630f800b008207b41728005011a180c06f848501360bc407e88df0c3a3a2472f87530da22ce204dc48503da002c17880fd11be187472f88610da23bc2046c0410136002c079808d0126281c37086ad05ca2c9c6f981a9038a036c0fc40f380820b9404d81ed08ea187c0058129090a0bc4050802d140e1b8435680f310c2042c02f889b035230dc0838a6a81e703fc53e805f14d502b66fb86150baa051a04dc04103da0dcc0468005013e026c50386e10e4603cc301802b015a284a079c1ed05ca027c03d800506d211d430f800b14760e2406682f10146280419d8427118623040a383f107ce03cc6fb850b11cd033630f8128813701040f6800b013e001408e8a2e811b01040f684750c3e01ae24281288083187c005811906d20104035807f80163012035c60305e207a446f861b0c3a37dc67a8943048a1464365808c8083010404a804101ea04641b4861f001601ac30182e30136070403f8e6711bd026e08c80f5008201ac04d861f0016180c1b489431126180c17188df012e0dcc23a83970db61b840158215040a1b1437a896110e6226445c86350c6e03a40b48585027219fa020c11906d2187c00580410132070c6f989430222180c17180cd11be344408988528223070c6f9809906e611d41cb86d9191629ac756897a808304641b4861f0016047c02081c1022201fe30d861d1bee01fc67a82450a323b54046c2e301190446301820f05c6237a06fc47500df187c088404186d2187c30184750016250c1b983970dc21bd417186350bbe147c76584e111ca0dcc00283970dc20274391852d0a52131402080df13a5010676081d7008201bc509411f86e611d44ed83971d8203fc371804100861a444b482e3024e035c4f5811f140200bc62e8c891bb202a4090c14f1c6a358a07ac11908ea187c00581210c0603d4096812b05e207a446f861d1cbe1b445a4412d80162a3407f82f103d204a44308e5f019903d60058119024203d404d8095023b0dcc23a811d144d03d600581190242180c1b4861f01ea070c4a182e3019a03e474e80ca81eb180c23a861f13a203fc17180f5019a01fc72f8860819b21ac06688de80d7020c005806b01d212545008dd913d504865178beb038637cc593411988ea187c005848502420464094c2f103d2234a08cc4750c3e0464094412b88ea187c0958beb0c0607a407a412b88ea187c08c8095145d048623a861f025604640908bfa825711d430f8119182d04a604a8a54824304844df8099149104861b984751cde1b646458ead156904761cb802b8712015c301837308ea1b640158a410da6073426287531c620caa08cc6030223239403f8cf501df03bc65640d399ea091406986cb0a3103f60f681d101fa3a2446f8b9b03da07440f2889880570e2402b847506fe180c37086d914821c8c36984c516c20cac1a2802a821f04a425440fd913201fc44a40f591ca01fc4694019803227c2079c8d9060a231a006c00d01e618cc31588e881e7003446f862711b503260648bf0804300842b3807d028d03be30d8615048a159467e40eb8902243a074c3350285036e6b889c881ab187c632406d8b5a01b200fc389003d01361b481f080330cf400c404b997a0132005c00b1ada012a069c2e1011903462d485d50aee0e9c1d18414808f011c6328479189d032e5ab80ff14e502ae47080ab11c502ee23b8bf6815f2394471862511a502ae31088e4811b22c4453829711b901ce067802480df0cac1f7832680b716b4775404798ca316a011c057008e3932006c8e511c218a4469400b801a002c02d401399ce0342006c00d009613bc456800b16e50036628800b8016004c5b3800b0026012c006803b160d004e0fa804b001a008c00984ef115a2622023c3e90655004e27783870096248c006804700de01e41b68d6b115a095c009406f809601e41b68d6b09de00344568cbd1246004e009833500e5004e025800d12ce004c025807909de00344568923008e05845a78181036e2df423b81e91a79004e025800d09de22b45ac83a9035202ec24a8923008e01e40b08012808f01e41b68d6b070e0584277854b0386323471c83a914ee134472540218bb60a12006c1f50016003461a401f80ae39341f7832a801b008c4de8b7900460034050804b003e0db41c3892309de32f40318d0c803f007c2a4804b001a008c010804700de2bf2023c335004e011a037ca4d03522a646118bbd17ce0ddc02182e10171011e0d0806e8043012c03c836d1ad6248c58d8cbd00ae0e1c0108d5511ae39241fb83e905610086218842d015600d46b4818d1b4a250200fc01f001a008c050401f801a012c03c836d1ad613bc491801f092a032c21680210b26166c2cc851f0d1a06a40098afc8043012c02b8023001a01e41b68d6b070e13bc71c8923003e066424a80cb085a355424588d71c9234142a1854107d20fdc1f1802107ea0ac40ef823d04fe18fc28f81a900262be200fc04b12460034065838709de38e403c836d1ad6) (q (ReplayFast.packedGroup 6 0x109c22380110e3615bc25d403f8e36298c01f40b7800a3a7c1968039020e02dc5554107800a3a7c19680431d8a041c61f83411615041e01c80b7816e3c12065c00f124603dc0658123020e00d45ac8a990212010c7608afa820f03dc60a40cb81ee305454c80cb16ba042402f8b268197010c1b580cb0e36041c084c42704b60dac1c283df08fa0f6c43c8d371b6e0902065c37701c2032c5568c8b0db2380c46841079d82041a070c36b00f20e141ef842101c2063c02381470e920b5c441810904aa136207bc0391b520d9c6d38b1a806b00d4531871b184a03dc54d403f836a07d2007c00f1456048452380c11b520cdc508803f11ae002c25d83bd06c63acc4fe41218182291c38e89d900863b04525406193b20184525409d86d20e2403d8421017e051c278847d07be2e0c45282d4801f003c515404788fa218a007c0c1013a01ec4918389197a291c753800f06c636a419b8a11077a011c01f8e4d1186122c3a98d4507c612ec1278a0a801f36a419b8a11077a003c2588d5e808f0cdc02340318b5a00c2081ca1914aa040c4ec411f805608aa012c025029a11ba08eca250056288208cc0051371044e00589c68223320425b8070821f04f44cf406386460d94258806280430a142ec8020800f0cdc00340639ace018a085c6db1a4631ec50c40f79732010c07b8bbe820f2a5c5cb8bbb008602f2081c04303ae394a05ec1b3017904060028bec810b0dcc04240fd9516074455f40f380163112075c0051811039e0a281f481cb074c0e78bcc81c72e945e340df839e074c5ea40c9800a311205ccdbf17e101ce6df80c0802f0c9400b8072815f0d7407589e08153001451d408586ee2aea02dc0051819008e00280391b522fc2004c08500b6002400a8c07004600145f88367066e02bc03e40858012021400a8bf8801300545f38009002a2fd423b80a9002a016c0648bf9180e02e457940d381222eca05cc33b090603946d08df3133a23ac72040a9803a03fc6f589a880bb3c0c222405b802a288a018c5ab0651008e5fa801580ba034c60f805d01a62d6406f805b0062034c00a805d0cee028400280a906d6039c57a842706d601e41c48147090607ec143848d0045016e05180318062024c06f8005002a00c4491836b0012034c02e84770172016c54f8eff1785016e241805b03ce052c44b40a9997a24ca018c0f301be034c00a805d013e2d6403d8923000a00c42138a27197a277c6a680a9085e04040718c8481e703cc04980d300ba28aa079c09f005a069c00a40df80ba304c069c0df03aa03cc06980df0012271c19a806081eb00a443b40f381be0754004801501a6037c63b8923046a03341b5805b18ea015623b805481df001455340df80d2037c06980150012000c50386e10d5a0014553833b037623140be8d7f14cd037e06980df001211dc77f8be081bf002400a800301a6120c23b80ff10d21ca416f88d281a7005411a800316e6017c589405b80a6120c15b838700b604ea00ac01518cd015602a88d0802b017400a8c1481732a5477f8bb8802b31440048003002a2aca037c005144d017605c806f00ba03360028c42817302e40378337078a2c9205cca5300df0334582806f019a02e402e800906e60cf426e849508ee22fc0028bc680df02e401c8da9019a02e402e800908ee0dcc1b38ebb092a22fc0dd8ee3125601bc5ea40cd8172017400480cd01a60dcc5b1849508ee22fc06dc0051791034e02e80cd01a3001461a40cd814202e404380a101720d9c0578da7165102e602e80b90183001451b40b9814600cc6d48a46816b3bfc50c40af80f60cdc01f8313062212dc01740ab80a60e941d082bb004900be65e82290712015c4618e4d1c5e0f9c1f6848b005e02d202ec05d18a2316c1de8483050e2dca037c3671d460ed419c83c51d7613fc01c8079056e01bc040405d98a20d8c62d83bd090637e44fe404181ae0302004cbfd18da314c02e800918362704001833501562ada004ca4b00ba314c60d8003156e0ddc630804117ae0b7c27381cf0172078400481a30d5502ae5d28bd6810f0cdc03ec4dd110239342458cb280df32040298599119e01c4035c05307da033c0a48e1c80bb292c1b38c53000a30ec6d38b1e808f28446198e4c808306a40c4402f82ba0f9c32e85d301a2051a00cc61f00de00bc3008019015500be30f80ef015d007e30f8041005e007c02e804716e235b401d8b10808f011c035405d803e00bc020805d00fa021c4478d6d15e22b8c0878ad6810f11ec03e8041010e234437086ad12e62cfa043c02f00822d3203ec01f00ba01040058b7f111e2c8a02ec02f0c3e121423d80cc803f010451e802f0082187c23d800500ba0dd40948a21146a027c115801f0dc21314043405d8082002c527402f805e01740e18df306d2010430f807d084e1c6c00d8c3d012a342464482cf043a08ec34482e311120aac453407d838637cc567402f8082314c02e80410016034c03e8a2918de27940548dd91a9a03e424a837505c611ec002822b146a1b8c348812701ae02344b18097005e014c6448120811b00a404640d3808227ea046c3351d8d0176020805d0386293458c405d948a010630f800b008202341b4805d01b60bc40f480df1ada023c01d8b170c06034c576408f884e0da40b9801b014230f4081808f02a9) (ReplayFast.packedGroup 6 0xae00881ed01420e2465e801103da00ac010836d00f2248c01f8427011e051c28684f109e62e0c759403f804235b400d897f002225f41ba869f1b6213143378e4d0dc20142015c01b137900a6767815a8043351c008401f9392006e00d80290042007c01f81ed01420014005894900f20da44918bcd00560dbc1bc8421027e02fc278811b009900ae0d68005066a002c1ca86e10d5a23140c08d6d1741006e01480210036007a014c021003e001419a800b147639b437086ad0055006e6b684fb066a39b437087230d5a1b6c1ba8029175a023400281ed05ee022c00d81f3171100f60028a328057002c0028a3b12e6284a010c04f008a35b40228389005600fc00f8335007a011c020800b038e2b6c010839880830da40148335001601846f981c7035234a41cc83af0db61b74349867b00822cc2023ccbd007e248c023403d807a007c015800b1dc20cd400583950dc21ab46b8845317bd00f6491803f00960e2401583690016018401e837316fd00f601e803e808f002c04e404581b200ae027801f007e00ac6b68045035237cc0d681b715a9011619a8e6d0dc21ab4023404183023a5c020806480570cd400f8e6d00520dd45d683af011a125401f8045035206b465e89230016027450b802b143a17cc76d889e808b007c1ba808d066a39b437087230db600a45d684fb05ee006c50c403f808a35b400f803f036e06b45c64045803e011401f404f909a007a01fc03f001631a200dc6a11b62006a01fc335003e39b4370872306ea023436d8029175a13ec17b803f17a6006e2c4807709da006c1ce834680371a8403b81d11d92006a01fc335007d011e6b888c4807f39b4010c6e10d5a07ca00dc01b09d20d1c296852b0b8e121c6a1401b8b42168c2974011809e00fc00f800500b2018c1b5871b002200ec4bb4011809e018c01f8059003e003c4918011115a13841b5871b022604246ae81f5037a22f44e04011809e018c01f8059003e003c491809506d61c6c181803b003600440108069132e25ac4c78047132101a60de849d12f6138c6ce88bd0e2225b4653810e8043272c4d1899512e2270c0d88d8880370dac38d84270386006c0788dc11a120b3c14280210aca15bc65b4063803e2592023c0ff008e281a030c4270161016600f8988809f007c4de40478db2322c048403f9352007e01f800f00d2013c007803f0016011c1818c070ab2007a027c03f0016011c021804f001e00f60148335175a0ebc01e4047807e02840278059027e13cc278803f08420da400580051246011c496847d009a2e0c6f34059807e028a023c04f0016248c023404f807e2fe2021c37506e6300201fc03f012a010a026c421027e0e340264043807e018c007892300860304027800b00b229540058e2502de39bc525802b14ad01660278cbd1cee12540748a4a809f0da4005807b08420e340a38e19009b11f4026825d1a6e359a025c00b008f32f404e40438182003c031803f0086294c49189e700520cd452580e91d42357436d86c5060e0ebc02589fc80870304529803f014e29540ee8753020a27f201fc06300c200fc02181c31be6299a021c03f008e018400783350606013c0df80590085013e007806300c2011c01f836b0e3637cc0274059950203a2027ca6914ca035c52d404381da2ae201fc04700c2018c00783350086013c0e18df31d8a01640058ad7164600fc571404f8086011c0308063001e0cd47628c6d009e06fc070404f9be6013c02cc0371135013e02183351d8a2c840658ad6808f013c491806300c210841b5807900b211f400280bd1a6e030c075804701dd030e0088aaa817b0e2c1c28aaa80b3149400880ee809f248c0318061009e070c6f9800b08fa004405e842106d6006c6e08aa0809f003c03180610186248c210836b00f211f402780c6808f11f42108bcb0a7a016402340c7800a0dac0088c4901961c6c5d040c3800a248c29280c300220d045844061818e003c19a806081b3002c52a40c793b2001407b800f00c6295451b8047031e183c07c8a5708f637aa061c4e306ea0cd473686e10e462cac36c8c8b01b2010c07a80c70ce2383c55680c304ce076c0ec8c8e81ef003c19a8e6d0db2322c292810280c7291c04a806281af12740744063948e003c5598b1b00860cd40318b7906ee00a419a8a4301f210f455680d70d022eac15840e183ea032e1bb8335093a1a942ee86c31956322c36e8d8e80c73b14630403f80861352011c38900ae0dac03c813f07be011c0a9832b0ba6134c27c400f8046003c5f34023807e003c011401780c6005a05bc4fb010d00fe00780a28047008c0078bf880230424070400f801e26b40078119001e004401c8da9137900464b2800f801e004401f80b70196001457a40eb86d601e40ab80fb08fa13d45c18286819703ac1b5871b000a00ec5a840b7816e0d9c00580d1077a2d8c05e8427050e111c38d8186817b001456440b7800a02dc04a8aa6816f001402180d1185e2cbc1968ec506822d9201fc00f01ee305457e836b0e3600ec5ac403580720d9c1c38337000e137419181108023003c04a800f0196004401a8005152900d6075836b000a00fc01a8af4807f0014607804301d60dac38d8b95017a2ee2008c0d116c6125400280b7154e2d8c008800516d6010c01c8367007d00461de8367140a))) (q (ReplayFast.packedGroup 6 0x82011ca4b00aa288a009c6db0dc21a843568012804300745c98e73172600845c3401d8022001c000809901b10046003809906ee00741cb86d9191600446df8a191496008607f8090803b001c04c8477018236fc52540038dc21b6439186d308b6000a00dc00501e60002004c0d90003002400e80071b7e006c0008c6d17ba281c07f80a4803b0004066401b8002006c60140098012001c6e680011579006e00380990002294a004c0010012307a00bc36b1561003e07f80d2801b2cc402f8ada800714a404d845c80030004004800700063734006800f002e008400e8ab3000a2a9c48c8a070dc21ab436d8d231246001c01681e114f2006c01240218002000c006800f002e11dc0108bf91dfe2f4a010c007001e373400b847700423bfc572805f168100860038dcd15e6017c5a74017801e001c6e68ab717fa06ec0118bd6802b2bc402f8b4c801b001c0018dcd0002003452589d908ee02d2006ca23000e00340c880c11b42279a006c00d0006391c0fa810b140d00360008a4a800700040038015001a024c00b84770005005e0048a970376008c5dd4015801a00240078be6801b0024515400380120ba2000c007001a000400a80031b7e3bbc080800501c62a8a000c001001a006401380031246001c00b8dbf000a245c0758a74802f248c00380211b7e01e41b5815709ea10841c580fb08fa34dc5c18eb50bbe036c0d781cf131a005c3884027800e36fc00280070012396c5dc8be50046024c54a4023839e00c2000c007001a00046df8023004e000c017800503762aac0728bcd0063078400b86a8805f008c00380051b7e2fca013c007001200146df8c0e8047001c6df8021002a000c002836b084206ec23e8023150e25cc3558d2300b9008e0028bc912e632743544021800e36fc002834115d500560038dbf00290006003800d1b7e00240548005143e289c48089030006274c4dd8000803301cc003400d801a004200bcc8b194e24fc729401580b600260038009160a024c5234009800e005c00c80150012248c04f83871a6a134402983390062233c019807906ce137444084b7015601b403883c500d500660048007070e34d42688339002a002c019808106ce027a00bc005000e2c1461a4015800e02645238b05000d00260038b05000a002461a4013826a022c6498bb103a639d2008c005018a001a007c099000d002600380331246002400b8c69001a003c63080551565003e00480070672003c6c68aee80130024633400f9c5a001a004c011001a003c27d801301761554004861f17f62fdc54784850c0603fc4348e5d11c9004e00380991492001c04c800d002229144eb80ff1ba6281a008c00f09f6001c04b8093001a010c2aa80bb072e0474004400f83da003c04f81ed001e0044006808509f6001c19c84dd0aaa1254004861f01aa12141cb86db1a46325c2ef80188023003c0f6809f001a003c04281ed09f6001c19c84dd092a155400480d5117e2f52007c007012600347128007067200340498e4d098a292450a88f300522342006cdbf000f001c008800f1359001e0038005001e26e2003c03b066e32f4007800709f6003447a896500fa00e408a89bc801b003c0068964801f00840088005002a303400a8011001e00144a28947005e2d8c24a8367002601e400384fb004630a40338bc90376139c45f88bd08f630ec62380af02ad008e00a802f16c61254008800f000a001c6b881f5004e008a017c01501a1008e34b8bc8802b00ec0088015182a0dac49b8cbd00ae004c03c800f000e008c6b880370a7a306c50386db16b2348c00dc8ad04b6006c1df89e080470dac00980790022003c00389930d5a14f43708a07183500560118057155e0d9c01c801300f20cdc6d380350029008e05b80068027004c0088005181a00bc01180070022003c5b1849503763a7c1968f04805f004c06840238192004e008800f03da0284017800709f6004400781ed0aaa003401180090026047c60d400d8022003c00381ed09f60032017c03b000e13ec008800f03da003460a401380223082006c38900ae155403c803906ce3a9c19b8311062600244618e4d1c5e0f0c1f3802f186635140568753048e3a040064007800a001c4dc8005000e310c0088005000e002c01e803f0082303c4a4801316150106022803f801600140038c45007a00440078007007e2da4020403d800a001c0058c45007a01166b68044807b001c01e40458022003c003804183ea00140598bc8807f001c008806e800f00ec01f8007138d00fe01089230016010400380111359001e003803a804b03f40e9801f839e2f7a003c01f004200e4022805700f6248c008800f007e011c0038337006a0f1400ac4dd1186033c012400786ce00e402b8389197a01ec49181ed0aaa005430f80ad066e001c26e8e4d110232046a28e2f02ba2e6c4734047808a007c0438020808b007c491800b0042010601c8017866e230c1ee8d8b06ca015c1c4807b002e0c4a01fcea7003d00ee008884d001d007e00f8011183d007e00f8d6d002228aa00fc011183e0044007800b03ea30840598bbc803704344564011803605b4008400183a601d4002837505ee39b40928887127a1b8400080490e463b1c5d683830936125c266839d179d006e00d8005003e26e2015cd6d0075007e015800b003d) (q (ReplayFast.packedGroup 4 0x1c0018170800b001c0048093001a001c0048375000a286451b8dbf0676292c7268a07098a00a2006c0070012024c00380dd0013000400680091ada000400381ed0006002c0078dbf156e281c36d86a101cd003e0028003154d00360018007032600264ec80038002000c6b680090002000c6b68011000e03046df80228007000c006800f002a0ddc00983970db2322c1bb80010016318c07f80df01110056000800b08ee318a006c00f00060ddc009800d002a0e5c37086ad0002002c00f8e74802b0004005819e801b003c00180830002002c0068a0c8027000c00e807f0001003e00180071b7e006a001c0030026003c00a805503a639d435586a11b622f4200ac00f03a6004c00180071b7e001473a86ab022e2f1a007c003003a0ddc00a80bb072e1b64645800f003a000c009801506ee02ec1cb86db0d4204f45da4015800e36fc08040138006001c0108055002636fc5d34013800600145ce400386ee000400181d300aa07d4009801505be06dc73c8b1f00563aaa00ac0130682001c6df8005160d004e00180550032292a001c001003a00141bb80070042288c012801300a60cec00a847701fe281c00186db0c061a84603813d0be6120c00b8b40802b020c00a4013800a2fbc0098a06804b02e40034021803a00140038b911b7e) (ReplayFast.packedGroup 1 0x6001c00083c11ae60012000c0011625001e0008c50800b00045b94003947e000600280010016295400280010016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23065 : (runProg 6 (evenMask 217) (s23065,get4 s23065 0) p23065).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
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
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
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
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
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
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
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
  have Z4537 := (m.poolC true [31, 55] [4] 0 0 (by decide))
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
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 20] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 45] [58] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6659 := (m.poolC false [45, 51] [58] 0 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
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
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h14 h16 h30 h38 h52 h56 h72 h80 h85 h94 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u13 := (R u30 (R u16 (R u14 Z674 14) 16) 30)
  have u10 := (R u30 (R u16 (R u14 Z683 14) 16) 30)
  have u6 := (R u30 (R u16 (R u14 Z685 14) 16) 30)
  have u46 := (R u30 (R u16 (R u14 Z687 14) 16) 30)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s23065 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4572,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u72 Z1233 72),(R (R Z6930 u6 6) u13 13),(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R u108 Z2263 108),Z7680,(R u108 Z2263 108),(R u108 Z2263 108)⟩,Z3211⟩,⟨⟨(R Z298 u78 78),Z5443,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1447,(R (R Z7091 u52 52) u116 116),Z1447,Z1447⟩,(R u108 Z2467 108),Z3384⟩,⟨⟨Z761,(R Z6065 u6 6),Z761,Z761⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z7255 u10 10),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R (R Z2776 u38 38) u56 56),Z3776⟩,⟨⟨Z1001,(R Z6767 u13 13),Z1001,Z1001⟩,⟨(R u37 Z1973 37),(R (R (R Z7392 u13 13) u52 52) u116 116),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u57 Z2950 57),Z4248⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4640,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z6977 u6 6),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u101 Z2304 101),(R (R Z7764 u52 52) u116 116),(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3265⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u104 104),Z5596,(R (R (R u72 Z404 72) u80 80) u104 104),(R (R (R u72 Z404 72) u80 80) u104 104)⟩,⟨(R u30 (R u14 Z1512 14) 30),(R Z7137 u104 104),(R u30 (R u14 Z1512 14) 30),(R u30 (R u14 Z1512 14) 30)⟩,(R Z2562 u52 52),Z3519⟩,⟨⟨(R u16 (R u14 Z790 14) 16),(R Z6247 u13 13),(R u16 (R u14 Z790 14) 16),(R u16 (R u14 Z790 14) 16)⟩,⟨Z1788,(R Z7284 u10 10),Z1788,Z1788⟩,Z2804,Z3823⟩,⟨⟨Z1063,(R (R (R Z6814 u52 52) u85 85) u116 116),Z1063,Z1063⟩,⟨(R u121 Z2093 121),Z7537,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u57 (R u27 Z3012 27) 57),Z4324⟩⟩,⟨⟨⟨Z88,(R Z4712 u56 56),Z88,Z88⟩,⟨(R u27 Z1377 27),(R (R Z7013 u6 6) u104 104),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2377 u78 78),Z7790,(R Z2377 u78 78),(R Z2377 u78 78)⟩,Z3295⟩,⟨⟨(R Z511 u78 78),(R Z5713 u56 56),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u27 Z1571 27),Z7171,(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2592,Z3620⟩,⟨⟨Z905,(R Z6579 u46 46),Z905,Z905⟩,⟨(R u37 Z1878 37),(R (R (R (R Z7328 u13 13) u52 52) u85 85) u116 116),(R u37 Z1878 37),(R u37 Z1878 37)⟩,Z2853,Z3868⟩,⟨⟨Z1134,(R (R Z6874 u52 52) u116 116),Z1134,Z1134⟩,⟨(R u108 Z2156 108),(R Z7595 u85 85),(R u108 Z2156 108),(R u108 Z2156 108)⟩,(R u57 Z3106 57),Z4424⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z5264 u56 56),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u27 Z1399 27),(R (R Z7045 u10 10) u104 104),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2417,(R (R (R Z7833 u46 46) u52 52) u116 116),Z2417,Z2417⟩,Z3313⟩,⟨⟨(R u108 Z600 108),(R Z5847 u56 56),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u30 Z1621 30),(R (R (R Z7221 u10 10) u46 46) u85 85),(R u30 Z1621 30),(R u30 Z1621 30)⟩,Z2700,Z3694⟩,⟨⟨Z932,(R Z6722 u6 6),Z932,Z932⟩,⟨(R u101 Z1904 101),(R (R Z7362 u13 13) u104 104),(R u101 Z1904 101),(R u101 Z1904 101)⟩,(R u57 Z2929 57),Z4088⟩,⟨⟨Z1194,(R (R Z6908 u6 6) u10 10),Z1194,Z1194⟩,⟨(R u108 Z2203 108),(R (R (R Z7629 u52 52) u85 85) u116 116),(R u108 Z2203 108),(R u108 Z2203 108)⟩,Z3160,Z4512⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4588,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u72 Z1237 72),(R (R (R Z6955 u6 6) u52 52) u116 116),(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨(R u108 Z2267 108),(R Z7735 u46 46),(R u108 Z2267 108),(R u108 Z2267 108)⟩,Z3234⟩,⟨⟨(R Z324 u8 8),(R Z5460 u56 56),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R (R Z1498 u85 85) u94 94),(R Z7102 u85 85),(R (R Z1498 u85 85) u94 94),(R (R Z1498 u85 85) u94 94)⟩,(R u57 Z2499 57),Z3432⟩,⟨⟨(R Z771 u80 80),(R Z6084 u6 6),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1735 u38 38),(R Z7262 u10 10),(R Z1735 u38 38),(R Z1735 u38 38)⟩,Z2781,Z3786⟩,⟨⟨(R Z1013 u52 52),(R (R (R Z6775 u13 13) u52 52) u116 116),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u101 Z1997 101),(R Z7492 u85 85),(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u57 Z2954 57),Z4264⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4660 u56 56),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z6996 u6 6),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2313 101),(R (R Z7770 u46 46) u104 104),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3271⟩,⟨⟨(R u65 Z437 65),Z5605,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u30 (R u14 Z1516 14) 30),Z7142,(R u30 (R u14 Z1516 14) 30),(R u30 (R u14 Z1516 14) 30)⟩,(R Z2567 u52 52),Z3545⟩,⟨⟨(R u1 Z836 1),(R Z6416 u85 85),(R u1 Z836 1),(R u1 Z836 1)⟩,⟨Z1815,(R (R (R Z7289 u10 10) u52 52) u116 116),Z1815,Z1815⟩,(R Z2827 u56 56),Z3835⟩,⟨⟨Z1095,(R (R Z6825 u52 52) u116 116),Z1095,Z1095⟩,⟨(R u121 Z2106 121),(R (R (R Z7553 u46 46) u52 52) u116 116),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 (R u91 Z3038 91) 121),Z4352⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4728,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u91 Z1381 91),(R (R Z7025 u6 6) u46 46),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2381 u78 78),Z7794,(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3301⟩,⟨⟨(R u91 Z544 91),Z5723,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1585 91),(R (R Z7179 u10 10) u13 13),(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2613,Z3639⟩,⟨⟨Z913,Z6596,Z913,Z913⟩,⟨(R u101 Z1889 101),(R Z7333 u13 13),(R u101 Z1889 101),(R u101 Z1889 101)⟩,Z2887,Z3881⟩,⟨⟨(R (R Z1143 u85 85) u94 94),(R (R Z6879 u52 52) u116 116),(R (R Z1143 u85 85) u94 94),(R (R Z1143 u85 85) u94 94)⟩,⟨Z2161,(R (R (R Z7601 u52 52) u85 85) u116 116),Z2161,Z2161⟩,(R u57 Z3118 57),Z4444⟩⟩,⟨⟨⟨(R u72 Z172 72),(R Z5294 u56 56),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u27 Z1403 27),(R Z7050 u10 10),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2430,(R (R (R Z7838 u46 46) u52 52) u116 116),Z2430,Z2430⟩,Z3317⟩,⟨⟨(R Z612 u80 80),(R Z5870 u56 56),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1650,(R Z7228 u10 10),Z1650,Z1650⟩,(R u37 Z2712 37),Z3713⟩,⟨⟨(R u27 Z941 27),(R Z6729 u6 6),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1939 101),(R Z7367 u13 13),(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R u121 Z2933 121),Z4104⟩,⟨⟨(R Z1198 u85 85),(R (R Z6914 u6 6) u10 10),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u108 Z2251 108),Z7649,(R u108 Z2251 108),(R u108 Z2251 108)⟩,Z3186,Z4528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4604,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1242,(R (R Z6961 u6 6) u85 85),Z1242,Z1242⟩,⟨(R u108 Z2271 108),Z7740,(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3246⟩,⟨⟨Z352,(R Z5490 u56 56),Z352,Z352⟩,⟨(R u30 Z1504 30),(R (R Z7114 u52 52) u116 116),(R u30 Z1504 30),(R u30 Z1504 30)⟩,(R u121 Z2532 121),Z3475⟩,⟨⟨(R Z775 u80 80),(R (R (R Z6088 u6 6) u52 52) u116 116),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1760,(R (R Z7267 u10 10) u104 104),Z1760,Z1760⟩,Z2792,Z3810⟩,⟨⟨Z1027,Z6801,Z1027,Z1027⟩,⟨(R (R Z2032 u38 38) u56 56),Z7503,(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,(R u121 Z2976 121),Z4292⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4676,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1347,(R (R Z7001 u6 6) u104 104),Z1347,Z1347⟩,⟨(R u101 Z2322 101),(R Z7774 u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3280⟩,⟨⟨Z488,(R Z5659 u56 56),Z488,Z488⟩,⟨(R u30 (R u14 Z1520 14) 30),(R Z7147 u104 104),(R u30 (R u14 Z1520 14) 30),(R u30 (R u14 Z1520 14) 30)⟩,Z2584,Z3564⟩,⟨⟨(R u65 Z872 65),Z6484,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1822,(R Z7318 u13 13),Z1822,Z1822⟩,Z2833,Z3858⟩,⟨⟨(R u30 Z1100 30),Z6846,(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨(R (R (R Z2140 u10 10) u44 44) u46 46),(R Z7569 u85 85),(R (R (R Z2140 u10 10) u44 44) u46 46),(R (R (R Z2140 u10 10) u44 44) u46 46)⟩,(R (R Z3073 u44 44) u52 52),Z4368⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5010,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u91 Z1388 91),(R Z7030 u6 6),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2392,(R (R (R (R Z7804 u46 46) u52 52) u104 104) u116 116),Z2392,Z2392⟩,Z3305⟩,⟨⟨(R u91 Z555 91),Z5732,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1592 91),(R (R (R (R Z7184 u10 10) u13 13) u52 52) u116 116),(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2632,Z3661⟩,⟨⟨Z920,(R (R (R Z6616 u52 52) u104 104) u116 116),Z920,Z920⟩,⟨(R u101 Z1893 101),(R Z7353 u13 13),(R u101 Z1893 101),(R u101 Z1893 101)⟩,(R (R Z2906 u104 104) u116 116),Z3888⟩,⟨⟨Z1152,(R Z6891 u6 6),Z1152,Z1152⟩,⟨Z2181,(R (R Z7618 u46 46) u85 85),Z2181,Z2181⟩,(R u121 Z3138 121),Z4464⟩⟩,⟨⟨⟨(R u72 Z186 72),(R Z5369 u56 56),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u91 Z1423 91),(R Z7056 u13 13),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2434,(R (R Z7845 u52 52) u116 116),Z2434,Z2434⟩,Z3327⟩,⟨⟨(R Z666 u78 78),(R Z6005 u46 46),(R Z666 u78 78),(R Z666 u78 78)⟩,⟨(R (R Z1656 u80 80) u94 94),(R Z7233 u10 10),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,(R u101 Z2732 101),Z3722⟩,⟨⟨(R u91 Z971 91),Z6745,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1959 37),(R (R Z7372 u13 13) u104 104),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u121 Z2940 121),Z4120⟩,⟨⟨Z1206,(R (R Z6920 u6 6) u13 13),Z1206,Z1206⟩,⟨(R u108 Z2255 108),(R (R Z7656 u52 52) u116 116),(R u108 Z2255 108),(R u108 Z2255 108)⟩,Z3196,(R Z4540 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4620,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u72 Z1246 72),(R (R (R (R Z6967 u6 6) u52 52) u85 85) u116 116),(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨(R u108 Z2275 108),(R Z7758 u46 46),(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3260⟩,⟨⟨(R u72 Z391 72),(R Z5583 u56 56),(R u72 Z391 72),(R u72 Z391 72)⟩,⟨(R u30 (R u14 Z1508 14) 30),(R (R Z7133 u52 52) u116 116),(R u30 (R u14 Z1508 14) 30),(R u30 (R u14 Z1508 14) 30)⟩,Z2551,Z3508⟩,⟨⟨(R u16 Z783 16),(R (R Z6156 u52 52) u116 116),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1765,(R (R Z7278 u10 10) u46 46),Z1765,Z1765⟩,Z2800,Z3816⟩,⟨⟨(R Z1038 u116 116),(R Z6806 u85 85),(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),Z7528,(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,(R u121 Z2980 121),Z4308⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4692,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1356 u94 94),(R Z7006 u6 6),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2366,(R Z7786 u46 46),Z2366,Z2366⟩,(R Z3290 u56 56)⟩,⟨⟨(R Z507 u78 78),(R Z5704 u56 56),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u27 Z1560 27),Z7164,(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R Z2588 u116 116),Z3578⟩,⟨⟨Z896,(R (R Z6555 u52 52) u116 116),Z896,Z896⟩,⟨Z1848,(R (R Z7323 u13 13) u85 85),Z1848,Z1848⟩,Z2840,Z3862⟩,⟨⟨Z1108,(R (R Z6852 u52 52) u116 116),Z1108,Z1108⟩,⟨Z2148,(R Z7588 u85 85),Z2148,Z2148⟩,(R u108 Z3090 108),Z4400⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5258,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u91 Z1392 91),(R Z7034 u6 6),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2404,(R (R (R Z7813 u52 52) u104 104) u116 116),Z2404,Z2404⟩,Z3309⟩,⟨⟨(R u16 Z570 16),(R Z5739 u56 56),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1606,(R (R (R Z7211 u10 10) u52 52) u116 116),Z1606,Z1606⟩,(R Z2642 u116 116),Z3689⟩,⟨⟨Z927,(R (R (R Z6660 u46 46) u52 52) u116 116),Z927,Z927⟩,⟨(R u101 Z1898 101),(R (R (R Z7358 u13 13) u52 52) u116 116),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R (R Z2910 u104 104) u116 116),Z4072⟩,⟨⟨Z1167,(R (R (R Z6897 u6 6) u52 52) u116 116),Z1167,Z1167⟩,⟨(R Z2195 u44 44),(R Z7625 u85 85),(R Z2195 u44 44),(R Z2195 u44 44)⟩,(R u121 Z3149 121),Z4492⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z5431,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u91 Z1427 91),(R (R (R Z7064 u13 13) u52 52) u116 116),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u16 Z2445 16),(R (R Z7851 u52 52) u116 116),(R u16 Z2445 16),(R u16 Z2445 16)⟩,Z3352⟩,⟨⟨Z724,(R Z6032 u6 6),Z724,Z724⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z7251 u10 10) u46 46),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R Z2748 u85 85),Z3756⟩,⟨⟨(R u91 Z982 91),(R (R (R Z6760 u10 10) u52 52) u116 116),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1969 37),(R (R (R (R Z7384 u13 13) u46 46) u52 52) u116 116),(R u37 Z1969 37),(R u37 Z1969 37)⟩,Z2946,Z4220⟩,⟨⟨(R (R Z1227 u8 8) u56 56),(R (R (R Z6926 u6 6) u13 13) u46 46),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u108 Z2259 108),(R (R (R Z7674 u46 46) u52 52) u116 116),(R u108 Z2259 108),(R u108 Z2259 108)⟩,(R Z3207 u94 94),Z4556⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4576 u56 56),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1234,(R (R Z6946 u6 6) u85 85),Z1234,Z1234⟩,⟨(R u108 Z2264 108),(R (R Z7682 u52 52) u116 116),(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3219⟩,⟨⟨Z300,Z5447,Z300,Z300⟩,⟨(R (R Z1494 u85 85) u94 94),Z7094,(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,(R u108 Z2473 108),Z3385⟩,⟨⟨Z764,(R Z6067 u6 6),Z764,Z764⟩,⟨Z1712,(R Z7256 u10 10),Z1712,Z1712⟩,(R (R Z2777 u38 38) u56 56),Z3780⟩,⟨⟨Z1003,(R Z6769 u13 13),Z1003,Z1003⟩,⟨(R u37 Z1974 37),(R (R (R Z7393 u13 13) u52 52) u116 116),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u57 Z2951 57),Z4252⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4644,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R (R Z6978 u6 6) u52 52) u116 116),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u101 Z2307 101),(R (R Z7765 u52 52) u116 116),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3267⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u104 104),Z5598,(R (R (R u72 Z405 72) u80 80) u104 104),(R (R (R u72 Z405 72) u80 80) u104 104)⟩,⟨(R u30 Z1513 30),(R Z7139 u46 46),(R u30 Z1513 30),(R u30 Z1513 30)⟩,(R Z2563 u52 52),Z3521⟩,⟨⟨(R u16 (R u14 Z793 14) 16),(R (R (R Z6278 u13 13) u52 52) u116 116),(R u16 (R u14 Z793 14) 16),(R u16 (R u14 Z793 14) 16)⟩,⟨Z1812,(R Z7285 u10 10),Z1812,Z1812⟩,Z2805,Z3824⟩,⟨⟨Z1065,(R Z6815 u85 85),Z1065,Z1065⟩,⟨(R u121 Z2096 121),Z7538,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u57 (R u27 Z3014 27) 57),Z4328⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4716 u56 56),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u91 Z1378 91),(R (R Z7014 u6 6) u104 104),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2378 u78 78),(R (R Z7791 u52 52) u116 116),(R Z2378 u78 78),(R Z2378 u78 78)⟩,Z3298⟩,⟨⟨(R u27 Z518 27),Z5714,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1572 27),Z7172,(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R Z2593 u116 116),Z3632⟩,⟨⟨Z906,(R Z6580 u46 46),Z906,Z906⟩,⟨(R u37 Z1880 37),(R (R Z7329 u13 13) u85 85),(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2855,Z3874⟩,⟨⟨Z1137,Z6875,Z1137,Z1137⟩,⟨(R u108 Z2157 108),(R Z7596 u85 85),(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u57 Z3111 57),Z4428⟩⟩,⟨⟨⟨(R Z164 u8 8),Z5265,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u27 Z1400 27),(R (R Z7047 u10 10) u46 46),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2418,(R Z7835 u46 46),Z2418,Z2418⟩,Z3314⟩,⟨⟨Z605,(R Z5848 u56 56),Z605,Z605⟩,⟨(R u30 (R u16 Z1622 16) 30),(R (R Z7222 u10 10) u85 85),(R u30 (R u16 Z1622 16) 30),(R u30 (R u16 Z1622 16) 30)⟩,(R u37 Z2703 37),Z3696⟩,⟨⟨Z933,(R Z6726 u6 6),Z933,Z933⟩,⟨(R u101 Z1936 101),(R (R Z7364 u13 13) u46 46),(R u101 Z1936 101),(R u101 Z1936 101)⟩,(R u121 Z2930 121),Z4092⟩,⟨⟨(R Z1195 u85 85),(R (R (R Z6909 u6 6) u10 10) u104 104),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u108 Z2205 108),(R Z7632 u85 85),(R u108 Z2205 108),(R u108 Z2205 108)⟩,(R u30 Z3167 30),Z4516⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4592,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1238,(R Z6956 u6 6),Z1238,Z1238⟩,⟨(R u108 Z2268 108),Z7736,(R u108 Z2268 108),(R u108 Z2268 108)⟩,Z3236⟩,⟨⟨Z326,Z5463,Z326,Z326⟩,⟨(R u30 Z1501 30),(R (R (R Z7103 u52 52) u85 85) u116 116),(R u30 Z1501 30),(R u30 Z1501 30)⟩,(R u121 Z2516 121),Z3437⟩,⟨⟨(R Z772 u80 80),(R (R (R Z6085 u6 6) u52 52) u116 116),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1737 u38 38),(R Z7263 u10 10),(R Z1737 u38 38),(R Z1737 u38 38)⟩,Z2784,Z3789⟩,⟨⟨(R Z1014 u52 52),(R Z6776 u13 13),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u101 Z1998 101),(R (R Z7493 u85 85) u104 104),(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u121 Z2973 121),Z4272⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4664,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R (R Z6997 u6 6) u52 52) u116 116),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2316 101),(R Z7771 u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3274⟩,⟨⟨(R u65 Z441 65),Z5607,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u30 (R u14 Z1517 14) 30),Z7143,(R u30 (R u14 Z1517 14) 30),(R u30 (R u14 Z1517 14) 30)⟩,Z2573,Z3546⟩,⟨⟨(R u1 Z842 1),(R (R Z6428 u46 46) u85 85),(R u1 Z842 1),(R u1 Z842 1)⟩,⟨Z1817,(R Z7292 u10 10),Z1817,Z1817⟩,(R Z2829 u56 56),Z3839⟩,⟨⟨Z1096,Z6843,Z1096,Z1096⟩,⟨(R u121 Z2109 121),(R (R Z7557 u52 52) u116 116),(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u121 (R u91 Z3040 91) 121),(R Z4356 u56 56)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4732,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u91 Z1382 91),(R (R (R Z7027 u6 6) u52 52) u116 116),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2382,Z7795,Z2382,Z2382⟩,Z3302⟩,⟨⟨(R u91 Z548 91),Z5725,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1586 91),(R (R (R Z7180 u10 10) u13 13) u104 104),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R Z2616 u52 52),Z3641⟩,⟨⟨Z914,Z6598,Z914,Z914⟩,⟨(R u101 Z1890 101),(R (R Z7335 u13 13) u104 104),(R u101 Z1890 101),(R u101 Z1890 101)⟩,Z2889,Z3882⟩,⟨⟨(R (R Z1145 u85 85) u94 94),Z6881,(R (R Z1145 u85 85) u94 94),(R (R Z1145 u85 85) u94 94)⟩,⟨Z2162,(R Z7602 u85 85),Z2162,Z2162⟩,(R u121 Z3132 121),Z4448⟩⟩,⟨⟨⟨(R u72 Z178 72),(R Z5309 u56 56),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R u27 Z1404 27),(R Z7051 u10 10),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2431,(R (R (R Z7839 u46 46) u52 52) u116 116),Z2431,Z2431⟩,Z3319⟩,⟨⟨Z656,(R Z5871 u56 56),Z656,Z656⟩,⟨(R (R Z1653 u80 80) u94 94),(R Z7229 u10 10),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,(R u37 Z2714 37),Z3716⟩,⟨⟨(R u27 Z945 27),Z6734,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1940 101),(R Z7368 u13 13),(R u101 Z1940 101),(R u101 Z1940 101)⟩,(R u121 Z2934 121),(R Z4108 u56 56)⟩,⟨⟨Z1199,(R (R Z6915 u6 6) u10 10),Z1199,Z1199⟩,⟨(R u108 Z2252 108),Z7650,(R u108 Z2252 108),(R u108 Z2252 108)⟩,Z3187,Z4532⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4608 u56 56),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u72 Z1243 72),(R (R Z6962 u6 6) u85 85),(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨(R u108 Z2272 108),(R (R (R Z7744 u52 52) u104 104) u116 116),(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3257⟩,⟨⟨(R u72 Z380 72),(R Z5505 u56 56),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u30 Z1505 30),Z7115,(R u30 Z1505 30),(R u30 Z1505 30)⟩,Z2537,Z3489⟩,⟨⟨(R u16 (R u14 Z778 14) 16),(R Z6092 u6 6),(R u16 (R u14 Z778 14) 16),(R u16 (R u14 Z778 14) 16)⟩,⟨Z1761,(R (R (R (R Z7268 u10 10) u52 52) u104 104) u116 116),Z1761,Z1761⟩,Z2794,Z3811⟩,⟨⟨Z1029,(R (R Z6802 u52 52) u116 116),Z1029,Z1029⟩,⟨(R (R Z2033 u8 8) u38 38),Z7507,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,(R u121 Z2977 121),Z4296⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4680 u56 56),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1353,(R (R Z7003 u6 6) u46 46),Z1353,Z1353⟩,⟨Z2325,(R Z7775 u104 104),Z2325,Z2325⟩,Z3283⟩,⟨⟨Z499,Z5660,Z499,Z499⟩,⟨(R u30 Z1522 30),(R (R (R Z7159 u46 46) u52 52) u116 116),(R u30 Z1522 30),(R u30 Z1522 30)⟩,Z2585,Z3572⟩,⟨⟨(R Z878 u85 85),Z6536,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1825,(R Z7319 u13 13),Z1825,Z1825⟩,Z2834,Z3859⟩,⟨⟨Z1102,Z6847,Z1102,Z1102⟩,⟨(R u108 Z2144 108),(R (R Z7572 u46 46) u85 85),(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R Z3074 u52 52),Z4380⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5053 u56 56),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u91 Z1389 91),(R (R (R Z7031 u6 6) u52 52) u116 116),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2394,(R (R (R Z7808 u52 52) u104 104) u116 116),Z2394,Z2394⟩,Z3306⟩,⟨⟨(R u91 Z557 91),(R Z5734 u56 56),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1596 91),(R (R Z7185 u10 10) u13 13),(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2636,Z3663⟩,⟨⟨Z922,(R (R (R Z6657 u46 46) u52 52) u116 116),Z922,Z922⟩,⟨(R u101 Z1894 101),(R (R Z7354 u13 13) u104 104),(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R Z2907 u116 116),Z3891⟩,⟨⟨Z1158,(R Z6892 u6 6),Z1158,Z1158⟩,⟨Z2188,(R (R (R (R Z7619 u46 46) u52 52) u85 85) u116 116),Z2188,Z2188⟩,(R u121 Z3142 121),Z4472⟩⟩,⟨⟨⟨Z191,(R Z5414 u56 56),Z191,Z191⟩,⟨(R u91 Z1424 91),(R Z7058 u13 13),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2435,Z7848,Z2435,Z2435⟩,Z3337⟩,⟨⟨(R Z668 u78 78),(R Z6007 u46 46),(R Z668 u78 78),(R Z668 u78 78)⟩,⟨(R Z1657 u80 80),(R (R (R Z7234 u10 10) u52 52) u116 116),(R Z1657 u80 80),(R Z1657 u80 80)⟩,(R u101 Z2734 101),Z3724⟩,⟨⟨(R u91 Z977 91),(R (R Z6751 u10 10) u85 85),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1960 37),(R (R (R (R Z7373 u13 13) u52 52) u104 104) u116 116),(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u121 Z2941 121),Z4208⟩,⟨⟨(R (R Z1224 u8 8) u56 56),(R (R Z6922 u6 6) u13 13),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u108 Z2256 108),Z7658,(R u108 Z2256 108),(R u108 Z2256 108)⟩,Z3198,Z4544⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4624,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u72 Z1247 72),(R (R Z6968 u6 6) u85 85),(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨Z2276,(R (R Z7759 u52 52) u116 116),Z2276,Z2276⟩,Z3262⟩,⟨⟨(R (R u72 Z400 72) u80 80),Z5587,(R (R u72 Z400 72) u80 80),(R (R u72 Z400 72) u80 80)⟩,⟨(R u30 Z1509 30),Z7134,(R u30 Z1509 30),(R u30 Z1509 30)⟩,Z2558,Z3512⟩,⟨⟨(R u16 Z784 16),(R Z6196 u10 10),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1773,(R (R (R (R Z7279 u10 10) u46 46) u52 52) u116 116),Z1773,Z1773⟩,Z2801,Z3817⟩,⟨⟨(R Z1040 u116 116),(R Z6808 u85 85),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u57 Z2067 57),Z7530,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 Z2981 121),Z4312⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4696 u56 56),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1357,(R Z7007 u6 6),Z1357,Z1357⟩,⟨Z2367,(R (R Z7787 u52 52) u116 116),Z2367,Z2367⟩,Z3291⟩,⟨⟨(R Z508 u78 78),Z5708,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u27 Z1565 27),Z7165,(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R Z2589 u116 116),Z3579⟩,⟨⟨Z898,(R (R Z6556 u52 52) u116 116),Z898,Z898⟩,⟨(R u108 Z1853 108),(R (R (R Z7324 u13 13) u85 85) u104 104),(R u108 Z1853 108),(R u108 Z1853 108)⟩,Z2841,Z3863⟩,⟨⟨(R u30 Z1110 30),(R (R (R Z6859 u52 52) u104 104) u116 116),(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨Z2150,(R Z7592 u85 85),Z2150,Z2150⟩,(R u108 Z3094 108),(R Z4408 u56 56)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5259,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u91 Z1393 91),(R Z7039 u10 10),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2406,(R (R (R Z7814 u52 52) u104 104) u116 116),Z2406,Z2406⟩,Z3310⟩,⟨⟨(R u16 Z582 16),(R Z5747 u56 56),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u30 Z1608 30),(R Z7213 u10 10),(R u30 Z1608 30),(R u30 Z1608 30)⟩,(R Z2644 u116 116),Z3690⟩,⟨⟨Z929,(R (R Z6676 u52 52) u116 116),Z929,Z929⟩,⟨(R u101 Z1899 101),(R Z7359 u13 13),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R (R Z2911 u104 104) u116 116),Z4076⟩,⟨⟨Z1168,(R Z6899 u6 6),Z1168,Z1168⟩,⟨(R u108 Z2197 108),(R Z7626 u85 85),(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R u121 Z3150 121),(R Z4500 u56 56)⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z5432,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u91 Z1428 91),(R Z7065 u13 13),(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R u16 Z2455 16),Z3353⟩,⟨⟨(R u16 Z729 16),(R Z6048 u6 6),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z7252 u10 10),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,Z2753,Z3757⟩,⟨⟨Z985,(R Z6762 u10 10),Z985,Z985⟩,⟨(R u37 Z1970 37),(R (R Z7385 u13 13) u46 46),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u57 Z2947 57),Z4224⟩,⟨⟨Z1229,(R (R Z6927 u6 6) u13 13),Z1229,Z1229⟩,⟨(R u108 Z2260 108),(R Z7676 u46 46),(R u108 Z2260 108),(R u108 Z2260 108)⟩,(R Z3208 u94 94),Z4560⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4580,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u72 Z1235 72),(R Z6949 u6 6),(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u108 Z2265 108),(R (R Z7683 u52 52) u116 116),(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3232⟩,⟨⟨(R Z322 u8 8),Z5451,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R (R Z1495 u85 85) u94 94),(R Z7097 u85 85),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,(R (R Z2485 u80 80) u104 104),Z3388⟩,⟨⟨Z765,(R Z6068 u6 6),Z765,Z765⟩,⟨Z1726,(R (R Z7257 u10 10) u104 104),Z1726,Z1726⟩,(R Z2778 u38 38),Z3783⟩,⟨⟨Z1006,(R Z6770 u13 13),Z1006,Z1006⟩,⟨(R u101 Z1995 101),(R Z7396 u13 13),(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u57 Z2952 57),Z4256⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4648,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z6980 u6 6),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2310 101),Z7766,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3268⟩,⟨⟨Z406,Z5601,Z406,Z406⟩,⟨(R u30 (R u14 Z1514 14) 30),Z7140,(R u30 (R u14 Z1514 14) 30),(R u30 (R u14 Z1514 14) 30)⟩,(R Z2564 u52 52),Z3524⟩,⟨⟨(R u16 Z796 16),(R Z6284 u13 13),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1813,(R (R (R Z7287 u10 10) u52 52) u116 116),Z1813,Z1813⟩,Z2806,Z3825⟩,⟨⟨Z1066,(R Z6816 u85 85),Z1066,Z1066⟩,⟨(R u121 Z2100 121),(R (R (R Z7542 u52 52) u104 104) u116 116),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u57 (R u27 Z3015 27) 57),Z4332⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4720 u56 56),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u91 Z1379 91),(R (R Z7022 u6 6) u46 46),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2379 u78 78),(R (R Z7792 u52 52) u116 116),(R Z2379 u78 78),(R Z2379 u78 78)⟩,Z3299⟩,⟨⟨(R u27 Z522 27),Z5718,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1580 91),(R (R Z7176 u10 10) u13 13),(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2594,Z3633⟩,⟨⟨Z908,(R (R Z6586 u52 52) u116 116),Z908,Z908⟩,⟨(R u37 Z1885 37),(R (R Z7330 u13 13) u85 85),(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2856,Z3875⟩,⟨⟨Z1140,Z6877,Z1140,Z1140⟩,⟨(R u108 Z2158 108),(R (R Z7597 u85 85) u104 104),(R u108 Z2158 108),(R u108 Z2158 108)⟩,(R u57 Z3112 57),Z4432⟩⟩,⟨⟨⟨(R Z166 u8 8),Z5266,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u27 Z1401 27),(R Z7048 u10 10),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2427,(R Z7836 u46 46),Z2427,Z2427⟩,Z3315⟩,⟨⟨(R u108 Z606 108),(R Z5849 u56 56),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u16 Z1626 16),(R (R (R (R Z7223 u10 10) u52 52) u85 85) u116 116),(R u16 Z1626 16),(R u16 Z1626 16)⟩,(R u37 Z2708 37),Z3708⟩,⟨⟨Z935,(R (R (R Z6727 u6 6) u52 52) u116 116),Z935,Z935⟩,⟨(R u101 Z1937 101),(R Z7365 u13 13),(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R u121 Z2931 121),Z4096⟩,⟨⟨(R Z1196 u85 85),(R (R Z6912 u6 6) u10 10),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2222,Z7643,Z2222,Z2222⟩,(R u30 Z3173 30),Z4520⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4596,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u72 Z1239 72),(R Z6957 u6 6),(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R u108 Z2269 108),(R (R Z7737 u52 52) u116 116),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3240⟩,⟨⟨(R u72 Z334 72),Z5467,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u30 Z1502 30),Z7108,(R u30 Z1502 30),(R u30 Z1502 30)⟩,(R u121 Z2525 121),Z3470⟩,⟨⟨(R Z773 u80 80),(R (R (R Z6086 u6 6) u52 52) u116 116),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1752,(R Z7264 u10 10),Z1752,Z1752⟩,Z2788,Z3791⟩,⟨⟨Z1016,(R Z6777 u13 13),Z1016,Z1016⟩,⟨(R u101 Z1999 101),(R (R Z7495 u46 46) u85 85),(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u121 Z2974 121),Z4276⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4668,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1307,(R Z6998 u6 6),Z1307,Z1307⟩,⟨(R u101 Z2317 101),(R (R (R Z7772 u52 52) u104 104) u116 116),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3276⟩,⟨⟨(R u65 Z450 65),(R Z5649 u56 56),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u30 Z1518 30),Z7144,(R u30 Z1518 30),(R u30 Z1518 30)⟩,Z2574,Z3550⟩,⟨⟨(R u65 Z859 65),Z6460,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1818,(R (R Z7312 u13 13) u104 104),Z1818,Z1818⟩,(R Z2830 u56 56),Z3840⟩,⟨⟨(R u30 Z1097 30),(R (R Z6844 u52 52) u116 116),(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨Z2112,(R (R Z7562 u52 52) u116 116),Z2112,Z2112⟩,(R u121 (R u91 Z3041 91) 121),Z4360⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5005,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u91 Z1383 91),(R Z7028 u6 6),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2388,Z7796,Z2388,Z2388⟩,Z3303⟩,⟨⟨(R u91 Z550 91),(R Z5728 u56 56),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1590 91),(R (R (R Z7182 u10 10) u13 13) u46 46),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R Z2618 u52 52),Z3642⟩,⟨⟨Z916,Z6600,Z916,Z916⟩,⟨(R u101 Z1891 101),(R Z7338 u13 13),(R u101 Z1891 101),(R u101 Z1891 101)⟩,Z2894,Z3883⟩,⟨⟨Z1148,Z6883,Z1148,Z1148⟩,⟨Z2168,(R Z7603 u85 85),Z2168,Z2168⟩,(R u121 Z3136 121),(R Z4456 u56 56)⟩⟩,⟨⟨⟨(R u72 Z184 72),Z5321,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u91 Z1421 91),(R Z7052 u10 10),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2432,(R (R Z7843 u52 52) u116 116),Z2432,Z2432⟩,Z3321⟩,⟨⟨Z660,Z5996,Z660,Z660⟩,⟨(R Z1654 u94 94),(R (R Z7230 u10 10) u104 104),(R Z1654 u94 94),(R Z1654 u94 94)⟩,(R u37 Z2716 37),Z3718⟩,⟨⟨(R u27 Z954 27),Z6743,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1941 101),(R Z7369 u13 13),(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u121 Z2935 121),Z4112⟩,⟨⟨Z1201,(R (R Z6918 u6 6) u13 13),Z1201,Z1201⟩,⟨(R u108 Z2253 108),(R Z7654 u46 46),(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3192,Z4536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4612,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u72 Z1244 72),(R (R (R Z6965 u6 6) u46 46) u85 85),(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u108 Z2273 108),(R (R (R Z7755 u46 46) u52 52) u116 116),(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3258⟩,⟨⟨(R u72 Z382 72),(R Z5538 u56 56),(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R u30 (R u14 Z1506 14) 30),Z7128,(R u30 (R u14 Z1506 14) 30),(R u30 (R u14 Z1506 14) 30)⟩,Z2541,Z3495⟩,⟨⟨(R u16 (R u14 Z780 14) 16),(R Z6096 u6 6),(R u16 (R u14 Z780 14) 16),(R u16 (R u14 Z780 14) 16)⟩,⟨Z1762,(R (R Z7269 u10 10) u104 104),Z1762,Z1762⟩,Z2796,Z3813⟩,⟨⟨Z1036,Z6803,Z1036,Z1036⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),Z7522,(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,(R u121 Z2978 121),(R Z4300 u56 56)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4684,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1354 u94 94),(R Z7004 u6 6),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2356,(R (R (R Z7783 u46 46) u52 52) u116 116),Z2356,Z2356⟩,(R Z3288 u56 56)⟩,⟨⟨Z501,Z5662,Z501,Z501⟩,⟨(R u27 Z1554 27),(R Z7161 u46 46),(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2586,Z3574⟩,⟨⟨Z883,(R (R Z6553 u52 52) u116 116),Z883,Z883⟩,⟨Z1831,(R (R Z7320 u13 13) u85 85),Z1831,Z1831⟩,Z2837,Z3860⟩,⟨⟨(R u30 Z1104 30),(R Z6850 u46 46),(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨(R u108 Z2145 108),(R Z7573 u85 85),(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R (R Z3076 u44 44) u52 52),Z4384⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5236,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u91 Z1390 91),(R (R (R Z7032 u6 6) u52 52) u116 116),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2401,(R Z7810 u104 104),Z2401,Z2401⟩,Z3307⟩,⟨⟨Z560,Z5736,Z560,Z560⟩,⟨(R u91 Z1597 91),(R (R Z7202 u10 10) u85 85),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2639,Z3668⟩,⟨⟨Z924,(R (R (R Z6658 u46 46) u52 52) u116 116),Z924,Z924⟩,⟨(R u101 Z1895 101),(R (R Z7356 u13 13) u46 46),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R (R Z2908 u104 104) u116 116),Z4056⟩,⟨⟨Z1160,(R (R Z6893 u6 6) u104 104),Z1160,Z1160⟩,⟨(R Z2193 u44 44),(R (R Z7621 u46 46) u85 85),(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R u121 Z3143 121),Z4476⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z5424,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u91 Z1425 91),(R Z7059 u13 13),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2443,(R (R Z7849 u52 52) u116 116),Z2443,Z2443⟩,Z3341⟩,⟨⟨(R Z669 u78 78),(R (R Z6014 u52 52) u116 116),(R Z669 u78 78),(R Z669 u78 78)⟩,⟨(R (R Z1658 u80 80) u94 94),(R Z7248 u10 10),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,(R u101 Z2738 101),Z3750⟩,⟨⟨(R u91 Z979 91),(R Z6754 u10 10),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1961 37),(R (R Z7374 u13 13) u104 104),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u121 Z2942 121),Z4212⟩,⟨⟨(R (R Z1225 u8 8) u56 56),(R (R Z6923 u6 6) u13 13),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u108 Z2257 108),(R (R (R Z7663 u52 52) u104 104) u116 116),(R u108 Z2257 108),(R u108 Z2257 108)⟩,Z3201,Z4548⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4628,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z6970 u6 6) u85 85),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u37 Z2287 37),Z7762,(R u37 Z2287 37),(R u37 Z2287 37)⟩,Z3263⟩,⟨⟨(R (R (R u72 Z401 72) u80 80) u104 104),Z5591,(R (R (R u72 Z401 72) u80 80) u104 104),(R (R (R u72 Z401 72) u80 80) u104 104)⟩,⟨(R u30 (R u14 Z1510 14) 30),Z7135,(R u30 (R u14 Z1510 14) 30),(R u30 (R u14 Z1510 14) 30)⟩,Z2560,Z3515⟩,⟨⟨(R u16 Z787 16),(R (R Z6244 u13 13) u85 85),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1786,(R (R Z7280 u10 10) u46 46),Z1786,Z1786⟩,Z2802,Z3818⟩,⟨⟨(R Z1041 u116 116),(R (R Z6812 u46 46) u85 85),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u57 Z2070 57),(R Z7533 u46 46),(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R u121 Z2982 121),Z4316⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4700,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1358 u94 94),(R (R Z7011 u6 6) u104 104),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2369,Z7788,Z2369,Z2369⟩,Z3292⟩,⟨⟨Z509,Z5709,Z509,Z509⟩,⟨(R u27 Z1566 27),(R (R Z7167 u52 52) u116 116),(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R Z2590 u116 116),Z3602⟩,⟨⟨Z901,(R Z6572 u104 104),Z901,Z901⟩,⟨(R u108 Z1859 108),(R (R (R Z7326 u13 13) u46 46) u85 85),(R u108 Z1859 108),(R u108 Z1859 108)⟩,Z2843,Z3864⟩,⟨⟨(R u30 Z1113 30),(R (R (R Z6870 u46 46) u52 52) u116 116),(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨(R u108 Z2154 108),(R (R (R Z7593 u52 52) u85 85) u116 116),(R u108 Z2154 108),(R u108 Z2154 108)⟩,(R Z3100 u116 116),Z4412⟩⟩,⟨⟨⟨Z141,Z5261,Z141,Z141⟩,⟨(R u27 Z1397 27),(R Z7043 u10 10),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2407,(R Z7815 u104 104),Z2407,Z2407⟩,Z3311⟩,⟨⟨(R (R Z589 u10 10) u44 44),(R Z5748 u56 56),(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨(R u30 Z1617 30),(R (R Z7217 u10 10) u85 85),(R u30 Z1617 30),(R u30 Z1617 30)⟩,(R Z2645 u116 116),Z3691⟩,⟨⟨Z930,(R (R Z6692 u52 52) u116 116),Z930,Z930⟩,⟨(R u101 Z1901 101),(R Z7360 u13 13),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u57 Z2916 57),Z4080⟩,⟨⟨Z1184,(R (R (R Z6901 u6 6) u10 10) u13 13),Z1184,Z1184⟩,⟨(R u108 Z2198 108),(R (R (R Z7627 u52 52) u85 85) u116 116),(R u108 Z2198 108),(R u108 Z2198 108)⟩,Z3155,Z4504⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z5436,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u91 Z1429 91),(R Z7066 u13 13),(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R u108 Z2462 108),Z3359⟩,⟨⟨(R u16 Z732 16),(R Z6053 u6 6),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R (R Z7253 u10 10) u52 52) u116 116),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2771,Z3763⟩,⟨⟨Z989,(R Z6765 u13 13),Z989,Z989⟩,⟨(R u37 Z1971 37),(R (R (R Z7388 u13 13) u52 52) u116 116),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u57 Z2948 57),Z4228⟩,⟨⟨(R u72 Z1230 72),(R (R (R (R Z6928 u6 6) u13 13) u52 52) u116 116),(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u108 Z2261 108),(R (R Z7678 u52 52) u116 116),(R u108 Z2261 108),(R u108 Z2261 108)⟩,(R Z3209 u94 94),Z4564⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4584,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1236,(R Z6950 u6 6),Z1236,Z1236⟩,⟨(R u108 Z2266 108),(R (R Z7684 u52 52) u116 116),(R u108 Z2266 108),(R u108 Z2266 108)⟩,Z3233⟩,⟨⟨(R Z323 u8 8),Z5457,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R Z1496 u94 94),(R Z7098 u85 85),(R Z1496 u94 94),(R Z1496 u94 94)⟩,(R u57 Z2490 57),Z3390⟩,⟨⟨Z766,(R (R Z6080 u6 6) u46 46),Z766,Z766⟩,⟨(R Z1734 u38 38),(R (R (R Z7261 u10 10) u52 52) u116 116),(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R (R Z2779 u38 38) u56 56),Z3784⟩,⟨⟨(R Z1011 u52 52),(R (R Z6771 u13 13) u104 104),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u101 Z1996 101),(R Z7489 u85 85),(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u57 Z2953 57),Z4260⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4652,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z6992 u6 6),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2311 101),Z7768,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3270⟩,⟨⟨(R u65 Z434 65),(R Z5604 u56 56),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u30 Z1515 30),(R (R Z7141 u52 52) u116 116),(R u30 Z1515 30),(R u30 Z1515 30)⟩,(R Z2565 u52 52),Z3525⟩,⟨⟨(R u16 (R Z802 u8 8) 16),(R Z6412 u85 85),(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨Z1814,(R (R (R Z7288 u10 10) u52 52) u116 116),Z1814,Z1814⟩,Z2824,Z3830⟩,⟨⟨Z1067,Z6824,Z1067,Z1067⟩,⟨(R u121 Z2102 121),(R Z7552 u46 46),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 (R u91 Z3029 91) 121),Z4348⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4724,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u91 Z1380 91),(R (R (R (R Z7023 u6 6) u46 46) u52 52) u116 116),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2380 u78 78),(R (R Z7793 u52 52) u116 116),(R Z2380 u78 78),(R Z2380 u78 78)⟩,Z3300⟩,⟨⟨(R u27 Z531 27),(R Z5721 u56 56),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1584 91),(R (R Z7178 u10 10) u13 13),(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2606,Z3635⟩,⟨⟨Z909,(R (R Z6588 u52 52) u116 116),Z909,Z909⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R Z7331 u13 13) u85 85),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,Z2858,Z3880⟩,⟨⟨(R (R Z1142 u85 85) u94 94),(R (R Z6878 u52 52) u116 116),(R (R Z1142 u85 85) u94 94),(R (R Z1142 u85 85) u94 94)⟩,⟨Z2160,(R (R Z7599 u46 46) u85 85),Z2160,Z2160⟩,(R u57 Z3117 57),Z4436⟩⟩,⟨⟨⟨(R Z167 u8 8),Z5267,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u27 Z1402 27),(R (R (R Z7049 u10 10) u52 52) u116 116),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2429,(R (R (R Z7837 u46 46) u52 52) u116 116),Z2429,Z2429⟩,Z3316⟩,⟨⟨(R u108 Z611 108),(R Z5869 u56 56),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1641,(R (R Z7225 u10 10) u85 85),Z1641,Z1641⟩,(R u37 Z2710 37),Z3712⟩,⟨⟨Z936,(R Z6728 u6 6),Z936,Z936⟩,⟨(R u101 Z1938 101),(R (R (R Z7366 u13 13) u52 52) u116 116),(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R u121 Z2932 121),Z4100⟩,⟨⟨(R Z1197 u85 85),(R (R (R (R Z6913 u6 6) u10 10) u52 52) u116 116),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u108 Z2250 108),(R (R Z7648 u52 52) u116 116),(R u108 Z2250 108),(R u108 Z2250 108)⟩,(R Z3179 u46 46),Z4524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4600,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u72 Z1241 72),(R (R Z6959 u6 6) u85 85),(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u108 Z2270 108),Z7739,(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3245⟩,⟨⟨(R u72 Z335 72),(R Z5477 u56 56),(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R u30 (R u14 Z1503 14) 30),(R Z7112 u46 46),(R u30 (R u14 Z1503 14) 30),(R u30 (R u14 Z1503 14) 30)⟩,(R u121 Z2529 121),Z3472⟩,⟨⟨(R Z774 u80 80),(R (R (R Z6087 u6 6) u52 52) u116 116),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1759,(R (R (R Z7266 u10 10) u46 46) u104 104),Z1759,Z1759⟩,Z2790,Z3792⟩,⟨⟨Z1026,(R Z6793 u85 85),Z1026,Z1026⟩,⟨(R u101 Z2000 101),(R (R (R Z7497 u52 52) u85 85) u116 116),(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u121 Z2975 121),Z4280⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4672,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1331 u10 10),(R Z6999 u6 6),(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u101 Z2320 101),(R Z7773 u104 104),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3277⟩,⟨⟨Z455,Z5656,Z455,Z455⟩,⟨(R u30 (R u14 Z1519 14) 30),(R (R Z7146 u46 46) u104 104),(R u30 (R u14 Z1519 14) 30),(R u30 (R u14 Z1519 14) 30)⟩,Z2577,Z3551⟩,⟨⟨(R u65 Z866 65),(R (R Z6480 u52 52) u116 116),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1819,(R (R (R Z7316 u13 13) u52 52) u116 116),Z1819,Z1819⟩,(R Z2831 u56 56),Z3854⟩,⟨⟨Z1099,Z6845,Z1099,Z1099⟩,⟨Z2117,(R Z7568 u85 85),Z2117,Z2117⟩,Z3052,Z4364⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5008 u56 56),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u91 Z1387 91),(R Z7029 u6 6),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2389,(R (R Z7803 u46 46) u104 104),Z2389,Z2389⟩,Z3304⟩,⟨⟨(R u91 Z554 91),Z5730,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1591 91),(R (R Z7183 u10 10) u13 13),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R Z2619 u52 52),Z3645⟩,⟨⟨Z918,(R (R (R Z6614 u52 52) u104 104) u116 116),Z918,Z918⟩,⟨(R u101 Z1892 101),(R (R (R Z7339 u13 13) u52 52) u116 116),(R u101 Z1892 101),(R u101 Z1892 101)⟩,Z2900,Z3884⟩,⟨⟨Z1151,(R Z6887 u6 6),Z1151,Z1151⟩,⟨Z2170,(R (R (R (R Z7608 u52 52) u85 85) u104 104) u116 116),Z2170,Z2170⟩,(R u121 Z3137 121),Z4460⟩⟩,⟨⟨⟨(R u72 Z185 72),Z5341,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u91 Z1422 91),(R (R Z7055 u13 13) u85 85),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2433,(R (R Z7844 u52 52) u116 116),Z2433,Z2433⟩,Z3326⟩,⟨⟨(R Z665 u78 78),(R Z6000 u104 104),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R (R Z1655 u80 80) u94 94),(R (R Z7232 u10 10) u46 46),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,(R u101 Z2729 101),Z3721⟩,⟨⟨(R u91 Z967 91),(R (R Z6744 u52 52) u116 116),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1958,(R (R (R Z7371 u13 13) u46 46) u104 104),Z1958,Z1958⟩,(R u121 Z2939 121),Z4116⟩,⟨⟨Z1202,(R (R (R Z6919 u6 6) u13 13) u85 85),Z1202,Z1202⟩,⟨(R u108 Z2254 108),Z7655,(R u108 Z2254 108),(R u108 Z2254 108)⟩,Z3195,(R Z4537 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4616,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1245,(R (R Z6966 u6 6) u85 85),Z1245,Z1245⟩,⟨(R u108 Z2274 108),(R Z7757 u46 46),(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3259⟩,⟨⟨(R u72 Z385 72),(R Z5568 u56 56),(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R u30 Z1507 30),Z7132,(R u30 Z1507 30),(R u30 Z1507 30)⟩,Z2547,Z3496⟩,⟨⟨(R u16 (R u14 Z781 14) 16),Z6136,(R u16 (R u14 Z781 14) 16),(R u16 (R u14 Z781 14) 16)⟩,⟨Z1763,(R (R Z7270 u10 10) u104 104),Z1763,Z1763⟩,Z2797,Z3814⟩,⟨⟨(R Z1037 u116 116),Z6804,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z7526,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,(R u121 Z2979 121),Z4304⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4688,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1355 u94 94),(R (R (R Z7005 u6 6) u52 52) u116 116),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2358,(R Z7784 u46 46),Z2358,Z2358⟩,(R Z3289 u56 56)⟩,⟨⟨(R Z506 u78 78),Z5696,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u27 Z1559 27),(R (R Z7163 u52 52) u116 116),(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2587,Z3577⟩,⟨⟨Z894,(R (R Z6554 u52 52) u116 116),Z894,Z894⟩,⟨(R u108 Z1846 108),(R (R Z7322 u13 13) u85 85),(R u108 Z1846 108),(R u108 Z1846 108)⟩,Z2839,Z3861⟩,⟨⟨(R u30 Z1106 30),Z6851,(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨(R u108 Z2147 108),(R (R (R Z7574 u52 52) u85 85) u116 116),(R u108 Z2147 108),(R u108 Z2147 108)⟩,(R (R Z3077 u44 44) u52 52),Z4388⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5247,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u91 Z1391 91),(R (R (R Z7033 u6 6) u52 52) u116 116),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2403,(R (R (R Z7812 u52 52) u104 104) u116 116),Z2403,Z2403⟩,Z3308⟩,⟨⟨Z565,Z5737,Z565,Z565⟩,⟨(R u91 Z1598 91),(R Z7210 u10 10),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R Z2641 u116 116),Z3670⟩,⟨⟨Z925,(R (R (R Z6659 u46 46) u52 52) u116 116),Z925,Z925⟩,⟨(R u101 Z1896 101),(R Z7357 u13 13),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R Z2909 u104 104),Z4060⟩,⟨⟨Z1164,(R (R Z6895 u6 6) u46 46),Z1164,Z1164⟩,⟨(R Z2194 u44 44),(R (R (R Z7623 u52 52) u85 85) u116 116),(R Z2194 u44 44),(R Z2194 u44 44)⟩,(R u121 Z3144 121),Z4488⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),(R Z5427 u56 56),(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨(R u91 Z1426 91),(R (R Z7060 u13 13) u104 104),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u16 Z2444 16),(R (R Z7850 u52 52) u116 116),(R u16 Z2444 16),(R u16 Z2444 16)⟩,Z3351⟩,⟨⟨Z670,(R (R Z6016 u52 52) u116 116),Z670,Z670⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z7249 u10 10) u104 104),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R u101 Z2740 101),Z3754⟩,⟨⟨(R u91 Z980 91),(R Z6755 u10 10),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1962 37),(R (R Z7375 u13 13) u104 104),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u121 Z2945 121),Z4216⟩,⟨⟨(R (R Z1226 u8 8) u56 56),(R (R (R Z6924 u6 6) u13 13) u104 104),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u108 Z2258 108),(R Z7673 u46 46),(R u108 Z2258 108),(R u108 Z2258 108)⟩,(R Z3206 u94 94),Z4552⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4636 u56 56),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z6973 u6 6),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u37 Z2290 37),(R (R Z7763 u52 52) u116 116),(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z3264⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u104 104),Z5595,(R (R (R u72 Z403 72) u80 80) u104 104),(R (R (R u72 Z403 72) u80 80) u104 104)⟩,⟨(R u30 Z1511 30),Z7136,(R u30 Z1511 30),(R u30 Z1511 30)⟩,Z2561,Z3517⟩,⟨⟨(R u16 (R u14 Z789 14) 16),(R Z6245 u13 13),(R u16 (R u14 Z789 14) 16),(R u16 (R u14 Z789 14) 16)⟩,⟨Z1787,(R (R (R Z7283 u10 10) u52 52) u116 116),Z1787,Z1787⟩,Z2803,Z3820⟩,⟨⟨Z1044,(R Z6813 u85 85),Z1044,Z1044⟩,⟨(R u57 Z2076 57),(R (R Z7535 u52 52) u116 116),(R u57 Z2076 57),(R u57 Z2076 57)⟩,(R u57 (R u27 Z3003 27) 57),Z4320⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4704,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u27 Z1371 27),(R (R (R (R Z7012 u6 6) u52 52) u104 104) u116 116),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2376,Z7789,Z2376,Z2376⟩,Z3294⟩,⟨⟨(R Z510 u78 78),Z5710,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u27 Z1570 27),(R (R Z7168 u52 52) u116 116),(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R Z2591 u116 116),Z3613⟩,⟨⟨Z904,(R Z6577 u46 46),Z904,Z904⟩,⟨(R (R Z1867 u104 104) u116 116),(R (R Z7327 u13 13) u85 85),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,Z2847,Z3866⟩,⟨⟨Z1133,(R Z6872 u46 46),Z1133,Z1133⟩,⟨(R u108 Z2155 108),(R Z7594 u85 85),(R u108 Z2155 108),(R u108 Z2155 108)⟩,Z3105,Z4416⟩⟩,⟨⟨⟨Z161,Z5262,Z161,Z161⟩,⟨(R u27 Z1398 27),(R Z7044 u10 10),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2414,(R Z7817 u104 104),Z2414,Z2414⟩,Z3312⟩,⟨⟨Z593,(R Z5749 u56 56),Z593,Z593⟩,⟨(R u30 (R u16 Z1620 16) 30),(R (R (R Z7219 u10 10) u85 85) u104 104),(R u30 (R u16 Z1620 16) 30),(R u30 (R u16 Z1620 16) 30)⟩,Z2646,Z3692⟩,⟨⟨Z931,(R Z6719 u6 6),Z931,Z931⟩,⟨(R u101 Z1902 101),(R Z7361 u13 13),(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u57 Z2926 57),Z4084⟩,⟨⟨Z1193,(R (R Z6907 u6 6) u10 10),Z1193,Z1193⟩,⟨(R u108 Z2201 108),(R (R (R Z7628 u52 52) u85 85) u116 116),(R u108 Z2201 108),(R u108 Z2201 108)⟩,Z3158,Z4508⟩⟩,⟨⟨⟨(R u72 Z289 72),Z5440,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1446,Z7090,Z1446,Z1446⟩,Z2464,Z3382⟩,⟨⟨(R u16 Z733 16),(R Z6055 u6 6),(R u16 Z733 16),(R u16 Z733 16)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z7254 u10 10),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R (R Z2774 u38 38) u56 56),Z3775⟩,⟨⟨Z995,(R (R Z6766 u13 13) u85 85),Z995,Z995⟩,⟨(R u37 Z1972 37),(R Z7390 u13 13),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u57 Z2949 57),Z4232⟩,⟨⟨Z1232,(R (R Z6929 u6 6) u13 13),Z1232,Z1232⟩,⟨(R u108 Z2262 108),Z7679,(R u108 Z2262 108),(R u108 Z2262 108)⟩,(R Z3210 u94 94),Z4568⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23065 ok23065)
