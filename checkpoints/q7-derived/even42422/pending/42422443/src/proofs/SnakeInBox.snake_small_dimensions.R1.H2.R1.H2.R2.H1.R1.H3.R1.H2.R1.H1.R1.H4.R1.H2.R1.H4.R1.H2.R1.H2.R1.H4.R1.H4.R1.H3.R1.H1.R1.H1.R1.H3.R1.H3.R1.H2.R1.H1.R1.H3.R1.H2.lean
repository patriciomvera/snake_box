import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s39588 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 70926889525345) (lf 846761397710192666) (lf 90119)) (node (lf 99517413499013) (lf 13423198254) (lf 99517413499013) (lf 99517413499013)) (node (lf 17114341567) (lf 9371954901322555981888) (lf 17114341567) (lf 17114341567)) (node (lf 1099008067021611172) (lf 1044957166320730163) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 918828892453707908) (lf 3408249) (lf 792723699739787300) (lf 918828892453707908)) (node (lf 1417261) (lf 7084360455804573614104) (lf 1417261) (lf 1417261)) (node (lf 1925325) (lf 630578718045208584) (lf 1925325) (lf 1925325)) (node (lf 68726792429613) (lf 7305703361494888349704) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 102815008792731) (lf 1144021519279570988) (lf 8191345264005464424508) (lf 102815008792731)) (node (lf 8855301943827497320616) (lf 8855473069064303984668) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 8053850136) (lf 1112518859862933518) (lf 8053850136) (lf 8053850136)) (node (lf 2056437) (lf 9445453618654073847820) (lf 2056437) (lf 2056437))) (node (node (lf 122606218076303) (lf 1135043458626453624) (lf 122606218076303) (lf 122606218076303)) (node (lf 94905178124558541550665754) (lf 954858790057263148) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8265145767599913156766) (lf 891809487940640816) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 17114816699) (lf 6936714440123032567822) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 9463472261) (lf 141304224751857) (lf 9445723842328297963546) (lf 9463472261)) (node (lf 15503515811) (lf 138550948364346) (lf 15503515811) (lf 15503515811)) (node (lf 96718788228420168508112928) (lf 1117010368754810966) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 62129454243941) (lf 7305541231908302716936) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 679955) (lf 13087522846) (lf 999889283538616356) (lf 679955)) (node (lf 11611185293) (lf 8412426952121298173980) (lf 11611185293) (lf 11611185293)) (node (lf 5436465167) (lf 1112510063367127048) (lf 5436465167) (lf 5436465167)) (node (lf 9298240007368016167116) (lf 8191246156226359771144) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 4093878299) (lf 1035935129162006586) (lf 9445723866517553774662) (lf 4093878299)) (node (lf 7852171301) (lf 8855473070163815612446) (lf 7852171301) (lf 7852171301)) (node (lf 16846151899) (lf 1112518860668239898) (lf 16846151899) (lf 16846151899)) (node (lf 8389599349) (lf 8707655913298387664908) (lf 8389599349) (lf 8389599349))) (node (node (lf 53330676293657) (lf 136349643374616) (lf 53330676293657) (lf 53330676293657)) (node (lf 68723570860077) (lf 1035937877001551916) (lf 68723570860077) (lf 68723570860077)) (node (lf 6510321745) (lf 1153019922709741616) (lf 6510321745) (lf 6510321745)) (node (lf 114852675792889672658288700) (lf 846754800640425998) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 11208351879) (lf 3375401) (lf 8191147090228696973344) (lf 11208351879)) (node (lf 97318121824421) (lf 15034122336) (lf 97318121824421) (lf 97318121824421)) (node (lf 9445602264933595545760) (lf 1117010369560117334) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 132506789404873) (lf 9445372551661757775880) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 5838725143) (lf 17047249022) (lf 8191201142220318539824) (lf 5838725143)) (node (lf 1433647) (lf 6641611578635998052380) (lf 1433647) (lf 1433647)) (node (lf 7516979281) (lf 76971183071244) (lf 7516979281) (lf 7516979281)) (node (lf 1974385) (lf 8707908112678497615880) (lf 1974385) (lf 1974385))) (node (node (lf 103914654638235) (lf 131954818703472) (lf 8560289170271767347292) (lf 103914654638235)) (node (lf 1564851) (lf 9297969753449839362088) (lf 1564851) (lf 1564851)) (node (lf 123709890928845) (lf 990890335050367008) (lf 123709890928845) (lf 123709890928845)) (node (lf 9298276040562678857908) (lf 1044912086343876620) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1008894837821505688) (lf 138548935098396) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 139101174472891) (lf 1026930677881012270) (lf 139101174472891) (lf 139101174472891)) (node (lf 1153045214564941984) (lf 108857020432435) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 139104664395965) (lf 1152999578523009038) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 900803497552822404) (lf 3440961) (lf 990879885126402080) (lf 900803497552822404)) (node (lf 6789194545579406164104) (lf 136354743648356) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8486466157489704943750) (lf 9298276029010826690656) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9150634525732254580904) (lf 720650712538939400) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 101715631349897) (lf 1144021518340046878) (lf 8560280138883256778800) (lf 101715631349897)) (node (lf 35737416605737) (lf 963880281889751068) (lf 35737416605737) (lf 35737416605737)) (node (lf 6376054855) (lf 1112477078420455438) (lf 6376054855) (lf 6376054855)) (node (lf 62129722499121) (lf 6936669403027247153164) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 18144022454287) (lf 1117015865977405536) (lf 18144022454287) (lf 18144022454287)) (node (lf 3825541145) (lf 1080973873006903336) (lf 3825541145) (lf 3825541145)) (node (lf 69825498701855) (lf 98417297195044) (lf 69825498701855) (lf 69825498701855)) (node (lf 1153058410315284712) (lf 6936669404126758780942) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 55528894308389) (lf 95668786282536) (lf 55528894308389) (lf 55528894308389)) (node (lf 9298023808194401697964) (lf 8855464075059188760628) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 7047258149) (lf 122057803939920) (lf 7047258149) (lf 7047258149)) (node (lf 1153061708849987774) (lf 8560009910810986151962) (lf 1153061708849987774) (lf 1153061708849987774))))) (node (node (node (node (lf 18692905713670) (lf 70926621089857) (lf 8707709964190497603610) (lf 18692905713670)) (node (lf 8412526040113757855906) (lf 102266661453876) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12819226783) (lf 9298276011418640646208) (lf 12819226783) (lf 12819226783)) (node (lf 7047274535) (lf 1062977063395098728) (lf 7047274535) (lf 7047274535))) (node (node (lf 351297264616030214) (lf 3539321) (lf 8707655926492527198244) (lf 351297264616030214)) (node (lf 33538393350157) (lf 963880281621315608) (lf 33538393350157) (lf 33538393350157)) (node (lf 1794243) (lf 806229004821676040) (lf 1794243) (lf 1794243)) (node (lf 558506284292014124) (lf 8560081958509419560968) (lf 558506284292014124) (lf 558506284292014124))) (node (node (lf 120409073901723) (lf 1116999921649516590) (lf 8560289152679581302844) (lf 120409073901723)) (node (lf 1080969475564863656) (lf 9372026939125384740892) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 8255152219) (lf 738675004706947098) (lf 8255152219) (lf 8255152219)) (node (lf 2056439) (lf 738667310071709708) (lf 2056439) (lf 2056439))) (node (node (lf 8191075032088930599054) (lf 86871619387416) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12819325083) (lf 8264952087519248678956) (lf 12819325083) (lf 12819325083)) (node (lf 9371950412022486253726) (lf 135801497845808) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 70926889607277) (lf 8560027918612425900046) (lf 70926889607277) (lf 70926889607277)))) (node (node (node (lf 1006706695) (lf 141303956250817) (lf 6493992592248802672672) (lf 1006706695)) (node (lf 1384489) (lf 136352327729216) (lf 1384489) (lf 1384489)) (node (lf 141300197744817) (lf 1144037464077221984) (lf 141300197744817) (lf 141300197744817)) (node (lf 66527500754985) (lf 8559919828922833928200) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 945853788618670227) (lf 13087703092) (lf 8191345250811324891172) (lf 945853788618670227)) (node (lf 15906218125) (lf 954855490448588828) (lf 15906218125) (lf 15906218125)) (node (lf 778319) (lf 1153057303420731400) (lf 778319) (lf 778319)) (node (lf 9298226494919463764140) (lf 990866690986868744) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 51131384569883) (lf 1144021520219095098) (lf 9445777909713082318918) (lf 51131384569883)) (node (lf 846777897163571364) (lf 900814494748737576) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1810525) (lf 792721498770374688) (lf 1810525) (lf 1810525)) (node (lf 8389566517) (lf 8117414146134136815628) (lf 8389566517) (lf 8389566517))) (node (node (lf 432380750814478360) (lf 92369446043676) (lf 432380750814478360) (lf 432380750814478360)) (node (lf 68723839311925) (lf 1080980470345105452) (lf 68723839311925) (lf 68723839311925)) (node (lf 53332555735073) (lf 103366106153020) (lf 53332555735073) (lf 53332555735073)) (node (lf 141304224768237) (lf 8707709957593427836942) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 1122313) (lf 3375413) (lf 7305757417884556427296) (lf 1122313)) (node (lf 128104984289447) (lf 16913170556) (lf 128104984289447) (lf 128104984289447)) (node (lf 1630403) (lf 1135030265627770976) (lf 1630403) (lf 1630403)) (node (lf 128108608430249) (lf 6936669400828223897608) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 14429659287) (lf 116561320017944) (lf 891809488611885104) (lf 14429659287)) (node (lf 11879702671) (lf 7084360458003596869660) (lf 11879702671) (lf 11879702671)) (node (lf 14295916691) (lf 990890333708189708) (lf 14295916691) (lf 14295916691)) (node (lf 7584194609) (lf 6493893502061884063756) (lf 7584194609) (lf 7584194609))) (node (node (lf 121508719730843) (lf 117661972848726) (lf 9445777921807710224476) (lf 121508719730843)) (node (lf 1564823) (lf 8264979106917989695528) (lf 1564823) (lf 1564823)) (node (lf 139103053717661) (lf 1044933530578911264) (lf 139103053717661) (lf 139103053717661)) (node (lf 974935) (lf 8560280119092047478796) (lf 974935) (lf 974935))) (node (node (lf 1008911880453062808) (lf 98966650126366) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 139100906021037) (lf 8264979113515059462196) (lf 139100906021037) (lf 139100906021037)) (node (lf 7181492323) (lf 990900781685899334) (lf 7181492323) (lf 7181492323)) (node (lf 9445872513900345000124) (lf 9445723835731228196878) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 900812294652502148) (lf 3490139) (lf 1153009474127659040) (lf 900812294652502148)) (node (lf 8560118009301034123400) (lf 138555109113976) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 127556839325832) (lf 9150666049822886068324) (lf 127556839325832) (lf 127556839325832)) (node (lf 893035) (lf 8707583853505326350344) (lf 893035) (lf 893035))) (node (node (lf 101165338640520) (lf 1026927928699289640) (lf 8707863098672456384560) (lf 101165338640520)) (node (lf 4132358929828213522472) (lf 1117002669220626460) (lf 4132358929828213522472) (lf 4132358929828213522472)) (node (lf 1108007568553951430) (lf 846754799298174990) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 141303419347177) (lf 8559982881516640485388) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 86441664369572614550798358) (lf 1080989262411497483) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12416622761) (lf 1026937274548125736) (lf 12416622761) (lf 12416622761)) (node (lf 4649011904371877396558) (lf 990890335318802468) (lf 4649011904371877396558) (lf 4649011904371877396558)) (node (lf 1153058410315186360) (lf 9445426598155821203470) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 450388552992464930) (lf 95669054717996) (lf 450388552992464930) (lf 450388552992464930)) (node (lf 9298023808193998979228) (lf 1135017069743407162) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 130307766132963) (lf 129754385449040) (lf 130307766132963) (lf 130307766132963)) (node (lf 70927023841393) (lf 8117306067439661121562) (lf 70927023841393) (lf 70927023841393))))) (node (node (node (node (lf 1597573) (lf 141304359002361) (lf 990876586591518746) (lf 1597573)) (node (lf 8412526040113757855876) (lf 131953475846196) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 35738221944865) (lf 125358554284132) (lf 35738221944865) (lf 35738221944865)) (node (lf 128108608413863) (lf 1153057309863182440) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 95668115988614) (lf 3441021) (lf 8191201135623248773156) (lf 95668115988614)) (node (lf 59927477723173) (lf 1117002668952191000) (lf 59927477723173) (lf 59927477723173)) (node (lf 15906611405) (lf 806241099449761800) (lf 15906611405) (lf 15906611405)) (node (lf 139104127639781) (lf 846751502105542664) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 981886983818403986) (lf 116561320247348) (lf 9445777904215524180028) (lf 981886983818403986)) (node (lf 417827) (lf 954855490582806558) (lf 417827) (lf 417827)) (node (lf 6376087579) (lf 891797393312735258) (lf 6376087579) (lf 6376087579)) (node (lf 2056419) (lf 8707601870102859120652) (lf 2056419) (lf 2056419))) (node (node (lf 8191210140077751713934) (lf 102264782405656) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 35738222026805) (lf 8855274919476792344620) (lf 35738222026805) (lf 35738222026805)) (node (lf 70925010329693) (lf 1112510066051481648) (lf 70925010329693) (lf 70925010329693)) (node (lf 70926889492541) (lf 7305703364793423233038) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 4764852231) (lf 9482770506747171700928) (lf 8117306070738196004896) (lf 4764852231)) (node (lf 57728185999397) (lf 14362935382) (lf 57728185999397) (lf 57728185999397)) (node (lf 141300197728433) (lf 1144039663100477540) (lf 141300197728433) (lf 141300197728433)) (node (lf 66528037642281) (lf 5903597689503081414664) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 28589181566994) (lf 1736899) (lf 8560289139485441769508) (lf 28589181566994)) (node (lf 103915728511117) (lf 9150341751067296202780) (lf 103915728511117) (lf 103915728511117)) (node (lf 13893165199) (lf 1112473779751305228) (lf 13893165199) (lf 13893165199)) (node (lf 7584178223) (lf 1152996279988125704) (lf 7584178223) (lf 7584178223))) (node (node (lf 33537319477261) (lf 1080971125838446656) (lf 1062970465587003472) (lf 33537319477261)) (node (lf 1098981675319574692) (lf 9150359772062875484200) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 68176164135002) (lf 846775146974248992) (lf 68176164135002) (lf 68176164135002)) (node (lf 16712114389) (lf 9445579719443640451084) (lf 16712114389) (lf 16712114389))) (node (node (lf 106113677910169) (lf 102265050841116) (lf 106113677910169) (lf 106113677910169)) (node (lf 33538661785629) (lf 9298167914032467279916) (lf 33538661785629) (lf 33538661785629)) (node (lf 8657838113) (lf 990895284127760444) (lf 8657838113) (lf 8657838113)) (node (lf 139105067049149) (lf 8191246159524894654478) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 21991843241990) (lf 3359031) (lf 8560136014899087638560) (lf 21991843241990)) (node (lf 128104984289445) (lf 136353804124246) (lf 128104984289445) (lf 128104984289445)) (node (lf 56080865017927) (lf 1117024663211278448) (lf 56080865017927) (lf 56080865017927)) (node (lf 136904835899593) (lf 8191047997842755108872) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 14429708439) (lf 116561320050716) (lf 8707755012281399296048) (lf 14429708439)) (node (lf 12819226767) (lf 9371756723147742019612) (lf 12819226767) (lf 12819226767)) (node (lf 134155184283858) (lf 1112516660705427468) (lf 134155184283858) (lf 134155184283858)) (node (lf 8657969233) (lf 8117206980551277395980) (lf 8657969233) (lf 8657969233))) (node (node (lf 121508719730829) (lf 136353670520952) (lf 9445795942803289505896) (lf 121508719730829)) (node (lf 2023575) (lf 900825489865179176) (lf 2023575) (lf 2023575)) (node (lf 9298167940976811278492) (lf 806241101328810020) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 2023639) (lf 8707863078881247084556) (lf 2023639) (lf 2023639))) (node (node (lf 15235063971) (lf 117658348077086) (lf 15235063971) (lf 15235063971)) (node (lf 139101174472885) (lf 116561655791668) (lf 139101174472885) (lf 139101174472885)) (node (lf 15369789603) (lf 1062958375723958342) (lf 15369789603) (lf 15369789603)) (node (lf 2089087) (lf 9445777878926756741134) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1155085) (lf 3539301) (lf 9445723845626832846880) (lf 1155085)) (node (lf 12550774947) (lf 7084252369413516525592) (lf 12550774947) (lf 12550774947)) (node (lf 745551) (lf 9298276037806919712880) (lf 745551) (lf 745551)) (node (lf 1941739) (lf 7305649318299359805448) (lf 1941739) (lf 1941739))) (node (node (lf 32437673631771) (lf 1144021519011135528) (lf 9445795912016963928112) (lf 32437673631771)) (node (lf 97318524526761) (lf 1080980469271363612) (lf 97318524526761) (lf 97318524526761)) (node (lf 9076798001593970114710) (lf 98415820800014) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140753663525096) (lf 6493974566855176880140) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 122606352326811) (lf 1144039662764933220) (lf 122606352326811) (lf 122606352326811)) (node (lf 12953526425) (lf 9150593959243499175976) (lf 12953526425) (lf 12953526425)) (node (lf 140202833862875) (lf 1044925281490239524) (lf 140202833862875) (lf 140202833862875)) (node (lf 8389615675) (lf 7305631307199385174030) (lf 8389615675) (lf 8389615675))) (node (node (lf 125905424130211) (lf 13423181868) (lf 125905424130211) (lf 125905424130211)) (node (lf 8523358271) (lf 9298167921729048674362) (lf 8523358271) (lf 8523358271)) (node (lf 130307766132901) (lf 140754065293392) (lf 130307766132901) (lf 130307766132901)) (node (lf 70927023808609) (lf 6936768489915630878746) (lf 70927023808609) (lf 70927023808609))))) (node (node (node (node (lf 1335443) (lf 141304358969537) (lf 1153006175592775706) (lf 1335443)) (node (lf 11342766243) (lf 14228602938) (lf 11342766243) (lf 11342766243)) (node (lf 96716463925156082222497824) (lf 1008923977697722454) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 9076843046387410583718) (lf 5903588682303826657288) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 927837191354310790) (lf 3383707) (lf 8191246171619522560036) (lf 927837191354310790)) (node (lf 12685025453) (lf 1117009266021957656) (lf 12685025453) (lf 12685025453)) (node (lf 1695823) (lf 98415418146824) (lf 1695823) (lf 1695823)) (node (lf 139104396091565) (lf 8707709954294892953608) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 18143888236557) (lf 1116999922052169780) (lf 1062958370958999622) (lf 18143888236557)) (node (lf 1466531) (lf 1008922875367522334) (lf 1466531) (lf 1466531)) (node (lf 14832853203) (lf 990876586591281178) (lf 14832853203) (lf 14832853203)) (node (lf 1859763) (lf 792710505600253964) (lf 1859763) (lf 1859763))) (node (node (lf 35736342749209) (lf 117657945423896) (lf 35736342749209) (lf 35736342749209)) (node (lf 33539064504365) (lf 8855301941074556616748) (lf 33539064504365) (lf 33539064504365)) (node (lf 6510338081) (lf 1044931877552939056) (lf 6510338081) (lf 6510338081)) (node (lf 68727329235005) (lf 8560081961807954444302) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 10134560903) (lf 9482761497348356702400) (lf 6936768493214165762080) (lf 10134560903)) (node (lf 89464347790445215167578120) (lf 16644636792) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 141300197695649) (lf 1144046260170244208) (lf 141300197695649) (lf 141300197695649)) (node (lf 132506789404901) (lf 639585919246123016) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 3489890328) (lf 15436636262) (lf 9445795905419894161444) (lf 3489890328)) (node (lf 130304812884133) (lf 6862963500321660567580) (lf 130304812884133) (lf 130304812884133)) (node (lf 6443114574) (lf 1112485874379390988) (lf 6443114574) (lf 6443114574)) (node (lf 8523669551) (lf 9445723832432693313544) (lf 8523669551) (lf 8523669551))) (node (node (lf 6241361933) (lf 117661167542358) (lf 1153043558988234832) (lf 6241361933)) (node (lf 1564857) (lf 7084360464600666636328) (lf 1564857) (lf 1564857)) (node (lf 68176164134940) (lf 87966299349024) (lf 68176164134940) (lf 68176164134940)) (node (lf 16980549813) (lf 8707754992490189996044) (lf 16980549813) (lf 16980549813))) (node (node (lf 123705863938201) (lf 123155772080156) (lf 123705863938201) (lf 123705863938201)) (node (lf 2361457992901419434012) (lf 9150611975841031946284) (lf 2361457992901419434012) (lf 2361457992901419434012)) (node (lf 141302345490593) (lf 1062952878165819452) (lf 141302345490593) (lf 141302345490593)) (node (lf 141304224653501) (lf 990869989521752078) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 110511187370117) (lf 3506491) (lf 8117459193125526880288) (lf 110511187370117)) (node (lf 101716705222793) (lf 136354475212896) (lf 101716705222793) (lf 101716705222793)) (node (lf 8486466157489772093634) (lf 8855473100950141190230) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 136905372803241) (lf 6051252706886319079432) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 270361) (lf 1135014318951071772) (lf 1044931877553176624) (lf 270361)) (node (lf 62125695688749) (lf 8486367050803601473564) (lf 62125695688749) (lf 62125695688749)) (node (lf 134155184283858) (lf 1153057303689166860) (lf 134155184283858) (lf 134155184283858)) (node (lf 62129722695761) (lf 9445372553860781031436) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 8117414157133615939724) (lf 1144031966183538774) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8120639541) (lf 9371810772940340330536) (lf 8120639541) (lf 8120639541)) (node (lf 53332690034775) (lf 891802890870874148) (lf 53332690034775) (lf 53332690034775)) (node (lf 113643749955258445950943288) (lf 9445795892225754628108) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 24741763391523) (lf 136350046027806) (lf 24741763391523) (lf 24741763391523)) (node (lf 139100905971885) (lf 1080980470881976372) (lf 139100905971885) (lf 139100905971885)) (node (lf 1876069) (lf 120958292295760) (lf 1876069) (lf 1876069)) (node (lf 141304358756543) (lf 6936696432321592819738) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 94568470126724) (lf 3424627) (lf 8707908125872637149216) (lf 94568470126724)) (node (lf 128654538801314) (lf 6641584554839210524696) (lf 128654538801314) (lf 128654538801314)) (node (lf 58280156708874) (lf 135800423866400) (lf 58280156708874) (lf 58280156708874)) (node (lf 68726792478765) (lf 8560027915313891016712) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 3320675158540660465674) (lf 1026927928967725100) (lf 999902477678149692) (lf 3320675158540660465674)) (node (lf 132503030833321) (lf 8855446047466539712540) (lf 132503030833321) (lf 132503030833321)) (node (lf 8120967193) (lf 1112510063769780238) (lf 8120967193) (lf 8120967193)) (node (lf 1007733) (lf 8117288045344570212364) (lf 1007733) (lf 1007733))) (node (node (lf 122606352326799) (lf 1144040762276560998) (lf 122606352326799) (lf 122606352326799)) (node (lf 16711622809) (lf 9298275998224501112872) (lf 16711622809) (lf 16711622809)) (node (lf 140202833862815) (lf 1153019921904435236) (lf 140202833862815) (lf 140202833862815)) (node (lf 16980599019) (lf 8560009904213916385294) (lf 16980599019) (lf 16980599019))) (node (node (lf 95119098552453) (lf 136350985551916) (lf 95119098552453) (lf 95119098552453)) (node (lf 8523341855) (lf 1135023667215827008) (lf 8523341855) (lf 8523341855)) (node (lf 9003074085041039229092) (lf 1044956071842349148) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 70927023611969) (lf 8191147086930162090010) (lf 70927023611969) (lf 70927023611969)))))) (node (node (node (node (node (lf 155655) (lf 70926889525313) (lf 8117414153830718210074) (lf 155655)) (node (lf 125906229502117) (lf 14228504622) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819325103) (lf 9150666030031676768320) (lf 12819325103) (lf 12819325103)) (node (lf 1892455) (lf 1153057309192093790) (lf 1892455) (lf 1892455))) (node (node (lf 1171471) (lf 3424633) (lf 8117360116132747804708) (lf 1171471)) (node (lf 33538393350181) (lf 7084387477402337886232) (lf 33538393350181) (lf 33538393350181)) (node (lf 1695939) (lf 806221308240166920) (lf 1695939) (lf 1695939)) (node (lf 558507933760831588) (lf 792708306576998408) (lf 558507933760831588) (lf 558507933760831588))) (node (node (lf 120407194837147) (lf 878307492130979886) (lf 8560280145480326545468) (lf 120407194837147)) (node (lf 1080961229026328744) (lf 9150620974244193681436) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1794139) (lf 1153057303823384590) (lf 1794139) (lf 1794139)) (node (lf 2007267) (lf 6493992581253686394892) (lf 2007267) (lf 2007267))) (node (node (lf 122606218043535) (lf 1144050657881211000) (lf 122606218043535) (lf 122606218043535)) (node (lf 12819341499) (lf 6862999537914772619308) (lf 12819341499) (lf 12819341499)) (node (lf 9371954918371161194654) (lf 1112497971423395888) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 16846119099) (lf 738668409583337486) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 11074084997) (lf 141304224751809) (lf 8707863086577828479002) (lf 11074084997)) (node (lf 11745419399) (lf 13423345728) (lf 11745419399) (lf 11745419399)) (node (lf 106115691421873) (lf 1144031966519083094) (lf 106115691421873) (lf 106115691421873)) (node (lf 57731273498665) (lf 630578719991365640) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 10403111059) (lf 13087604776) (lf 1044925280483409956) (lf 10403111059)) (node (lf 15906218149) (lf 6641584557038233780252) (lf 15906218149) (lf 15906218149)) (node (lf 6375989319) (lf 1062947927477813256) (lf 6375989319) (lf 6375989319)) (node (lf 9298240007368016167084) (lf 8560181037701221892104) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 6241361947) (lf 1080971125435793466) (lf 8707863110767084290118) (lf 6241361947)) (node (lf 93091568025198314593337380) (lf 6641602578033813061672) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14967070875) (lf 738678303241830432) (lf 14967070875) (lf 14967070875)) (node (lf 8121131109) (lf 9445525676248111906828) (lf 8121131109) (lf 8121131109))) (node (node (lf 288248520107065368) (lf 138548666662936) (lf 288248520107065368) (lf 288248520107065368)) (node (lf 68723570860061) (lf 1135017068803883052) (lf 68723570860061) (lf 68723570860061)) (node (lf 8657838173) (lf 1153057306105086000) (lf 8657838173) (lf 8657838173)) (node (lf 114852675792889672121417788) (lf 8117414147233648443406) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 13355835527) (lf 3408169) (lf 8560081971703559094304) (lf 13355835527)) (node (lf 92919941079177) (lf 15302557796) (lf 92919941079177) (lf 92919941079177)) (node (lf 9445602264933595480224) (lf 1026943874570682464) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 132506789404841) (lf 5903651732698609958920) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 10268893331) (lf 878296495538143256) (lf 8560136023695180660784) (lf 10268893331)) (node (lf 3288719375) (lf 954858788983521308) (lf 3288719375) (lf 3288719375)) (node (lf 6107619411) (lf 98415686582284) (lf 6107619411) (lf 6107619411)) (node (lf 7584194665) (lf 9445777875628221857800) (lf 7584194665) (lf 7584194665))) (node (node (lf 121506840682651) (lf 136352865214584) (lf 8707863122861712195676) (lf 121506840682651)) (node (lf 1466535) (lf 9371756729744811786280) (lf 1466535) (lf 1466535)) (node (lf 139103322218709) (lf 999887084515123232) (lf 139103322218709) (lf 139103322218709)) (node (lf 991351) (lf 1062926485121794060) (lf 991351) (lf 991351))) (node (node (lf 8265006124671624773784) (lf 92369580261406) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 103916399665325) (lf 9150593962542034059310) (lf 103916399665325) (lf 103916399665325)) (node (lf 140752589668512) (lf 108863664291910) (lf 140752589668512) (lf 140752589668512)) (node (lf 139104127525053) (lf 8191345238716696985614) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 900812293645844612) (lf 3522881) (lf 999887084515360800) (lf 900812293645844612)) (node (lf 8560118009301034123428) (lf 136355548954736) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 128106595147913) (lf 9372063005305799114848) (lf 128106595147913) (lf 128106595147913)) (node (lf 9150666052579047833768) (lf 8117288043145546956808) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 828750302635278472) (lf 878307491728326696) (lf 8707854091473201627184) (lf 828750302635278472)) (node (lf 62125695672361) (lf 1008916278163537948) (lf 62125695672361) (lf 62125695672361)) (node (lf 103367511432038389123694614) (lf 806234502782550030) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 70926084153425) (lf 693631313797922828) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 52229017165851) (lf 1135030264486920288) (lf 52229017165851) (lf 52229017165851)) (node (lf 8120639529) (lf 1117002670025932840) (lf 8120639529) (lf 8120639529)) (node (lf 69825364451415) (lf 90167940087844) (lf 69825364451415) (lf 69825364451415)) (node (lf 9445854497302812360888) (lf 693632413309550606) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 55528894341157) (lf 105564391079976) (lf 55528894341157) (lf 55528894341157)) (node (lf 9298023808194401697948) (lf 9372026952319524274228) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 7852630117) (lf 127550328799283) (lf 7852630117) (lf 7852630117)) (node (lf 1148555360443547838) (lf 8707583863400931000346) (lf 1148555360443547838) (lf 1148555360443547838))))) (node (node (node (node (lf 1106053) (lf 70926084087873) (lf 9445579727140221845530) (lf 1106053)) (node (lf 8412490009117514285188) (lf 105565196386356) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 17114325167) (lf 9372062987713613070400) (lf 17114325167) (lf 17114325167)) (node (lf 6913024071) (lf 1112518865902731368) (lf 6913024071) (lf 6913024071))) (node (node (lf 351306060709052422) (lf 3375485) (lf 9445525689442251440164) (lf 351306060709052422)) (node (lf 59927477755949) (lf 1008916277895102488) (lf 59927477755949) (lf 59927477755949)) (node (lf 1925315) (lf 806232303356608520) (lf 1925315) (lf 1925315)) (node (lf 558507933760782380) (lf 8707655911099364409352) (lf 558507933760782380) (lf 558507933760782380))) (node (node (lf 837756402579759250) (lf 1135014320159031342) (lf 8707863105269526151228) (lf 837756402579759250)) (node (lf 1466419) (lf 9298275991627431346204) (lf 1466419) (lf 1466419)) (node (lf 6241869851) (lf 806241100657721370) (lf 6241869851) (lf 6241869851)) (node (lf 2023651) (lf 8117306059743079727116) (lf 2023651) (lf 2023651))) (node (node (lf 8191210140627843104918) (lf 92369177608216) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 16845856923) (lf 8412526040109193527340) (lf 16845856923) (lf 16845856923)) (node (lf 1843297) (lf 990888681219186736) (lf 1843297) (lf 1843297)) (node (lf 68727732019261) (lf 8707601871202370748430) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 4764803079) (lf 141303956119745) (lf 6936714450018637217824) (lf 4764803079)) (node (lf 57727649128487) (lf 138551351017536) (lf 57727649128487) (lf 57727649128487)) (node (lf 141300197744801) (lf 1035953272043389028) (lf 141300197744801) (lf 141300197744801)) (node (lf 66528037642341) (lf 8707493781512778776584) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1946361875) (lf 13087752250) (lf 8560280132286187012132) (lf 1946361875)) (node (lf 103915728511141) (lf 8264898035527627112476) (lf 103915728511141) (lf 103915728511141)) (node (lf 6375989263) (lf 806222408020246540) (lf 6375989263) (lf 6375989263)) (node (lf 9298240007367613317292) (lf 999873890375827464) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 2214830093) (lf 109964250579008) (lf 9445795924111591833670) (lf 2214830093)) (node (lf 9002857885867424759972) (lf 954857690277183528) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 68725987057755) (lf 806241101060374560) (lf 68725987057755) (lf 68725987057755)) (node (lf 7852564533) (lf 8191201122429109239820) (lf 7852564533) (lf 7852564533))) (node (node (lf 88521357631641) (lf 94568469331996) (lf 88521357631641) (lf 88521357631641)) (node (lf 35738221912093) (lf 1135023665873649708) (lf 35738221912093) (lf 35738221912093)) (node (lf 70925010313249) (lf 103362079621180) (lf 70925010313249) (lf 70925010313249)) (node (lf 141304224768221) (lf 9445579720543152078862) (lf 141304224768221) (lf 141304224768221)))) (node (node (node (lf 21991843241990) (lf 3391797) (lf 846764696245076000) (lf 21991843241990)) (node (lf 128104447402121) (lf 17047388286) (lf 128104447402121) (lf 128104447402121)) (node (lf 1728707) (lf 1144037464882528352) (lf 1728707) (lf 1728707)) (node (lf 136905372803301) (lf 7305604282303086018568) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 10671546515) (lf 1080971123154092056) (lf 8117459201921619902512) (lf 10671546515)) (node (lf 97318524477583) (lf 900818891990007836) (lf 97318524477583) (lf 97318524477583)) (node (lf 14698602707) (lf 999897532962947084) (lf 14698602707) (lf 14698602707)) (node (lf 8657969257) (lf 6936615359831718608908) (lf 8657969257) (lf 8657969257))) (node (node (lf 103914654638221) (lf 123159530987616) (lf 9445795936206219739228) (lf 103914654638221)) (node (lf 2023615) (lf 9150422822457658785832) (lf 2023615) (lf 2023615)) (node (lf 9298167940976811344076) (lf 1112516662047604768) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 2040055) (lf 8707854071681992327180) (lf 2040055) (lf 2040055))) (node (node (lf 1335331) (lf 102265185058846) (lf 1335331) (lf 1335331)) (node (lf 139100906021021) (lf 8265006135112823734324) (lf 139100906021021) (lf 139100906021021)) (node (lf 477437642305986594) (lf 1112510067527876678) (lf 477437642305986594) (lf 477437642305986594)) (node (lf 9445872513899808129212) (lf 8560289127390813863950) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 106507) (lf 3514795) (lf 8191345248612301635616) (lf 106507)) (node (lf 8560118009301034107016) (lf 139654620758136) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 127556839325832) (lf 9372026978707803340900) (lf 127556839325832) (lf 127556839325832)) (node (lf 1007723) (lf 9445453616455050592264) (lf 1007723) (lf 1007723))) (node (node (lf 828750302635278472) (lf 1080971124227833896) (lf 9445732861622180626480) (lf 828750302635278472)) (node (lf 504430099387744296) (lf 1135017067730141212) (lf 504430099387744296) (lf 504430099387744296)) (node (lf 1108007568553951382) (lf 846775145766289422) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 132507057856689) (lf 8707556834106585333772) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 88521357615255) (lf 1080989267981631588) (lf 88521357615255) (lf 88521357615255)) (node (lf 12416622745) (lf 1080980470076669992) (lf 12416622745) (lf 12416622745)) (node (lf 3542202753600629358622) (lf 1112510065246175268) (lf 3542202753600629358622) (lf 3542202753600629358622)) (node (lf 2056315) (lf 6051252710184853962766) (lf 2056315) (lf 2056315))) (node (node (lf 450388552992489509) (lf 98967589650476) (lf 450388552992489509) (lf 450388552992489509)) (node (lf 4362592315) (lf 1026937275756085306) (lf 4362592315) (lf 4362592315)) (node (lf 128108474425509) (lf 135805524607056) (lf 128108474425509) (lf 128108474425509)) (node (lf 70927023841377) (lf 8191093043734633545754) (lf 70927023841377) (lf 70927023841377))))) (node (node (node (node (lf 1204359) (lf 141304359002353) (lf 999883785980477466) (lf 1204359)) (node (lf 3154452519) (lf 138550545711156) (lf 3154452519) (lf 3154452519)) (node (lf 70922862567473) (lf 126458065911910) (lf 70922862567473) (lf 70922862567473)) (node (lf 127008828350631) (lf 1153051258992459884) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 113260302033030) (lf 3473789) (lf 8560136017098110894116) (lf 113260302033030)) (node (lf 59926403915789) (lf 963886878691082264) (lf 59926403915789) (lf 59926403915789)) (node (lf 14832738445) (lf 846751500763291656) (lf 14832738445) (lf 14832738445)) (node (lf 139104127639725) (lf 8117414143935113560072) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 981886983952621714) (lf 1008913530995081268) (lf 990900775847329862) (lf 981886983952621714)) (node (lf 417811) (lf 9297915704756752678942) (lf 417811) (lf 417811)) (node (lf 6107586587) (lf 84667764465690) (lf 6107586587) (lf 6107586587)) (node (lf 2056403) (lf 9445471633052583362572) (lf 2056403) (lf 2056403))) (node (node (lf 1318945) (lf 105563317338136) (lf 1318945) (lf 1318945)) (node (lf 35738222026797) (lf 900825490133614636) (lf 35738222026797) (lf 35738222026797)) (node (lf 53332690051105) (lf 999895880608145456) (lf 53332690051105) (lf 53332690051105)) (node (lf 70926889361469) (lf 792711605111881742) (lf 70926889361469) (lf 70926889361469)))) (node (node (node (lf 4764917767) (lf 9482770506747171569856) (lf 8191093047033168429088) (lf 4764917767)) (node (lf 57727112224777) (lf 15034024032) (lf 57727112224777) (lf 57727112224777)) (node (lf 141300197728417) (lf 1080990367828803686) (lf 141300197728417) (lf 141300197728417)) (node (lf 540493534982881380) (lf 6051171642093026263048) (lf 540493534982881380) (lf 540493534982881380))) (node (node (lf 1879244818) (lf 14362894422) (lf 8707863092075386617892) (lf 1879244818)) (node (lf 130304812916909) (lf 9297915703657241051164) (lf 130304812916909) (lf 130304812916909)) (node (lf 14966972559) (lf 806232303625043980) (lf 14966972559) (lf 14966972559)) (node (lf 8523751527) (lf 8191345235418162102280) (lf 8523751527) (lf 8523751527))) (node (node (lf 51129505521677) (lf 1116999922857476160) (lf 1153042459476590672) (lf 51129505521677)) (node (lf 466983) (lf 9297933724652820332584) (lf 466983) (lf 466983)) (node (lf 52782799994908) (lf 1112492472791433248) (lf 52782799994908) (lf 52782799994908)) (node (lf 16712114357) (lf 891789697402585100) (lf 16712114357) (lf 16712114357))) (node (node (lf 123705863954585) (lf 105563585773596) (lf 123705863954585) (lf 123705863954585)) (node (lf 68723570810925) (lf 9371954890327439704108) (lf 68723570810925) (lf 68723570810925)) (node (lf 70925010214945) (lf 1112510066856788028) (lf 70925010214945) (lf 70925010214945)) (node (lf 141304224719085) (lf 8560181040999756775438) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 2684551177) (lf 3522871) (lf 8707709967489032486944) (lf 2684551177)) (node (lf 101716168319113) (lf 139652339056726) (lf 101716168319113) (lf 101716168319113)) (node (lf 47284235067398) (lf 1135039061720793200) (lf 47284235067398) (lf 47284235067398)) (node (lf 136904835899561) (lf 8559982879317617229832) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 14429642887) (lf 1008913529384468508) (lf 9445624775231123537968) (lf 14429642887)) (node (lf 855780697969049742) (lf 7084387479601361141788) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14765695186) (lf 1062947927746248716) (lf 14765695186) (lf 14765695186)) (node (lf 8657969201) (lf 8190993956846249820172) (lf 8657969201) (lf 8657969201))) (node (node (lf 846764701413228684) (lf 138552693776508) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 9076653869361316282518) (lf 954868685393625128) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 9298154428528259072156) (lf 1112485875990003748) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 2039929) (lf 9445732841830971326476) (lf 2039929) (lf 2039929))) (node (node (lf 1368227) (lf 123155906297886) (lf 1368227) (lf 1368227)) (node (lf 106115557073053) (lf 1035937877538422836) (lf 106115557073053) (lf 106115557073053)) (node (lf 15772475619) (lf 1153030368271532102) (lf 15772475619) (lf 15772475619)) (node (lf 8658083935) (lf 9445795893325266255886) (lf 8658083935) (lf 8658083935)))) (node (node (node (lf 1879154698) (lf 3482023) (lf 8560289137286418513952) (lf 1879154698)) (node (lf 15772115117) (lf 900805697581842456) (lf 15772115117) (lf 15772115117)) (node (lf 876623) (lf 9372063014101892137072) (lf 876623) (lf 876623)) (node (lf 1925347) (lf 738665111048454152) (lf 1925347) (lf 1925347))) (node (node (lf 50029859676187) (lf 878300894926897196) (lf 891816085681651772) (lf 50029859676187)) (node (lf 106114751783081) (lf 1117009266290393116) (lf 106114751783081) (lf 106114751783081)) (node (lf 8120967255) (lf 135799216144398) (lf 8120967255) (lf 8120967255)) (node (lf 132506990739632) (lf 6936696424625011425292) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 88521357582479) (lf 1080990367493259366) (lf 88521357582479) (lf 88521357582479)) (node (lf 16711688377) (lf 9298167911833444024360) (lf 16711688377) (lf 16711688377)) (node (lf 140202833862871) (lf 1112516662316040228) (lf 140202833862871) (lf 140202833862871)) (node (lf 8523833435) (lf 720654011073822734) (lf 8523833435) (lf 8523833435))) (node (node (lf 99517413499043) (lf 14228488236) (lf 99517413499043) (lf 99517413499043)) (node (lf 4228341791) (lf 116561655889984) (lf 4228341791) (lf 4228341791)) (node (lf 134705812644005) (lf 999920075568562268) (lf 134705812644005) (lf 134705812644005)) (node (lf 70927023808577) (lf 7305703371390492999706) (lf 70927023808577) (lf 70927023808577))))) (node (node (node (node (lf 1597587) (lf 141304358904033) (lf 8191345245313766752282) (lf 1597587)) (node (lf 11745435815) (lf 123157785346106) (lf 11745435815) (lf 11745435815)) (node (lf 96718788228421268288241712) (lf 1026938376207237206) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1108013067185733798) (lf 6051162634893771505672) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 1204243) (lf 3441023) (lf 8560181053094384680996) (lf 1204243)) (node (lf 11879686285) (lf 8855464059666025971736) (lf 11879686285) (lf 11879686285)) (node (lf 5436465223) (lf 135798813491208) (lf 5436465223) (lf 5436465223)) (node (lf 139104127590605) (lf 9445579717244617195528) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 33537319477275) (lf 1135014320561684532) (lf 1153030364848586822) (lf 33537319477275)) (node (lf 1466515) (lf 1117009266424610846) (lf 1466515) (lf 1466515)) (node (lf 16846135515) (lf 990890334647713818) (lf 16846135515) (lf 16846135515)) (node (lf 1728691) (lf 8117360102938608271372) (lf 1728691) (lf 1728691))) (node (node (lf 53328528793625) (lf 123155503644696) (lf 53328528793625) (lf 53328528793625)) (node (lf 33539064504349) (lf 9371810775139363586092) (lf 33539064504349) (lf 33539064504349)) (node (lf 70925010329681) (lf 1044933531652653104) (lf 70925010329681) (lf 70925010329681)) (node (lf 68726792364093) (lf 8707655914397899292686) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 11208302727) (lf 3547567) (lf 7305703374689027883040) (lf 11208302727)) (node (lf 89464347826474012186542088) (lf 16913072252) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 141300197630113) (lf 1144050658216755320) (lf 141300197630113) (lf 141300197630113)) (node (lf 128108608659657) (lf 8117206978352254140424) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1237015) (lf 16107724912) (lf 7305757426680649449520) (lf 1237015)) (node (lf 130303739076749) (lf 7084324429206577840156) (lf 130303739076749) (lf 130303739076749)) (node (lf 7516856398) (lf 846775145632071692) (lf 7516856398) (lf 7516856398)) (node (lf 567515132814213198) (lf 8560289124092278980616) (lf 567515132814213198) (lf 567515132814213198))) (node (node (lf 6241624093) (lf 123158725681248) (lf 1062977062656868432) (lf 6241624093)) (node (lf 1515687) (lf 8264952085320225423400) (lf 1515687) (lf 1515687)) (node (lf 123709890978005) (lf 98417028759584) (lf 123709890978005) (lf 123709890978005)) (node (lf 16443547861) (lf 9445624755439914237964) (lf 16443547861) (lf 16443547861))) (node (node (lf 123708011454621) (lf 125354795368476) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115557187765) (lf 9150666019036560490540) (lf 106115557187765) (lf 106115557187765)) (node (lf 141302345474209) (lf 1112518862949941308) (lf 141302345474209) (lf 141302345474209)) (node (lf 141304224522429) (lf 999877188910710798) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 110512261111941) (lf 3522875) (lf 8560181050895361425440) (lf 110512261111941)) (node (lf 128105521225897) (lf 138553498501216) (lf 128105521225897) (lf 128105521225897)) (node (lf 7896134315035445444742) (lf 9150666047623862812768) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 132506789159081) (lf 6493974564656153624584) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 204809) (lf 1144021518205829148) (lf 1062946276331094064) (lf 204809)) (node (lf 35737416622121) (lf 8855301932278463594524) (lf 35737416622121) (lf 35737416622121)) (node (lf 16376365269) (lf 693632411363393550) (lf 16376365269) (lf 16376365269)) (node (lf 62129722695729) (lf 5903651734897633214476) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 990895282651873420) (lf 1026943873429831776) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4362543145) (lf 116561655693352) (lf 4362543145) (lf 4362543145)) (node (lf 69825498701915) (lf 891811143516471332) (lf 69825498701915) (lf 69825498701915)) (node (lf 141303956283625) (lf 5903651735997144842254) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 29140078338083) (lf 138549069316126) (lf 29140078338083) (lf 29140078338083)) (node (lf 139100905971869) (lf 1144030865665278004) (lf 139100905971869) (lf 139100905971869)) (node (lf 7047258211) (lf 120954265763920) (lf 7047258211) (lf 7047258211)) (node (lf 1153061709118619870) (lf 7305631313796454940698) (lf 1153061709118619870) (lf 1153061709118619870)))) (node (node (node (lf 112160656171140) (lf 3506547) (lf 9445777888822361391136) (lf 112160656171140)) (node (lf 128655344124076) (lf 6862945483724127797272) (lf 128655344124076) (lf 128655344124076)) (node (lf 1695949) (lf 135802302988339) (lf 1695949) (lf 1695949)) (node (lf 68727060930661) (lf 8707601867903835865096) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 3320675157441081655306) (lf 1035935128222482476) (lf 1044938474622943292) (lf 3320675157441081655306)) (node (lf 132504104607917) (lf 9150593952646429409308) (lf 132504104607917) (lf 132504104607917)) (node (lf 8053850198) (lf 999877188910473230) (lf 8053850198) (lf 8053850198)) (node (lf 1007715) (lf 8191075021639542636556) (lf 1007715) (lf 1007715))) (node (node (lf 122608365609119) (lf 1117024662070427760) (lf 122608365609119) (lf 122608365609119)) (node (lf 9150449853405299277976) (lf 9372062974519473537064) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 122610245099679) (lf 1153057305299779620) (lf 122610245099679) (lf 122610245099679)) (node (lf 16980598971) (lf 8707583856803861233678) (lf 16980598971) (lf 16980598971))) (node (node (lf 125905692598437) (lf 138550008840236) (lf 125905692598437) (lf 125905692598437)) (node (lf 12953575611) (lf 8855446067257749012544) (lf 12953575611) (lf 12953575611)) (node (lf 1062977070778040484) (lf 1112516666074136668) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 70926889590897) (lf 8560081968405024210970) (lf 70926889590897) (lf 70926889590897)))))) (node (node (node (node (node (lf 286727) (lf 70926889394241) (lf 8191201130125690634266) (lf 286727)) (node (lf 125906229436549) (lf 131953073193006) (lf 125906229436549) (lf 125906229436549)) (node (lf 12819325087) (lf 9298239982621621616704) (lf 12819325087) (lf 12819325087)) (node (lf 7047274595) (lf 1062977062656868403) (lf 7047274595) (lf 7047274595))) (node (node (lf 25840603750407) (lf 3449251) (lf 8191147092427720228900) (lf 25840603750407)) (node (lf 26941055082509) (lf 9298023787849274884120) (lf 26941055082509) (lf 26941055082509)) (node (lf 1794255) (lf 630578722608611336) (lf 1794255) (lf 1794255)) (node (lf 504463088763568172) (lf 8117360100739585015816) (lf 504463088763568172) (lf 504463088763568172))) (node (node (lf 102814874558611) (lf 1035935128356700206) (lf 8707854098070271393852) (lf 102814874558611)) (node (lf 1080969475564880044) (lf 9150666010240467468316) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 6376104027) (lf 720660606197432346) (lf 6376104027) (lf 6376104027)) (node (lf 2007251) (lf 6936714439023520940044) (lf 2007251) (lf 2007251))) (node (node (lf 122608365592719) (lf 1144052856904466556) (lf 122608365592719) (lf 122608365592719)) (node (lf 12685107355) (lf 7084360466799689891884) (lf 12685107355) (lf 12685107355)) (node (lf 9371954918371161129118) (lf 96762392371248) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 9372081034554964132026) (lf 8117306060842591354894) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 11074117765) (lf 141304224686273) (lf 9445732849527552720922) (lf 11074117765)) (node (lf 15503581351) (lf 123158187999296) (lf 15503581351) (lf 15503581351)) (node (lf 106115691421857) (lf 1026943873765376096) (lf 106115691421857) (lf 106115691421857)) (node (lf 66528037642343) (lf 8117197971152999383048) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 14161207443) (lf 13087637548) (lf 1062939679261327396) (lf 14161207443)) (node (lf 12684992653) (lf 6862945485923151052828) (lf 12684992653) (lf 12684992653)) (node (lf 647239) (lf 1112518859460280328) (lf 647239) (lf 647239)) (node (lf 8855504637150434525356) (lf 8707754990291166740488) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 33537051025421) (lf 1116999922454822970) (lf 9445732873716808532038) (lf 33537051025421)) (node (lf 103916265447589) (lf 6862963506918730334248) (lf 103916265447589) (lf 103916265447589)) (node (lf 14698569883) (lf 806234503990509600) (lf 14698569883) (lf 14698569883)) (node (lf 8121131061) (lf 7305757406889440149516) (lf 8121131061) (lf 8121131061))) (node (node (lf 432363708182921240) (lf 139648178307096) (lf 432363708182921240) (lf 432363708182921240)) (node (lf 35738221977645) (lf 1144024268058640428) (lf 35738221977645) (lf 35738221977645)) (node (lf 6510321697) (lf 891816085010481203) (lf 6510321697) (lf 6510321697)) (node (lf 114852565098911132447113276) (lf 8191201123528620867598) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 13355901063) (lf 3424553) (lf 8707655924293503942688) (lf 13355901063)) (node (lf 128104447402149) (lf 16107864176) (lf 128104447402149) (lf 128104447402149)) (node (lf 9445602264933327044768) (lf 1080987070099226720) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 136904835915977) (lf 6051225685288554807304) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10671562903) (lf 878307490654584856) (lf 8707709976285125509168) (lf 10671562903)) (node (lf 11879702695) (lf 8855220867485170778140) (lf 11879702695) (lf 11879702695)) (node (lf 49483795292178) (lf 76973800554508) (lf 49483795292178) (lf 49483795292178)) (node (lf 8657969261) (lf 9445795890026731372552) (lf 8657969261) (lf 8657969261))) (node (node (lf 103914386186381) (lf 138551888470140) (lf 9445732885811436437596) (lf 103914386186381)) (node (lf 1466519) (lf 7084387486198430908456) (lf 1466519) (lf 1466519)) (node (lf 123709890928797) (lf 999897534305124384) (lf 123709890928797) (lf 123709890928797)) (node (lf 1040503) (lf 1152998479011381260) (lf 1040503) (lf 1040503))) (node (node (lf 1008911880453079196) (lf 94568603549726) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 103916399665309) (lf 7084387492795500675124) (lf 103916399665309) (lf 103916399665309)) (node (lf 140752589652128) (lf 135802974240838) (lf 140752589652128) (lf 140752589652128)) (node (lf 9445872513900345131228) (lf 8560280120191559106574) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 7379454317793297612932) (lf 3547567) (lf 1044923081460154400) (lf 7379454317793297612932)) (node (lf 8560081976655523119240) (lf 138554572243056) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 15570903238) (lf 9372081019704308629600) (lf 15570903238) (lf 15570903238)) (node (lf 9150666052578913616040) (lf 8191075019440519381000) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 87971199107208) (lf 116561320149032) (lf 9445723854422925869104) (lf 87971199107208)) (node (lf 62126769446957) (lf 1026930676673052700) (lf 62126769446957) (lf 62126769446957)) (node (lf 122609976631495) (lf 792711603165724686) (lf 122609976631495) (lf 122609976631495)) (node (lf 62129454063665) (lf 8117261023746805940236) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 52229017165839) (lf 1144037463741677664) (lf 52229017165839) (lf 52229017165839)) (node (lf 8120639513) (lf 963886879764824104) (lf 8120639513) (lf 8120639513)) (node (lf 69825364451359) (lf 135800692539428) (lf 69825364451359) (lf 69825364451359)) (node (lf 1153058410315284664) (lf 8117261024846317568014) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 450384154677518370) (lf 13423149096) (lf 450384154677518370) (lf 450384154677518370)) (node (lf 9298023808194401632412) (lf 8265006138411358617658) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 7315693605) (lf 127555362160720) (lf 7315693605) (lf 7315693605)) (node (lf 2105473) (lf 9445453626350655242266) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 1204357) (lf 4759827492747887902816) (lf 891797393983979546) (lf 1204357)) (node (lf 8412526037914533249156) (lf 13423247412) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 17114325151) (lf 117661972889686) (lf 17114325151) (lf 17114325151)) (node (lf 6912794663) (lf 1153049056546455603) (lf 6912794663) (lf 6912794663))) (node (node (lf 351306061715726346) (lf 3391869) (lf 846766895268331556) (lf 351306061715726346)) (node (lf 59926672416781) (lf 1026930676404617240) (lf 59926672416781) (lf 59926672416781)) (node (lf 1925339) (lf 738665109102297096) (lf 1925339) (lf 1925339)) (node (lf 132507057873125) (lf 9445525674049088651272) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 981871590655615122) (lf 878304193998700596) (lf 9445732868219250393148) (lf 981871590655615122)) (node (lf 434227) (lf 9372062967922403770396) (lf 434227) (lf 434227)) (node (lf 6376087635) (lf 1112485875318915098) (lf 6376087635) (lf 6376087635)) (node (lf 2023635) (lf 8191093036038052151308) (lf 2023635) (lf 2023635))) (node (node (lf 8191210140627843104910) (lf 95667712540696) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 9224227824150620029082) (lf 8855247897879028072492) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6510338141) (lf 990890336124108848) (lf 6510338141) (lf 6510338141)) (node (lf 70926889558125) (lf 9445471634152094990350) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 1543626759) (lf 141303419248833) (lf 7305649331493499338784) (lf 1543626759)) (node (lf 26940786647049) (lf 139650862661696) (lf 26940786647049) (lf 26940786647049)) (node (lf 106115557171377) (lf 1080989268317175908) (lf 106115557171377) (lf 106115557171377)) (node (lf 62129454227497) (lf 9445363544462503018504) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 3556974611) (lf 13087801408) (lf 8707854084876131860516) (lf 3556974611)) (node (lf 97318390243469) (lf 8486258964412544385052) (lf 97318390243469) (lf 97318390243469)) (node (lf 647183) (lf 1112467182681440268) (lf 647183) (lf 647183)) (node (lf 7584178279) (lf 1044909887320621064) (lf 7584178279) (lf 7584178279))) (node (node (lf 4093911069) (lf 116561320345664) (lf 999920069864292432) (lf 4093911069)) (node (lf 1098981675520925874) (lf 8264916056523206393896) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 68725718605853) (lf 1112485875721568288) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980582645) (lf 8560136003903971360780) (lf 16980582645) (lf 16980582645))) (node (node (lf 106113677910173) (lf 95667980976156) (lf 106113677910173) (lf 106113677910173)) (node (lf 68723839311917) (lf 8855446056262632734764) (lf 68723839311917) (lf 68723839311917)) (node (lf 8657838161) (lf 135802303152188) (lf 8657838161) (lf 8657838161)) (node (lf 139105067180253) (lf 891790796914212878) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 1610686470) (lf 3473717) (lf 8117414157129253093408) (lf 1610686470)) (node (lf 101716705222821) (lf 123159664394326) (lf 101716705222821) (lf 101716705222821)) (node (lf 1859779) (lf 1080989269122482276) (lf 1859779) (lf 1859779)) (node (lf 132506789388489) (lf 693629114774667272) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 14429642899) (lf 1116999920173121560) (lf 8191246178216592326704) (lf 14429642899)) (node (lf 105015240155279) (lf 954862087518453788) (lf 105015240155279) (lf 105015240155279)) (node (lf 14430134419) (lf 1112511163147206668) (lf 14430134419) (lf 14430134419)) (node (lf 7584161873) (lf 7305550241306580729868) (lf 7584161873) (lf 7584161873))) (node (node (lf 121506840682637) (lf 125358554243172) (lf 8707908159957497610334) (lf 121506840682637)) (node (lf 1368215) (lf 9297996775047603634216) (lf 1368215) (lf 1368215)) (node (lf 8265136760400524181660) (lf 1062947929088426016) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 2089207) (lf 9445723834631716569100) (lf 2089207) (lf 2089207))) (node (node (lf 11208532131) (lf 105563719991326) (lf 11208532131) (lf 11208532131)) (node (lf 106115557138605) (lf 8855301945472603127860) (lf 106115557138605) (lf 106115557138605)) (node (lf 15504023779) (lf 1044943973187911750) (lf 15504023779) (lf 15504023779)) (node (lf 9335178535360133824700) (lf 8707863079980758712334) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 122891) (lf 3391845) (lf 8560280130087163756576) (lf 122891)) (node (lf 11745468579) (lf 139654889193596) (lf 11745468579) (lf 11745468579)) (node (lf 127556839325832) (lf 9372063007504822370404) (lf 127556839325832) (lf 127556839325832)) (node (lf 15906726115) (lf 6493992579054663139336) (lf 15906726115) (lf 15906726115))) (node (node (lf 101165808427144) (lf 1116999921246863400) (lf 8707908134668730171440) (lf 101165808427144)) (node (lf 504438345926295596) (lf 1008922875233304604) (lf 504438345926295596) (lf 504438345926295596)) (node (lf 1108003719927611542) (lf 1112492471583473678) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 141303419347121) (lf 9445426597056309575692) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 88521357615247) (lf 1117018065000661092) (lf 88521357615247) (lf 88521357615247)) (node (lf 16711622837) (lf 1117009267095699496) (lf 16711622837) (lf 16711622837)) (node (lf 4649011904371877330974) (lf 999889283538378788) (lf 4649011904371877330974) (lf 4649011904371877330974)) (node (lf 8523849851) (lf 6493974567954688507918) (lf 8523849851) (lf 8523849851))) (node (node (lf 95119098552483) (lf 102266124582956) (lf 95119098552483) (lf 95119098552483)) (node (lf 4362592303) (lf 1117009268303659066) (lf 4362592303) (lf 4362592303)) (node (lf 130307497681061) (lf 140746078945331) (lf 130307497681061) (lf 130307497681061)) (node (lf 70927023841345) (lf 8560027925209495666714) (lf 70927023841345) (lf 70927023841345))))) (node (node (node (node (lf 1335431) (lf 141304359002305) (lf 1044919782925271066) (lf 1335431)) (node (lf 6912548903) (lf 105565599039546) (lf 6912548903) (lf 6912548903)) (node (lf 70922862567457) (lf 131955624050800) (lf 70922862567457) (lf 70922862567457)) (node (lf 1108013067185963206) (lf 5239505895649074839560) (lf 1108013067185963206) (lf 1108013067185963206))) (node (node (lf 113261375774854) (lf 3539325) (lf 8707709969688055742500) (lf 113261375774854)) (node (lf 59927477723149) (lf 1008922874964869144) (lf 59927477723149) (lf 59927477723149)) (node (lf 15906480269) (lf 846775145363636232) (lf 15906480269) (lf 15906480269)) (node (lf 139104396091621) (lf 8191201120230085984264) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1286173) (lf 1026927929504596020) (lf 999907975236288582) (lf 1286173)) (node (lf 1482931) (lf 6641602572536254922782) (lf 1482931) (lf 1482931)) (node (lf 104576584825608357357961242) (lf 98416626106394) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056371) (lf 6936768482219049484300) (lf 2056371) (lf 2056371))) (node (node (lf 18144022470681) (lf 13423018008) (lf 18144022470681) (lf 18144022470681)) (node (lf 35738222026781) (lf 8265006130714777223212) (lf 35738222026781) (lf 35738222026781)) (node (lf 6510338129) (lf 999897535378866224) (lf 6510338129) (lf 6510338129)) (node (lf 68727329366109) (lf 8117360104038119899150) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 4765048839) (lf 9482770506746634698944) (lf 8560027928508030550048) (lf 4765048839)) (node (lf 57727649128457) (lf 15436677222) (lf 57727649128457) (lf 57727649128457)) (node (lf 106115288670369) (lf 1117019164847833190) (lf 106115288670369) (lf 106115288670369)) (node (lf 504460889471877160) (lf 6493893499862860808200) (lf 504460889471877160) (lf 504460889471877160))) (node (node (lf 3489857554) (lf 15033983072) (lf 8707908128071660404772) (lf 3489857554)) (node (lf 130304007577741) (lf 9371702679952213475356) (lf 130304007577741) (lf 130304007577741)) (node (lf 122059683840142) (lf 806234502648332300) (lf 122059683840142) (lf 122059683840142)) (node (lf 7584145455) (lf 8560280116893024223240) (lf 7584145455) (lf 7584145455))) (node (node (lf 51131384602653) (lf 1135014321366990912) (lf 1044957166320730192) (lf 51131384602653)) (node (lf 93696104730989123072213014) (lf 9371720700947792756776) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 558499136593936412) (lf 891811143248035872) (lf 558499136593936412) (lf 558499136593936412)) (node (lf 16980549861) (lf 8117459182130410602508) (lf 16980549861) (lf 16980549861))) (node (node (lf 123708011454623) (lf 13423050780) (lf 123708011454623) (lf 123708011454623)) (node (lf 68723570810909) (lf 8486529189186280128556) (lf 68723570810909) (lf 68723570810909)) (node (lf 141302345490653) (lf 1044938474622779443) (lf 141302345490653) (lf 141302345490653)) (node (lf 141304224719069) (lf 8707754993589701623822) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 110511187370119) (lf 3359035) (lf 9445579730438756728864) (lf 110511187370119)) (node (lf 128105521160357) (lf 125359358771296) (lf 128105521160357) (lf 128105521160357)) (node (lf 56080328089606) (lf 1144050659022061688) (lf 56080328089606) (lf 56080328089606)) (node (lf 128108474212521) (lf 8707556831907562078216) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1253401) (lf 1080971123422527516) (lf 990888681219424304) (lf 1253401)) (node (lf 1450033) (lf 900822190524940316) (lf 1450033) (lf 1450033)) (node (lf 134155184283858) (lf 1112518859728715788) (lf 134155184283858) (lf 134155184283858)) (node (lf 7583965233) (lf 8559928838321111941132) (lf 7583965233) (lf 7583965233))) (node (node (lf 990879889489084556) (lf 1080981571400237142) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 4362543157) (lf 9150449844055423057960) (lf 4362543157) (lf 4362543157)) (node (lf 9298167940976408625308) (lf 846766893926080548) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 8658034793) (lf 8707908114877520871436) (lf 8658034793) (lf 8658034793))) (node (node (lf 1859747) (lf 125354929586206) (lf 1859747) (lf 1859747)) (node (lf 139101174472877) (lf 1135017069340753972) (lf 139101174472877) (lf 139101174472877)) (node (lf 15504007331) (lf 1153057307581481030) (lf 15504007331) (lf 15504007331)) (node (lf 115457138711704186634616894) (lf 6051252716781923729434) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 2952896522) (lf 3359091) (lf 8707863089876363362336) (lf 2952896522)) (node (lf 15772115119) (lf 954848893110288408) (lf 15772115119) (lf 15772115119)) (node (lf 647179) (lf 9372081028500401651824) (lf 647179) (lf 647179)) (node (lf 2056427) (lf 8117306057544056471560) (lf 2056427) (lf 2056427))) (node (node (lf 2139957435934103977994) (lf 878307491996762156) (lf 9445624781828193304636) (lf 2139957435934103977994)) (node (lf 132503030849705) (lf 1135023664799907868) (lf 132503030849705) (lf 132503030849705)) (node (lf 6510272537) (lf 990869989521514510) (lf 6510272537) (lf 6510272537)) (node (lf 140753663525040) (lf 7305631306099873546252) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 122606352326807) (lf 1117019164512288870) (lf 122606352326807) (lf 122606352326807)) (node (lf 12416524441) (lf 8855464068462118993960) (lf 12416524441) (lf 12416524441)) (node (lf 123710025162911) (lf 1062947929356861476) (lf 123710025162911) (lf 123710025162911)) (node (lf 8523833403) (lf 8117288046444081840142) (lf 8523833403) (lf 8523833403))) (node (node (lf 125906229436579) (lf 123156845821996) (lf 125906229436579) (lf 125906229436579)) (node (lf 8523341883) (lf 1008922877649223744) (lf 8523341883) (lf 8523341883)) (node (lf 134706081079461) (lf 1112511168515915868) (lf 134706081079461) (lf 134706081079461)) (node (lf 70927023743073) (lf 792718202181648410) (lf 70927023743073) (lf 70927023743073))))) (node (node (node (node (lf 1597603) (lf 141304358904001) (lf 8560280126788628873242) (lf 1597603)) (node (lf 15503532199) (lf 125356808634426) (lf 15503532199) (lf 15503532199)) (node (lf 96718788228421268288241696) (lf 1035945575461994582) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1108012517094375590) (lf 6493884492663606050824) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 188435) (lf 13087473688) (lf 9445624768634053771300) (lf 188435)) (node (lf 15906250925) (lf 6641539521041959993372) (lf 15906250925) (lf 15906250925)) (node (lf 6376005711) (lf 990866690986631176) (lf 6376005711) (lf 6376005711)) (node (lf 139104127590573) (lf 891787498379329544) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 51129505521691) (lf 1144021519816441908) (lf 8560280150977884684358) (lf 51129505521691)) (node (lf 1482805) (lf 9150593953745941037086) (lf 1482805) (lf 1482805)) (node (lf 14832853147) (lf 1112511164086730778) (lf 14832853147) (lf 14832853147)) (node (lf 9224480056518695862450) (lf 8191147079233580695564) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 53330676293663) (lf 126454038577176) (lf 53330676293663) (lf 53330676293663)) (node (lf 68723570860085) (lf 116561655726124) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332689952801) (lf 1062947930162167856) (lf 53332689952801) (lf 53332689952801)) (node (lf 114852675792889672658419804) (lf 9445525677347623534606) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 13355786375) (lf 3383707) (lf 792721500716531744) (lf 13355786375)) (node (lf 89464347826477860678582280) (lf 17047289982) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 7121298999747529801888) (lf 1008923978503028822) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 128108608659625) (lf 8190993954647226564616) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 2080579607) (lf 16644595832) (lf 846773492338098224) (lf 2080579607)) (node (lf 130304812884109) (lf 954857689471877148) (lf 130304812884109) (lf 130304812884109)) (node (lf 61579094270030) (lf 891811141905858572) (lf 61579094270030) (lf 61579094270030)) (node (lf 504461439227510830) (lf 8707863076682223829000) (lf 504461439227510830) (lf 504461439227510830))) (node (node (lf 51131384569869) (lf 125357748158475) (lf 1153049056546455632) (lf 51131384569869)) (node (lf 1515671) (lf 8412526037910170271784) (lf 1515671) (lf 1515671)) (node (lf 123709890977949) (lf 135800424103968) (lf 123709890977949) (lf 123709890977949)) (node (lf 16443547829) (lf 990868890010124300) (lf 16443547829) (lf 16443547829))) (node (node (lf 123708011454617) (lf 131951865233436) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115557187757) (lf 9372026947921477763116) (lf 106115557187757) (lf 106115557187757)) (node (lf 140752589668572) (lf 1153024870713393212) (lf 140752589668572) (lf 140752589668572)) (node (lf 139104664527069) (lf 1044913185855504398) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 110512261243017) (lf 3375425) (lf 8707755003485306273824) (lf 110512261243017)) (node (lf 128104984289417) (lf 139653010145376) (lf 128104984289417) (lf 128104984289417)) (node (lf 8486430125394151096454) (lf 9298240000213807661152) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136904835670185) (lf 6936696422425988169736) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 2214797321) (lf 1080971123556745246) (lf 1153018270220681264) (lf 2214797321)) (node (lf 62125695688745) (lf 9371810766343270563868) (lf 62125695688745) (lf 62125695688745)) (node (lf 1761367) (lf 720654009127665678) (lf 1761367) (lf 1761367)) (node (lf 70926084186193) (lf 6051225687487578062860) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 990895282853224588) (lf 1035951072684589152) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 4362543129) (lf 1026930677478359080) (lf 4362543129) (lf 4362543129)) (node (lf 69825498701911) (lf 1112497970618089508) (lf 69825498701911) (lf 69825498701911)) (node (lf 141303956283577) (lf 6051225688587089690638) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 29140078370853) (lf 139648580960286) (lf 29140078370853) (lf 29140078370853)) (node (lf 139100905906333) (lf 9298167918430513791028) (lf 139100905906333) (lf 139100905906333)) (node (lf 7315726437) (lf 135804450734160) (lf 7315726437) (lf 7315726437)) (node (lf 1153061709118619838) (lf 720660608143589402) (lf 1153061709118619838) (lf 1153061709118619838)))) (node (node (node (lf 112161729912964) (lf 3539315) (lf 9445795903220870905888) (lf 112161729912964)) (node (lf 128655344107682) (lf 954855490180153368) (lf 128655344107682) (lf 128655344107682)) (node (lf 1679555) (lf 135802974158899) (lf 1679555) (lf 1679555)) (node (lf 62129722662957) (lf 9445471630853560107016) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 3320675158540593283082) (lf 1080971124496269356) (lf 1062952873400860732) (lf 3320675158540593283082)) (node (lf 132504104607913) (lf 9298167905236374257692) (lf 132504104607913) (lf 132504104607913)) (node (lf 6443155480) (lf 1044913185855266830) (lf 6443155480) (lf 6443155480)) (node (lf 111830139851395718072385586) (lf 8560009903114404757516) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 87421577519247) (lf 1135039060579942512) (lf 87421577519247) (lf 87421577519247)) (node (lf 1531963) (lf 9372080988917983051816) (lf 1531963) (lf 1531963)) (node (lf 140202699579599) (lf 846773490995847216) (lf 140202699579599) (lf 140202699579599)) (node (lf 17114816747) (lf 9445453619753585475598) (lf 17114816747) (lf 17114816747))) (node (node (lf 125906229469349) (lf 139649520484396) (lf 125906229469349) (lf 125906229469349)) (node (lf 12953575599) (lf 9150593972437638709312) (lf 12953575599) (lf 12953575599)) (node (lf 1099005867797004452) (lf 1062970470351863900) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 70926889590881) (lf 8707655920994969059354) (lf 70926889590881) (lf 70926889590881)))))) (node (node (node (node (node (lf 286739) (lf 70926621089889) (lf 8560136011600552755226) (lf 286739)) (node (lf 6641602578041397330052) (lf 136351119769646) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 17114325179) (lf 9372026958916594040896) (lf 17114325179) (lf 17114325179)) (node (lf 7047274567) (lf 1062977067421630568) (lf 7047274567) (lf 7047274567))) (node (node (lf 207182076540174342) (lf 3473785) (lf 8560081973902582349860) (lf 207182076540174342)) (node (lf 59926672416805) (lf 116561655562264) (lf 59926672416805) (lf 59926672416805)) (node (lf 1925327) (lf 1112466082901360648) (lf 1925327) (lf 1925327)) (node (lf 558507933760831532) (lf 8191147077034557440008) (lf 558507933760831532) (lf 558507933760831532))) (node (node (lf 102815008776339) (lf 1080971124630487086) (lf 9445723861019995635772) (lf 102815008776339)) (node (lf 1080969475564880040) (lf 9298239962830412316700) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 6241869907) (lf 806232304564568090) (lf 6241869907) (lf 6241869907)) (node (lf 2007219) (lf 7305649320498383061004) (lf 2007219) (lf 2007219))) (node (node (lf 7010483411371519295630) (lf 85772107743256) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 16845873339) (lf 900818893063749676) (lf 16845873339) (lf 16845873339)) (node (lf 9371954918370892693662) (lf 98418102501424) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 2072701) (lf 8191093037137563779086) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1105927) (lf 141304224555201) (lf 9445795899922336022554) (lf 1105927)) (node (lf 8486285992611741450374) (lf 131954281152576) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 106115691323553) (lf 1117015866312949856) (lf 106115691323553) (lf 106115691323553)) (node (lf 62129454243881) (lf 8190984947447971807240) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 14161240211) (lf 13087653934) (lf 1153011673150914596) (lf 14161240211)) (node (lf 15906349229) (lf 7084306414808068325404) (lf 15906349229) (lf 15906349229)) (node (lf 5302181903) (lf 1153019920025387016) (lf 5302181903) (lf 5302181903)) (node (lf 9298240007368015970476) (lf 9445624753240890982408) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 51129237069837) (lf 1135014320964337722) (lf 8707908146763358076998) (lf 51129237069837)) (node (lf 134702859460773) (lf 7084324435803647606824) (lf 134702859460773) (lf 134702859460773)) (node (lf 16846119067) (lf 1112479278651703328) (lf 16846119067) (lf 16846119067)) (node (lf 8389566565) (lf 846753701128798220) (lf 8389566565) (lf 8389566565))) (node (node (lf 432380750814494748) (lf 86871887822876) (lf 432380750814494748) (lf 432380750814494748)) (node (lf 35738221977629) (lf 1008922876307046444) (lf 35738221977629) (lf 35738221977629)) (node (lf 70925010313297) (lf 103359462211635) (lf 70925010313297) (lf 70925010313297)) (node (lf 114852675792886373586534460) (lf 8560136005003482988558) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 13356032135) (lf 3457321) (lf 9445525687243228184608) (lf 13356032135)) (node (lf 97318121824393) (lf 16644735096) (lf 97318121824393) (lf 97318121824393)) (node (lf 9445602263833815416992) (lf 1117015867118256224) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 136904835915945) (lf 6493947543058389352456) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 10268893319) (lf 109961363521547) (lf 9445579739234849751088) (lf 10268893319)) (node (lf 12819243183) (lf 6862999529118679597084) (lf 12819243183) (lf 12819243183)) (node (lf 14430150867) (lf 135799081926668) (lf 14430150867) (lf 14430150867)) (node (lf 7584194641) (lf 5903597691702104670220) (lf 7584194641) (lf 7584194641))) (node (node (lf 121506572230797) (lf 139651400097918) (lf 8707908158857985982556) (lf 121506572230797)) (node (lf 1564839) (lf 954865386858692648) (lf 1564839) (lf 1564839)) (node (lf 139103322218653) (lf 1044923081459916832) (lf 139103322218653) (lf 139103322218653)) (node (lf 974951) (lf 8191345237617185357836) (lf 974951) (lf 974951))) (node (node (lf 1008911880453079192) (lf 95668115193886) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 139100906021045) (lf 900822192135553076) (lf 139100906021045) (lf 139100906021045)) (node (lf 6913040483) (lf 990900775847247923) (lf 6913040483) (lf 6913040483)) (node (lf 9445872513900345131196) (lf 8707854072781503954958) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 900812294652502150) (lf 3408215) (lf 1062937480238071840) (lf 900812294652502150)) (node (lf 8560118005452542083208) (lf 139654083887216) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 13490503816) (lf 8855473108646722584676) (lf 13490503816) (lf 13490503816)) (node (lf 1925227) (lf 8560009900915381501960) (lf 1925227) (lf 1925227))) (node (node (lf 101165808427158) (lf 1008913530189774888) (lf 8560289146082511536176) (lf 101165808427158)) (node (lf 62126769446953) (lf 1080973872201596956) (lf 62126769446953) (lf 62126769446953)) (node (lf 122609976533143) (lf 806241099852414990) (lf 122609976533143) (lf 122609976533143)) (node (lf 70926083956785) (lf 8191048000041778364428) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 52228882915343) (lf 1035953271707844708) (lf 52228882915343) (lf 52228882915343)) (node (lf 12953526453) (lf 1008922876038610984) (lf 12953526453) (lf 12953526453)) (node (lf 69825364418591) (lf 990882084149420068) (lf 69825364418591) (lf 69825364418591)) (node (lf 1121531563521933496) (lf 8707556835206096961550) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 450388552724029474) (lf 131952670539816) (lf 450388552724029474) (lf 450388552724029474)) (node (lf 9298010295745849426076) (lf 8855301948771138011194) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 107598678076773038304280612) (lf 135805256138832) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 70927023841401) (lf 738675006653104154) (lf 70927023841401) (lf 70927023841401))))) (node (node (node (node (lf 1335429) (lf 4759827490548327645248) (lf 9445624763136495632410) (lf 1335429)) (node (lf 8412526040113556504708) (lf 123157382692916) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1581121) (lf 123159531028576) (lf 1581121) (lf 1581121)) (node (lf 128108608643271) (lf 1153049059969204328) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 2877899257575230226438) (lf 3416479) (lf 8117414159328276348964) (lf 2877899257575230226438)) (node (lf 33538124849165) (lf 1080973871933161496) (lf 33538124849165) (lf 33538124849165)) (node (lf 1053962173398220994) (lf 806234502379896840) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 139104396091627) (lf 7305757404690416893960) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 981886983952629915) (lf 878307492533633076) (lf 8707908141265799938108) (lf 981886983952629915)) (node (lf 483379) (lf 9372080982320913285148) (lf 483379) (lf 483379)) (node (lf 8255168603) (lf 846761396367941658) (lf 8255168603) (lf 8255168603)) (node (lf 2023603) (lf 8560027917512914272268) (lf 2023603) (lf 2023603))) (node (node (lf 8191210140627843072142) (lf 98966247473176) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1548349) (lf 7084387488397454164012) (lf 1548349) (lf 1548349)) (node (lf 53332690051153) (lf 990888683031461936) (lf 53332690051153) (lf 53332690051153)) (node (lf 70926889492573) (lf 6936768483318561112078) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 2617368583) (lf 9482770506747171700960) (lf 738678305187987488) (lf 2617368583)) (node (lf 57727649128485) (lf 1736904) (lf 57727649128485) (lf 57727649128485)) (node (lf 106115557105825) (lf 1117018065336205412) (lf 106115557105825) (lf 106115557105825)) (node (lf 66527500738601) (lf 5682236760618164142088) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 3557007385) (lf 1638595) (lf 9445723847825856102436) (lf 3557007385)) (node (lf 130304007577765) (lf 8855193845887406506012) (lf 130304007577765) (lf 130304007577765)) (node (lf 14966972615) (lf 806229005090111500) (lf 14966972615) (lf 14966972615)) (node (lf 8523751531) (lf 1062924286098538504) (lf 8523751531) (lf 8523751531))) (node (node (lf 6241394717) (lf 1035935129564659776) (lf 1044956066809086032) (lf 6241394717)) (node (lf 1098979476296319140) (lf 8412490009113151242280) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 68725987057693) (lf 846764694902824992) (lf 68725987057693) (lf 68725987057693)) (node (lf 16712114405) (lf 8707709956493916209164) (lf 16712114405) (lf 16712114405))) (node (node (lf 123705863954589) (lf 98966515908636) (lf 123705863954589) (lf 123705863954589)) (node (lf 68723839311901) (lf 9150593961442522431532) (lf 68723839311901) (lf 68723839311901)) (node (lf 6510223393) (lf 990895278289027123) (lf 6510223393) (lf 6510223393)) (node (lf 139105067180221) (lf 8117459183229922230286) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 2684428294) (lf 3522869) (lf 8191201133424225517600) (lf 2684428294)) (node (lf 97318121808009) (lf 131955757547606) (lf 97318121808009) (lf 97318121808009)) (node (lf 1630279) (lf 1135032464651026532) (lf 1630279) (lf 1630279)) (node (lf 132506789388457) (lf 8117261021547782684680) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 10671546503) (lf 774704900767711243) (lf 8560181059691454447664) (lf 10671546503)) (node (lf 11745419407) (lf 8855247889082935050268) (lf 11745419407) (lf 11745419407)) (node (lf 8043744303020015894674) (lf 1044933529236733964) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7584161841) (lf 639588118269378572) (lf 7584161841) (lf 7584161841))) (node (node (lf 121508719763613) (lf 131955624009840) (lf 9445777922907221852254) (lf 121508719763613)) (node (lf 2023591) (lf 9371783751342576058408) (lf 2023591) (lf 2023591)) (node (lf 9298167940976811344028) (lf 1112518861070893088) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 2023655) (lf 8560289126291302236172) (lf 2023655) (lf 2023655))) (node (node (lf 1351843) (lf 14228373534) (lf 1351843) (lf 1351843)) (node (lf 106115557138589) (lf 9371810779537410097204) (lf 106115557138589) (lf 106115557138589)) (node (lf 15772459235) (lf 1112516664597741638) (lf 15772459235) (lf 15772459235)) (node (lf 9445872510601273245884) (lf 8707908115977032499214) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 221195) (lf 3457381) (lf 8707854082677108604960) (lf 221195)) (node (lf 12550791341) (lf 6641530511643681980440) (lf 12550791341) (lf 12550791341)) (node (lf 15570903176) (lf 9372026979807314968678) (lf 15570903176) (lf 15570903176)) (node (lf 16846266603) (lf 6936714436824497684488) (lf 16846266603) (lf 16846266603))) (node (node (lf 1269787) (lf 1135014319756378152) (lf 9445777897618454413360) (lf 1269787)) (node (lf 504438345926295592) (lf 1026937273742819356) (lf 504438345926295592) (lf 504438345926295592)) (node (lf 1108007568553853078) (lf 78070694699022) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 141303419314353) (lf 6051252709085342334988) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 105014166282395) (lf 1135032463510175844) (lf 105014166282395) (lf 105014166282395)) (node (lf 12953526441) (lf 8855446054063609479208) (lf 12953526441) (lf 12953526441)) (node (lf 4649011904371608895518) (lf 1044925280483172388) (lf 4649011904371608895518) (lf 4649011904371608895518)) (node (lf 8389615707) (lf 6936696425724523053070) (lf 8389615707) (lf 8389615707))) (node (node (lf 99517145063587) (lf 105564659515436) (lf 99517145063587) (lf 99517145063587)) (node (lf 4362592287) (lf 8855446063959214129210) (lf 4362592287) (lf 4362592287)) (node (lf 134706081112293) (lf 140749501890640) (lf 134706081112293) (lf 134706081112293)) (node (lf 70927023808625) (lf 8707601877799440515098) (lf 70927023808625) (lf 70927023808625))))) (node (node (node (node (lf 1597575) (lf 141304358969569) (lf 1062934181703188506) (lf 1597575)) (node (lf 6912598055) (lf 13423296570) (lf 6912598055) (lf 6912598055)) (node (lf 70922862469153) (lf 136353670561912) (lf 70922862469153) (lf 70922862469153)) (node (lf 1108013067185963174) (lf 5682227753418909384712) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 113261375897743) (lf 3359103) (lf 891802891542118436) (lf 113261375897743)) (node (lf 11879686309) (lf 1026937273474383896) (lf 11879686309) (lf 11879686309)) (node (lf 129757137707148) (lf 74772159815688) (lf 129757137707148) (lf 129757137707148)) (node (lf 132507057823917) (lf 8560136001704948105224) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 2214830107) (lf 1080971125033140276) (lf 1044943972181082182) (lf 2214830107)) (node (lf 1532083) (lf 116561655611422) (lf 1532083) (lf 1532083)) (node (lf 14967087323) (lf 135800021450778) (lf 14967087323) (lf 14967087323)) (node (lf 1859795) (lf 7305703363693911605260) (lf 1859795) (lf 1859795))) (node (node (lf 35736342749213) (lf 14228324376) (lf 35736342749213) (lf 35736342749213)) (node (lf 68723839311931) (lf 8486367059599694495788) (lf 68723839311931) (lf 68723839311931)) (node (lf 8657838175) (lf 1112511165563125808) (lf 8657838175) (lf 8657838175)) (node (lf 68727329366077) (lf 8191147080333092323342) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 9597689991) (lf 9482770504547611443392) (lf 8707601881097975398432) (lf 9597689991)) (node (lf 89464347826477860678582308) (lf 16107765872) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 141300197695665) (lf 1117024662405972080) (lf 141300197695665) (lf 141300197695665)) (node (lf 540493534982864936) (lf 6936615357632695353352) (lf 540493534982864936) (lf 540493534982864936))) (node (node (lf 3489890322) (lf 15302418532) (lf 9445777891021384646692) (lf 3489890322)) (node (lf 103915460010125) (lf 6641602571436743295004) (lf 103915460010125) (lf 103915460010125)) (node (lf 61579094270030) (lf 806241099718197260) (lf 61579094270030) (lf 61579094270030)) (node (lf 8523751471) (lf 8707854069482969071624) (lf 8523751471) (lf 8523751471))) (node (node (lf 4093878285) (lf 14228717763) (lf 1062971565098647632) (lf 4093878285)) (node (lf 1515699) (lf 6862999535715749363752) (lf 1515699) (lf 1515699)) (node (lf 68175962783772) (lf 1112497970349654048) (lf 68175962783772) (lf 68175962783772)) (node (lf 16980549845) (lf 8560181039900245147660) (lf 16980549845) (lf 16980549845))) (node (node (lf 106113677893785) (lf 14228357148) (lf 106113677893785) (lf 106113677893785)) (node (lf 68723570745373) (lf 8855464070661142249516) (lf 68723570745373) (lf 68723570745373)) (node (lf 123710025212065) (lf 1044938479656304700) (lf 123710025212065) (lf 123710025212065)) (node (lf 141304224653533) (lf 9445624756539425865742) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 110512261111943) (lf 3391803) (lf 891800692518862880) (lf 110512261111943)) (node (lf 128104447385737) (lf 131956428636256) (lf 128104447385737) (lf 128104447385737)) (node (lf 127008023060679) (lf 8855464093750886432854) (lf 127008023060679) (lf 127008023060679)) (node (lf 136905372803273) (lf 9445426594857286320136) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 2214797321) (lf 1116999920441557020) (lf 999895880608383024) (lf 2214797321)) (node (lf 26941189365801) (lf 954868684588318748) (lf 26941189365801) (lf 26941189365801)) (node (lf 16376307922) (lf 1153019920293822476) (lf 16376307922) (lf 16376307922)) (node (lf 70926084186217) (lf 8707502790911056789516) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 990895282853224602) (lf 1117010368419266646) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 3825639465) (lf 9298023796645367906344) (lf 3825639465) (lf 3825639465)) (node (lf 1826911) (lf 846775147242684452) (lf 1826911) (lf 1826911)) (node (lf 8121032761) (lf 9445777877827245113356) (lf 8121032761) (lf 8121032761))) (node (node (lf 1351717) (lf 131951999451166) (lf 1351717) (lf 1351717)) (node (lf 103915996946589) (lf 1008922876843917364) (lf 103915996946589) (lf 103915996946589)) (node (lf 8634112179769926238370) (lf 120952453726259) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 141304358985951) (lf 6493974574551758274586) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 24191134965770) (lf 3391859) (lf 9445732852826087604256) (lf 24191134965770)) (node (lf 102266259734690) (lf 8264843990133075312664) (lf 102266259734690) (lf 102266259734690)) (node (lf 876635) (lf 135800021213210) (lf 876635) (lf 876635)) (node (lf 1941613) (lf 8191093033839028895752) (lf 1941613) (lf 1941613))) (node (node (lf 3320549056651515281418) (lf 109964250415148) (lf 990895278289190972) (lf 3320549056651515281418)) (node (lf 132504104607919) (lf 9371909845535072895004) (lf 132504104607919) (lf 132504104607919)) (node (lf 8120885273) (lf 990890333842407438) (lf 8120885273) (lf 8120885273)) (node (lf 140753663492272) (lf 720652911562194956) (lf 140753663492272) (lf 140753663492272))) (node (node (lf 105014166282383) (lf 1135033563021803622) (lf 105014166282383) (lf 105014166282383)) (node (lf 16711622825) (lf 9372026945722454507560) (lf 16711622825) (lf 16711622825)) (node (lf 140202833862863) (lf 1112518861339328548) (lf 140202833862863) (lf 140202833862863)) (node (lf 17114833147) (lf 8191075022739054264334) (lf 17114833147) (lf 17114833147))) (node (node (lf 99517413531813) (lf 131952938975276) (lf 99517413531813) (lf 99517413531813)) (node (lf 4228243487) (lf 1080980471687282752) (lf 4228243487) (lf 4228243487)) (node (lf 1099008067021611234) (lf 1044956066809086003) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 70927023743041) (lf 8117360110635189665818) (lf 70927023743041) (lf 70927023743041))))) (node (node (node (node (lf 873787397950718084) (lf 141304358772929) (lf 8707854079378573721626) (lf 873787397950718084)) (node (lf 11745419427) (lf 136351925076026) (lf 11745419427) (lf 11745419427)) (node (lf 96718788228421268019740704) (lf 1080981571735781462) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1908841) (lf 6936606350433440595976) (lf 1908841) (lf 1908841))) (node (node (lf 221203) (lf 13087506460) (lf 990882084149657636) (lf 221203)) (node (lf 12684992677) (lf 7084261378811794538524) (lf 12684992677) (lf 12684992677)) (node (lf 663631) (lf 990890333439754248) (lf 663631) (lf 663631)) (node (lf 139104127393965) (lf 8117459179931387346952) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1946378253) (lf 878307492936286266) (lf 8707854103567829532742) (lf 1946378253)) (node (lf 4094074917) (lf 9371954882630858309662) (lf 4094074917) (lf 4094074917)) (node (lf 14967070931) (lf 1044919782925033498) (lf 14967070931) (lf 14967070931)) (node (lf 2007157) (lf 8560081960708442816524) (lf 2007157) (lf 2007157))) (node (node (lf 53330676293661) (lf 131951596797976) (lf 53330676293661) (lf 53330676293661)) (node (lf 33539064438813) (lf 1026930677746794540) (lf 33539064438813) (lf 33539064438813)) (node (lf 70925010329633) (lf 1112518862144634928) (lf 70925010329633) (lf 70925010329633)) (node (lf 114852675792889672658419772) (lf 7305757407988951777294) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 10134610055) (lf 3490079) (lf 8117360113933724549152) (lf 10134610055)) (node (lf 89464347826477860678565896) (lf 14363033686) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 9445602264933595545776) (lf 1026938377012543574) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 136905372803303) (lf 8707502788712033533960) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 5838675991) (lf 16913031292) (lf 8117414165925346115632) (lf 5838675991)) (node (lf 8707709976289488437388) (lf 8855211860285916020764) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 61579094270030) (lf 1112497969007476748) (lf 61579094270030) (lf 61579094270030)) (node (lf 567515132814016558) (lf 9445732839631948070920) (lf 567515132814016558) (lf 567515132814016558))) (node (node (lf 88521223397517) (lf 126457260564582) (lf 1153051255569743952) (lf 88521223397517)) (node (lf 2023609) (lf 9150395800859894513704) (lf 2023609) (lf 2023609)) (node (lf 139103053766813) (lf 990879885126164512) (lf 139103053766813) (lf 139103053766813)) (node (lf 16443416757) (lf 999876089399083020) (lf 16443416757) (lf 16443416757))) (node (node (lf 864779649745649816) (lf 136349911810076) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 106115557187741) (lf 9372062976718496792620) (lf 106115557187741) (lf 106115557187741)) (node (lf 123709958095008) (lf 1153057306910392380) (lf 123709958095008) (lf 123709958095008)) (node (lf 139104664527037) (lf 1062927584633421838) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 756688309476966532) (lf 3408193) (lf 9445624766435030515744) (lf 756688309476966532)) (node (lf 128105521160329) (lf 131956697071716) (lf 128105521160329) (lf 128105521160329)) (node (lf 8486466154191170060422) (lf 9372026976508780085344) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9150666052579048063144) (lf 7305631303900850290696) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 88520954929289) (lf 1116999920575774750) (lf 8191345257408394657840) (lf 88520954929289)) (node (lf 62126769446959) (lf 116561655595036) (lf 62126769446959) (lf 62126769446959)) (node (lf 5839151175) (lf 806232303759261710) (lf 5839151175) (lf 5839151175)) (node (lf 70926084186161) (lf 6493947545257412608012) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 1302559) (lf 1080987068958376032) (lf 1302559) (lf 1302559)) (node (lf 8120705081) (lf 1035937876733116456) (lf 8120705081) (lf 8120705081)) (node (lf 53332690001951) (lf 90165322604580) (lf 53332690001951) (lf 53332690001951)) (node (lf 141303956185273) (lf 6493947546356924235790) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 55528357437477) (lf 94569274638376) (lf 55528357437477) (lf 55528357437477)) (node (lf 7084401006900703232156) (lf 9371954894725486215220) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 59930430971941) (lf 122052099571763) (lf 59930430971941) (lf 59930430971941)) (node (lf 9445881521099733975230) (lf 8117288053041151606810) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 112161730035853) (lf 3375481) (lf 6936768495413189017636) (lf 112161730035853)) (node (lf 128655344124066) (lf 954857689203441688) (lf 128655344124066) (lf 128655344124066)) (node (lf 1794253) (lf 16576544819) (lf 1794253) (lf 1794253)) (node (lf 68727060930605) (lf 6936768480020026228744) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 87421711769747) (lf 1135014320024813612) (lf 1153024867290447932) (lf 87421711769747)) (node (lf 864788446912544936) (lf 9371954881531346681884) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 8053768216) (lf 1062947927880466446) (lf 8053768216) (lf 8053768216)) (node (lf 2023669) (lf 8707583855704349605900) (lf 2023669) (lf 2023669))) (node (node (lf 105014032031887) (lf 1144046259834699888) (lf 105014032031887) (lf 105014032031887)) (node (lf 11585104751533025091634) (lf 900815594528817196) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 9371954918371161194702) (lf 846775148047990832) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 17114816731) (lf 6493992582353198022670) (lf 17114816731) (lf 17114816731))) (node (node (lf 125905424130181) (lf 105564793733166) (lf 125905424130181) (lf 125905424130181)) (node (lf 12953575583) (lf 9298167925027583557696) (lf 12953575583) (lf 12953575583)) (node (lf 1099008066820260004) (lf 1153042459476590643) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 70926889590849) (lf 9445525683944693301274) (lf 70926889590849) (lf 70926889590849)))))))
set_option maxRecDepth 524288 in
private def p39588 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa2c03a52d1821a4b3e00980929dcf4b3c7a381291dcd4b3e092813d20351f7e3bf87dea59b0a2403a52cb85a20d4a964c751007e13ba961c3ff2586063a1c6c317080a0e32963d2c70262046c09a8ee4a58f4b1c09e81291db54b1e77c81251fbd4b1618b838ca5870cf421e44ed8ea213b2960c0dd009911d62528474a57f0a8495ec1cf04f94ac614592b0a57704dc09d8f3ca57307140e08371087d4ade06a80b2a56b08d48c4487790ee1bf2959c01504154ac63cd8686907f21ac41f52afa4c64282956c11b1dc54aae0a39012a553134c52252a78b4a14ca90bc0c5242d11d623a849f21e54a961b8843d069203a2951c34908794a8606d823500a54a7e06c80b295032a041ce8a82a52b036c029528d839e0832934c44d0ce6123a932c6730e3911d6934878724ca127c88c92950f2249cc946911b0b6a124c28b8551028e403408a8499253e057c23a529f828e403404f814d20ae045492a8e9d01ae02ca94ec0370129483628b920ca53700dc0108062a3f31d448fc529981ae4a5e04f80b2a52b44643cd9112a52710440d35271a4660d4c3af8838a4cb499424f9270a4e7127c939529182e24942947c09f01614a362568faca5170df413e52898a46043a943c02301c2094c0345263804a498a942c44d0e394a0e15091c2a503073c13b527f88220bb293ec1cf040d49d609f927500f549ee5a68391168149e61b8843ca4ef164429a527588fe0432939c4a9222949c603a8f32a4df0034088526d891a09fa934c49f21e6127c93484730d0e4462935c02524b7073c92d526985164462933c5230225499614582891e7147ee00a809488eb11d423891faa4c70a840405261a49e497e0058092a4bb16bc260525b8542081a92cc5170b09495e39b87c6a4ab00dc04952538b5a1302928c5230219493e249924d829a01ea925c47f08f649263a8874d0afd491e24082cf03a609e2922c1cf003d490e1a187190c2d49060a781c8a47f0e14087523d8e6246fa91dc29f2473073c1055237851a01d291ac2ab05fd48ce215843906a548c623e922f86360c6400f522d8b4216bc835522b8b423d1a914c16d0219489e0bc8580a44b12e4911c4710a65488691092230b2a16848a25223a44244cc2c69138a443165c2d685a32259487e006921d892a02028cac4912329486e0359219825601ca90bc06300c20dd4073521582e605dc1a945878b0e12142c15213890e12342c05211819a13aa8ecc74d080e47623efc74d0fbd0f261e4877b0f8d483e18a836b0659064619e8339032148362db8550a417100421f51ad8e9646b23b4c74b06e6195c3b452098e961da28c3c74b230d481e1bc9186a40b19649005203880220742224381861e03c41c04899861e0e0244bc899112d48063a583770ec547fe288816701ed47f61a48444a3f7027c07b51ad8cba46b28fcc4c709d9218e43188651129215644c88548c33190c10ec21d0c3147de2f4871ca3ab1d2c1bb91d4a3eb1d2c3298762a3e71d2c8ea5175846e0cd48ba8840909f04ec772483b9076213a8f8c74d0eee1f6a8f7c31507a20d9c39c832ca3b71d3c31c91da908f21cc42351ed8d321f2a441c885110547ae3c087dca3d31cd43e44331862a0cc28f3c84710e6221a8f2c31506ce0cb28f1c697041906364258880831306241a4818ca3c3048c76d51df8e721f228eec83b10c521d63a5873306da1d8a41ec83d10ea1bf28edc5cd0c31212e447884aa3b31e043ef4851907a214419a484590c2221442251d7844a186a8eac72d0ec5474e38a8352a3a31cf419751cf90ba10628e6c74d08161f828e5c3170e9a1e0438e432b862a0caa197c315065d47263b8837f861e0dfa8e3c7770fb9471633891c3839e09e28e0c1cd044d46fe26384d68f9f14740864329862a0ca23e5c7cf0e021f2a8d2caa716720e6c5a24b6d8ea2032426384ea8c031d2c39791a48bf71d2c8df45d5866a45d442e44478e962db2110c74f0442175430b40ed8bf61c0c30040e581da0cf40724443888e0ce422151bf86ee1cc43b351bd9802317c4048c62a3770dd4075834d04cd31c619c834704cd300e6018c710fda31ca21bc73b0bed10a621b842906a546e62ee8634a36f0aec24a802500f946d61b7826923670d1c21f51b186e61da222ec44908b946be3a591ad86ee1da28d4c5dd0dae31a226dd1a906921f82269c4d30e0a136a8d5c2ad00f946a63a684eb0e261f6a135c21d0c350996132833b04d546961bb87669533469454c51a786f21da25b6c3790ecd2d965b68b6709e62d928d2ca95152713cc54951a3844a173430b51a18e5e1d828cfc28500e94676049809500c60184068840906ea459a8cdc6db2333177434251978466013a8cac671091d464e15486a4a323147c38e518f88120d4a8c6c2c3230901d60358074a31708b48c4c02b009d461e3968764a30b01b40455183845e46062f081e4a2ff0b2404a517d802a003c12e8062a2f70dd413151798d921a128bbc335109245d644c8850a2e70b043608302a2e3093c031516f8062022a8b6c25700c545ae3038ba0a2d3037c1a951678e9e08741a95165880e1e041c6516383e207fc00f516186e206dc073515f8e9a4576112861ca2b7087430b4c3f89f213cc61f51598c42171c2f34c3f952e30fc8abc0c909d5455612d824906a5454e0f681f9003d) (ReplayFast.packedGroup 6 0x4d9634384770a694d8e0078278a6c310ec87f535f81be4bb29aec50b08f14d5e09c8076a6ab142c990c09f01f549c60119270a62308a40275271849e017a8f5c4272621223e87e888f26aa43f49ab9321111e1b0487e86c50d8643fc87d843b1b5236b403a930305020a4c84682510602102416291eb02e205ac1a992710ebe1eac3f18836a69b05bc9a6535b80520222990c88f1fb24c8487e5359801a1f3c9a65357a46e42f2990c6c90d8642f487d807526060a4c84681cf04a2047c80087cf0a3a043c00680a726414d562dd86c521fd4d4e014804ca6a300a48c2534f82da4d3699e9000a697121c13c53498962010c04c488f911e01d29a3c03126294d16161916ea687059c439934180060222999c66905861afa976c24704b20d4a922c03108a5490e2588043012547fe01e84492489467628890f89fb304549814a938932024c02192ec911f43f414690bd017e126425284a9095a43cc87c8fa102f2010c1648098911b00dc8ce4885893612ea43ec297266521ce03791fe90d71cfc26b44db8e9a136a3acc4f91525138e3a484e28e871d0c3ac47d58e8a1f5207ec06f01f903d603780f481f701bc07d40f980de03e207bc06f01ed0236036808c86470c34191408780da021a047c06d011d0226036808880ef01ac03b486589663f6242dc86510b521a644288688a2b21ac28a486f90e621ba43bc88f10ed21ee447888c90db223c4364857911e215a37ec87d0df921e643d86fc90d321e437e451590d214528b7c4a700da45ba903c74b240d1da64148768843b1d3c10e46198e9e1862908c4cd2421471e3a691c6a3eb0ddc8fa51d78e9e475a8d3c74b234d46863a591a0a3631d2c8d851a38e9e468a135c74f04d51186224846088b3112422c47db8e9a1f6a3f1c74d0fc51f763a687dc899f112c26747678e961d9a3b1c74b0ec51d863a587608fc31d343f040a9863602a23b2c74b0ec90cb618a832ca2bb1d3c8ae461d8e9e187230ac74f0c29456e3a7915a8c2f1d3c30b461b8e9e186a22fc44908bd116e224845a8baf11342eb51578ea2455a274c75109d113c63a884f089d71d4427544ef8ea213ba387c70f2485471615191c48c03194c3005333859205b404b8487238502fe85e80bf26163c9a05fc0bf21e642f4999933f808612c48bf533d80d6047c03b5333a1fa02fc87990bd265e4ccc846829321fa423499dc5e5267319a43425333807a008c127806300be118c07090fb26664cde3349198a66b0a5c8e153339b520a040e7820b040e1cf41965331a1fe1d5431b532f9f423a44996c02925e54cae14b820a95ef17cc57b5325840e1cf48f252e98a364ba2922c02324894c866d68da90502081c105873d0bd62bde1c5871c95cf174400f40bfa17a36b46d4930b1e4e02fc7d08ae7006e2bdc08a811f200205b43e78091001a028c16682cb06a64c6e070825900bd2bde98d93211b5a36a40b6851d021e4ca43e785bb0b6e029c90890ff21f2476427087d315ed45d612c8247242a45d40df5321a1fa4c2c9908f26a6374c9487e4ae7a1fa4c2c793931b15cd4c7623d84850a994c6e08a8dad1b52047c80093290b764c6c87f4ae79d2200ac22792ff21f64c9498e90ff0dde119c573531da6163c9c992931ca3830b2c8e0531d80d601dc98d8293263a4232994c16d0f9e071400980a3084e10d4048932785960d4a992d30b1e4e050c9905323852e082298ec28126394c86035931f211a0a4c03b531f852e4c7616481cf04ee470c2438675071a025a98dc16d0f9e004c049809109660b0487c866926331f4c35f530189ba138487c92278966145c2db9226a2eb485421382f306a600fc04840bfa2ea42f487e9301017d4c562708452a60316ec21d803121fa4bfc87d86ef04ba0c1c160845309ba138487c8517260145d6041844f217a43f48ba8115262a3c9c98bc49326114c56041844f21fa45d485e803108a6138498985b721f14c4e08a8dad09ba138487c85170b0647ae08f90008b0705c40e28583021e109c8f55311886a4be205fc0311b4e36ac748930f25fe022e018806d009a013c044808b08a602fc1fb836184260d82987c29300e94c363bd827ca60f01b4026808901aa057c0e052f980724be28bad175260e3eaa985c493029a4c2614d807ea60f3e84982c5ad096d4c0e0358072a2eb12ec8ba52f980760d4a8bad17525f14c06036808f02be160c3e892f58cd21afa8bad2f51e4e124c0a692fd00f626f423480250c9a42342f289ba86c3013c026836122e94bfe3038454a5f34bd497c52fd8926053497dc02100f54be625d8f27029a26d297bc1430f9d4bd60368072a5e7036c02652f18b3612f2034c25d00cf019c0058068a5df1e6c29a52ed894a43ca108c25506a50826108800f04114bae0be8352a5d3146438e52e7800a012a949c59925254b9628e81470f9e043c0068013010209bc04c5273894a49ca971c25f06a54ab6971813125594b8e77b81251fb911d6252847490a70c7c05b4335866a219442952e186de10f296fc041059e0262968c6650cc6173430e4475a5a211d296ec75b10714b6e011825704214b46364849f22313f66291818125a136ce6d98ef31dc204747944db39b66046409990029b6741340938fd89b6336c46d98352a5b3112c24752d780564b028b2c31722c94b562388536a5a7)) (q (ReplayFast.packedGroup 6 0x16e45765415a6023e8405f8023055e093c97f90f3007a49c407081cf26d54bfe256803125fd504e243829d26614d367d08f2708ca112487d80bf269a465428b851d21f24004439c09f023e21caa08c1d50bf94dae103820b0bea0cb29a6cf27260200f407d80bf1b5236b424c8487095e43e49b5908d0bc20a749989411001a003c02c941326b201dc0af934d023e400413c816b05820b141a9808f086a00140e481e90b7602bca0390fea82701ac0ec81dd04f20b04a098003016e047c800808d02be1f3aa09c009011e027c9ed541189224cc4114805f01aa501c87f940f8dda50363db86a6a80f1d542cb8500a663124499886a70f6e43fc3aa86cb0c6d4cc636086ed26614dae980803d017e008c157824f24e203548ff932f8032026c103831d01694c067938e91265e4c049b553e98e721aa2980d407217a4c049f4940ba33e4232a04d2e90e3a19bc24753e9889212c49f45407a67e4c02a02c6a50d521edc37b54038a3a4002a00c6170e2e13aa9ffc4a525fd4ff6293838b02214fee2559350a7f30a7435253cf89564f3a9fbc36d0ec94fd600c820aa7e712b49f8d3a723094f6e0af93daa7df0db419653eda74e45ba9f4c0bf27d201d29f5c2a304154fa61408671238a073c8ca82d104fa4f9e28d851d25894f9616093e38ce20a7413c53e1850201d29efc5250e394f7624886a125b31ef43d692e925b21c72980d30121e5233e08f88cea60312949b5802b2602114a9d9c2af27654f6e3e79000a79f059c04440fb817e03ec9e793d9892a00849ebc2a900f94f5614e825d0dd60c0a9e0d2ed00bd4eae3d9871ca4bf12443db86a081f74eac05f8e91279e125409f814d01f646dc8468671055201f4007827904fa0b2416892c5217a1c4c38087110ef608b426c86a90d4e2cac32785fc81f73a449e7814d21ee04fc800850b013e02fc24a81151f4200a49ea90f3089219c415493c101f64afc92f8403258a12643c1848ea7ab3a4401493cf029a43dc09f9001017e045425386710552497a9e9c3690e7e0cb29e8c7e310694f3e9d5811500ee3c9a9e6c839106e1ddc3f153cb880e1e043f151f78bde47da9e4c5cd0c2d4f1e23d84870d494f16049803f06a54eee26384eaa75702fc14093ab092a4eec9e1c02100f94eee9d5813f2002027c037814d21ee02fc24a8281022a3a449dd908d0ce2076c879844927823e84258924300fa123c007939504f94f0605f86712002027c28580fb27824dd485e53c18ce21254163807d001e09f49dfd2c50e021c443bd93ada75a1a9a9dec6eb0bf9076e9de81db016d4dd62569374a77b00ac00453bba75646dc05f53b9846a013a9d6c6eb27594ede16491c4a76b144407b53b389221bac12885f10d560c2410487bd23c94ec62828532a2d303848b453af8a0a4dea9d6c5fd0d514eae7ec8f26a7531d5462353a7858247129d2c40325894e8e21d85b9060a0c2416392ed01be05d49b853a18e6e1f229cfc517095e46529b9c025055a01e2549c25700bd02fe05f939f1f424dcc54980bea73f12b405f488f813e048c07b40bfa1fa223c7d080bf02f243e40b69001273b1444037938ea72b1e0c1c6518386a6032c067801e911f02fc87e815f111e3c9c9ca935b1d22008403c828105360a8485e908d0bca4e740028027006207948c190f3045243ec2318062a73b02fc9cdc15f01114e5605f9395272e057c4478f27022a04fc4679000a72f142c282900102e243e29cac0bf02be223c79390f725fa4d6c748538d89a6290a33cc6790a6d4e1601480db00954dee2c68532a6f300f400f525f813e142c92f80fb84f60df407d525f85824612467c09f01ed02fe4478f2721fa02fc87b88cf0d9242f49c690fd119e1b2485e86c521fe10ec9bc8fa1017e43dc9bd937d038a162c29948cf911e3c9c05f90f721fa19a4467938505024e5a467c88f1e4e43f4334925f26f64e549cb88cea72b43f433480bf21ee4de47d0937b26fa11e29c1c02527294df628585052002219487c537b911e3c9c87e80bf21ee19a409f900126ef01bc9ae525f817e43dc4478f2726f23e8487e866905024ddc03f807908f6497a9bbc88f1e4e04fc800806f26f902fe4478f2721fa19a4249814d017e493c9bb86c9004a4e6a9bcd38321fa1b2485e86c521fe10ec9bc806d0cd24dec0e285b921f2141423c539785424e6a9c4d2f900bd4e0e9bd9383271242f487e8669111e3c9c9ba8e91272e4e6e84693998bca1a129cbc021272b0a8403c53938cd24d729c8c06d271f19a423c5383a6f243f43349382a71b0a6c9c2538b853601e29c4d0fd0cd24de49c1919921f6223c79390fd0d0e1a143c785e521fe423421d86ef055a0944184537ba1fa19a49bc888f1e4e01b49bd538790d2226a9c1c06d111e3c9c14093831d2200849be8078a707223c7938281270a01b40149382a70b045403f807908fe0034086812320014e0e4478f2705024df403f807908fe0034012810d211a4e06800809f26ff02dc0ed8008a6fb223c793937b827e4d748005379911e3c9c87b92fd1d224dd405f537785020a1c0408025211902fe4478f27029a43f485e80bf0d8a43fc2dd843b03894dd6014918ca6e712a425690f902f23e829b8c43b038d4dbe1638352a6db0974183488f911e4dae87b936982724c0a42bc41d10ae217a9b3c2c9012d) (q (ReplayFast.packedGroup 6 0xc0265463813e4f6aa30c78128bf101c3ee545da88e3c9aa2dc51d031e101408854599f4200a405692c12095515e259818124a9515643d879ea8a70ad403e545180564ffaa27c675091d485e90b8060a89b05849ad544b80524d62a24c29b0101511e14d807ca88b17948bc544389c215aaa20c4910d4950fe06884eea2f319a48bc543d806e45fa971c24b25c550ee16493d4a873145c8ca5437895211e2993c093264e0252a1ac4cf0e3950be0999302a7d7073c9f55429806e49c2965c2cf2595508e0c1818506a54c9e2049326a837008c01b9170a817133427654078b264ec2a01c00301654fde0fa801ea7b7058c9da53b384421182020c03f00820d4a975c17f25d54e5e285816101ed4df600a820c9e4f02b48258f2702564c0c7934047808e0d4a9acc4ab02ca02229a7c671053a1bac352533181ae03944ca532b8cd21ad43425301839e4caa8cec0d7130d36b6119918881d70dac0754da981ba4d4a579c27904fa086c20182d281f7125457940bf845a4e12056c0bf01f602b424a858296db125415d802501012bce15480808b070aa403f456f892a0ad403f40ad815a15bc5b640ada6022bcc7d080370b0603840568da91b5a092c8b4921505a202422b7d30115e63e8401b8f270ade03ec0318023211a4df485e8285269e4d62579caf316db15bc07d93311e4d2bce98080ad16da097412b90bd15e642325b6d19d21e64c042c180bf015a15bc06a8f2701f636a46d68b6d20024e0604f811f01652db601e84910a3a4dfc3e781b302de05c42a6916916da184422f537f801a018a9bed3010b06038405f80ad27660ca4846856f285d467605f84912602160c79380ad0ade03ec253803108a61154270860321f248343db9207233a097412b940b2179467633186950cc1160e98080ad0ade3c9c07d8da91b5a01a42c18fa1006e019c12f824b242a02440df81c107fa10fc2dd93308b073c9c98080ad0ade01a485e858304ae4672579caf31e4d4d860ea85d68b073c9c05f9301015a15bc03490bd0b0646768468af3850a2bca8bac73327ed2bce03a8f268b07008c9d38065007a45bc879456f815a4c0479380fb017e118c87985831f4250ac87c84a309c215bc06a84fd08a6162c2c68597000643dc87f80b309221edc08f94030aa115be98085831f4200dc05680fb017e36a46d6856f15e6097c125865b0caa485492a8091037e070423d848707fa50a421f4af38ade42f47939301015a160c7d080371526423414280fb00be4df49a7935921ed2a4e0118a928adf02b4980846321e6160c7d0942b21f213842518f2701f636a46d69423001a4df487b919d0b1616ec87f87d30ad215bc28893da8b073c9c98080ad08c643cc07d80bf094e00c48ba90bd04ba2bcc070845308aa180c9b0908d0b0643dc269813928364d5a9b0c6eb0be20abc32f820926271ccc1965175a816118c9f690f295e702fc98080ad15e6423423190f30062129c793806b01f6114c2c190f702724d5c9b0937f0a66027c28193972002026c0864583815a4c0423190f309c243e426e8f2700d603ec05f8dad092248342db85170f6e4c4c2c1938100ed2bce12e80230be249c415792b2815b3c9c87d80ad280e42f43678af3211a0a1411785e1269e18d4921860721e52bce6d68da9260202b48ba80e1285643e401b8af321f6008c0318243242a490c879941389c25092a03caf31e4e03ec99890fb260245d457980ad285636b46d480e101aa43e405f9413211a501c87f843b065203eca1782470b7648540e2542d8c0e30728bad301015a00dc5798f2701f636a46d6806100ce008c8469175217a0a149a78091037e086ca0ac36f04c502b65798f2701f650548469331015a467c85e5331a1ee134c09c8ade815b43eca0a908d0bc24c0405680e106522bcc05f942d21e600f4a178229266150bea178f26a8670b1413c542f80ea28340ee89e4a85b50bc7d05415a60202b457980bf282a504e01180e1055e093c031801526d52bbe2558167011902b67d08f27015a42f4a058fa1282a02b687d930115e6019c127908d0bc20964793806b01f602fc194941321ee04e49ab82810ce250b423d80ad21e600f4030845d001e09e48ad91a30e2e1c0c26c8aee815b00c45398acb015a4dfaa16c0bf0ce24c04579806701f636a46d6942d00c2003c13c827d058e0bd417992ed0d4e06fc0b594318ef60e32a09d0fb26022bcc033824f211a178411480bf285a50bc8799331a826117414e915b0cda4cc2a17d2ff21f550b698090fb004e00f49ff90f2a6fb03ec9be81390a66162c0e0815f02da223c800542b82f212cc92a5429904e1a82579caf31e4e1194921815f02f205b487c9001284f144446753298b7615428cec0fb1b5236b499481c12002057c0bc919d119d5096252860708a1508e01b805f04b2091c90a809105e606fa579cf2715e642f48cf908d282b02fc793930100465052a10c66f0cda1c72a02c4912809505603a82810ce24d368e281cf04fa100c169833b04364daa579d0fb26024d34a0a8465007a2bca9b0c0fb0b16168c9b081c8a83f1a9c24787870a0614da579d0f71e4e42342f0930101f6134c09c935715de4ebc87c941b15e6016c55481dd159a507639e8330a837035402e80b9283307745544af381f6017c53a860115e61d5427c90ff282f) (ReplayFast.packedGroup 6 0x55862168300aabf1ee43514f278a2e16d4793404789223c9a022c045008d2ade18f8283156d557609b812b20a5556e28b84af0afd55662528452a51b4a3415f4a6f863e29baaabc1192605555602184b108b5554e1b88440aaa30324276554f88ce28ba9bec00b26f9553624f954b8daa12eaaa4c4a12a89551e24d95458b5e12e2aa1c019041955069be805eaa7f03644cb553d894e4912a9dc16726b554e60129537854201f2a9ac1372a670a3c03b55318926053403f552f818602a2a96c7c30f8217daa95c57921ef10343f04c35986a3e242ee8f8a986b17842f28fce978b124c0a88080971f13b487b84ea9707017432d846c9577073424480230076007a1d5c3ab07620e7c5e24ab995722d8c55b839115752d8e55c839507362e125afcc3516c618945af4ab995722e0c1d38b8eaa530c7c6a85519862e0c54a8c5527a12a3c8296ec7b525b954960a783e4818f031c061801eaa471274a665521854a02b2a8fc4a1230954762509350aa37053c3dd854eaa33053c21987bb07c5545e1178b74aa2b17dc15185fcaa271b6425d534389564d0aa88c5e925d1543e01480311c415436066801eaa171cfc197507f852a0a4c83f5095a12a43141479088a12b0a241429094aa130a0c7884c278196007a136c26d003d30863da873b0a9d021e014808695231cc43b34a899512306454584f31521306627b84f5184d2a2660c8a8909f230820fcc1f904c5541e01884a7011d2fa61da839b17d154162ca84bf893a12faa81c28d050e0a2c78254718e4a51c2a80c83b11292c063148b00a9ff21544454c358c62189c61a54fd89423e42a7dc09f10a553e6246847f0102003c13e4c41824a01da61ec51909ad2a6609b93028eb32a643ac8c4109ea311a3acc75909ee30f2316d4f90c5a30b43178c368c5b18b43188c2ea9f32d845b1862b16b953de3728884a9eb19a424f8478a9e71b8425e54f18282532aa77c15f0b01538ea7190a2a9db14142c78532a9c7127ca7154eb8f3614e2a74c12f280d539e285811d254d538ea7194c12155538e851849f29c5539614a8074a9c7124485a90a309761b1c85154e1806211522aac36100e9153e2a7847f0aa9033e06780c500c1537e2d18a32a2f70184031821b22f553760109452a9b71f4c2b654d982a20ac403f54d786ea099aa6ac52302e21602a69d355016e0e7429b54d18f3614da447c50b111d533e15483f78ce209f21b0c02926a20224027804d07ee02f416b8360a99b165425c54cb890211fca64c385298f0444a62c01904f9530e0158452a983168425c54bf824e4c0aa5ec06100c6031497654bb870a0442a29c49528a552e610a8623047552de103820b0c9621d2355c7010ec91a8e35184810d5552d61128616843f007c917821f06a52116422841ea967002c00a820ea963177c34254af87f64b1220ec043096202521f8c3f1083952b61f7841ca9571bfc38684d6a95304041c654a7a332529623984baa9471b8444254a1894212ea93bc50524ed527e24f931f8d9a12ea43ec87d263d527614b81cf091a147428d91c304fa0b1c962549b855a0202a4cc40d0fc5525e2d386d1096d525625b852b0d05521e09f9486a927051c03f51ab804a46aa909c487242615fc20687dca923211c426548f82f2071aa46c48d0d49210e8ac886d1085522e0a6856ea9131474088548782e20702a42c1272907142c29954818e96197aa3fc11f260551f60a193b4a8f7114c27a80b2a8f312cc0bc8092a8ef05e40e254758f6e16ec2a8848d0d414ed60b881c4a17b036c059508d88760c22825c4a1097140062d484b89e4f1edc2a54e91896616022edc09f276902b6056904b1e4e176c8468f2720023a4401090bd0bb551662da8550a1ef12bc22e50f38a46063a800c5db015a412c7939001211b124c09790f6a003516484684b10892176c056904b025e43dc08b900128ea1474793848f0bb60454006811104e601fa85ec11500f542362ed811528ea3c9c012908d21e601fc14d918b217951d62ed811500f63c9a101c73d040551ce11681e5000a013aa37c77b25894f5e24a93d6a8d308a4181544f8536513a0c1c1830125513e164807d012a120400a8278a1f71484a2750f98062129c044420384060caa7d0d25508124a726d5c4b3030a49526d3c2c30119223612b820c8bb73c9ca348021015a412c2ed8fa100f651ac800814728ae43dca0390f88f2b12c401e845d111a116a2edd4690f2a43cc01e8f27015a412c6d38dab08f6124c87b940701b2169494f80b90a6614e427e80070142027423b85090e521374271846108b6219c301846310ee43ec2ed85ca9f433e84a3480ad209651bc85e929f00064632a37cf2728db0084a23518d895a46323cacf2728d20084056904b28da1e547d0945721f2501c87b945d8926051c03d50fd8f1e16ac29c4795815a412c793945d092643dca0390f90062129c22984dd08aa125487e848108fe11ec036946d28d200849ff860b0cd211e428385090f2a16040af808f058642f414d946f00f11e56056904b1b4e36ac2c585390f2a1e3c43b888101b2140405c947186b21d0aa37c15f0202023c160827aa8bb3c9ca34802128ba4d1485e546d815a412c800946b813e4a7aa22c287288951a6056904b1d22519e06b9465a8ca02ca3bcc5510a9a1cdc3bc871ca8cb)))) (q (q (ReplayFast.packedGroup 6 0x46340148c9300623692ac2c67126d236bca3f8d0f092231ec185829d0dd61a9435387350bd21eb438e96a5192600a498181152b095a96b458da59b4a5a8e231939ead1701b418983112d155a862509578ad3712bc2249438a73f4e7c250969aad3f467c6b3569d8a3a050c2a8569b86260c345068a2f09721cfc8df80b509ea28c2b4bc1b325ed4e7eb4b8d8526d2375c224969b273e377ab4dd69b10e6344ab4dd3691bae5a74160969aad3b0a7433895872d315a6e2558c7f061602340af8165247e34e4056814325ee04dc4d6800d058e441ab4bd3691bae1124b4b8499095e377c161808d15de057c689923f2d332a640565697a6d2375ca1c91951bbe1474b4b8aef1a255a5e1609195238a14746af8d13050a4cf2b4ad21b1a7d5a4e90d8d28ad230ff4169568f8f864442b46c6710f861aa2b45c03100115a2624887c32d0f19c435353f380524fcab42c25700cd5a0e282856aad030e14a62810aacff1ac48c243b985120ee2b3ec73d0bed588e01196228c7b05bc21381c48b9b173431e915aacf7162c25c565b8b4e12f2ab9c0d501694dfe0108078a6bf00a400443b9861e0c340988411077145c624d9572a22314740a48552a21b127c36684b6a20f441c030935f00c5441e01d803922d24bb403350f582e243d287fc29907060b1c13b50f58a46050408650c78ce20e0c13d5055857a01f2805c02322e13eae33891c50806560a798c02304ae073c2f8820a9b7b36f487f4e9b86f21d926dfc6070c6936f6b3190552cb63cc4863910d1f561284a5084b90d824c0c03a82811b7a1b348884dbd8942599474d965b1e6236fc6de825d06060c2416091eb0b42047c046916f220e402c0af90f525ee118c9bf510dacc64154b328e9b006e51e4886567989425302b3bc2812ceb124c03e565ba1fe127cb328e9b004212e4aa2965b0b42441ab39c2c315dd59c6257848eacdf00849c5566d821a1214049566b893612e2b32d66521fd59a6248854caccb443497980291f56009cb32947920a9599e24e858f097151063389440a21b548c8865649893a592241ec83d11161e82942c44b250951ae08b946aaccb43fcb31c5af2cc3127c25c5463822e518ab2fc4710971597606b9465825e5192b2dd24f20a959664cf84f7149d595e3988760a8d30b04a345655893e594e36384baaca314142518478ac9f00ac98a564d81b65192b25c67104f14e5601484a1230a013c16e84baa18f5534863410982124e52b24c59d0971591e2509000ac8b131c27454378a0a50dab21c6d9110959062509512ac7f0a1403b562b8362554a0c6d62b031a51c298ac4a3262958f609c81371d2558ee3f091d908020f92b1cc7710f4158de39387710cf61e7a963c11f02463d2a6d9d2c71b6558d639f920eac670eb4340879eac631c8c317961b86c61d0a8e4c3f52c35215642a91c8ac5f1c843188742ac5b19648d7562b8e4a0c8ab14c3672c4f1ce4195518790460dcc8c3562590aa2262b11c24f04151f563b687d48843200c21053c182ea05ec9e056218b6e070ab0fc7bb0aa158761b4873d03fa0cbab0dc7750ac21f52b0bc7332c2d58661ff8440908b027c05b423786b6211411b561786da1d9ab0ac36d0e660caab09c2c1060d584639f91e4ac1f1c4c3ee560d8f861a9ab05c44908965542b04c8b5003d482e1b988192415581e36a84c0a4eb05b409f927500f6004c23d8092819f018c06792e2ac0b04ac03b56038eaa2962b00c37101cd57fe3988446abfb089416955fb8fb205ec2c255f9a35a469c02f55f787a6110aa21c505288557d60b0808cabe7008c1928253040d57c6010959aabdf0bac1ad82ecabdb0a945e255eb850649faae8c1512ba157a60a38080abcf1b0444255e58b4212f2af1c0610cb6017aaf0c51d297548fe28e8149247d577e1a992cb070609daaeec15f010d576e021801eabb30c9412a8206abaf0df499055d5826e01daa9dc4ab2a75574e152807eaba3009415b8080ab9f1eac38e55cd82be13742b55261896605e493055cb86d60ca20d2c0d90349572601e8062ab8f16bc25b55c5890209f2ae1c37d257d570632680ecab7f193410455bd8b42303a9b1c29b26c556ee21d86f0ab731f4c51e52b380164acaadbc01504421172adac023260156ce2569184ab6300f422e55af8b9a185261dc7d30eaa30eaad6c755147156ae13b8019022156a606a858b038d569e01b8259048e48540485241885e4902ad2c14b056201e2ad1c493028e4beaad0c0a302d60432acfc36906515676152959b829601e2accc243039a081aacbc24f0611565615c86712ae9564e2fa85ed0e3956462c784beab1f10cc21786f6a91b11fca465497893e525aac6c36b01d1562e36384bcab131b942605587870a09eaac2c44b014e1494086848f02be12640445245894e4912ac1c2a32579513e24f84baa6c70b249b1807d0016003c9a58094a6c70b2423d848126c6513a9dfc29b092a19c403e800f04f209f416393beab03125415e807eaaff142c08e80f6a5df04d42c9850525dd55f60988076aaf7485c92a55798b5a12e2922c031248a0224a77c4dd29dd55de0149196aaeb073c1c2827c8d1f1244246868f0aa555ce0158454aae31e1c341556f898e55b606884eaaad717c4351556982da490aab3c52309ca029c2675565845a014aab1c1792485) (q (ReplayFast.packedGroup 6 0x2b045c68d851a7233f4aab8d12971b2b04b498b91260604548cf87c309222e342c58551091a146428b851b2c1a31dc36081191a852e463e18491029214742a8858b171b13043609688959f2b045c88b8d18f22b3a67ed19f2b2a357a5c6cac1171a467caca8d67285e348a5c6cd8b285e34a212acac11a5e35f412a92cd171931ee13e93a504f12e36a3f8d0e84ab2b046978d7d259a33f428e962b02da050c0868019001a56845608d2f1afa2e3403a8c7b09220c2c142867104f2355435492cb04161edc12a86f69afb2a646be562b9a5e58aab45cd85015a0ee469c562b95825a04966962a9a8754146a156819afa5aac69444bf8b3a12fa67ecd2f158233f2697cde31a5e5746ae893692d4557460a0816d1bff19c4b404d2f9a5e378e248968c9b5f11fc69fc48d0d5134be9b49694971b2b045c6944119fb4da467e4b91972250bc6948d2f1a330a2409e807699fb5aa46d74b919b5e362c1dc8d3e971b1a8c3e18cfd15824da435187b90f860c346c58dff0dce2e341428d672b2a347c68c811f2ba12e36187830d171a0f1c5c84cfda6d2375a560c311158233f46f1551b893e530267ecac1062233f43758ac1062219c4b06951aac7712cc0bc8096ac67004400e8206ac5f4c0c08a83e8ac531f0c1f25583864a0822a40c47b090e1aa29e2c73d0655377e38087110bf9370690a93c49adb1d4406883529a8f0f8408083e89a0b1d3ca404ac19bbe19c416493b704f200545608d050dda4cfc048809508d2126423d848509663704338827b04f2074c0ea8ddf2b0e35b41868d47085e0bfc1338369141935b6202830d0326062c19e826705fe0f041df83bb0d5217f439d85532c5226ba6a3cd39293e351a682cac10ce20b2413c81d3276e377c181830506de099a63cd62926052b0633882c904f2005413d93b706160c343758091012a0c0c18283ff08f612cc12d95830d4e4f2c3bd8d6d295e52a40b6817d158211048aa87b71a0a31e2b15d21b1a5d341609881331b5d2b3e68294bf1a7d2b065688acf0d6e2b02b14c13302323462b08c229231157ee338827d1a3e5042ae8c3cb078e2b3aabac4910f86053c9065319823e03d26fbc4a92631309e01b92ed00b6309a6f6c7350bf9377e1888ddf2aea378e54c8ce89bbf55d46ef86eb0dda50f424c84b11b8337040569535276e357a6efcdf7092250eca1e8499090e12c425986a70f5a1edc3ed8dc11bda378c6ef86cb1c1b1f4c5334dc19c1a22146e04e0d8d9a1b447065575862255d437595d119fb33f4a4f8ceeaba355d437686eb0d8250f424c84b1096637044428ded1bbe1f4c981811529c2119451e5575ad1237de9b48df700d636bc09b80729bef4da4aba86eb1bed55d61888cf52aea560aaccc0c501cd560e33882c90d4e09ec1e08304aaeb0c4423d943d2a374da467a550b852a01da9cbc11d272d53868f8963aa77f1c9cb194b63a36e4efa1d5c3ab16c552c608f9320a8eb1244a3a5333852652c233cc4770cf136d6364933286b30abc6da418d86b20632a6cc5b92bf553263fd962ea68f129c9a3539f852a310283fc28d20fd3cc61518f30a18f0a9c8635055892a41529b0c3ff2c554d7e0119598a423129ca7051f5853e55d2700c5bb2a35371e24994d89b33048c9aa4d93892657426c0c3cf2c2135b61e896289a3f19c4ac14d118ce64d82684c36b2a15327606491f8992f1d449084c938e5e47d2646c4870d4d31f62488dd68623323463e8c93054e19c4036831306225a9c24887c30d4e1b0464e949f26be325a64ed4a11bc5323663e8c93054e19c46848c9d09221f0c35486a70be21b04688919f26ea3232688d4a11b0932766848c7d26d2362c9ba8c9c9a13324c15386710dd6583463e936900da0c4c188935f193931f664982a70ce2020c1858d1f1ada12443e186a918fa342401191c52b0647fc2fa85ed070e0e0c169834f2b32564c97483c50992154a684cd111ada324c15386710f8612443538d1f1b02467c36094a11abd31de1858d0918ee564a63ecd6d092219c464982a70f861aa468f8d112d1636048cf86a70d820c2c63e8d592b0617d42f683870e3a4ba42259195093237026c0cd99293e36126b6d6af1a23347c64982a70ce23cc46e384910f861a9c354864d0c725a2c6888d81007a11742578d930586467c5778d6c9b270c4c1878d9302ce144407e4d819b02467c6ac4d1199260a9c3388dc709221f0c35386a92d1617bc2f4864d273e0c2c63e8d1125d20524a644dc799260a9c7988d1f26d25a7c6c54d1f99260a9c3388dc72d6612443e186a70dda5ad468f95571c02527c69c8ded085e053c90683e92d72377a700ce0d1a8e10bc0a7920d07d23804b5cd63b10ea5ade3e98a6d94d628b43ff8a6cad6b05241c2958705ee0f926e0c4bb1b815ace6e396afa6d237dab51d47f1a3137de6fb949f1bad371e64982a70ce21bac6e3960d892258326e3d3692d5e5a8c6e356b1885e0c22b57c031094e461416093d4ad5b0cb410456ab82624c0ab54d2cd1b155a9e9b48c9d1bee55dc9f98d669a3f344ca4f8d1ead4b0cfc9b55585849e008c33891ff039e560c053820b0716564a649ca99192536d612e86eb004617c4104820b039a074435187b72b0a00546da558588c618748ba865e9b6b019490386649927324c6da8da5a93e02b2649d5851afa) (ReplayFast.packedGroup 6 0xa840e796f700fa082c10380c308fa4fdab87c5952e1d5c6e0308a9308c95c4e2f281e4ae0f0ffc1e9843cadef0b44b8f5659843600841299230aa6f1b1cb2c96f72e165c6cb8895372e0e00842499712aa6f0084a9b82572e4a0b44b93c02124b600dcb8f525b86d6496ab92d29d090e4a0ab8dd6f728ae5c6ab90c3a903195c6e2d7971b093612dab8fc2cf24630d4c1509230adeb12ccb7a929cae3751ac7f9570b88ca4a6c076970b0de630b294dd29b06ea008401b96bf08f6120c03e91530186039ab2cd6f7004200dc03084650d8e00dc010806100be197432a95e315265c6cb8e972125c65964b8f9254ae47028c00f565981a25964531572180423e84b8fc47b2e2701f41409712ae3b12cc6d5818325c55c6e9178d510bca25aa136c47b090609b403e5719a3ce1d0aa9bc0c52a6e4952b8bc33901cd5c5618a831904195c4e99d84bf21095c4624d849d21995c2e2f285dd210d54de23d9536ae0f12dc25f85a921bd5bee010970aa46348c403e54fbadda25a401b97072cc6417424d96fb20ea1654270970f01aa2a4ca7d906f0a0a11442b486b3096d53ee81b802109264bec03e82a5022a051c82994fb1fc55c3e27084fcadf7353401080370966515c6d5818324aa3f8c971815f00be0354b7d888f20dd5c3635c8a3cae17124ca9b5709822a4beab83d709224e434437286f32e0d5c26379970921da1b343038465253609ac61957098de61b54b83c465146d5c1618a83190e0e1c642fb820cae07027c07a56edadda5be2b80c25304860d4ab76c9692dda3c5c24d95451de12106428884104755bb6a5196ecadff1b8425d56ef851649fab76c9692dee3bd2b3bcc2d0c0e56bc6194107812a120c24384b3003e09fc04880cb020d5626af9835292d300dc22496ef2dda0084917879508c625a4ac490ed2dfe4112ac4c03708920084917879508c625a4b3b903720f208bc2f086e50c6e541483a94571fc656242d084f920de5bee24992fb022a4a5aac4d58920f159de2d7960692d303b401096fb2dd6410c36c85dd0de625a433494f5221a4664341852b2ced5bfe2d7910cadf7008437096f72dfe1774b7d86e12dfe03b437986690bba466c62682810516134c5e2902aadff40d4b7ec5e52df70a1c99c56edadda5be6aa68f20addb5bb4b7796f70dc23bbc2f28287294a1a12b7bc6e124b95bce1178634addf5bccb7756f5a8ae060cb7a5677acee40fab79d6f30962060ca2b929d08925af4b7ac0230542073c9c192cb00fa57cc2498156ade712c492a8fa12de347fc9c180cb01fe062ab77d54d1e425bb677896eb8d8e4972b74c181247d5b9e2d79588ad1b12c4b465299823a4a62b72c2b701594b3e2598181259e044ab71d4451ce55b8628596d2adbf179445b56dda5de5b6e93780acadb3001c05b56d789265b560a39262ada7047429956d1818a028c3e755e9892657a2a7cd0a11fce518c8174245839e53e2108c24504215b3e0518112ad9b051c28e8552ad9704b40d454f9870a0a7c13b526f854a0e140a294cb29f249bc04056c9828e5b1e28e810ead8b14142c9856a9a1f01bc68756c3870a0f92b60c5e5050e1a12083c405020e062ab5fc037004255eab5ec037004648bab5dd12d20c25ae6a319010ad6b047c09581391fbd4fde10293f6ad6708248f78308a7eb00349fa56af862a0c6410756a9826204f48304183807e060ab53d09f29d24282b51c50b024e14d2b4fc44908d222bab4ac42f07d15a4e23f848d0d4d4c9e021924302e64c9ab46c74f0ea2010c230568b82da043a8b3c2af0dd617c41288d0504120c548b3468f89221a8c34786a8ad0304e409b904cac57127cabc55d1859a05dc0485583984e019aa59c41d059a0b2cab184b10086309c231845d08b6019c3a791570e3645a2a04c6cd0da245229fcc58f0b4e3afa9efc42f087636f28b3d3c722ce0b2c1668dc1274b10d412d8308a2cf025404b8303007e05dc8aa514589361274750507785661f0c3514d858da239aa6bec67127f12e3624887c3171a34e26b6c58f0b4e41da6b3c13920d935563a78460984f10741669243096200dc12e8259184e016c22e845b0e1e03448b34c2784b2097420e82cd0596490c2588449006e48bc3ca8d6d08c21d3c1108c269a8711940314d3985665832697c491281134a624886a1091a152a646c47b1919348e25294c29a271274687c51108f133ee10494b305ea025267ac6eb2ad533be126958299d3142c282901281f314440b180f899cb19c4164827a99bb19c4164958699b70c6c18b8110972340c40938fd4958316742d9914487731274978431185ce2212185c6710d4109569f08ac106220954672830b259a33a2185c31104aa33bc12a831106164da467a87c30922053c9068cfb093a2e42185c31104aa337466d831104aa33745608ce507720c2c6744cdbaaae336a63fc14302da4b3c3e74c7d84a6017a63cc73b09ad31de09e93028617467caca921b1a450956560825506163614567d2cd01590c2e12a8ac12a9a35f212acacf04aa2b041858c791b0a31fc8cf8d5f0be217d42f6936918fa375c3e1814f25d215442dd8c7699fb149c9ef4c79959e31e40a7849f172131e6ae88ace98ef19c437b86a697231f0c24884bb09721b042c5960d171b12342a84acf95822b3cb458ac12a9a5a02567cacf04aa))) (q (ReplayFast.packedGroup 6 0x127c2ca86d5096d5cae8b49729a5c6017ab93c0ed14bd566e870860721950ade15b959aae4b5bf473b571d9ca25c7c7594e4585425c74b7e8e452e3f01bc9c9571dadfa39d2b8dc7510e9a161a7f5cd350cd25b047f5570b80423e8415081cf0e1201f42408c7aae1312c422e92430c2205dc0b996f9a5c645a403356f78d8e5412b7ac4dd244d5bc60b692f6addb0fa413783e2adbb1cf419656dbac6a0cb439c854ea9531eec41c52e5889212c420e924302ee485410f82251a1b325c2304a55806e0c94011971b00be1124258968d2486090cb5e81771b810c9601180e118f907961fe843e8187030ca54832514aa079486d903d1a1a42042f292e521aa5b6c148879b0cd21a22b6dc0ad253259de9378ff4a5cb436c84085e525ca435ca318ff524de02b4058c29101ae0c7c09680b103d14b9624984b328d63fd40c092e4a71f046c06b928f863e4a3a686c1e5207a2954686965d21a934360f2903d2cee29520f2ca5503ca343483396cb271e418ab62c669286d4e3e833938f20c219a436484a92562343c056926f1fb94e3e249938f2daa3f72b5fc41320d14e3e83392e780de1444254938e9a1b079452a92e7254e3434a3592392db63f9a686cd0d2cb14b9e89b859928c6405cb6d84112b7d34366c98d0d24de5afa686cd931a1a53a407796ba9a1b597489640b1800e02c20f2d6c514aa343406d96dd205e1794143822d25ce0792b6ec0db01ca5b747ee81812dae134c543924308cd5b7604f80b30242048c0568d9320c15b2e953902ead8b343452a946b254e5b147f3965d2472427cb7480acad8b59dcb5f926f2cb15afeb2e9010acef364cb2cd2390159570e33395c2a8e719a42528478a54f179414394729a1b295483380dd1a1a55948524d0d94aa419c68690172cba5b5c8984d0da8d6419a52aceaf1d061b247308a551d5216949538d0d0a1602b4726814501ca134c06c812f14e9295633486c92d8239cc2499263028e2952953c12f254d24e627084e9127156fe06c96ca94ab51ac7264325a9523bdc19284a9094a3cfc7998a5524850c96a548f431e3219a436496c11e12030c7118ef7198e330c06e92d72582014c7998027045208d4258841d24863d0416084092dde1af4056860308c2117414f82cf01a203941a9899f064a56faac4c4010fc152a624f9653295154de28a8878a9f7137454d54f9825e14e2a54d54d2cc64112a2cc5a109814d96237845ca4b708b494a45d783a2175a91cd2f3025a367a918c7e7180d367e001929e9a6b01bc69a4d978b1e39926c1c51728b1354e145879b1a5b19a43434d13804a0a8491c4d0d85161e6c09a93648aff5954b7c419580de344a061c0c3032a331c6f58d890afe51146b2457f80421c341a89230832b030cb46874d0ea20654010954d1b3e34b46c1849b0d8e19a46868d530bca1a1414084bf096e01f46cb858b08f611fc2bf4d0d80421c24150938300fa11ec2409255257e057ca548d93056e364403c8145111e3432923c49f2dfd48c601b82a1039e4e0c03e847b08fa495400f80ff015132fe3e68830832b030cb468cd51972528c65f40c38186065478c90db207a19a491890d70952343c7fa95a32dba4352918d4570ad751ac7fa4195818606542b592311f4253e492d92552d7e057c23194fb24e619a436492472d82427c84b90a109c25b12a7dd4570cd2501ca358fe6a4b753e4010847b096601f4152925b015953e6a22902ea4b71b2492386692d82427c97790a0a48f568cb7e94f8a4631bcc7d080ed24b653ea7d0c021006e0a840e7807d248e11ec23e8fa124aa4a7400f80cb246153eea2290a2a80f1b24b60525b8bba1b6c52f5231804248c4b2c925b00bd15ae0ca80c30ad64a6ea228f088ad7030c0ca80370d924a6c25891ff280e325c79f846108b612a430184630ad63d02a03cef7198651ac771818126920b04b7780ad039e47fc16782d1053e028cac4529b81863bdc7998dab01860654364929b04ae3bdc25986c9004600dc06c946b1dc60604291809905825bbc056829f070a4cbc089529b9e663d0423286f30bba59da6d5cf3f1a8b166462bc4e11537036427e4a55830251ac77149699a1e3b8a2b5c5dd0d9219a4342863505ae1af20cac0c31e86419c6f48021032a1e54231913b0ad6429407685e1153644dc2cc89690b7e29522b5c19509623e8492196f11bd25bd20cad0672232129454d91370b3213844b491310a0a501c27e81950ad525a6ad189689537515c4b4d46b202d030e01b89692dda0084a7d9537018640ec54d90292e360354363970b04ae315c2598dab03065c9c94e4d358a1653d262bd70f20812a6e01085e50d8e19a43428281052201e403e903908f6124c0a29255207e3f5c136c15f111d030ea9b80c304da035462b8a9b18d31b84b7e4c5781aa12cca2b925502be1b84b7e8fd5111e027c81884932e1202ca54dd02d2e1e40ca136d5370dc2030c24f8021006e017c03084652bc6092c32a865d04be5bdcb8e8d3518ae09b492a80d102fa2a6a62bcc9701462a6e94d85e5153631a427b8c569a6b4b2c2778d35245e35142708954ae3b00dc010806100be1974af184b303065c7438d922f09da232c4bd84f712a95bde3708021006e4a740488483096648bc9758a5f0bca4a6e819939d1fa9030e01080372e365c9494d805d24b6) (q (ReplayFast.packedGroup 6 0x5dbeb2a8075052a0a0421d8309060a09341208fb90b7633c467980ad058e49040a783532edb03140e2576b8cd21b0c31b86830ea61e1c41c5769880e5d9eb2a8fbcaebb57fc41c575b8d825282203c43b080e1bbc12e975a9c67126caf24407aeba101c7199748ad8b16e42dd8eab2d8a3aa2bb2c6690d8e1a1a719d75d080e5d649878e32aec733f4089576182e2354abafc47b0b015d7612886ef08765d6e03a828106115d662509652aeaf057c0e255c988c65722baad16927115d4e15583089ac704f4a854d5f852e565a203c6ef0c3e10ecba98407261e01d4a8e8d5f1ac612b41b0575384a21bbc21d840700ea0a04ba8c301058212b49a84407880e5954ba057458be61ce41045741a6d23ee2aeed3571f71101e03a829505021bbc21d97410052101c9cd951d80520a04a8e82c126220c029cdc5bb087602b40a787bb1c025a542568d092736070a203c295050216ec377843b25ba094418082c12a3a02b42dd843b029e1eec7009525106a101c3c087e3237e145c906847b2bba1602ba0c075052a0a0421d9655015a1eeca92838526065cee08f8f62810f057c1608086add3057c0e156138052013c9a882292c25372e021845a8e8f15443a2c11500ed1aee3a287470d75295628e81490aa1030eb468dca80a75d14ba090db093e5d14ba0805301865cec84a90db26d24c0ca6690e3023e43a4b748ffc80a75d04ba280c32e760a0490d904514aa3a2c06d930326d2014c08f90e304523ff499796f094ab5d04ba290db2856295487480d501be165427e92e509c24342997c00d265d5d3e36e9252ae8b5954ba2574d8d8e4ce2ba2d7452e82420498780c2ae8b5d040618075052a02b4981921b023e40f47f58ff4ae83030caa697452e82467c852574181865534ba29741260604dc08f80ad1fd6405aba5c65508dd5d269878e72ae8f16dc0e252e5806e0c94011942b08925a34b5e92e4ae8b48dc0615743abaa02b2ba0c0c3246e5534061973fa436419ab9ec5b724b15cee03a80c2a33319a43619198ae7304947fa5735ade23fd2b96c5dd0d8636fab8ec1432d8d5c2e28294d0adcb073c14f814f04f212042a8568b82861474b455537a22e419496b8eaca7b74bac9a452e7a5ce3f9a0e8c44d03a2007a335c5e50bba428a287c66b0a1e11e29cec51d022549d608c93da8143028404f9536a2db19d413c4feb82da354a6fac36706a511d632186f2856f008c8b640f3804a0ada061c0f3018611d46fa86af202e3fd433486c92d823f9c012924f056e40442bf80ac9beb11d407980c31e863c64771816d0cd21b24b608f091aa602b46fa857f1e7937d6b608f0902da354c056828b198e330cb7881430a3a004c051968b0712466c3428f410bb2084434393f50f0e1e441378f45013216ec23d85508d5f3fac93a447581e6030c35784750016008401294791bea5c7404f96e301b65cdc059972d02425484a984df581861abc23a800b28f2009401080f31d5e429489b8df502be490cb2791189beb036c44791312a620a94056831f024202e223ac0c30d5e03cc92784751bea5cb4285959d015a04a4a684df581861abc6fa924308ea493c03780f3273a4354b9c90c8a73b03cc06186af056e02b46fa924308ea493c077828b05425c2c23384d3173937d607980c30d5e05e40af8475249e223cb72447581861abc92780f321b644c4285939d2486446423a90a52b3a02b409493af0a6644dca1594791d5e009c1168d2309ea014223ad24f2262490c15b84751be94e76927826d22611abe0798f4300de030cb9a92431e664e7479f86af1e7a5ce62859472a73b12949ce46afa4863ccca1586af1c455cd60798f430cd2030c0bc9734ae6f036c09180b2ae6b3cfcb99c4a91a1d5cc601592f2ae5b427ca2290d4ae3b4b9c86b56e5a1aa44b428886690d925b0484f809f01ee045409096e500f1570eace80ac9beb142c03784792b8636626a9d1f5070a0504246810e8d5f489c26e8d228aff1b246a940f3818615fc6fa86af2a9a03cc00580251fd651e4b7b971cae4b1b1c99d4fa1863e2c5e09080b681e71abcaa69275249e3e8492792750d5e553402481792ac6119c07985a1162d03ce02484671fee127c33480f2962f134c60785b9162e12dc36e8e451ffd2c5e238849b0a621e3c86940f380de134c06d809f162e11e407980b28d5f5534b92800b1fd651e47fe90e901b601bc24e85950a2213f423c84e12a0a4344921815f0d5e15b2b92d275249e3ff487185a10a165cc4299571da10a3fe42f286c70cd21a1469a82812a62437ab36c58f1c893fae005800d02da04fcb364e458a16048c2994df5818615fcb968df5093e39143638feb001651e4a828e869fd71b1c92795e51d093916b968df50dc23914005802528f25414b924e45ae5a1b846fa849f24ea493c72295052e39391692792750dc2127c25981792ac651e40c180152b3a391403e847f090209f463d91650e2613b42c44df5a856008497e92751bea3e867d096f71a6a3fe27d0d6f721bd37d6010927528561b846fa959d2e1654143708fea9beb1b84a8292fd28561b846fa86692d823e84854572dae5a127c74586d52e66002ca3c95051d795cce92795e51d6d5cb6a15802125fa49d4b9690e921c63ff49d79731ab3a04a4862572dae5a5cbe24f86d52bc95cb697e942b2286) (ReplayFast.packedGroup 6 0xfe01f8074ab730b24b1d5091a67e021a01fc087050200fc1288c29985221f201fc29505260a043f28087007e00dca15825d2ba21f847378281010e1f4c84882c905fe06d404850918b2e2972737d091185310bc16482fe807f0a4c01f9655213d00fe043933f08ce0a5414982810fca00fc2db960f1cde56e473b403f810e4cfc233829505260a043f2803f2c1e39dc7398e6f0b361f4c0a794e1185156e60a794e12b71583e1499655212e593c850403fa8f2489c0bc8517096658ec01f84ed0b0a0b34b0750b78bca177485b579d8a0a14c2bc7c2992f1d5e6e2558478af330aac18057978d861b1489e520f8e7a483abcac25100465722bc5c03d08bd56d616082448bd717ac9fd551d878e09f29fdc60f1a211b5eaea8dbc8cd7093cada408780ea021c36b866b052a5e2c6de52318582541a335d51d0cd6021c36b9795039e43fc21782810cee1bc4acb8fd90cee1bc42ee96410d865d749fd842f0f0e5a5491883e4af2b19ac043951d0dae5d6421782810cee1bc4acb97669bf34c0c9b48df91bf6047c1a9901d02d6354abb3d32d1d591b5e14a86d7015a0a54a8e86d7293e3e9a36bc0870dae59547e046d7acaa5d9c36b85dd0502547404386772f2a3f643c3842f2d2a0f9443a83850de25cec56d87ff16095e563348682af27035405c5231870e21d43ee8c030ffe48c2bb3d51d2ecd5e46120978f858a0bfabc6c6690d8a1a0abaec6690d861a0a335d51d010e5d743358074aea704dc05655b3826e36f236ecfd90aa119ae36e866b052619dc0768677214e428c37886d714bd1b76250930f2a261b7485b44738d0a11cc25b551d80ea5d4c04395b32a3a0a54149828104ba5e34bc7842f2d620bfc36094a1085e35948538d61213e168c3c782c5058e14c48b4850b0a0a3f9c850814102e206fabc7c0ad2cf2423abc6c25d052a0a4c140978d085e5ac417f86c129420b040a7842f1aca358416282c722d201a40df846302be541c84b578d9b7a5a8405655b3ab665472bbec315062e0f7aad9c25100ea0a541409753010e008cad98dbd2476094499b86c10046193415b806722fa00ec1038315294237c487f9168ab67094403a82812ea60a54bc686c12f1e10bc17f82c12efa193415b80272b655e3e14a94a101595e3612893372f171b7405650afa6ae42babc4c4770a615e1e14c82feaf0b0a5c18157838f222992bc0c5051d295dfe3268068aefb008c91d46dd8dba5282bbdc5e50d155d4e043807505265d4cbbccf832c563e32bbbc0ad2ee358ac6de576f85325ac2bb6c5d924755dae3628d2caed31c4c26b5747826e4d5c7d1551d810e01d414997472ed254749968e72aa3b0a4ca8e96a11cf9547614a94a10d821b749ef951caed35d1cbaec0750526021c7c6974f1f055d1e03a82950502021c12897532eb202b4217933705fe1b0416093fb265a19a42568df71d564c0c9b4808d022a3aa40af9746aea7094403a82950502021cb2a8fc10cd202b4217933705fe1b041608df71f764c0cba08115023e16dc9da8f62ae931794b62c6c526714fee9968eb0a66f10bcba94d5f9fb20722203c74b0e9a20da043c40700d6357c36080872ed201d41408293052a528433580ad0cd212b423c86830f0e4c4484f94370a164284bba8fe6a62316ec920814f1c0221166849694810f357c3608087080e10ec33b8023049e21149888281052a0bfca5080ad266e073c16382c52476081c18a873d22d21c2c2fb5337849e49c4033803d08c94c4699b94a1049e008c21d95d5015a0aac17f931127374d5c8975311887616eca8c9241029e38043dd80df01c20714a55969510d6102422584c925f2087a6afc4070876357c988807505020a4c184830504520b04bac866b214619a425686c325ea1a0c31b87d10f0e1d4c41853119abe101c21d8677186a4c44140829306123e0c7c48229221a162cbb553119abe101c21d807726224e6c2dd95dca73704540e49357026e3ee405687bb2eb94c4633b8407186a5d326afc0870876357a043c4072caa5da498880868a5b08a49c240878cd6021c360852d1d5a5dbc739452d80d600a403a930f26060a0414a939b0cd212b484f84790a5a1a0a043d749087600a403a930f009e0a041148087060216e416093fb21414c46bb49655080e4c44360806b2ee2177499686692d8a1a1434184ad05020a543c38479015a5db475494370a163aac726977582e205041c29288aedb10ec0a796952ea34904ac696e5aeda0722988c4072caa5da4bb8843b00d65b9403a8281052a02b4ba893112d895d462ee806b010e19a425686c308f21a0c285852b0a5a39340a08af8adcb5dc421d807505020a5405696e50b763aa4988c02926225d42b72c43b010e3aa43dd88352a4a1f449e584ad0d864bd428b82c12dc9021e014804d2606013c06a81150452070c0438300aebb5d742a7577180ea0a5414080ad2ee25dce9b4912eaee310ec3dd952526060e1408f9014aedf0a4c99b5769acaa21149878f82908b595421d806b00ea0a0414a97690bba5dbc36080ad0cd21a0c3c388451f7250dc09c8fbb2ee20c7405b809b013e43d47b1577187d20f840a0837d1b323d8a422c43b029e5494b4a8385063a3d8c08f8844aedf5dbcb2a97690bba01d4140843b00d60c2411486690d8650dc34186371f761e1c3a985b91071))))) (q (q (q (ReplayFast.packedGroup 6 0x3f4a652c073194a5f3c90d8e68af9f329499680732dd3486c7bd4ca580ea1f040398ca52dd25f3cbe8d36922615f3e981807324ca10bcbe6d369026e4412b74d3691d6d499608a9264994b32949818073265a04dc74c40ab805201ac1b09353270a07640558008994b3294981526580525ba2652c14f050210bcbbe8073265a32943d8811f1ca934063d890168f8301cc3e08a991f511f0603993691f8e340467f8281085e4c0c08f8f670f6314740a783852a4a04443d887c10032029c932827caf6f19c4bdb523182be48c2986d30d18f55f2e159868ea7f34fe4759859b1d715f2614e86a6af8f097437582b32d615f163388c7aaf8704cc09e8f6eaf8304f493bc79324ed5efe0b18f62aabf0accaaf57bd891a154a17cc2f905ea09e2bddd3471d795ee63c98538af6f0e1435387bf2bf52e3682594a10b161b045c657b588c6116abd9c2c7218d5ec6b3c906ea91b523429291f6af5f1ea438e57ad8dd65eae2488d7cadd34d4c250904b011203542c596e8a8d31f0c24886a8a6a34e14a349350aeaf1284825808d0b165d5a8b9c029270a1284a509185045245cabd4c37d07c91c3638684d0af4f1bac3388d38a9b712b4288816729b51a3e3e1868eaf4b059487c5747ae8e01da039c0732caa5d4ca8580acaed745d43b2872f041956ee21695988cc71d3c3a5866280e701cc03a529d88620c22039c37b0cee0a04add929d00e55cb618a8319040d5c56259818101251aee21886baa53b093ca0d866b2e2a1934a97407386f656ec01b8293050200fca1e933f0592126424384b30122561c13c827b001e0e0c0c580c500be08a412e80732e5a544c94e572dae5a40b2039c06b206a01cc7f655d9858e108c17f55bba4365dacadd828126060dec12780230c3e00fc33b866b039e081c19385f70b9e470c8fa95d92c82047c7ee552f849e008c33581cf21fe57cc1038315064e17dc3858717089a173c9c492f9003e47d4a9757a3a43640d2bd0c54509a556ee90d976b007e56ec7bc975920c956eeadd803f26065d649b4811f095a41847ee8245247e5e5e0af978585820232addc281007e56eabb5d21b052600fc81797591ed55c561649784abc30524af05713a2de1ad490856a7826e3972aecc075052a0a0498181150bba00fc7b78ce126d2047c16282c71eea3d6c1c2851d2eba04443c380a307ca0f9c6fac3151be956ee9b48f752606073c87f8cdf19c2045408f8f5b048a0e1428e82c50222003405195d906a5560e981811502214c66a4f9034a5cf0aac0a493f50f9d01ce08c807286f7486c1bd529d852a02b4140930f21424b9c1c2958704ee123400c811102925a9a625c6ef18950dee1bd965500ea00fc1498295205e02b4164824528fe3f7285bc2c9269142be04f9318997f047c7ea4c4b88620c0236bc4310609143e06280e286f759541bd803f243639821bdc03f265a021e90d8f72807f021c287803706f6560c20e803f049e008c6a1403f810e143c01b9583012205cc94e84872ba219dc01f843b0dae0c1c182843b18620a64976874b080e16ec65f46d7807e312c043850f006e560c0488173253a121c20e837b2ba230c441e822905f21b5c13c81cb2e2520f621d8037012205b494e8487083a574417f82991a86003c13f838d0e121c4441e8615044d20f6618916908ca019a01fcc4b06f600fc41e4c4b810e143c01b9583012205cc94e8487083a0decae8867705020a4c61886d7189635ceadd82fe8daf08a49768d5d2e5a35ca1bdc50f007e0974ac190b715ca0dec91a86d695cb10ec377936c86f7021c01f850f04ba560c85b942b296600dc048817309de05b494e84872e2a0dec9b6842f086a06c40da806900be30c40079215044e09fc322838d0e261c0426b875886f700fc043850f04ba560c85b9715006e02440b9816d253a121c242847b2ba20dec0e9822704f209fc320863905320e340348dbd0ef606ac0d98551215e04dc2f28ae4ae2b5c546f8437b98620d4c21a837aae2b5c946bd437b84ba0bfc14c8c3122d20d4cb958069001e195c13f837b071a1c0419850b785020a549ef82fe997f1bfc384874d197d39be011874b0ca25c548b44df9828206fa6acd27319f71b0425d450f8a1e01d2618c317063209fa5e0c13d024a404241ec669216e5d34bcb86848d77094437783088a1f143c0439583083a00fc1408293052a5dac234963b0cee073c43e9335185243fc13b842f090e19cc1148241049a0c5c9e583051b821b0437886ff0e9617dc67d83c7106616ec6fc85dd0c6a2f0435c8c308a1f021cac1841d2c7649cc01f828105260a54bb584690cd219dc03580ed2f4217743618e6f185a1bc4a1b850f08f210ecbae86bb0a1a0bfc11486352e5a18dc3028d590e4220f2bd0d0a321365e7e3638884aed74f7c18282ff0d821bbc12890a7110a4272ac1c2c9010d426601b95d109625a3420e958308ba0b2c3879168807f01d4b158295015a10bc140803f0fca021c33b86f105920c12848c7912ed533be1558cee9cdf426444290a098970a041648302807f00fc8488c4b26ae021c12e979e989700fc9ab87e5010e4244a1580372ba21f8401f852904ba134c2de828105260a5473785a30fa6312abcfc2811851583e2ec978ca9bf17943445091a122119c01f85290fca021c164963b0b7a537a91ac42f2469) (ReplayFast.packedGroup 6 0x20f68be819f213200dc039943d0592121c0488c3102da20f413595a70d724cf4690483d833e00dc164809102da50f4243848508f65744a15917d00ce018c41e81b30356003c9f19008833f0b240cf470b8dda4a720cfd17d283601cc01b80952812067c6154351806e0244033830305fe53c43769360833f0a0401b80950966121c048941b19ca30c49a893e3080a0d4437f870b001e062c2fe806319ba04049e38d330dda0bf42e18a23136a067c51954f1806e024403395bb05fd30ae259848709321074a78954501da0a048529119227609e42f08607044230aaa04d52f083a45f4a04826b0d715026a04952f806e0254259917d00e65814a78d07920ce41d46a5c595221935263668dbe9a67349c1478d3296ff352c6a492eb1fc11ae601b809509660a746728b7f17424f2c35c8ba4a81300dc031800f27c529563e18a54a2fb0b24a04942b04ba019c01b95d122fa02540488ae508f61214243816d036206cc0d582ff26da0a04375900980e6474c13f92c50ef61d1c910900915c55026164825d00ce45f40398037012a024461b84b3018a1bac37785c301ce0ce4a04818aa97b419cb15907ca813121c8e9827f2aba0e2c0808ae324ae48829a8c03701220a74672964b080a4d429c6c29300ed4d4600794bca6830524b684ac18b522b022d5c5ab2259474e14c82788e131c248e95257890a11ec98e92570aa14c966468092986f00dc0488307018a5802619d7c31eea04c47d14b5f96be30dc619862916c1463e72e828f1cb1443e09b811f1c9141b638b85fca0134024092813d203d40268048127220910de21b871709ad1f063e080749c0b093c01181cf264a19aa675cceb2149340612792b3041249c418e97928f831f046808e0526053d86a3190169c0b01ccaae8073023e04549b4812b20de3f8c14084ad2fa9340698187c1022a04dc7b080ad01563814140861f2a5e02ac9b4861f00e603b468090ad0bc24e32680c115050210bcbbe87c1023e3d8403982811bd634027b0c28120da5f4c21d8f60a0db10bc7b04fa7a41e081a7b0d4a12eae1b04703c2c10609381605587c100e64cb4a4f8eae8f8301cc3e096e884830934120835299f305849a0957e971b42b49d790b2815701d467c8e05171a02ac1118e069c1753c4bdb86a49c0f5dcc25093691532440c703954520d9381e9b48281085e5ac4a5094092abe1ee4b0e962e99f32e341118cf89c0b088c5c680ab0dda38143608e069c13223c04f8e4502be56a40594e07a9425dca702cfc51f7a525c7e84cf9a6d23f12676c4032a4933ae14780ac971b33b4055822300ea33ac5c6849105025eac981812b026e047c82897b71fc133ae67c8b8d971a33dcb4c9303171a33dc09b811509421244a6697d322121edc6c14b8d80ea1bb41408ceb0dda12443e1814f085e4834b4a8b8d226a538443a96b7227933e636094a124364192676c22319da486c7bc4cf7829e10bc15987c307d241dcb0e96b099db088c7de822319da2a647d34ced844602ac24887c3029e4834a918fca8157088c0398fcf00e644ec03980ab1d82412ca50858b0d82552483c807500e64da48a38e071c160a0467680731532443a676d6b1029e10bc12c82472dca07148c78304815712847048e0500ea02ac9814ca5869a0cec073422399ee32941118ced19f23d827eccc470ff631127b0c07526d23d8490d90609ec31284aa28f3109424da41409031051e19c48269303022a5ad46ff97972b0d33e61118ca500ea33e437582811fb2412cbe9858b0f6e5cfa676cca519ee088c03a97c704ba1bac1408309087633ae54c97d30159088e67b8ca5044633ac90d93691ee933ae12e97c72e8e1bac14096b326a1088e65297a72cca329467b97a72f5a17bc2f4835904ba1bac9a88077022a04dc08f8ceb19da3d849748222aedf029c088535185020c2421d9777051e5de2111d5a10dd64f5414e82c5058e4e941a9421f843e088c1a9526581b62a1a67bc07524ca5a649328ca519ee5e9c9b48ea92606376c12a84ad015549966528cf726a2499499696a7a60604acb535265aede4994b1ed63d26054996932843b260604dcbb8576f8502329424886eb0ce21a9c3db97d2a6a3329467b82812ede0a0437584a126a15dbe3758fd926d24c0c3388115023e393ca6586a70f7252843688eb8a4cb499498156b38dd609442f896b319e933de9b48cf71f7233e6bd3969899ef33dc67c9665a60604ac09b8f6e99f333dc9b48cf915323e8a67cccf9153238da67cd3030502047c09b8f61093e33b467584910dd619c46be86a70bd217bc3db87ad0e3a599405392f7097205c42cd8fa499ef4da467b97a724363dd267bd3692f4e4c0c1408115023e3d9467c8cf7085e1bac6ff816f02d645541844fd99fb22e32b9fc4912d261b72652c0752f9e01ccb9f8ca52ede5f3c03984a126d25f64beb954520dd5f66039921b1532414abebcca52f9e4c0cbb784a1050201cc08a812b023e3f8cbeac51d247e5e5cad5c3852b555f3e65280752ede5f540398deb1bd20a049b49303153244c408f80ad2f9e405abeac28104ba5d6cb58830908765f4e98196a12b655f3e21787b0aedf01cc7df80732ede598c7bd576f80e63efc039825d093e5f3cbe995d52ede3ea2be9c073093e5f3c12e8281061210ecb158fd2af9f1b0437784b70b5a)) (q (ReplayFast.packedGroup 6 0x357608f8fe29a4312cca1c4ba1870a561c13b848723f5231e2d986d10981076e9b188c7174234840158bd31aba0acc96b8ef720c201ac09c935703b6337404f8fdc9aef597479e4d5d815a357477b90611ad70a3c9ab4d5d815a035c6a4c12d1a670c7c05c4d21818a3abc7548d210566031460d8cdd06fa36647264d219a42388a5d0c8c7089e03145d0802b17a634cc9ff97a72a6d34ce05692d72a6a3bda5e9d2c120cd2e860628eaf1c4634cc159844f018a30dc33881d303aa51a469c861d0bb21b0437584691d5a17f4303873d0c6a2e840ee8bd29a670314690ce61025654cc0564ceb85663372612c78f2f19231e03988c726c63bda463c073118d02c62f280b094e714740a495aa918f113c062846701ca0364a3588c7150e51cc2698503184a371c056812d14e602e40a3831f1fcd30962278e23184a3b8c69184b310ca060426e85450b01339639c833098530a5c6144ccda84251a2617c16d012612140894c1b853a33925dcc1252a652b9621782b32c5125a63768d7c927b504c7864559ac3a0fa2295c48708f6503a202c8f303c223e2064c0c909dd0d4618f81e882e706ac92a40c5a6c614ac0b9942901be4b9406a824f0046506c01b95d128560d4406292731a8615642028e6f127a331c6619168927b1b1cb1584b72a0a3d4c2c58bb90dde4f32202c24f2852506c01b91c10596190420245599e863ce4b878f5082e714ac0b980c51e1250ac0628f0d06a25bdc788452ba6c633320b9d36302e5060e259818282e733344b48ae50cd217940eb835101da50ac0628037267e0b249398465012205cc0b684ef183614ac79f97331dc514ae33485e503ae03b449e84790d8e5c9434184b7185a0a0414887870a5615643788f2b26223d1a572c969199a50ac1a880c51e863d446a58f5492d33334a1580c5006e0974a59927319d619a4164809115ca05b461789691e7d30be6668037012205b4334942b018a1b1cb928c2f096e0a0414897331a6a162c6908f2b24823d1a675cccd06a203147a1962b1eb20b24572483d8c0e178441e4ccd999a12cca1e4ccd818a333499f8c24999b03141a8849f267e33347a88efb0d8e571a666c5952a0a1b1c77f8c571e71309e258846329f6372a1a8cceb04ba309c23280c529ba0d44a1582c90ce230c49a88cd1198e352c6664ceb99d650f2658ccb1195e0d4a675c4b1006e50ec6a1800f186f0b249f14c2fac563bb2615c44d08fa122c3538ded0d492ed6011972c86a30d44a1e46b98bc236fa1a8c4b329ba0314a1d8351049e1ae47848f0f1dde3c3436684be8d730d4411480c529ba12c4a1d84b30d720a045da8f411e6630ac2f086070c6a1b043658c8d0f6e3d125dacc2f018a537425984990d821bb45da4c2f86a2093ca1d86b905024f1c64687350bfa17446174351859250ec35c8281096211941a84c2b9dee3cfca748f3c8d730b2499f943b27c6088423286b8984b3bdc6d58f329773333466584292c563d4a5dac4b7176a12fc2d98f52976b3c049788efa965f572c0334629976a2cbc3148bb88daf14140938532835f17840f5419f823e400a062c19f0dae06bc062842f04ba2e361649786835f067c0d786d68e1705cc97241af818a21f4039870b035e5f3403b80c5285630945c6828f05922b94bb841af833e06bc36b4c2599d65d0a0d7c0c504ba1c2c01b81af00be00dca1e82c901222b940d981ab24ae4c74389870109ad06be00781af050230ba0d7c0c5001a5bc400780372ba250f4164847b090a121c048827f258a1c4c380877b09ae1d1c0d7855296ff05b46fc470b833e50ec36bd33f08c9101601b809103620c1a12cc43b0b760722123d3c52c4e1a8a0e5d1d107c1041e159870a81f30acc37686d6818b00dc03982c9287a121c2598091020e0a04617800f03a6031412c8229266a4cfc0e5824701f2486c164828104f60df40af9335080a2dfc8578fd496ff17848578d491fb520f63668634880b0a0461892eb2b0e34ca07cc28104f60df40af8c31080a359481790a102564bac07c8fe6880b0a0413d837d051e17840569587080a04ac41e9703202520f6a7480f92d764034b0686070d8218d2202d0af1fb9091e1238405243640da202c5e12436352482e4247850244dc67590672b0e3d820e5c03700e60b24a1e8487096602440838281185e003c0e980c504ba096490d815f20e6509c5bf40c5850209ec2028c31266a0c0c17f805f06e203140c583532b0e4d843768d77051e36ea083d43d059200dc048819f107a08a412c824704ba016c08381cb0592121c6189335184a460490d8d2725d64cf47ea4c25a4364cf45bf483da87a121c99f82c9033e01cc01b8465287620f402f800f23a6557403b483da67e067c232943b059201cc61b86ef2c0a52f20cfc2c9006e067cae8917d107a40241238259012205cc384816d012a121c14090992856506c6178c3104f613bc00781d52b4e4b1403086ff0e9652ac21781b3035617f498e83050d8230ac6ae85e1184935766b28d5d1c6635aa615c83d0502067c01b95d122fa40241238259012205cc384816d012a121c13d92c5085e0c143608c2f001e01840d981ab1862569ca55931d213230ac6e78e331bf54026140803700c6003c6174d21806e02440d882fe985f50f4164934a984b306c61284f3185d30ae6f38de52b4d) (q (ReplayFast.packedGroup 6 0x71c0e0843b029a30ba66dc2d500a64e5467f4c8399a601d41408c88942f285c5068391144530c618b8d1e985f384c2d38dfc942b10bc1ef4a0f8582272e3388c308d3f0c5c18d8c2e8a7f28d43598a3c833b0c6418b8281059209da081c19d05aa040c02981031396067416a8c89050214fc03a8cd28a7f0674370853f2942337a29fc5af033a1b842604103992a040a0acc7e3105d040e4e5819d062e347c0818cbb233e355a081c1030936552c0ce41038206283c66d89cb2afa32f2081c19d141e10441fb867105aa0d0419b843d1396346c2588449062e0c546418a0b142a490c34f839b091e38cc29f810302b1346e18c8671062e09fc1a0834305a5336e14083f6996716a49119000941f283c64ac2a707ef0c6418b83f695030ae42f892da941f34c40ce89cb19660a2450780769397272c0ce82d500a62a0467f8c9518d2338a540c19d19b6346c16a805319120a041528c69150236e268dc2d500a632546ba86e12941336e0ce82d500a6353464482a118d23492665c411115932be1d38b36993f104447a4c9585423222645c07d09024afa644c34306820c6418b82d304ed320e18b83151543282c50a839d14552a0667f86d5058649fa4e5c319062e533a0d0c7190e0e0c6418a82ad004a28942fb820e833b06744e58a811a820684b758cfe944b0ab40128d2a83431f0438c87071542320c0d08c8b0042263c5128c89004e00c49178dd11ab617fcb6f4c89894202240af8c95191128961568a24992b0c5c18d811308fe51b2645c1a115421284b238c9f0052322c9ad4c89ac8e346a0d0cc83154206846478da91911323e249946c99072a842508caf1996336c08a8d9f01112a862508aa1190633e46644c83813e4e5c0b084a1289a43e464f8dc9162b00844c74aa186820d1407781871542124c58a8da928da328a58ac4931b8e05848d5946d066e0d1418a80e31312035c64a8c8f05360c7c1488b1495430d041a280ef030e35fc65d811b19a6058407784a10e321c1c18d944d21f2320c65e91ff196a17fc0a985e5154135fe0b084a106320c5c14c978504ed3506542819c9997057c18b831b195632bc0b281130a46332a66dc341068a0c5c18d810b21e6336a683c2af1449322e9ac815f062e0c6c68d92671be52a0654089cb19be1284683932d191534ae128972c971719dc38c8707062a075c18f82910bca17fc5c54d078042263c38383370e360d1427684d701ce265c51f8bb589ea12e2540c9cb15020672542c319062e0a741fb4a83852e2892540ccb314e3527c0554a25849e2ed24e5c19d139628949b18cb2944b0c640398c371a99283e08a8139023e35046e78d069397272c0ce8a0f0162486c6694a0f863230da4e5d3630339263e18c831b08924de20cec19d131d06860a38dce833b06740d049c98a464b3a0d0cd2b0e0e0cdc38d834509aa039ca9f419d833a34ac1a083370b6a11146d080d9034206746958337068a039c18b8315139235fc4e583e3029237b24e5c5471b9e37b24e4c317062a10545408a83150a0e6c2a38a70931f365424e95451a5506866958337068a0c5407380d9131d06760ce81a093231ca4b1c41a1996e486c695419d9bf635fc1a08337087a34ac18b8315033a36342d48a1b141e0e44512419d86820cdc6fd843d1afe34ac0968e3306320d1418b83150636051c4e48a09143628544559529033a068401289cb1322007c0c3803701c527261a083371bf610f46bf8d2b025a38cc0a38345062a39645078a0b033a06844e4898f030e36fc0714e59873254a41c882a113dd38ce18b8315136226bc1c889b29bf734ac19b83451bf605442498dcf25f6342c64880e3022e46726fdcd2b1b1a16a4383871b09b229026fcc2bd243937b6a358d0a9b9f147466d4dcb80ea32da6dfd3d900a50f6e15982510be233d41ed82089b7717bc6974dabaf023a4a6bbc13529d52a3e0c090b68ba720e441a875f0fb20d4a1bdc5d30c2d0b2e8998593227102c6b2a8155018a36ac0628dbb016203141bd8f4101ae177425880e508de2a349328dcb0e7646fa058c0c50162486c71140b185960dec06b80b128ca3cf2058c0b1015a51ac7718a73859213fe14c8a72816302c478442cb818a36ec6df815506f63ccc6bb80d71986331ca358ee30596137454d84ff0b1616c43a98a8f1e890b2e02184b10556372c230863b05950dee062837a9b7f0314b2c8dbb80e6388a6d5c37b1e6533be9db8eb698af17bca884c4b84d656bc110820a8d7712142a94155a6c61aec06281552e62388a5e9c36b2db50b2e28e825127ea08249598149189604448e082cb0776190418041558d7605540628bd300e64edc7574bd382aa1aec062802b06f64edc5e946bb8d760314b9895471c31312e67792eb25cd2a2e29181811d211aee0aa9731094a5514062837b276e39a20edc2ab0d7505560aa80c503b6386c96b8eee83b701ac90c80c52e6239620aac1db1896055422780c501ca119c96b85af01b2315cb158a8b1c4e38b454385b509a533763db8d28951f1bbc5474c4b82aa0314b988e1882ab1294aa28154951f10c4a544155818a0dec22780e508ce5cc4734962b1cd61bb40aa8e670d9a4434a1284f5151d0556062837b2e6239a4b158e6b0dda01d4140918f059219c466e84312abe1ee46258d3902aa156252ac49114a9) (ReplayFast.packedGroup 6 0x4c1e0c98154a59f0a64aec52bf852e5e426ffc1ad2e0d37b61538dfe9adb16a46b64ca3ad1a37b23cacca30f2936d62568db4942b052c50a5299a36e06822bbc3f50aed2236011888ca20b1bb4aaf4cf5855e33d2862c363299115d60688574819b0334a054d3b820634ea6f4c19d1bd1022e253808a8ef312343bc404ba806012a829c20b27a6083a801c1150a653a6674c80ac9f53027cb9b4fa58946400a797c5a10a653a6624f8e992a8a414a74ccfa51d323cbc3e095232b72088a74cd661093e431474c8fa8a203035412c50c5a6c63e9274cc4bb0d82431474c80290942162c7d2910120a64c1c95f814d08764b3c88251019f4a16bc8259100a21704fcb3750c5a18a3cbc6178fa92216414c97e96792209442e61795491f51431661787c12a9a4312880d3631f5143062af82229f4b4a648624f2b89425332111c0ad1f4a3cac11192992182031493f904f8d9a02aa802c6d511093e9611180211f4a4f5c8854fa5844640147d28677185d401605690052caa442a802c2a904460084802910b092a01f2802c22300424014b3a9100a00b01b48029311209d4a7e097929ea62302b4978c49f2001401633480ad093e088c01092fd00f2440409f935d20094bae01e82b6a5cf46dc6174dbb8bd236ea972c2a90d514b3e2d38dbca57b1bb43db96931fd94426249814d24c53a5636394589b4b01cc02942238446369488442239d2a4a6486092bd259e02b424f822325ca551482752e5815a1bac14082c92c564f7c1824223815a127c30f8fa5044600a47959453001e4b6e9f29184a59f4b3c03a8f2aa59f4a6486092bd28a6003c9678c371f494b3e9968e94a57f1284b0952bda21659540565299815a1b5493fd44f0159499e154867100fa123c007810904f9498698686a8a4af105c6de524d890e1a825b1c56f027e2d8a90cd3ff015547ee1be8d1ea383073c9864da7895a369a8cec49b298115d62ba93baa31f0a7c95e517d852a0a2487846d78b1a1b5a879c28d26ad42d623f847b2a0e53bca9e50b1877e09f2857c28526ad42ae20587dca14703143e0509b86ae08ea84ac00d0026018a83fd07f2129424e00a800f00c531d6142828d21593026201827c980729b46048c0318ea424a604c7ef0fee1fa46044c7590121fcc63a50938fde1f9c6024c758ffe31d2843c7e70fe22ffa81ac2f306de0792804c4951e1d06962cc81a4805f00bc851437b8b1a3912112c22506f5400e270858d2d0500be017952321613fb63db93289f134f143504f0f827e4bea73cc13b2e1539be20a81a89ae31edc6b7d6930aa12b1e56387dc95a7148c224967090cb0af45e248419bbe1a822aac03d08ba1734031402f908242ac4328e79005e3c3c5698d6f1ae239bc2aa8f889cdf00bc7878e6f2136558cbd14e6f9a464b5c26e9227206921960178f0f21462ae4aa69086908300bc9b48f0e810b5c4ca50402fa9c600bc04288411fda21940a58151206a42ac152807d00424a6473c4865805e538cae94841828a2192042c02f010a49bc7f64085810a3e22044c1512ba50216a71808902c240d40a595d2805f39bc855802f1f12021400580212e2a51e473c8fed253240d2042d4e300fa424c737802f1f1242ac9b182a9210e15fc85a402f81122b4ca718d6f1ae202148c2802f005200b473c802128da01f48438281055242d43648db52bde0bac1fc8840810b022485594e305820b0c0429087053651b403f807d1cf2003c13b837d1b323fb409f92c12069022656994e3011a02241618029210e51b473c4e6fa9c6145c737945d028e2194006807f1f1204340af8ad30536369c8434e6fa126400c8048e6ea13303944c45009a9c616dc0a6926125fa49347c48e79001a3f6c7f6809f2012057c95b81c0a01300a45698088a007538c08a8121025a01ec7f69035001a3f6e0b892f69ec306042c24f2789a626da770c37d1b313a4603e800f18f53966010905495a72b4c2568f8895a72b4c72c80432ac65c54737d03528d63fb272cc4a521352b4e25490b0958f12447934ab9818a02aa1d5c7ff2e4108ee191949104750e6632591a087272ae41d58399158e0e4c5644399874a0e645694c0b9cb2302c5fe87f718c5302e3fa880b1815396640488070fde3002719cf2902463b82709d221148137f63f38a2a9bf7025420480929acf37ec6b38efc9bf704bc0958f488aef1dd41bf45718aee15c42474df38046082c1b4970125f25c8a6f6c4b1264d37460928dc9851201da6dcc4cd019a02a26cfc025293536760a393169b2b1cc43b249e393ce278c16f89e09aff10041fd87849aeb040c01f819c9a830c6418b829704ed336e0ce867702061c543838317062a10bc66d82ab029e1f141f04d318db252949994d2b808612c422e4d1b82962db20cec19d150a346a692c2af04a217c41044d1b833a513c36a81030e0e1c6c24f86d1298236846c684910f6e16eca918d950a2e33fe26b854a99a7052cac04ca386320c6c22495da9907050c6e7488d86320c542f8888c833b067465181031906334c97e8dfd185e59e467f4c83833a328c61787c12a9a3672617c0c500a50676617819d00a6320a66dc317062a10bc15583de833b30bc66987c1033a01d2617ccdb1b3a30bc9b18cfe942b0c5c18a82b1142930be0818cdb1b3a12840148089009a12e40af80d50b16)))) (q (q (ReplayFast.packedGroup 6 0x1c043ee8e130cc352044e88d3f0b09086605483bb1a3e02a41e883cd06d60d1c35186e9088a06c41e780e303de3424197868f0e0a1c0439987dd01d2016433086112aa2161c70941ef81520f3410d8219077609da071c1bd105a1112054c0e30dfe02a410d81ef2b9502a68f780a88f4722ec45382dd114502a61b5931301510e061f98380815358d4524836b28361bfc1a3843d036e06f4b1a854f148251941b5941b0dfe0d1c21f87e5087a06c407196350a5e02a458d8bed07e603c41d187711132216c44a832d0e3e2c42054d4650a5e0daca0d86ff068e10fc3f2843d036206f41a780e32c6a0c5439087a3168e18bc3188beb074639fc1178235211e3a4c97c8023065a1c1439e8c3f189a20740544bebac6a0dacb6e8beaa93715841fc87d4968f1f9429787212c36220443d8a1916230e8cb1c47a396222d1c1f980f107461dc43d19638a8cb506c37f836b068e10f40db9635136d50f601b80909c6718c4b0d46ff9c66506cb1a86ff088606dc4db526d8ffa1fac58641ef83de07dc13b46ff862a1bfc1a592331be548b628e854a9c670dac719926c8d7711ec35d41f38b2a48b2054c11517a6572c94489d10152067c04081f3003e120c2448584a4db045437f83ff287a038ca32810b021e006493654919e8e548c79e5465822a2f4cae5819f289b009464542018402292281cc13b01593b9e09b8e7e93bb40743aa902093a311ec23f85848abf40e42af89dd0aba2742529cee70445157e2af856114a51bfe1b586fea87b0dac1fe86ff8dfe37d2054c36b015150ee1b58e32961f1fc45874afd95f62bf43f38afea85312bc230542795723d5a557caaf0ff61f9c5844b078ffa2c1aa0dc36b01d20dac196873d0cd6572a9cec0c515723b5299acee91e5a04a47a44e33837a039a427c1cd04151bfe37f832c833f213c7198139033d38ce4278e32a55b055472f50c382aa3bd285fc125027a40724f6c4812f790e864d589b1074227021cfc9ed14420e7c4fd49ed876e0e8c4f650bba55a02b281cca5d149a159c4e94b038e961d344174b018be21992557cb0716161fbc5874aad96062c045568625155d2c063188b0096072ac4582862716053e3e3a684011be937ce1b580e6957705749ce8152909f04dc090884e81530cb438280a881c7038cae544ed8a5e252a100c52f1481038e1b583fb040210f40e7829701c5115e27088b2840358d41b5832d0dfe1c1418a83fb037a2aec137820103ee37d439981cf01d24be4031822708ae290451f84f3148d115e22b84ec95770fec1b5832d0e021bfca57873d039e0c5455d801b1be603a255dc1b1036e0dac19683fb0dfe37d438094af021a2aec0744f158f3604ec57a40e386d60cb4071873d2c4515dea7f85769cff02b4a488f151cfe509c85d4e7fa8ca40e4ab18f15285239fa78ac0ad28ca40e4a4d941b1e2a3e3c2db944c9f1f519481c949b28563e3c250941b1e2a430c74c94c1217e1b74a1d50c3a8ca40e4a4d942b1f1e128499a951321854cd6a3290392936506c78a80ad093e530403a90bf050216dc981943d28fe045499a8ff10046095c93e817117a6070260ec44f0c0e138430d80c91839526e0569491aa46088aa0dd46520724bf485f94911f1e50ac357941b0445524605684a128ca40e497e94c1217d5196b3180ac834b05940d25455828e03eaa26d369217d50f624f9369217e4c0c08a811f1fe214747f6943baaf236f2a14d32d1f1d509eb988e7ea84b19c41518d1f039e1a9435385f50bda4c343bd92850e3a1494247541b86f63fc2a07c76123421cb4350540b82ca369aa04c4a121f254f42af84b8a8071cec2fe462b8e4618ac3a14c8b8542322a9f2c77d0fb51b7624885170f6e1b729aec6e926b94f7e10d82d2a7a7048c70452c9a4864b2404947258e4a51c49cad45511014de6338827aa6bb4d74a1087b30bde1a8a9aec6a50d4e17bc2f497ae8f071e0c63d446b889211aa8becbdd07222ffa877c3730ecd43ae38087110bfd43962bc818aa1bb191c10e50d383c200ba823c347067209827ffc50b29a133e62508cf89f3b05b492a4f2382324d0a746c3ff087d368e2858f2e9b4336847468da3265a3e726d1cda11d1a4de48728da3208e036c86e805321a63c8c9c08a992a463ffc6de90eb0b6e2952869c6af19a63ffc6de908b813e04840594da3acc643726d0d17d21ba4de48728da11b464d747ff851d028656848458f9d285600dc63f96f12d1605b487584b1001a0244869840309c21654a0984fd21de0354b94508ba6f2439497e8f2321ba4d747ff84a126f24394a66807509724c0c875858b026e422c52a8dbca6bb4de487292fd28fe3c8a8bed37921ca411c9ae95a322f94de69bc939521d54de69bc90dd0b424f4c7228fff0d5e412c7ce53d3a08e4f4c86e96470b523e7472294571ffd4f4e823965d1d194e5e04f947b1c894e569bc93af024604ec7ff926f1b794de69b48f22a6bb3c8c90d9046a4eb027c93a517da8d63ffa878c0190225422e878917d052636f4bb0908a835f0c7c0d747a790060e5c20d88632c6d1e8ea7f8898875718bc0f083aa8df31e8c37c87a6a6b30c541b48352a6a318ec9e4534b902247c299ec55724414cd674c950320fe3c52933c49524cd4c9e1168235005d4c462f2802ea10f1fcc8434fed89223fb24c8c39d1321) (q (ReplayFast.packedGroup 6 0x6743cd976485d3361c0818e7f2a3210cc6c683d11b0e067418b83150aed080618b831504020ba46c38103033a0e5473f9519086636342af857787c61e1cbb2455f9cfe040c1e8c14b26ae32da1cac2e91b0e067433b86f30c3e080438a8707071e0e5426a8d8d0f9a1e6c1e844d5822a361c081814d07eb01dc65b42e98d82513c17443d187a2208434c8b56879f067433b8052872b0c5c18a8395234a20a434c83cf073a0e8c55143cf862e0c5459b83b515490ba636082e91bd219a41e78686872b0c5c18a83f5072a32ba1fac317062a2a8c1c88aa4879f0fd42078201062e0c543c383cf015a0f8c08a855f09aa05442bb44d59a761c1c19b871b068a039c26a80d914f915de03b8cc28abf54640a58dd926ae330a1fac2e90de608042af83f50cae20a45a843f58c3e1dd405687e50e0e1c6c18b831507ea2ce45a28b5528e2220443d89910a5213545a943f58fca0c5c18a8433103a20b469d83f516462cdc59d8b3f16860f4c3b887210aee2a8a1fac3170e520fd45988b4b16e22dec1e98771156215de29785770f410fd6394947110fe220444b887b07ea2c945a78b4907a61db4552852f0f410fd64c8812f0b260f4c59a83f51659164e5558ab507eb164c1fa87d48eeb02b43f28317062a20843ef8433103a209469d8b7d169a2d045998b790eea0fd41e99471156621fc08b96248fbf208405687e5062e0c545938b39168a2d5c5aa87bb07ba204ca388dd9154e2d6443f81230eea0fd4b12455f8402157c3ef8821905220845ab47df84020ba4379855f071e187c38a8707062e0c5434c91a516ae1f342a48b528d330e3c3f28341066e0c5c18a881d104a20b421e8b7d169a2d045bc8b73073651c4559887f035a225c8e48b128abf0e3c1a083370abe20a4416843d062e0c5434c8b3716762cfc1d18aa309f206dc53c4699873a0ed45a48b4b154a06dc27c8a7a8abf0c5c18a8b39073a2d12174c6c1192a272c1fb80ad05821a6417483d1862e0c5493d83cf862e0c541cb83a9166d080637a8677033a37bc6c38341066e0c5c18a8c9507ee10fc056869908262ce45a2839d16ad07be0119704836319dc0ce8319062a08a41178d610046478c103410f94260e44510410b805212849a98bb508a502a6054958c81d73a1409c8e1c815350ec07580a9079e0eec1e8836b1be606c4212843323a25874102810f03de015408541ef8a9e1cf426b844b09924fda087c4d3062a0dac05483bb079e37cc0d8842501d647440fa8205163650ec2178433079a57c44db961d07a2273c0f78da10402364478d92f900c6043c5768b070c9a43843aa89be821f047c7fb9289021e1f7c2af49cf862a0dac05483bb079e37cc0d8842501d647440fa8205163650ec4db961d16c926de3a8960b25f2007c64b92891b7107be05483cd1a3a02a40758b1b287637cc219836b23a207d4102961d084a06c41e783bb07a2080408589cf136d042e18a8063212a00ec97c810b1f1e07ba4e7c055139e29144588a4714822864078864d003e13cc4ee8a3f099a4a248ab4d1d85c627ca63ac2e321c130fe225847d0aa21362583cb07161620045824b07900e2c1a530c0c514c211123c2c78525092fb69de85fe943f1bdc2f886f4936b11f435385fe909f27b4b06477f87fa0bdc2224381ad6a0e0477281171df11c363bf91908d1f12cc96f40ebab1a02a41e680eb1a121cfc347836b062a198407384250e1a45a2330c0230cc103ae1b580eb01cd0e0609791e081d702a41e783d1037a08040548433084a06c421781bd07021a3c07583cd079e0eec42789b51e36287c8c78487091a19d43ee85852921213e054884f079a27c24dac079136a01fa588c285005d0e06a1d838094c30ffc1fe943c870302a41e689f301520f3c1e882010701287650f90828dff093c37f49b5801e57121c0cb1b109e1a3c07580a9079e0f4451989b514760e040d88a1d0d02290a50ec68f01d604ac8374381879a0f3c1dd838f07021a0450e810f02161234a624a1d80e22faa1c0ca61143a27543fe87210ee20e04a7f8b1097d74b1c80f455f8abe437a58dc73301520dac58d8764968f12bc234484f909e02a41e689f2909f5634427943b168e1a3c07580a9079a0f3c02e805900f22fac8718f1b052648ec8414beb86d602a421780e6968f02a41e783d10401213e1b580e9015237cc21281b1037a2d1c1e683cf07760f4402e805917d64fd4427810b1f1e07bc6fa4beb81520f346f995f1037a1a3c07583cf07a227cc1008a1f98ea287a5a3c0a906d62c6e21980e6943f3d2c1438f0a943700845e2468fa87602a41e783d10a9e34241e783d107761a3c2a88481231d1a3e246918e8cc3090c42741efae361a3a075c31506d602a41e883bb079e0f340f78f8f01d6198407346ff80464acc03146619b5e06f40d8842522d210cc08786610d1d03ae0f78f8f01520f441e68daf079e0eec07581bd03621094219810f0cc237d4347c74b0ea2157c68e8e030dfe1a3a0f7c0a907a20f340f786a307760bdc9bc4201840226da4dcc123023e3d3237fc6ff143603c44dc87fd1381286e51087fd14351bfe4e987fd13b51a3e4df8a1f01e227620f7c0a907a20f341b581ef01ce563c351421988fa122c35441ef81520f3c1b583d1079a1a8c1a380e303de1ba422281b10432213c684868f065e) (ReplayFast.packedGroup 6 0x14b4721884d15723b6a426cfdd0a5a390c4268fd5018a3d6c03694dd00423f8c2f289b7050201f49bf8493022a3f7c33c8896936f14b47218fdd109a3f54a6e97251fc5263e06380e6909b263c4268eda931f14b472191ab09263f7c9b981571fba53747f18115018a3d6c25085a10a7212dc3c786d91fca076c7f0452d909a3b6c29693631eb5225e24f86c7292a53d2296c52d1fc65d647ee488d84a2344a296c84d1db60ad424a8fdd0ce24d8c7ad80290942547c25d82c10d82592c9bc86a7001e51242fc83fb0a5a0c02426c8291fc201cc7f186eb00ea4c0c08a96b505023f7424f84912c5612e47f2858b1ae120a6a4f8fdc8097036c05c81dd00952086294881dad6a4c0a409c62711091f7e036979a8f8b0c341f791770e311dd61b987628e3710248c147198e520ea419147158e623a6a387c3cd2b951c1e39993ee86db1ccc1b6832e81a7034ca86469990de2132314c4c7171d17e61e5946e8b274f948f886a68aef008426ac25d2b910f8615e81510f8635ba1e8c1512b010f3e1e7803b00725be21e7c06100c6092c8b443458c3e02aa18cc54309a1061e0c383cf00ad07be18f8b3c830f59540c381ee834309441044187acaa0c6405683d11a7619dc02b87190e0e0d041a281a1056217fc6b085e507c234549b18cf1030e05844ea43e1862e0c6c0a2811108fe01fa1e8c057142a0f8218cd6550cee015c18c81a11ac20a6c5c541a18342015a18cd65503df15dc02b410385225c9202dc05706320c5c02d829b0d31016e02b80c500b602ac02d805715062a14667825d1bd2330c363806f0e321c1c18a85ff196a17941e88be103ba2dd202dc057150a37a4062806f0e321c1c30f86c30bba07bc2fe870f18ce181c3e08cc3197a32d408183d1131e0a042c98c2d00b65ac21f0c057007e330a1efc139275d07be02b8d07049e07ba1e7ca851bd10bd61648d408117544c045405785ea015c67342f5879e361a02bc057265a324202bcd87033a0bd46a883df1b361b64011867700de1c6438385dd0bee5c144b58c2d00ae48ba1efc2f51aa2008c18c8317062a095c10382811916372a17acd87033a0bd41a1c2812e490bd61fb834280df01bc14083f705ea01bc140834380a6322217aca8505ea01bc6f483e106860f7c6b08291015a4d8c9378a1519e2345469d8dc702c2223c6ec43df8e0e1c642fc8de905021c5438d8103142a54c413384d90f9a0f7c1488db7093e544a1efcd571ad21e6c627434385ea37a40378629068635d465a434380de0bd46f485930c52040c18b8281062a10bc1ef8141022a1354a8c834306820cdc1a282931992382465843e19bd20bd403782810dde0f842c984d5020618a66b0829319850f863778de905ea01bc14083e102061354a98862906860d0419b83451b7a525c6d843e19bd20bd403782810e2a1c1c18c8317062a358414880ad04ee0bdc1f08dc70f891a66ae2946c8b27164c14982951aad18a61488d69292e35e22c9ccb5052232ea26ac42f09a90bd60378281062a0bd437786eb144a09446f482090bb215dc66d8d7519ae32ec3c8978c8aef01cc66142f5950a01bc14087190e0e0c6418b83150bee0bd4104455f808612c49b244d58e2a1c1c18b831507c20f7c0a787c488eb12cc2db817924b10fd625880432aaa190423043958c46434a133c5dd262101be1ca806f00ea330c14d8267072a01d4661802106320c5cae2807c84cf0e54133807519850bd617a827684cf0e5403786c104ce1bac5128de926763582133c70f00de1c643838343066e0fd43b1847503ae2fb413384d5056a37942f0862889ab0fd4378447587ea1bc48db8d6087eb01bc3768de5233237a21cac06f0d8206741fa9299072a1bbcb929199005d0e560819299142a067433484750bca0e5223ac68503390fd60ce806f0d8211d437783f50bb235d4b628cd687eb1b040378475033a0fd4ba64475833a35d4a538cce87eb067403785e5033a040c18a803f196a094499143d1ae4a06721cacd792122355a174c79b2ef508062ef8b9e836319a48cd406f80de0e540d882e904010e56321870e85d30d0c19b865b0de630c413141b18362361c03782290d8233c416182ea840306c403782290d8234ac6e1820123123262100cd87185e283c17541b18d8201bc0ce86770de611d4327865b03620d0c19b82610402009415096ae840308046958075294232aa100c075110a32f20d8c19d04ae06c41008d51261e32da100c19d00ea08020d8c19d0cd2095c33b82e900a606c2174d3991aa106c658a825703610806a228cb483630674b928ce3268a356a037c06f2caa0672037c06f04020c5c0d88c99045a35841748d1f00a50ba664c937519e106c603782010e2a1c1c1a083370e3606c41748cf1185e1ba46f783951bb2136464a843f015a1f24209879317f10e56100806f03620ba46788c2f111a358437483410e2a1f746f78341066e0c5464a843f015a104c18f890f179e34843e98de085d301bc1a1834106320c5404182d3139637a41748d61004608342ec917885d351146f441b18de606c46f2406f9b0e067433b86f505d20e3c38a87070e360e540378d8d0f9a136478a406f833a040c2dd83d12eca124c6e78d0b033a1e1c2a8850300de53d21e8cdcf1a1604841fa43959b0e067433b86f505d20e5426a8d8c872b))) (q (ReplayFast.packedGroup 6 0x406c250942b1ec92d267b287c1020e5a848104b45a46e391a5a1c1c52dca064407446b9845e1ae259fc671054e5832592d32d164911663a8874f08b128c651884f314712c9659e8b250256047c2968b3f2e763fd45a1964f1a465bd48094b43a67e40325a0c03f1d312cfe9798b3d164a047c09b802b2e7602b480692a1202a0b5402984b10892345c68a89b5854e19c48ca89b528d12ac616a8281156217c46f14b3d964a047c09c9010964f48dc5f54b258256047c2968139164e2c94a2786cd25e6548c055802728f2406a592cb2716492cee6318c650ffe3002593c075026e047c095852d2a9a2c9c7f88b39893e548c25d8ff90d8e55d47fe4b27964e58aca9180731b7a088c36e8e98964f0a0459387c125e6548c039802728f2408a59bc0830f812c9e24f867119f65832592c11f027255347fb4b1b8f721ba43514b13867a0ce40c74b078d221a6c247484f8f86213a558cff5050a3f9a4dac519090a36ea47bc5a1221907ae7708d1e810323dc7b68081166a3b1a040c9b5054a26d40f5848b08fa007400890b1010123de4da88f708fa00443e08ec7056201f24dac8f71ef611f400889b50f822ac458949b59ede11f40088f6d160e3b1c4da807c960f23dc9698f7a936b2c947b688f7288a3dea47bcf7311ee3b1c0f5848b08fa11342418ce119be26d458386a50d424f7414083d5186601da583c4492bce3dc24dac4491ee23dcc58395e713692c1e2248f71093623dc76381eb089a112c6708cdf156a2c6c39a8f7d08861c7405587ad0dc6596c7ba49b591ee3b1c245847d27c21a9a47bc2a9165907ae0f58f728f5f2ad435341eb83d63db458387af115a11247b8844d003a0044188829d27c64574a298ec70156187c3038c2b11ee259a188d6551ef507ae2248f7103d653dc7bc41eb88923dc44568b070f5e3dac188919f1d8e338466f89b51ede0a0c2098f7d03d60ea45938f7b0dc25dea593c47d08960aa49ae49b58f5e3dac8cf8ec708923dc424d848b089a338466f8b27166e3dec2f78ab5057a33ec4da4b378f5e31a47b54b31854a01f2593cb070f5e3dac6708cdf164e3dec14382a511f12c9e55a82bd04312c1e2248f71160e1b045984b078f5e3dac2f28f7b0bc21764456848b08fa338466f86a50d422ad458d8f6f1efa104c7b680ab056a3b1a3d7c7af05424f8476347af8f5e38c45968ec708923dc459a8f6d1187514405547af964e22b45968ec7091611f4226801d0022112c6708cdf1186081c59a873d1eda3dcc38e87c111ee1a9c3d787ad18664c0a47bc4491ee2126c36086ed0d2a12dc7be8805160d230e0fe824f1eda0c9c47b88f300ee017405788c2966b0c9c03a4b2d80222cd2593c8ad165a3b1c59382bb166d2c9e4568b2d1d8e2ce47bd82a108923dc400e801111f2082c2ee8229164e3de259ccb2d1d8e11f4008828100f92cde0088b2d1d8e2cd623e807c966322147b94b2d965a3dec3e092371ed92cb6596848b08fa00740088b31055e4fa41074b3199be33845998b311edd2cb6226844b19c2337c596871c96633db459884131ef92cce55a82b904312cc66708cdf16360a8c10c4b2d8cea5992593c257231238c2592c2a11ed52c6e3d487b325092c4e03e8ec6960f11247b8848b08fa113435386eb1ef218543038976956b1ebc3df928495674a2c6cc4ab180e60a6c7634aab82761e6c29b84770d052a9e0e982cf2c95226682392e090b3027c28594d2907f124c040457ba7c258321f9c57b2ad905a61f9889902d220fc42c4aa587fe063a551d6f102da004c0484a8388260a0c1764a7d828237b253dd65f0a6129e615a921c9483036428046278056013c31391708dff093c37f90931f4e019a51fc28d22f1019601e846300c914ae14e852b232928961438e7e94434c343534a198ce212542474a0f90321f724eec36f043609824e5d54d20cd2076922858b2cd519863729078888b0b54029432785020a141468289088a353c74c90371a9a073c33a8a0f103a008c33095f3041e0c9c942947f0a5a47d41c282450ce61c6c38e80a72ec52076222828d05123a641429037141e0a04734881d20ba40dc9b4906f13ba0034af089ca942b0524a4449ddac2248ea40ec9dd091a20740069303022a047ca5d852c903b285424693fb0cea073c6a68d4f041e0c9c40e871c942b39a483c8235252a39a2507ca0f051a11141448e99050a40dc33a8d4d1a9e4c0c50a873b0e3a173c8fa8d5c942b0a04146844505123a641429037141e4c0c08a86751a9a353ca3f852d23ea532c33981390e3a41bc39a9110941f0a3422282891d324da48378519103b4c0c08a811f0a5a0e14bb746758cea0e1c8c7444585120a14140881d05aa283c815902f142a4c0c98c81151a4e0fdc33885ef0bd21c741c387af04fa09ec1f383e500320d9c1fe93fd088a2e44374960c942b28541c28525014e560a50accbf2605283e2f88671141e27748284a0fa93e19c405689dda3ea272a4e7cce12d1a34da4e5d303023e14b240ec81d050a0a0414489cb26d240c240ec2810512272c4e795951039275639c832c939f4da482649cb892219c4a3486a50d8249fa36ec5b50db926fe3388d1f238a12545b685f1080617e435449b78f721bda0c5cdfb0315225e37294a0909b1ba4a0648298daa5282296cfdd0a5a55347eb452d9052) (q (ReplayFast.packedGroup 6 0x1a462f88f411daa12843868f49092212ec36086908e1b53047a0469d9eae1054adf469b82a62a2c4318181098e472c697801b15751a462f685f50be25454b43457da396347a18dc31b014e564a2b8c33b065a4d7a0b5c16b2d9d08162f888110409133e3718da084ab2d940968b56840b095401285f1040a133cbb98f40899f081412a8023004a00342f88571099e546c7a49303022a359c9488b3c8ae31e1c2b88f49228212749818137220612e43dc859b229115c69b48f4f0b1e29ea267ceb526d238a218bc8230ee9081612a82050be21a4434d869d0d2a134c18b940f230e1ee426780ad173a2f441d28bf2899f1a5412a84d30d9a305218bc25503fe1a5418b43618a42564a18bc4d316b630543188c1684ab1a540ff89df0ae209541b08b5e84ab15c455684cf13be1edc3e183170046009400885f10d221a6c12a8517091e12bc3868a391daa38a40858f3684ab09541b0c5ed0be252d48e242558ae22ab426789df0f5a1edc3e18317002217c4348869b0d3a1a545a38255091e14641fb89e92b25095624c8023004a075c5bc8255260656cc2be8ae915c23ecc6e6836095c32b840158c1900992de67148f4f2c9e3cda51cd3032b6628cc51e87f114712d1e55684cf13be1eb43db8023004a002c2f8869b0d3a117422f84850ea20fdcac984c70a9a045438693031daa3d3c7ab859720951c36bb38fbc8afb15f43868bb30fde2eba574ce291d2e02ac1448e8895c31264a614aad8a86277c51744cf8f6e17c48d089df0f5a1f0c01181ff004a003434e87350d2a2d1c24c84b3096256bc1fb8b5f099e46fc2a18b7915c22ba479b8f4f09c22ab2574c11f026e04acb78905095c32b8457484f315c52d1e3db85f12342277c0ff80110bda1a4434d869d0e6a1a5424783f725d21d3c5af89e8946336f41448da0899f17c401184850932009400689e92b26133c26e8a31155b3cdca618e289463126498181152ea659ec98e49e99bce58ac70849df8be22046011846e8e1b1fd44038bbe8afb2eec5de87f1175915c63db85f10d221a6c34a940e872727dc4ef82dd13d10c5e34e83f7062e081401181ff002217b42f886910d361a7439a86950afa1ddc3a68025001a20448f894990fc64f2c3dc87b7102a5d8c5c5815b033e0e4c55685711e5915f63a6870d168e123a2b8c7b70f721ddc3a68025001a52649e59763033e4c0a18bc69d07ee0c5c10281ff0bda17c434e87350d2a2e4218bc6910d3600442b8874d0bda17c439a8811062e471c1a0870d091e15f45188a32902320448f98339238d0c5e3db87b90d361d3400685ed0e6a1a545cf831723961c34a12857d09a6133a5cfc5f10d3a1cd4afd4b918eee1d34012800d03ae4d2c8f894990fc64f2c3f287b90f6e2054bb18b8b02b6067c5af8ae9072606345654ae7889a2b9a5c5c3470c2d2df61648aa296f741a409f8f44894b129422a4b798a924e8237dc3ff035a10f217ec36f05fa480a317c1df0d021c9c3179631110e2204437887b0bce1bec9df4b73881e1b0417389e296e3073c14f95f296cb5a045ab813b1df1242e3bd87cc886f1cec21b490992161ffc4844b5984a6008c033909306d6081a5abcb57025604bc7944b57ad023bca4eed719047d21fe01c972290c7148c2598f608df302f41f788508d330bcc4ee432386461a648ac44218cfe0b9421088630df1215642a887e96ab06dc93c4b5386ce0f3421e4b5199261a8a5a7c5170aa105a6022846081e3047c772409981e205a2020c04101311cae2ab958884771cac0f0823a968b19342324b27894212f20d2c12b03492c9637487a90d411b6615386a68d1717743454559857233320e1c6752b25047e095811f0a5a2c942ac81c3221e2c9c72686d91caa55d4a918e508db32d14bd386d89693316c62e87ff17f52c9e592811f0386443c2ac812b0a5a045459384910f8655d47288b49085e0acc1f49525257a21d48ec96b71cad2d267268e531c8e1b9459395752a0a3942593ce55168a1b6601f8e548af716ecb0f41c38db2047c5938137015a345c68a8559025614b408a857b2032070c5a78ab19fda1ba45a441c388661eec2dd8ab1038620ccb0b82a707d1070e7f6851b2aea380421987bb0b7652649e581c307c6549415c8d0895633fd480a90170db610cc3dd85bb0de619a441c961707d24ccc14f8fe68af7047c36c85590af6405409b80ad164e3fd45a78ab100e915ee36c811f164e04dc05685590af62d3e7fa9237202d15ee30f87e50ce21bdc2bd4b27826e1b6405685590256047c2968115085e00fc80b87c32aea33dcbe382b30dda4054b4a94e1203245d45a746d9964e04ac08f852d0ab204dc36c4b4f8eaa29b453487ed14511b6606290a3169e02ac36686d8969f55d467b86c10dda548c9299024964f047c5938b3900a648dc4148f66969b1b9c9294b4b8fc620ca59cc1371cfe1564095811f167214b25a4cc5728e92c9e2ac812b023e14b409b954d1cfe55d4a918ff88db3548c92982230dba36f22acc11f0272156436c8ff68ab304e408f8559203a01c40cf8b251c9e4044062825d16911b6609c811f0ab240740388b251c9e2c9c8cf8f311fd1156608a811f027204ac2968071033e40445a586e50db21b8c7fb901f204210bc88282b30f7215640834b4b82722c9408f8e4f202204ac29695230976) (ReplayFast.packedGroup 6 0x204408907b25ae3b0a3d7c93f12722ccc2e3848b08fa2d1c83d8e0f1c2245443d78a7a968f020449f8da110222ccc245847d168e1a9c03a92b5146232a46538ab4968f020449f8da112722044556d2b51d8928e676292d720f924fe51c88110b8e24fc0aa80aa927f1124408844d0c2a181c49f4a3988920204234493993d201cc49c49e990ca2ab249cc811010221942e38b6512723c02408c86508923cec408912b13d201cc6d048118892219479d85c720be37546e98b33091611f422588111b4229ec8cf8ab5213a070c35448118892219479d85c720be37546e9848b08fa11342418b5b25b250bc890408190ca11240408f3b168e368440885c70892020482f88651e762d1c53d8dd51ba6112c5bc8a3922552de6224808110ca3cec5a38b65a46e36825adc4491666122c23e86a70dd6446ca4f9128968f112404080c51f6e171c82f9549223529ee5188da11666171c5ad8dbc8103171c0408b4720d1115e6f78285051a429c53d913e8103115c2e3849b0102368403a9545064d02062e38457018a02acaa392ff01012d6e2218c9e96af087445c4b47a436115a59ec44b089222f427c84f3113a5544459445790ca115c59e48e9803a004400b801b2c11115e43284571db223a47a2445790ca112c22494571ea613a422b4b3d9dda171ca358f00966721949f08aad88923cec2e38f012a8e3d122c4c4890906582c2c449dd91721acc4604939a5ae38b2432c47d002201f414d847d002201ec03e88650b8e41a46d095f7115a1044a90491f8e7e0cc2487c90f073a247a432caad0b8e219422489dd20bd219649c82d510ca1bd2574c47d002201f41e9807a93bb579c49c48658b8e0b5449c86c110ca110c6658dbc90cb004422488651bf204544428cb3224124e636a88ba91cb129c03a84bb05b245ba41ec11f260520468cf909c8b8f171c6d0847d0022511c40889390b8e3684008801708925a7c6a180c5284e08a4127883d0d9a528241ecfb7107a3e32408c9390b8e3684008861f15d202ac408945311d23b62408c5c71b4211f400894470c3e171c6d0893915d202ac00880171eb22044140872300924c6c12e974d003a004422585d90bca178c789820d2ed621ac4a888e5129b0d8c4ee48e988923cec2448483281220747a948118c3e171c6d0893915d202ac76c881122e638b2408c8110c3e171c6d08ae901563d6400e844b04ba588c78985e511f223a40ee894d10d62452408cae90c3e171c6d0893901563b642268011002e45cc7168b3304ba17fc02f80630e761cbcae08309037a2042599c01700224c6c12885f32c66402c196864d2d612ba62e38da1002e120c8bf4939889224e4570c61f08ca22ba49cc44922362b847a285c71b42112c00b8ab90156119ca3c893922712b862e38aad9b4211f400894468b8f064c23e80110b8e2b847a2924f00f644cc5bd814b155a4062570c5c70c922b84244848315d238b4a918f532856207476c4ae98b8e1924570849b097600449278ae90dc24f5c8a54ae988fa004403d813f0c92052c6de85c715c2126c42c95e50dc24f5c8134ae188fa112479d8ea725fa3c3c97d9121201e052c556c8591b79192622480490c91171e2e387238892192623388ae8b8f11242e3911b1516112c00d86492aa222cc981936909c2047c8998fdb2271192600b8a930bcf467c85345c7951622bc245847d003a00442e380e100ba228c2f388bd22ea194432b92072ed622a445b88bb0d42078437090b88bcf22bc54585c700ba228c06f861f233e01d414482e1031a22b405488a88b8f22bc30f8011002e017c44e95e30caa197432488bb116e22f445c86e10b8e1c8c1b28743110e21bc8cf85e6951722bc224846494f737c416a844b146228e60e18b3293d348dc89549df8cd2099c3424859824221624a4cca91d8a2ccc73e4811929620444a848638022005cafc48118896112427c84f3119255444a447ad89a622c2386c33d23f91a7601e97b482473b8c0918f3c8d3719c41c282a721e209f2348c14102da37b22c3d61d061115f61c282a7298d07ae2f8857d1e9207ac68f867123ea0df46cc8ee88afb07ac2f685f12a5a33442fa8ccf25d212442be8f4f0b0e3ba43488551029e518c77e46918d221a747ab46918b7651ac77e457d8be215f47748587ab2a07aa2becd1f06fa07ac2f8946b1b323bf4aba8f4883d717c42be8f4903d63ba42c3838b1a3d161e2f8857d1e9207ac7748cd1199e564c29285f119a2333cac985f50afa3d243488f2d0bda4714a8a869b05821c347a7817102763d043d68f570b423d0424f85390a661e1c23b85868f5b169cbdc45879e8216e42c384c709ca1194ade45878b02161c64687d10d821afa386c13b0a0a14cc2c78f408afb1a442be81430be233442f685f5199e4ba468f91c507160b04942831b232a0434b78849902be3b54a83808f1e6e00a48ff8e288afb17c42f685f50d223cb4774809f024247ec34d871301ea057c2be93210a223d3c2db925908ea161c2578ed509ba54f479b469b8bda17d42f881cf2a2a5f12348c5f11e5a3bf409686910f0e1a6c7a487b71eae17c434ed62b1e811a6e96a870c8d2317c47968efd025a17b42fa8f410d221a6c7a485a924461c3234dcf411dfa3cb46688ccf2c923d3c34d858b0b6a1a7234dc4b325d212442a5869b0aa1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x78c45782fd0022005c22488cc8433030446041e38102078c3fd88ba83c722f405dc30d017a0dcc3a580990182113422480bb0f5e11041a0834708020fec9429175123a24a430e871f0e5e0e744a391ad043102ee05e837301820e3c0f180bb235a191432891750eca1c7c38082190802283a187ceef28d63b7210cc97f11e225e44b8891d0cf60d5c10bc1e10645078e0608947156a02f20e1c213042a2412057c1670a5902660e180af0132085c49641c38132070c0dd8217037a45d446488d08387026406084890896120c22481e306920d0420083ff07f6070c2128965125223842c2873309e224744ac839d2181078e206809906e610fc1dd81e3081a0a9c37a41e381321034596830f04320304245848908fa007413e8395077e0e44476855111b62594480891d12e214bc0f18a1c8777103404c8373087e122c244847d003a106413e83bf0aa2122c00e8915091611f43538b2d010203041dd809900360f9c47691d911b22ccc87a894b100223f446a896b09da1a045f54419881a02641b9843f07a62ccc040894b1002253a206c081018228e41dd842701320dcc3558a0e877725fc4008964817b02bc4564099815e22b404088bd0ffa030400e8011002e006cb0480810ffa103408a81930912006c0da81bd021a2284460889d01320eec4554099817a1dc41d1872b0131103647481bb113d0eee1c89164872b0fec1b383bb087d0e46245801d0f020ef485582788183030445f80810fce22f20e1c48b09120d2c1fd878481830204060821712a61fa44a740c181821da410b8936818302bc04089350fd224c45c5892a815f020405787d10fda25d422b8b8b128902be057898501020e44207898106be0e544b788110386112c2249461124e119c23289530092190432d886b10ca238c060891a872b0204207839110220e44040840f038611245a24391815e254c10bc44b16b503063118215072208ea057c081100a085c06080af12ee257c8558701240a0e52057c0af042e10344be80811006253a060c2170102030420c952b08ae2e2c4a3441981022014235439588320e52060c21701022014060846b92be58b42688395872a256c187c46b061d1346040895f0833195c49d43958bb2239c00e801110ea24241068913072a2572206c44b0e62106446b84d081831034060430f9926192c49c40c1842e0204401844d0896115c48388dd0ae60fb44aa8749018218644b58c930e5e23ac74d91cb06b6084c16d88cb1246066418783970df2473a30cc081100625048d688eb22ea0d6c109891703c21f12235c69717211066225854516c9103610b830d971622ba10bc0810ffe22f205dc86308d502be057917501021ffc05d895108961cfc26c40bb822a122423e844b173d02be1d7811501021ffc207848908fa11342258449122214a42a8855312c6070c4ba891914f60c341aa8729015e231464e895709ae1d24380873b215625b447783ed081a238c30c837510ca085c05d88511092222c38c85e50f4a1dc4a2f8924817702ec06080e70366237a206c3ed0e920d5418681e104260b6c38c88491096214442f80bb0182106446f8193081a4392488c08110062444269894f12fb2e2c49b49118ffe134c4a848c9922202bc4644963891211f42258b5b0aa5257e4af897d1016258a4afc803100a257a53dc4890036044453d810c92eb25d43ff87f313092e7e43585528eef1d343bb806f25092e7622584d097231134397864b0bed23b600e801111da083a5c5c4490cae11925bdc40b27bd15ce22584490ae52de6245801d04f2122c00e90ab0f0209f25b2c73109a12366226872f0bfd235e040848908fa112c46c85530ffe235c5adc73109ad2d1e39b84d6966712243988c3e87ab122c00e83d4956b0dcc20086ab0fb923e633d88f8955b11f40088ae900fa0bec22148d391b2235c3fe88d294f715e48ec4a3985f6122c00e82f704f1067e0cf889e93d325ac340897c9307004400b844912f7350cb4f496192c225ec4b287e712c525ee3f887fd130925864c089830fd6258248ac3bb04f90cce1698278847f195c4574239847e0ccc11c4405880a07740ef891492ef25dc4c287f912c525de40287ed12c90f661ec951c86331cdc18c497593061fb44c04943891611f432c86530d410f561e083d504f9233602f8466918b23343ff88c483cb122c00e81e5128610fa4a4d0352389250e1fd827e927f0cec8d94909889a112430a45738ae613a2481c74d0eee4a1238cc3550e3123be484890291c7238c4774939889a007400894b712671cbc2fe48ed9926081a432c86512ed238e47187ff11d921964ba87ff125d204649589430ffe25123d7c48b09120dcc6bf84408387070c4be897b0ffe24c22e3c5c712c2258c3fd895e8b8f171c4be88071301171e40087fd12f5115e22b87f71006261222bc97f0fda25f20e1c1c3126a1fec49941c39012200c4c040819272204404085c7147227a40e1881116661ebc36086eb1b42229444284568f5f27a43d78da10386122c599847d0d4a17c4353919f00ea35e46bd8ab514611ebe0e189e90c3e007461b80aa8387020443281c31c5a3d5ca2888108387020449c8811127e36843d78a7b1292070c5564949966628c445241c38102467c03789391022112c0e192b51291070e8cf92b51952070c73e4a7b8b8e) (ReplayFast.packedGroup 6 0x18c232861f0ca222fc32280cf114622a445b83ed11720d5c3948216819f23ac4b5891712e607843938215213502f61e188bf017a065c0cf80bd117e0f0c067419f83f60fb20cbc0bd0cee22fc04c819704360f0c10e847d089a004422481f70d3209841bb84ed1062457c0cf841900f9067e1e188bf043a067c05e867705e107de0cf80bd0cee22fc1e1821d03ee0bc615f80ce83ef02f433b88bf032e0f0c10e847d0022005c03e826f03ee0bc4076865509da187c030835b07fa15ca1aec3eb10ae0dfa0cfc19f032e1a6445f80990866086c10e836f04c6004400b848303ee1954abd969083ef22fc1e183ed0179067e05e88bf0786067c17883ec833f067c22488bf01320f0c0cb8831089a457c05e867709da0e1a0cfc197078622fc05e826f019f22ec33f88a4817b0f0c245847d017a1a8435380cf033e0da4101419f832e11f41e1848b017a1a9c13788bf0786122c23e80bd0d420bc42be819f032e02644188449089a457c1c340cf8786122c23e86d9017b033c23e80111662033c0cf81f706d2065cb768449089a0f0c45f809906ee20c48af80bd09da0d7420cc26f070f22ec45e88b90c4a0d6a1aec1150786067c10e88ad1176229417293031e4107de067838f1bd20f0c45f8099033e0d7405e87e5032e086c160821d091611f4226801d0022112c224826303ee01f445d88ad114a0b9413e8387070a434479090db1ffa1c74029849b0eb63e6c45e95f5297e0d7c21041f7819e0e3c0cf80bd117e02643f28197078609bc45d88ad11561dc41bf885b112a58dc3cf88b705e213b2067c0bd032e086c10e81f7019e098a0fbce99033e02f445f8197043a11f4008836908ae09bc03e81f711ea0ea447940cf9d32067c05e88bf032e087420f826f019e1064b0a845788d6243a20cc483002e024c0cb821d078622fc04c819f16f620c21adc0990fca0d6a067c21d032e086c05e841f04c2187c6f483c3117e02640cf835d0022005c20480cf0cba106220fc47d002201f420dc1f711491066276841886b70d6c456419f832e086c10e80bd06de098c30f8699117e02643f283c3091611f4008801708361a8435389430caa22f4030870f1152067c1c783bd0e4a1dc4455419f87fa004400b80610ae6122400d843d16aa09bc0888fed033d106e10d841e83ef3a6483f95092a4d02f645f80990fca0f0c226844903ae02f417881fb03fa22ec45e88a511520ecc0c6861f0c4a2d5a05ec8bf0132065c1e1848b08fa113422486a11bd2106c22b81f7017a457c418435d8e961d3441841f783ae02643f2844d089622ec44e88ad116e22e41ae872722b221c4436886f1076220444987190c5622a445e873303ee1d2c38e88a50ed64efa22bc48b078611f435081970436087420fc0532d21106e20d82570e45106e22b88ae883322b404c87e504de0d6a1f6c8b70cf622ea0cbc3c3032e230445386b711750bc632982f0832f22fc04c8197103e206420c42df90b23fd20cbc8bf078622b445388bb083e065c2e388a711760b7c1f688bd06be1c8404c87e5279622ac1cb87a7083622dc43085cd110622e43128742832f087445683c311760b7c02b80990e9a113422587d70e3a174c2bc88a1032e227cbd088b0883f107c45f45d38786026441c87311161107e45388ad078622ec16f83ed0132107c41c85c7817a1ad445c441f81321f942248817117a1c841af841f10c2220c57087428b13112c22480d109e115f6394872112310f0e1e18a8a8af7100c68f457388fa004403d8ae916a914be10d969088af112402e846888330074008801700360be21e1c65b115d0dfe3b883eb072e0dfa1adc8bd11560d7c3a183eb072e215217ccb3d2c110bc6245847d089a106439781fb0d4e17da11cc23911fe23e447e423993d219fc33e896e843b08e410e825d0e450876b4f8449089a08e410e88b905f222ec12782f10c4a188445e8419116d0bc606282390892113410e88bf05f222ec245847d00220d6c17888a500fa1a9c33f80ab1ea90d6e45c88bb0d6a229a17cc48b003a0be211cc2d50022005c22488a3117e026411c88bd042622ec377897a842718c4109864908ad084e226844904260854453915d117108e604c82d513061bbc0efc8bb0e46187c4518011002e012403186510c8a22dc45c87270cf608e40ef81e1114a22a41ad81d72c290d6e1e683c3115a22ac1ad83eb0f4d08e6421823889db113438f87270e4217fc4b6445786c6115a268c75b0e3911ae1d483971219115e11e91e7218911061f58397083510662268932881b123490944058ce215f21f9c66f16490eee0a7857a87230a844df43238fd6526a044c49301110c5e39683168627132c1f940998f0e0262187c00f27ad0c3620385d281430c4c05042fd99061ec217dc4810ef1089e33192d083c719dc6d240e389224af2058c1930161030614b8e04817b113422490dc817722fc04cc099010202ec0608b7912c1026605e8081017603042e38099091211f400d82fb2bee110c4698551155a0ef40888380818302f404c81e305fa0dc42e180c105f6480c07183ff0b1103060f180bd01320bf41b8877f115e11245c18017003a1194320822708ce2ab430f8a610b8a2d1403780c10022082c460874d0802480caa9835301564d043ee8701065e0c3c20288a285fb03044608099017a)) (q (ReplayFast.packedGroup 6 0x22121b4c1e306d238c4245d2ff0155120e4e59044884310841e181e31c323bfc22380c51d8e4bfc24144478786111a241cf311df9108624183c303c6122c26c8421293e2ae226cca992055122e70c8489818a021476344838786111c23ec8850daa11ae54c8e7e88af2cd4814444dab3e2cba223c49b2a963bc2210d5351cb9106e158937f049e51341e2926a87af4c34380871127590f0e1eb841b09260f0c0f1842128da397a210c49328da126c2498e310062111a20dc45707ae124c21092fb02a21134824841b2075115e9ec8420889b11341e190052eb23db2226c3d709261084010807d200a0aa482244218786078c7188e5f268a396a1ebc42100420f5ca29844d0942115c82c847d20b9115e010945308ae0084a29965508d511f636395e488d759bca36811508f611fca76881d20e9115ebac906e889b0f0c7b8849b29823dd2223d3ff1cce0a6c223844baca639a2224c5d91119111e33886eb0d4e1edc220cd85097510860f18e5f07860214718441f8d821b4435387b71b41106e36a905d003619a499c96c12332176481683f320b510662b882d287e7095c68943d787ae0fca1fec5d529590f5e1e1849f29820f5a1f9d03b078602147b643d787ae41621f8c6e10cc10fb628f91f687d7059c87c43dd8f0609f21ebd3451ee90f0e9b183c287ab04eca7643c387860f4e9ec8c2e8787127c0f183c2879b1ba492f43c3aa96396a1dec67114410ed61588bc4876333ac29643af89720eae2c5835a874f508c020439ba9823be21c3cef126d240fa0f1d7310702078c9968f708703553481d437f8f524eaa0f1c1e326c60dfa0f1d36321860e04140815503c641743758387205a0a3c82486712c1a546c82c438782aa078c9db905c87030554a4f905a86ff01d48614369818a4ab21b1d43d059e5caa1afc0110a550d6e3db8357a7c25cfa1a8c31f2db20d4219fc0531f2d0c663f687f314d10c5e28e9668862b0ed41d889fa85f30e741cd89c085e30da40fe93c485cf24fcb48423f8022102c10f423d96be468c316423b823e01da11cc8132421087611a8233210904461d48110843309e48e19410842f10cc41c4215854203b2109c29114490836937852c83f718c44a641f7867a4a8a0f2ce271b523b4a0f0ce551d6e39a467c8e3e83bf0cdc0c382d50879070e0ce8d60833f17c41f941118e521c64a80879e819f05146fc40bd86ae08ea04cc72106be4e543a140819bbe1ba4875401787f2159c3ea40119162077c05e88ad0f5a02640088549116100463d68099091211f444f854d0e6e005c04087bb0f561edc06788a9074e004474c806f030e084c45d40cf81321eb43d587b50f76113422583150e3a0cfc4ea401d87ba47b200bc0171169006e14589ca802f02f4456809910161fe445d87771181004600e801b0022005cb04809909121134225848312061c744609249019e088a05ec19f013222c439b81110022007400b801b173a150cb0480bd03860ce40f240bd803a006c0088017017a02620e1c19f013222c439b8111010210fc19b8373120622f43f888c0833f0f5404c4197867e0d2c21e411188fa00440cf807b0132113422582d5032e209440a843b0862061c458889f11761cdc088871d0e9e2772088c48900361dec3d581111b65065e16a8099030e22c439b89031182065c0e188b483bf026422583188387026422583191161067e04c844b11621cdc2a484d8832f020404c87f10fea22f445d823f062d033e06781f6817b209c41182f8817702ec86c86c9227502ee36a86c721d9026605e8011002e1c8c02f8063013202ec32b95ff116102ee45e80bb017a1c8c00e801b0022005cb04805f2c1613cc45940bb817a004400b87230176018c04c8449105a2d14232861f0c82070c0cb88ad01761f9445f87212c36221c4238363017a004400b872300be012404c82e1116e22e4452819f075652e444f88a903ae0f5cae541c3817a228c45f872101761f94391804906c6586c4438889108e477411e8215038624bc4b384410c5e248413788fa833f0ebc3f287210e8622248ee888110f6206c460876d07e204bc3d040cf8aae15742c488b28133067c04c9617019e02f40ef88be833f033c0f04197817a228a067c0bd114622fc04c80bd032e0d9c245847d11761e8c17188a5079a080c35083ed04de3a6445583a3113e3604458409983f622fc04c87e5019e15f405e8197033e187c244801b114622ec45e88a92c360b8c44088a510f60834574843307a60ef444f811111560e042948990841b02f445180cf117a07ec45f88a9033e187c04c87e5041a22ec17188a50f4609bc45587710e4a084e37080ac841b07ec05e88a311760b8c45287a3115222fc1ce826f115507ee06781e1817a228c45f88bb042622f20cfc0bd1305033e05e80cf033e1cbc008801700c6017c3288446833f033cb4f8651115d033e06780bd003a0044106848b08fa1a8410e819f042e42220cfc0bd03c1033e05e801d00220834245847d0d42033c1c7821d032e0dcc90582191056067c946807b1bfe07ec0f0c8a31152078445b41fb891611f435081fb042f0fb445f41fb8912120c2c28017003a004400d90b3118258240fbc5611141067e05e801d00220834245847d0d42087403e82390835065e45188bb05ce22b2067c0bd0022005c22487230092) (q (ReplayFast.packedGroup 6 0x581c70e475b8dd255aa265c4cb09d11d5e33882a72b0d1a3e2d696028bff1d4c419423184621d5c31b404d89b20132235c36d107108861108c36859b027c58b425b8a36120a0bcc6c70da23d62026d731009a11ac0bc83eb1c5202149ce4179889e01342ff846b04b60fac227849b0eb6595471586eb02f2021470a4179990e0b540c381792c7612cc347818308ce0b346e091552982089c21a83791c4a16dca47475b87d6389cb2a8e2b08a63cac70a44538dd60e9e14e879e84b7013423583eb0936595412d8085018a3b5c062875b0a2e0d7cabc8ed884b7031404283eb0eed013624d825b0056114cb3584f50099096e24d844f04b655140f1425b88d62ae424d94c1015601cc03a8281074e096c75a43a788d602ac3c0930284b73adc375879e849312cc124825b074d1e7e60d8c37059200541828095012210bc646816d2861198e33194408f032df408f446baa9a11ac3c083eb010a3b223c0d54d08d6113c2ff83eb0f025cc470e4781a85613b6a918f1c88d71e04aa684ed093611aca60908288d714ac235478189da5534bcf908889db55343c0879f093613b4a6097311d091e7e042879f089e1e8690d81e28f3f1e04aa6849b09da1e148ce942b0e4d1e16a608f9489db13b43e18783aa6a39fa3c0d54d261e1dfe042874c8ef353047a34777aa463b4a3add4c11da11d3e59c81372eea39fa1aec39706b9144e28988688e875dd408f44db89c216543a18f570dee1f4c52784db14cd1d0e2dd87b7149a591427485190a951cae33883cc8d330b440bbc177287915c60a1977525710fae2b883eb028e1d0a2b8c699262e0faa196c1cf0542008412b820b24d617cc196857106720b4c8b692c525011a661f587430b061a6439586abacaa1d3234cc3eb0d560fac3a181470926498c3a1844f0d3217fc1f5844f0d5e1d6a34cc743089e1d3c39594a30d311cae1f587430e56160e0a384930b051d6e0a3851d055215f490f8fdb09691cae1f5872b0d574bf4355472b806259549a2875a8c43014c7e343ebacaa0fac8ce8621089e17fc09f877116da1caa3b8c13f26e51da60e787688ed704ec7934769a38a347c2018105003e00ec169474980425672310d19d0e921d0c22785ff0d5e04fc310856f2caa3f1a310c743089e17fc3578769233a1d243b58e3b201218823b5c7490e86113c2ff86af233a3e548c58769889e1d0c3a4919d1f0a1d3e35785fe8e93113c2ff87490e8604fc22784d32cde553a3a4d6550e9e1d0c41487491e1e402423d847f2812207487443d587aa3af23a4d19d1d091d0eb2a844f0bfe1d0c98583ea8e871da422786452a9a1d243a18ffc8ed30facaa687490d564bf40a68e470ade39523a4d6550e911d3e01892f28e93551c22781e30e920fac0a692fd2a9a124c6cf8b6d2e623a2a3a4c44f03c655341f587490e9e39fc3b48cd30e991da61f592fd2a9a00c43a1875ba5e63a2a3a7cdc729163a623a4c44f0e92078a3a6c0531f351d26090809f07d6053424993092a9a1d0c42990888e870fac0a683eb09260aa407d800f2bce1cde338960d07791a9635289b70d510f5ea29800f056a19c41eb8e908e534d8c71b43eb889e0fac2ff470f8dde42321f5d79f0e1e467439491b7203e0facb988eb687d746dc8d5847f08f64b9c7e383eb103a450a399d2b31a851ca68ce87290e57553487147298e1e2db40a582bb092a22143608723839e0ef2387d731089e1c3c26987232a9e0084a6e95a5203e42b474c8725813e3e82391c4d32a9e0084a6e80c52b4a3a6442c96791ecd1c6e72894dd20451c3e24d87250e1e1c6ca608ff68e370084391871a8e4f548c86f47258e4a0084393919d27ae407a393c7272856467404f93451f8e3e1424a8cd325f63e8c08a88528e4f0084393872b1b7e1ca2395d3d71e56450a394d5231f851c9e722885927a6163c910843304451c96269844f2a9d1c8e722885927a6169c73f84331b411c3e7458e8519a61c3a38dd3d721c51c663db8b0315611c461548671061e4982387ce7f10b2391a37cc2a90ce20c3c51046d9827e4a4235ac59522851aae22785fe8d333e6c71f918b1f151a5e0298e348d031e6cbc492b08a431484241467f9e424d1476b467d8046073c5b8824500224b2a33dc2b91635198e62b848e8caf147432b46618a3a123a32dc671054e51a232bc149080919560298fce8ca70a045e282128c930a9450d4645a5ae078a2fbc5f71b42105473f46418a2e12cc241463186ce0ca2317c2b1028a4dfa316cc2f1f1518ae14183508c4b16bca794351825a0d42311c1551c7d18860298fc718d23e5230ec31f01b202e230cc4950ce2464a2ffd54703c517de208925687871ee437486a687031b5478d41e3a93e0da41e18ef503c6397c55c836907010046008887e8bab00444da45d380222c1a2e3c0110e35087e008821e81a7004406945898022263a2bec0111431031e00880c68af300449334573802234822b0c0112d79157600894388a9b004487d45498022507a247c0112329122600891628907004424743838022454a00fc011003d09ee1c182d104f50da6bcf8368888f539473f44219ada41c21b4c44706d2120c2238421091214ae3e184eda7c22214b3586c10b165cfa244c49b26d2552c81f44478786078c70c8489088d1086210847d06d30da455c84d98d9a) (ReplayFast.packedGroup 6 0xe4e45285910b4e435a16bc2d70725229686f859b21a9209eb0b883085b30edc078c9b901e24da477642d785b2279c16b8a048fd71fac41348a394c6299c3f38a648fd7215453387eb14c9215640387f514d50b6617182d913c1209e4138a5a8743008c21e927918f90e7e1cf83a0876f2154435431591460c5450983b713d5228e4d789ab07662702450c9ab137a0b8c4d4489f8fce317a0b5c11302d605bcb80486f803e041468f47f78046094c1b5805e8fe721bc3f988090fee29aa1d2c3a51421227695d80ac8fe7298c3f98a6690b736f442d89b313820eb44d5489594ca298c3ff8a26912707dcb00439d97ce2f341ce8c049017202c78c488d97262e1c1d48ba2911336e400f43a391122fa45e383a317a9222e7ab9369229120065a4880118c220245ff4801900620043fd8bfc8fd31fa44008c0091132bac56a839d15950c6653683191bfa28a2443c1c11d1a0722442ca6b13b2159c5284881a03244cca428f4490c32bf49368b0f16150be66de886105f121fe59d908718c21fb45fe487b8ea23552438c87122fa2fc2438c87107520e745f2487197920e5c5e5486f944e28a43f78a2c900b20147a0410f9542043c1cb83a91411083e0e782a3041d21b699a90bf200e049c88147f9a1c21fe478f467f8cfe02b217cc9af05f226c2430c86d10c23d32436c13d024a4082435cf4526d244ca33fcbc10cfe3cf2295cf3d0a563cfa432ccfd0219218e60591bd18b61fcc5fd486182523bb242fcafb0fde2bfa42dc13702763d3242ad30310a9215e0558f5690ab3d4cb338f4c9097212c42a8bdd074a2ffa42ac3b3075a2f2a425cb8917620ea45ca442195821082424c1211fe9211e2d68da0908704ec299483b8b52365a413ca570ff62962412c1292685208e15995608317062c049481d9e821d547a2481b9e8240547919134902f35ac0564601820e1804418481396265862408c5b30b3a4492067c021019d202e6d090d52f82435a402d12f227a5f0489a47fd827214ca3d8c1390f611fe6a5f8ffa899f1b9426747c582764eba3dac28f050a39fa24ec49d09423ec23d8c59127611ebe97c80a5003d06be1178283035d1eb60558e148f573d7c7ca88591cfd1ea69e98e450866169c6d045278a4e52323d3c49505521be409f807e8df3125437c47a3827649da34bd16900d119fe0948ee28cdf1244198873f0f7a154a322c73b20da135a313cf3f0c4705341a0c491055203ec007873683bf0d040ef40af82ca02ba310c28105125834056458f82821012295c5911e8913662b7813f07ad122e0a5856e88fb21d493e438188fa02b214ac29507023ab223ec5f72d7e40f21c0c2951d0608bc7394295a64e4364119908084731b34876408bac923af2042c295051a39fa027c5f1288100aeb98802a809b10bc0e782c921fe30a495f91d3049a121c6e0402b87020214026808300561f0444288290d8e3a2a015c085009a020c245802a809b02141c0804d0936013c04580730f82188c26c866f1d81022e3138620809f0214026802b09b24edc055402b810a00ac295847c8057013c322919d0b1e0214041802b0f8201340eb849b1b1e438c6c5808a8057020c042802b015608e48c4402b810a22140159303009a163c08f813725fe1e8c3688e7f0cf63682322c04f0062020c042919d24320e04026849b1d0a5bfc9f68eb6809f013c042804d00e6467433f88850d821a5c3229451228e01d41288281211a58ac8a54645889e191234bc04f010a19fc46193b7009919fe8ce804f010a01cc1c0804d19de38ea027c67f009e021444286d51dcd189eb7f86968c43014c71f404f809e19dc24d80532dfe1e12027c67f233a1e9c310402b8056021402685f10c4e01d463a804e8f4f01341f580848eff093c91a4381810a0e04039877f2eb20e023bfc67f070219dc042849b089e5bfc09581e32a461d3c19f4381810a0e048518381200a1dfa3d2c381010a19fc802813921c50e061c0867f089e021409581e3022a047c28e8fed026e14acbb843818cfe021409b811f0272136402683810f475654881479fa3ca565a33fd3030109175e18d93f48b1f239404243ebab2a047a085c4912d1d0216aa3810b089e078c2c785d70cfe59541f580851dad1cce7a596791dad19fe026866f84a230a22ebc10b00a659541f5867e8b1f042c1f5858f0bae1ccc76a83eb0cdd1e066b983028e67163c2eb804d089e1ccc011824f27fe009c6a1473387d64ffca2880311c29175e1f585d72f3e3d522ebc0c50bad19bebac8f548baf0faca2896431c55163e2eb8083006246342c745d780a60fac76b96431da90e06798804c8217013408585f10bae12449a783810216175c248804d0be20a8c8e28d1f0ce2196c35484030f7a0b4c9ef833b2d59175e2eb838107d6467476845d7a7da01320f5c5ad1e99042e1c083eb03d651440858ed483d701341f5844f293e07ac71480230bae0abc12787328baf0faca4f8f1f07d64d1476a458f87d63b2497f8f1e8a430034aa144db8cde14821e6c66d0bad0e06b98844f03c60134a4f858f1e620e020b9c5bb0dd20f3438c848702e50e062c780c528560e0424883eb089e3c7c7a786d509b50e061f5849b0702163ca1587788b1f01341f58e2922ce553470e43818b1e467406283eb070254122c7c04d07d638a471291670b1e)))) (q (q (ReplayFast.packedGroup 6 0xc0e3688e0c84a71f94ac487db23e247349b687010a3e480418340f1843e0b540c387e52f8e03c210fc7e505aa061c022962b043e562421780ad04a60c547118f3d1d9e3cfc28280290fa60c0c5334315885e54d4056421fac56087c1a28e231d9e12b4014829d1c0e4612181c4ad2cfe1f7a17cc14105e7149c20242d9acf2389210fc7e505aa061c02280f1043e02b440282532a6a0b6210fc7e50da2087c26042f19bbe1f6a16cce232aee3b3a129d0a103eb3c24be0909e81e303c48f8842f03ea03c43df8760843f4fe42cd85a71f8642a4abb914081e303c415e8c8d2d2615f2102c6d10d961b4c86c40f1808a03c4102851f2b121fac3d281b511460a9c6f687e70da21b2c7a08b110ff1081602280f1054e1a8c39785fd0ec617442e7833b06720cca078c2b3085e1a8c6ef87db2342300a022c045092a2db468d813f0e45013e12b937d15250116027804523e2073c68f82a3238a1dec20193df05a60d341a7833b05b2094c3f98da101e2510439b82050636087a078cd1f0ef60a8c07891e913aa0822078c2a31a3e56541e580f11141094e1518d1f0e5a47cc2f8944104a6082216cc3c1127d08f60a0976e809f08f416c82af009d0b6611e8251008a0abcba28d251a3e094e3bd83c70f9108f615782d92882011416c82f30f8612441578205238a0b14163949d0e460bc40a195a1047a10d41a98e11293e37c211ec143293a5684163959710ae08f41148253048108f6237823c85e7011416c87c3055e47c40e791c52882081417887f3086a0bcc9b542f1a3aa11f216cc2af008a0bc416c8dbd1a3e47143bd91df23d208243358229206a0be41818fc1270a3ac2181c6cd10ad0be64fb83a5144d0b66178959505b10bc6157804523e2347c8e2877b05e210bc17991df23d20822178cd1f0ef60bc43e4872d0fe50bc615787f3039e19c41ec87bf23aa2294102927c85af2c143f88b08849b217c40387f5161907d691085bd10c501162d9804482d7278c0b58b73116d05ae51382db14090116022849101a505a6248848d0a361464ac986a081a719c415186a6808b46dc0b480d3008a05aa0f8c753160905ae49f9691238901160699589008a05a415786a30bea1dd40b58dbd03e23d1463b913283e300ac8909667224905ae2de87ee81a70a8c06941118af64f7a069c04502d2034c12686a30bea347c8e284030831034e35181d70cee565c2348309060a0bc48e68110808b011424a82bb2d0d01161518045004600f40b481f123623234351969310f6155419285bd01a6093c2e68887087e11841fd8c9702d6056a069c6a30bea17b4011958902d216ac02f801903ea06dc9b0887510ca0fec06982f8808b0a8c0b481f1191a011443d800b002a2524b5242539a064e1465440d390c219fc529886d0b361b8c44a40458d4617b464681f102d201148da842701a501160b481f123625624022893f2d220b5c6d08e7f0f4a0e7c1ca8314808b1a8c2f68c8d03e210d4213804508de1174a5a830283e30a8c0f841ff88f649320fec03d296a34348ff41f18d4617d40f887610a3d07c60b4885b022a0eda0b4c2b9191a5a4c0b4848f069e0d2c0ff81f082d305a415c86a30bea1164248960d029e27b42c994212cae11940fe8425085e093412988ae83fb0ae435184652b5e0fa460181fd16be453c89e8f2b1fa1116622c853f05e647123d2c1bb0fd514fe22c82b902d207fc456824c891322ac68f44599f560ae468d816903fe093433b87e108b2300c3f687a510d5116615c81ff049a1a8c2fa8b710ec5093635195af08d222c451d8a37049a288cac4853e849b200c44f41ff85721a8c68d85f5085e5ecc3f09337240207f460183e902820b620b4cd1b057232340b4845910f600f423741f185a647120b4c2b92d26323424782b90d4617d40b481f10eea48842de880883e305a415c86a30bea17b46468761244216f44008da103e200f43fd915b1a1a12220f8c46f146505a615c86a30bea17b4646842f2b2e5ecc3f080d32f321d8423794b518062d7c44540d383e209348ad824103fe034c0b447ef8fde215453187f114cd1fbe52e8a590fde295a426d68d27b508e636382388fff1694520472385461c8a39bc4910e6d08f630f823c81331ffc04c44f1801a13c2210d1a108411fa640187e88f4f334c3d3452f892221321eec48d07b9127601b8a92889f126c24e4369889e0da2179c2f30a5d0f362f683cc8dff008c37f45d5992a17523a9c753155d22e62d09224916f0b744ff48b581563cca459c13d0a69221e221836f00ba221a458c46913e11ebe0f1905683a30744a1a42538046094c0f887af2e0122be011806316b24be2456cd1f004622ae1ca927c8fcf27e44fd87e713f90e76209839c8fdb44849b48f3a89e3133427841119476283451e8a230eda1fb408844f181a613c2454c0ab1e6d16ce151956a8b570c94011936a8b23165c2d690d685970b2c2d985910b56418a453c0af2f7e3dca44fc2e51b4121d606f80a926be45a2404c4d3086621d46d08809188921d62698874912b316c44f8c5c90eb3f6462447fb85721fec404c86b0dca222a3fdcbfb175a0b845b7451f912a147c401880914d1147e51487fb14550d8628f8360884321d48d782088597108416590688b23167c2c890608b6716cc6b6859b20d5229643a92010411) (q (ReplayFast.packedGroup 6 0x12443f287d30b3e170c102413d8a8e034a08ec1270b3e0e5407887e50b82047405682d7038604f436990d485af049c1ca811d015a105407887e50b82167c16b8495056a164c19987d318024d8c7dc816510262c7a199c13d01590b5e0938395023a02b409e96ab1e7904f609a9276823b03c43f285c1024e167c1ca811d0fa60b5c24a82bd0b26317c369813d21a90b5e1ca812701e21f942e0811d0fa6167c16b83c718bd0b5e3698211a1aa4da478c411d81e21f942e081270b3e0acc08e87d30fca0ccc62f840f23e247344008b5106010476093859f072a0474ac08115028a0c1c29996b8823b03c43f285c1024e167c1ca87d30d960b5c1c98f3d2f6633ac60d87e11dc6047410843938b3e1f941c997b319d6306c3f09011023208421c9c59f0fca04ccbd98c1b0fc208461088afe85af12a42cf80ab1e7a3b3c28281650ad908461df83cb0fd23192093c39501e21f943e981270922084481e86d3167e02b42218381180e1f849e593e523e20ce41ce8d1f1f11084607883950fca049c3e985c30b2e1f9414e8491040b164c52e41278fa61f9416585c1024e40f4369833318be0f1c1c041278fca170416587d3024e0ccc62f87e1279647c48e68bef18ba0e5c86380ac824f418428287e50596049c15a8495200601fa093d0610a0a1f941658ef704223bdc83085050fca0b2c3e982d7072608144018535024e0ec21c9c1550f5e12c48308505059634f469d8423085a0b24254804102be15b216bcef70d9602aa102c5c105960f1c60041f18b8612441f041c3888617dc5fd413d825e4ec2078c7e501e2081409e962b0386435c369839302861abcb458f3f28c22cfc1118413026e2b6c1fd843f06e60b5c0f88af10a862be21c9c6272026435c59f8dd1044504f610280f107261abcb15912d1e7e1a44111813d074e372486b4393840a03c41c9912d202633a41db87a71e7d0ede89683b704461e4c3f292212d450ede8968cd31e7e0e9c86b83b7215e42821dbccd31e7e049caeb8d1e872708140788393076e525c3d38f46876f088c0388a531b92088c63b83a721bd0e4e1028cd3107a525c7a34203a3e20ce41ce82030d410cae59f80ac840b0814b1580f1072602b436987d30fca299c3f093cb2b121f6c8f883391a3e1c04195839c87271b4c3e987e50ce20a9c13d87e114cd0816b1580f10726070c1db962b072608143e980f10fca2cfc05683b902865a2ca30813716110ee60e1962b07262cfc202430799d214448084211860e02b2102d62b01e20e4c1fb80f12c560e4c59f81870fa61f940e18d89040a10140a1851d2de205b4b45838b0712568400680a70772564c10893ea880b02b42488ff50e460494a99908087ef0e9c1dbcf190d5e188a1c9d62b01e20fdcb1583b701e2061cb1583a71b120e4c86a821f1c8a3fd21fbc3a70f4e3c621dbc0ad01e21f9403883a710150e7e9b490d485e3328c15993a485cf0c4c24741778fc247340bb41f589a631120e1c3a701e303c4b1581c31f76435c0fa8223259a3cfc17392fd05e10b9e86b87e51bc2011485082230506104c36982a9073e0b9c5cc41f5ac56070c0fa8cd31e7d0bc69ba8eaa83eb58ac0e187e51bc2011485080f1233e435a0e1c7a72c560edc0e181f505e22cfc05695351d9d0bc6b1583b7038607d436984a90fa61f94161919f167e023405681d702be059c77181430a3a5c74337946105e107d63f28b3f015a4b3466180451e11070e1db962b038607d4056919f0f463cf20fac1c3076e1b4c3e9962b0fca07d47678285054e2ef41e3c7e1239a431a0fac1c3076e58ac3f2919f0a56331ca6d8cc3043e3b8a0e1d62b0fca070c05683c7008a07d21e3cdd92f82330a0e1c677078e070c784909f1aca087c1ecd4bf1fcd0f1e02282b907ed0edeb1580f10fca061c02283b7167e0f0678c82f921010ee628e81431cfe4204b8e866f28c204dc18f8ad0876f03c4b158f1921aa5f040568d89030e087ca5f8ff4874b1b9ca50439f892a0aa433886190d4e4de43bd91e88667317cac48bfa862b01d414096890f690be63da807484a75794768421f854e19c417c8e0a81e31e9c1cf83332c563cfc3e98ecf0fca0b540c380451e1203c410f80ad09220c7c129861f062a0e94231934711690e962cb87e500d2113407083a517be2f6c6ca81bd1805094e0568f09063e3cfc3e987e51e82094c2f086cb18d650745f1439f8fca0b540c3804501e2087c199962b073e3cfc3e98f09015a124418f829d0ce251042c986a70bde0cc41d2c59717be150c5ed439f9c463cfc3e98f0909221f947a082530bc21b2c1198c6b16ee5d2c61c43958da20ee2199c34501e258ac10f80ad2a6a1f9416a8187008a03c424882532c56428401787d30d961d5463991a11af90c0e14e866285e30c7c5f14253a7ca1f6c8f88840843f1f943e18d39029e0acc217969527ca45d460140f1843e0c0c0788f3d1e7e094cbe387a30159094e10f80f106063cfc3e98f410d96094a078c3030fca0b540c3804505e2428489680f1102d0bc618187e505aa061c02287d301e202b4be08345213e0a3c3f288050bc21b2c14e8bb705e22ef2129c25314cd0c1e3c988b28607087c1838302862b56248e6936c8607127c12983030ef10c1e10f87e505aa061c02280f104a60c0c11186d118ee42a4147829d13ed) (ReplayFast.packedGroup 6 0x270c171829f138904f61b8839d027a0a2c05691f5048a121c33981fc827b0dc4246853d089e04f229ec0ad258614f405689bd144e5d4c2088ef6891b48fc056848d0a7b1b6caea8f40891b26f429e89d6873b1194246839c86e30dc458995991526004c01c945a86e3095c01187cf2d8e004c00c80a31526039c3fb8371040e14fe137816a8a4f149c232848d8db628da207c053081e123408a81c300a6052405682bf0a6a3bdc9c6902e8a6b059420889c513de2c4c37d440f80a6103c246c189114e1b244eb440f8a6a070c207803d08c6123429f95e1001a485a207c1c3081d14fe91f82bf1356271429ed75302ca3bda29ac0ed04ce0e5c4dd86db20ca04ac7a0452b828e229c0c489d68a4f4194bd291168a3f062445389d70db6206c83244998312229c85d89a6891b070c15f86c913ed103e03a8ef72f4a3cca1dbc3b700a6108c2078e39254e3e0c884845980a61162207c423076e103c249814d24c64cb4b71440f876e48dc1f9d32d1c450ede21192fd076e48dc7a243b7876e108c97e8053004e0fcc0118257246e3b3cae492fd081d0fce21192fd2536108c97e83f288b348dc76743b788460edc97e92371e82116470082170e622dc43b34459815a0a2c8cc43b7a5fa070c1db844f8db601d47a043b784ce03b497e81c3176e0afc700821700ea3d0478485fb076d108e2118027089e548c898444f804e548c0138423089e014c7df940b20cd113e0138423089e116423ec5050b1a400c9c14459a14a11647578053017e3efa22cc0531f7e0084ace80ad104a405c09f876a889f009c21183df1e8510fe3e58a64885b04ec55e4425827614da211c4d30d922912200c839080220ba207d3471e650fde385924287e7070c03a43e187c24e421f1c4ab27210f866da85651b4d0f2e2dd814f0866085c70095ff03910f1e18f909e867f0cfc79942178b761eec10b43bfa7960f8a1dcc03722f602521dbc5df2a2d0ec6241822508c10e7688b93471f790e4e0968a6e86f318acaf680ac867f4d5c889433388662dfa16bc5bb029e10cc3dd96e5039220e41bc80e8859700dc0304235a33e427a10ec5bd1511079600c84f083870a1c1468f08804f070c0f2802721d2439cb20833e804f07940e183b1059607940e186e105ae0ccc10e802500a60e4c1ce8235277212ec8dc80270932180c0e78d0d003d0e76b208e3c86673aec02993751f95087610e83b68597070c19981e5073a4bf416586e1072e03cc111828b054227da1cec1e503860b5c1d8433383ca070c199839c8763453402988971f990cce0f281c306660ec21dbc0ed04ca17745ba43b1a0e6014cb208f76843b08741178e76873b4534372925d20e90e5e13397268407168409d853883e3118c97541e583ca070c87481f12eb23e5a0f2c1c303ca014c4148fcc83cb070c10181e505ae014c97e8493029a31a41cb926326ea39da1cbcc69092605349318f86872700ac1c942d78386014c370923729423b4a101c1c304060b5c0e143939d424dd47d842d78dc24aa2165d14300a659e47e64203ae5e450a0f2c1c303ca43a4b75904083cb07940e1805304060b2c16b8fcd07263af4014907525823af21c9c6d508c600841c992eb21650e4e7e682c320ea57b4af5822285af080c0f281c30dc20ccc16b8e6501ca036c4cf42d78dc20b5c99c85d90bca0fcc8194333add6070a16bc2810516286c11142cb80a6070c0f1802b2246113c31242038386080c83a91430b52581a101c1c30dc216fc0f98a5683eb0084231879483cb070c0f290e920823c740f88f9703ea36a474341f58056433423192eb261e42120f8c083067d07960e181e520ea014c7e681f11b523af20f8c02b22463d4423192eb233e42ca0f2c1c300a607c40fa923703ca3bea0fac6e108c628da0f8c053089e5bfa0e1d137038607d40f8814d09264abc86b92fd254e3aaa0fac1c303e2124c86b80531f76418c89b82c3095a5114850808d02c24aac93141f1a1ae44dc91b8f3e8387014c7dd9137225a070c0f881f5265a3aaa0fad12d0042435cace857f044507c686b91370d92418c89685bf0b4a07d20e1d13721ae43cc79f413d853e27da08ec7e501e2047409e81272c56418c86b86d3082e070c10184430b06088c24a82a90e462e6414190a08387418c16585c1225a070c0978af9028a33a42994127827a04740f88f3f21ae049c126c6710c4201d20f8c8c703e1081629e848e83e303c409e811d1df62cd482041a38d264f7209ec11d01e21f9409e8491040a0ad4b15906303e2088c20a949320c6088c09694dd1d56035c80981a320c6057c0b08fbb02aa490c88a4205823a03c4b1590631e7e0814b558222840b2cfc09ec11d01e21f9416585c1024e1254a6e82b50b2604f4463912d1d56081409780d7049a05147378222849b1f9457c824d15da1c5453b420599d25b4c809413d81e20474b159062824f0474093813d225a50bc79f413d918e049e078811d20c6525c835411d81e21f941ca8127023a081409e82030886160c3f285f7055212443f285930fa6301c36994631fe9080e3f281f0827b081408e8491024e167c1ca80f10fca1f4c59f80ad088617dc09e820327c23c62101c7e50da6301c3f093cb27ca080a09ec4910fca164c6008b9b180e1b4c78c8131051e2b7409e9080840b0a7408e80f1024e))) (q (ReplayFast.packedGroup 6 0x59cc7678853027a3c220cfc19f1e7d074603181d11e323c7c6a58f1c83a3553403180131e823d1436781d1049a0f2c056830707ee06bc78443079e7e11947998c1509c2591460f424d9e7e3cf4282858d09a614cc60a812308ca12c47ce41d19e7e3b3c0cf84910b761edcb4e96731dc5067e6638cc31e7a14142c685330246087c44e417380565304865416b806e118cb4697088127024c86f88f721cd024e2ca9505012605b436690e11c8a3fea049c4d32486024423291d718260f7cacd40638026018c0498da102a316ec1ad406380c6024ca91951b21bd024eaa68063802605440318da100ae362486b83df21aa12442dd87b72d3a3fd428880931562053c05680c99e6205aa049c5bb09221edcb4e8ff5006e0f2c056884900ee233c140815f2649018e0a880630126004c0648173023e01dc338862082e737bc6f880372d165bc40b6800d014602442018362819303242b0813d8be205cc24e40c98b7612443db969d027a09aa049c38300c605440098093244244cc28287fc8127024c183819f093a035406493812021067e18380c9213e047cb1f40c98b1a047c2994093806e05b434f8f9d2486134c23d84850126008c2f8849d04ae067c19293c703fe032468282b90f66275429081d0812705b49218093049a427c1428ddd2baa0e72126c4e10b1a346427e80ad01aa0cca049c33f050a425a031c1510026018c89c91350d9e024c126836c812744b42699357182a0a1423283f72141018e0a88063002609341b6809320320fdc8538285065601da1b6c3cb04d702b408f8dc8849b31fc28e814309623fb40494063802605440319221012612c47ce888080c7018c269824d07ee1194517424d84760a1484f86d71fcd018e01b816d1f3a490c23d848708ca093401182cb00c6090c135828105120de4353426ba736307419f424d9f3a121401b816d012245ec0069229022a05042074151802605441358da082a3093486b83df21aa16ec24887b72d3a3fd40a8851121aa16ec24887b72d3a233c7fa432b824a0caa126c36d049a0eda207cdc901590f667c182852bb90ede7988370846b08d403a828507b10db6126836c873b087c0564383a6d244b21b6c36d007a0dc48ff8d1f0546471464b84032bfa118403a8c8d05120de63dc80ac86e34da411a436d869a3eb47de94131f750d369b4934522250b8e1ef909e84d737bc02285e683db141442140939bde37c489c911b227a1b3c30386b9214e008c022803702ee0c946a1822904d6090c31a8c6f242a17645908093278e159c1c181ed09e231620acc40102b10b760698f08857f3ccc76792ff1e8105467c981671fe9009e9a28f328027054400980272a46436a0b2d26f1cfd0546013801302a2059415f9523207a43540298f931b523a0c81e95a30ad50afe013801302a20594b33903d25de02b4a73967682cb009c00981512a4605920f4c1e9000e02d20b2c1650042570c152d2fd1cf243520a8c0272a4605420d2c02b1e2d05460a8802700263c6481e8053034a3e4a0b2ce8300a64cb47c94151802605946d08f1908660e7c3dd85bb106a054403a424588f612141dd416baa6a42020b2c0272a46004c78c808500e9054614093cb2a4904f60a785bb0f7610cc10b883506da0efa07fce3102c638ba043c02b1d99004e0099523004d004e21180270026021c07f906700a63efca258eae81ff05443248053027a405c7df906702ca03fa09ec1510926051c09e926302d504f6029813c82d742940298151028e3efc8338165004220fc1528147015a1044096831f02d62c4c9618329159105ae0a396c9153a2a7c1c48b5282a3014c7df906702ca12ac7a18f23202e05448528acf1f7e56d40464151a33e3d0a043c0530026108c89f8087029a124c7df815124c642920a8d2fd017e3aba043c5bb1e8601d414082891d32053c3dd8433106a4f2c1f2401380a6108c01383b70026021c71c8f7308b2035c09e8189114e3d8c4c48117048a05444d3413dadae05aa043c3b70026108c0138087027a09862499538827b009c1db801304c204f41468e232a763b8a130c02708460edc009805303fa098458982bf0292143c06c898702560fca15fc053162607f405692c308220364287899284c307f40b280d92131091605692a5082227320fed32d1cc1021e029808702d6062445381fd011202b420889cd254a03644c4416b892651740a3800d00fe52243e78b1302d60d341308089258614fa0fed6cb1cc1021e0e18087027b04f40fe8f23279e00a471141fd80ea3b8a09ec0751ded021e0e18053010e059409e923f02d6032caf0416b831e2a94823816a827b02b415f841113de4b0c4e240879dee40bc03dc5e5147d004e0138423076e004c0298087114e3d8c03d8021027a3dca043c05300263dcc04380210926051c0fe92631f0507f62f28378810f004c03dc053010e3b3a032c25700c9004e00984930042014c03d86c90a5504f6af680ff815a046c94940138956014c20780130312229c28f89d704ae270c16e808c8027014c09e811500460524056828b01fe095c0fe8165082214d40e7801300222c4c37d818f02d710240b5401384ae275c4e189cd05ba07dc8b089c7152609bc0098aba81ff045429381fd02ca47fc07f89d70db602ea0fed3031ded04f609e8189114e147c24c89d704ae) (q (ReplayFast.packedGroup 6 0x2bc404f8d95160a1d5486c825724fa0c7405b426d80c608f603a8f18847304e49c6908100461e3c9ab86790d0617642ee923b04ae436210bc06303a30adc78c406380c60084ace806325fa0744898804f0fca02b43e5841302761e4c26985a315ea31240dd8bf883a3018c3a48063009e1b7c97e87e5015a1f2cbc14063809e1b4c0318f431bd637a496680ad00ea0a1485292a9017b06d441e4063842e018c0e8804f0dbe0a3461780bd029e33cc6788239036a0a7cb9d8abe847330bc36f96fd1f0502f67dc80bd09a604e40a08af0842f013c0e892370dbe085c7848023053e4d14799823904ae572211cc7e5103a3d0421091a9086e31420dac29f029e14746a98385047a47d417e8673036a0bea10bc6df2df9074602786df015a0a2c3c88d2c82e71f9421f40bd9f723d8cb9d878f067d018e0298ece809f05cc97e8021009e018ca1580bd1b4207447e485a11c8a3da4804813f1fa601e4370828108e61a042f28dbd01e63e320e8c04f02e602f46d087a725fa1284b3c96ff229502f60b987a700c616e40b98021042e02f458a803d095e118cae4845d10f609b205ec06302e616e406680bd25fa134c027942b03a23e547af87a90f550746031942b02e616e406692fd009e07440158fae83a307442d086e11c8a3d9a10bc0bd02e64bf403185b9009e50ac11c821705bf1b943708fce842f134c0e88fc71f8a177462680ed01e60a847d1828b175102f603185b902e6008405e8b15007a12bc43d8363042d09b61ae83ce842f085c11cc17325fa134c02782391489085e027817325fa134cb3c8a450dca1b848a340bd809e05cc97e806309a616e4a158049019a085c13683550c3e12842dc92112a7a0b7c8718ff70d8e183404f8c15188a13cc27a8c51016a02cc32e865102422dac05e8c4c85bf579436386ad26ee3ff2136c4d300562914370826d223d085e250846505be00ac10b8a3686ab432c7f9885927a610cc73f42df80564344a8990ce842f1b94370912682e7013c03182df02e650ac10b84af0aba3684a1583552e5e3f221aac8291b41085e0158da110523eda0b9c355009e0b7c33b819d00c650ac0b984af042e157424f949f06db5304870417380563e4478b84a10dba05ca10bc03d095e21ec2dc821686ab553402742df809e018c16f836d06aa3c821b6c2df009e018ca1583552eb23b221aac74f26050b7e027806328560b7c1aa88291dad0d5603a93030512047cbba8e9885bf491c02742dda5ba573a136c02b2cf23ed20e8c5a11889013e03181d1009e36843d385b925fa435416e814b0866067c0e2826d1fe90b7605680a9a1b64bf486a82df0b724bf409f8f0f02e227440e288150151013e0e887a7009d085622d95b71111013e0e8804f0042567497e9133227e02b43e5821510b2406210ad2fd226604fc054c4d31e29013e0e880212b3a018c2dc81d125fa008405684d3015244c41458215009e1b240f895c9078e567c5ec404fa5fa50ac7dc80cd222640442538031013e0484a9e947b016602dc26e8c0f01aa0c741e387590ca2013a10ad131225e1b6c2ee8ba9042a3132054d2fd09a616e401082dd162a00f4257887b01520d541b1c4632b920f3cad8835d8fb210ac323883686ab02b4195828b0f36216480a86db0d150cae42c9016815300f4257887b162a16e4010813f1e1e148c0b89567290e4a24ad08079038a12044e8826f015248cc3eb881510324a0c19580ed08c61552195c7410e3a184c68842dd8b72033405688590afe405a066c13f1e1e148c0b880cd24a1074603181d105ba36842dc82112aea12443db969d080a3c6210bc4630d3a085cad842dd83a2018c1ae8f4505ba04541b185171fd90b76031835d1e8a074419584910b721edcb4e8ee32aea027c056885305b90cae031835d1e8a074419587b90b7210cc41c8f3d1986064c1b684af09a65dd4771835508c61a74ad884e70c220c321aacf412c2e1b3c5fb8c5306aa2f621b6cf3d28563b3c2568f3300625dd49cb8ee2865702b479e832b09a60db442c8ee286db12bc2dc8cc7198650ac29181712ace5354a6c858509ce1f5c1b68f4108c64b8c8fb95b10cca183c268436d8d9e06bc5788f0900461da21aec1d100c64c0c1ae95752ea50d7698180630e8622721aac35506ba366210bc4e709ca183c308923306fe0c320e8c06303a2368478c85b906da04e486a8137015a380410b82450e6246fca6a811e86db07449818f18856f436c05680852ba90746031942b03a23d0c7678f450b720adc195836306f2145c257942b1d9e02b40908ee302e20db42c2437988661eec41a836d8fa236d21b1c89d2eea048a15bd42b1d9e3d0c195803d095e1b2416182b706c6145c700814f042e536456295fd247a11821b1d42b1e7a3b3c25686690d92134c578814126ee3b8a15bcf430cd21b24195803d015a0a2c8cd96c11e823c2423182b6867f142c29b43338afe3d0a195d42b060f009c767424daeea3b8a0e8c063259a02b43a19302833f05c40a081c4819b0334baf406380261e9c031413d9e3e3c74a098f1680c7004c03181d1027a368402b8f191972067c78d8ab1022a053c0a18e7f1dbe027c4298f311e05067e78e85951972015c2828e4510863b7c10f8e7e827b55340e880630026330c7a28f3f198e067c5588115029e050c0568ee3013e) (ReplayFast.packedGroup 6 0x1402792cd015a05cc8cf8d64809f4bf4027807482e755d425a85d48247001497e80270d821bdc37981231d9e0b0c97e8f091e8208bc078816f815a0a0c1754123959e03c624885bb029e196c1dd8e01184230f2027c1c3009e3d0a066c0372bc61194165407baeb6009a031c2571a2649ac326920f2d09015eb158f4c800b0014016c027002f1b04a274005800a36fc002802127ae0014010802d002e015cace80272262001436080ad0f220a2cbbd909f04ae018a02bc0050042567400b87e5015a1f2c3c984d31491005e002805701e602b400b9133227e1f2c26988591e2a04fc80c4017800a015c07980ad005a07c401386c100f644c46ed8dd71f72444c1458669058601b401884a50c161a142f194730d0e36d4a8395590ee6130c9c3801680f700b400281f101e602b403d847d226e16e4066832a80f700b400280f3015a095c145879b00c7134c689944d054217cc4858baa80af001401080270d82015c899913f214e0a1cace82e90159015e01386c100ae009c002802d004201bc031803d08c65724af1824b04be190c06f845f08ba1d445c7847b24661c1438984cd25f601f4197801f029609c405687cd021d018e00280212b3a02b42bf8fbf22320b0c9a38859226e405c2dc90b51e1d015e89896fd213d001601380050fca1bdc037805700a600dca158063198e3cf479f85050d3219c43d180ad054e2a9c8b495e3001e09f41be83851dc6048c99040639e624b3405682a728561f940bb87e5244216f44fa8a5d050a1f4c8504057804e00143f286f700c63cc402b406380f6001479e80f1004e1f9437b85a302de05cc231806306b905ce7678f33049a4d1cbba8f3e82df08e479e40f19e12009c3608f430f1e070cbbd407b804e00143f286f700ae3cc402b8027000a1f9437b807505120a14056807b08c6018c11a407b9f060b8c12697752141018e53e858f0eae05bc24295fd2b61015e01380050fca1bd2016c6f3004d0016013806f000a00b4029942b02d61ba42de91392442446c8998f4509c23e9468c84fd02be220405680d502820702016c005004e00b47a28f3d1d9e1ba40368f430cd212b402b828b015a11e4a1b81b480af009c3608f3d0dd23d0c33496c11e12095c01183330d0a5db4056402d800a00b402b828d1e625f4202bc02d000a3cc49ab9237226100b60028027005a0a1402786e9214d00b60138005005a1ba42f3402da6ae44c403d909e800b009c3608005006e50ac0168f3d1e823cfc2c684a90a0a015c784822f0bc21ae431a8f330c0612c492195cd08c1015ea158f3f1e8200dc01183f708ca350c799806104863072016c02700a601bc03a8289015a563c02b8289015a0a14140942b213e35948508699154e16348b4948516fe3f9a002c02701e23cf4002802d0de60afc0b980ad1a3e565403141738502331c42c8ee3039e347c33891ff15e60e2c2eb406386fa018a016c00501e23d0401386f31d9e4e9c0118cc1198a009c360819305d646346d382ed2bde08a4115802d07de214442e91c505464faca56857b0bea0e3c20c400581e23d046608cc51d9e009c36081931e121784117863504620014141860905860bbc8c68da7005a0fbc1fe400581e23d04784822f1d9e4604002918c81e3009c379837100ea0a24056805787d64c0a027c1c3050a4292013c02700ae013c07884af0aba015c3d382b7009e1b440b9804f00ae03c415b942b28b25a847ca42b7842205ce0278b4d02e5082e8cf8f8482e7009c02b804f01e212bc2ae80570f4e015c02780f1056e082c02b804f056e1b4c3f2836105723cc440e817286c33cf42d182388417015ca158023009e009c01e84af10f61f941b1820b1502118c12b91751601082e15c87e508420ae43f28c95238a347c0e7811128c2082c2448c0306c2174a1b1c0ad113a372215bc04f00ae03c4a1582b71f06467c76742b7804e013c02b82b701e212bc79e85a3198600f443d8239043e0d76771812329050ade02786d3056e009c02b804f007a03c4257887b192a087c11a43558bc208bc31b4239815a2274bdc4027804e015c02780f1047250ac01596a11f2108e602b8239009e03c401390c900ae50ac9d3916f1f2508e602783550da208e21aac057009e03c4a15802704720d3601594a11f2108e602b804f01e2009c84082391e324da486a95750f050ade161826d84da02b2013c057009e03c401382b725fa55d4a15802b074a3b349668f9e867f16dc0b8971d071215c215bc04f00ae03c40139575015a4bf4a1582b7259a3b3a15bc04f00ae03c40139575015a4bf49a292cd1e6509b62098a8305da0a247844027809e009c02b80f1285600ac3d3826d1d9a4da47d7426d809e0e94013c057004e46dc02780f1285609b4ba08ece84db015c01391b7009e03c4a15834d1e620afa013c23900ae013c078942b04da009c02b804f01e250ac11c826d049a05c453e8ace84db0f64767424d846a009a11cc7a700ad085e8d39175235e4684aa041b58a16093479f40639b323b8a02bc05700c606d43a696a1009d06d602b974f009d05ce2108a6280c7015c5a6804e80af015c010959d00c6436c02786c500ae018c86d804f25fa43543c7817280af018c86d804f0d8a018c10b8f1921b6362402b804f0fca08e486a814f04da0a041499081036a2dc4011811f1fea))))) (q (q (q (ReplayFast.packedGroup 6 0x136204ac4950ce22b4a049c2210abd01f614e937880f70a9c33883c280c7325415386710eae0e1413e801903a60754169969106960ce4204869b2ec611fc3df81cb0d51018624a867105521a9c027c7870a7100b63cd85e50a6e11dc3444011839e347c011838b00220c6cb8093ea804f2db4011876902ad007624a80210ce203ec15486190d4e1ecc2fe82192bf6100c2fc82d3020a00ec5734017895e1532002c01d27b2005ca158037000a009c03786c1005a013c03183f702d60254049806080c700b400e80172856001401386c12e22018c37493051b41018e027802d002e50ac01b800500c6024c09e4063804e1bdc00e801704620252027c02d002e50ac00280270d82013c030d5051e39013e013801700c20fdc0028e7f005a1b040274061805a01840028027003a1ba46d0801728565c44360930480c3005ca158005027a007401680172856001423280270dee39fc01b86c1012612443db85bb2d3a013c01180611a86037c12181ee809f04dca1595052a664212016c017000a009c0378f19009e00b41fb816b0962490c04a8f9d02be43544478ff4805b001400b942b21ae00742548027219200b43748da10fa613842c887b109fa435406a80cd0ad200342889734809f005c0028e7f009e0fdc25890811f3a5ce4a99404f800a39fc00e80c9005b001486480172856435ca0990d8803b30bc00bc017000a009c360802d00424bf402780630dd212548db90551b42211c97d807d1cfe007403d803d08c65724af1844d0c8619640dc81b72b6221fc43884af23b101ee03d84b680c700b43a4806280f7126ca7e4063800a39fc027802d25fa005c01386c100f6018c84490830f36080a03dd45921c6084cb92404f805a00849eb80212b3a001486d80271cfe0a9486b80a90de900b6002801700f600b401386e9108e1b04260402d800a009c00b807b005a013c0da8d8902e501ee00280270d8202f40d6807b017a00b400b8005004e1b041a686f527c206ba03dc0bd000a009c360807b28b23e5203dc07b017b00b40028f19009e03c48408d89004e01bc05e40f1800a3c6486d82930479013e0028210805b00b40028017009e3cc41e0404f800a009c360804f01e206b6a508ec881e3009c360844729423e6a027c00503a1005e0138017009e001478c802127ae00140278f1921b21d2473f92fd21aa009c36090db0bba2aaa027c04f293e009c0028f992eb6013e002804f004e4da40e190d4809f013c01386f7000a1b040d681f901e252847bf8f991a621d320fcce7f004e1b04a5095351efd06b60278005293e3e64250836c809f001401386f7009e06b40789081261e436a0d6c0270dee013c2dd8005210239fc3da86f309221edcb4e8c411fe9013e1cf8005809e06b40298f31000a06b40298491009e0fdc01b8023004e1bdc6a185bb04621edc121969d019a037c0f7c037064a073c34c867105461c2463d41ad835a013c00281f903de07c401382451e621bd2122d2fd00561ba4b2a8f388387008c0e141f9809e07bc0f881ad000a4bf418341ef800a07bc02741ad848a013c0fc83f70359091600281f9009e014c24880270d3219c41518f311a3e501437b86950b7608c405693e704730a243a34235807a56c4bc58629263908c624887b70b7601bc15c95752b1e0eeca9293cb0a3614646d788330e96564a0fcc1f90056013c0118005004e070c79886f52eb608c414f81af246e3ed2118c0270046070c798807505120a3474c41c3839e070a0fcc027009e00140f78f3100de01d4144828d015a37ac05e41ef839e008c01381c380de1bdc37984910ce20a8c8e2940515e615ec16985f50bda0d3c19d92e907764daa0d7c5bb08c6053c1228e0108661eec34e95b1098e54941f4863f0c1e1cfc8e58832812b009c37b87bb086638040a785bb28560724aff8d09077e20ca027c00525fa009c03786c1009e00dca158699012a07e4b46841d02d612c492182cf0dee1bcc2478dc122d216ec3db80f10a3610e43f1883303860ddc189806708c24d440f782352a0a3c340d7822283df3c247a080ad0bc208bc0f741f9809e07e404a8005004e1b0402986e904624bf4a158176846350ac93992fd1e7e3ccc7a2859709c21f4c97e942b1e7e00dc27e80d52bc615a400685112de23b8a0fcc005004e1bdc37980f1004e1b0400292fd009e50ac04a81f9046208d40d7893d1e0d08d6a828f4e84633cb479286b91e0907e679f8f3328263d020e1c3312c2a0ca41b38701169502560278699000a009c03780952d1a10740b584b1059e1bdc6e091690b7610e46af4095812a013c0d6d42b1ab2009a04ac1c3009e0014013806f012a05ac25886f71f3a03c413540958386013c34c8005004e01bc04a8acf029e196c32b82a70c9a193c553806722d252ac08f8ade812b070c00280270dee03c400281c3004e1bdc3db85bb0922013c34c8037285602b414484650e8e1134242851b27ce025492a83b90fc60e8c16781ad035620cc446806706ee07e20e1cc2f009d05deb1595051ea5013e016804e8247050c1c594c527f9013e00280270246013c0e181768457019c84a969683874bf43748f451d9e0b0c3608307036a09b20bbd2fd1e12009c36096fd1e85013e0138123000a013c0bb8acf036b118c3e1814f0cb617bc31c978b2b6246fc35d41778246) (ReplayFast.packedGroup 6 0x6563e08e2a830703d4042930b01ea021404382d91c3e060c5384125acaa03d4042930b0249060e2489563244e11d4b1d84b30306102c26d91f9158d04960428087032a3954715812505d239ec43e87c085d354cc71542cfa21e048470b4195810e021407a969b0ae6065207ac085010e0b3c11080f51d320ba46d5872900da53d2174c08701ea021411082ed05d23922176c08701ea3a4c1678d351d3103d611082cf010a021c07a82ed0ee20bbc75b81031ce90bbeb2a83d485db0bb47598e4f26c638ec0b381210bb50bb6176813b1ffe39e472842ed9d7a59b472a40f5810a088407a82e9827e05c4928800d27150b5e3c882d681eb021c167808504420ba475b8e4f013e0484363849f05da3ad48cc82911cea46aca2684b706fa45942c580f502be2742176c29b0d8e0bb43c387911d7210ec2dc870f0dde134c41c865d18290bb614d82ed052239d401282510e1e4c04b078eb885db19a4b928689089239d2174ce9510b2395216ccb411c3d0b5e148977a859f02145b18221810e0882143d3b7053a306c61b83a7017a00543759431071a45fc6ef948084e7049c7164221ac7a546c7124195805629c4710418b9c4a216470f4151815638a2075c0ab05b21eb2042c087010a062c723926f010a03ac043818b1c8e051c28e84931cfe054472d819500a6517403f9263005600347368e81025a0c7ca44810d04e626bc5698286832b021c04280eb0316160c723418b810e0544a358e5a82a3021c04280eb2a62124c0a692631cda05441a18e8a82a30aa404240eb810e546c7424085810e021472d921b1c390346a358e46810b021c70e80d100a63a2c0758e85010a5d3c6d04085810e38d425080750976021436082d681d7021c02996791c69034606880871c3a127c0a885bb19f60d6a068c0eb010f021c06880db26a61aaa068c0870442127c0ca8087059e0344110849f03161edc248814d0b765a7425d86c1068106566d08cfb0239062e25c85952a8a4102068c0870442127c16780d1032a0bb40c582e885db3c74b248ef0832b127c0ca82e99b4233ec0934195893e12442dd87b72d3a062c78e8ec92a763b7a068c0870442034401595232199062e67d83ae81a3021c11082cf032a03440438221093e0b3c06d80e5132a11bc37483af09d9034692180430962368409386f707ea0344330818a832b021c11082cf02a212c4b4684910b761edcb4e849f030e0ba425d86c105da0ebc3338f1d032a3b7a176c4910906146426b87030e764f72174ce011cfe2a64276422185d2021c16782ed093e551411042ed8a2e05347f6815085d30b3c01580872d363c5c36e8150859f021ca8d849f059e021ca8d87272a36021c01590cb2ac64cb47ca42e3896215e492142cfaa8a40fa0a8d62b1b41024ea8d8f1a810f021c9b1808701260b3c2b9815100564cfc93982cb102212e20a8d33f03c60b8c229846902a20b2414e8aa71836280430d94612e1a28d2171c573267e078c229846908a60b8c0bbc1f902ed0b8e37687b70b7610ec1e58839106a4f2c383802b142e3c92167c087059e4cfcb2a802b2a46448a167d663010e024cadc96551dfe4c0caae8a73023d021e049808705c64cb416796632916548c7bb42e381264cb4167802b0a2e5a6c1af962b1f6d0b3e0498087265a4c2cb318310810f29c404341518dda0542043c087265a1dda108ced30dd6049c76c82430f6e053c67a859504223b2a165c49104d5021e538808684435a6c0f14087acaa024c9968221010d061606d80b88127024c9b18184856f11bc2698c10830b546c0c241f3827e4ed20cdc4af043106160cd8093030a3f0c0f996491ee907ceb2a82cb1f8d06160c280928337024c0f99655093e066caa28f748433125426d861907da15f20cdc49f09760864014806d095e4d4c9ad951f09721ac40cd847920de140c2be41f3acaa07cc15b82cba36e02a215bc49f263e451a0f9c1f3049315bc24586eb027e1be20f9cfc7030b0a6c8b94129acce3bea061c1291e5d024e15b9655030e0b2c9b482cf05c61e84049849f05c6030c0f984b8818700ac06186eb059242dc14e8aa703020614a118249104636cc98142e380564cfc229949f22390b3e015933f223d0b2e15b951b00564cfc79a42b794e2546c9968ed0854b139417d429fa6b20fa2026c04d10f905ce0b98e14851b1654759428796260ca2138c31d24d5042625890b718360424247425f88de097a136c6eb060509ae3db86ed0279097e6518d2b2aaa0cf419d9400849b053c21785b728ed092e2dd843b0dde010cab18ca32ba21d7c9e64245a60259f493e42438dd616ec558843b080d084e2178212847b00ac79c42318dde16d4214830c84435a6c76b421d82e25c7210ccda903c5032e91f95e1058e032a109c29905f9084621d85bb106a20e49e5961510e107e636086cd023a3d5a0f7c6cd1e91063e9e594e10f720f92065c0cb031d07462ca8f508397165491540eb9c3a03ac98141c3992e13ac292810c836b11b410e41af82da02f20d6c52d016239520b9ce2b0162386207fc13b025e3972057c0af01fd05ae1c286710b1e29f413e8485062600549d9414185661ee4376882707d1043e9e5810e827b19c4be44105a92e44347ab40f182825b0a066c2c905322e82064c6eb05e102f61648c37002a0242054c48b092a)) (q (ReplayFast.packedGroup 6 0x95c0e780c724d509dea828f7684e71924042423585624a720c5c42f04ba062a115c46300d2037c12e8143045608d431e86110d2d097e317852c8497092c299424d852204ec016424b822a59ba120c2ad0dfd06e68d5847b055a4dcc12780212b4a1dc437f824124e2017c0dc924a8483093c00a92b3040e17cc326879e83570ab4127802116b2019c849858880b712bc01e805b00ba085202dc4af007a21ec16a805b2782071c2c0842709ce4bb202fc47f26360b5402d805f01be06e40db81ab05fe27442c08db9047d088e04291ab08f60ab49b9824f00420b5402d95a50dfe119401e887b24e24c6c0dc81b703560734baa82ff081627420f5c29b0e1d021e01e81ea802f0a8401095e9095e00f46c984930a2e073c00b832d010e49a423094b50c2e09dc1a392c48443364c10ec021054257a4196420f892646aa0f5c1db24e107360e69623241e4d7a0f0c2970cd603040ed977f2b2d076e12780230cd60a5c907927c835b05ec8b492ed2f1d069e1489198833716dca3e418ba59e5e3c34b41738f7621120b1c5a103d505463db85bb0a950496967975481d710bc14c80f081c71b543669042818f031c6f94087804a0a840e78087003d02be32d80ae819308942414095854619c4248865b0d521ef4b56408b8b421ad2043d5e91b710216aa69655012a021404380eb011649bc72a408b81d6021c064946b1cd10216aa6802b010e038c24f80eb010a02540458ea51c42078c98795131ce23a8c0ed88c71d4d038eaa680e281d7127c075812519f62cfa092d54d012903aeaa680c92cc6021c07540af8ce203a41518485290247040a196f12b4200340574109892a1c4207fc67125c903d624884af0a2e120c33684db029a16dc7f6840d24920a92074cd1f238a123c20193e6815f0a8c68f91c527d6083c553840326b1021eaa6808681170324042808701d202bc07a808b03363862045c0f50116049207ac0f52a46389a07ac1632c92127c463944f09723afc36083aa81d7546c73140e98192021404380e92d3603fc041817300e6598c73440e9810e032407480eb1cc604ac71240eb82724bc470c40e9893e22e4aa28e628193025404280870192038cad2800b1b8e122c217818b01d204248a280eb2b165eec71f40eb9d425bdc75240e98562052cad2800d01e6371c245842f21ea03ac0a8849b085e19a4363962b096e03d42c581c92dca03a41ba836b0e1e5a54133957083171abca3c80eb228a0424ac541519d3e4f4c72540e381920254042808702a2062c07181a68317021c04280c9012a054412691450316069e0158e21007e3a920c5c14f085e0acc3e196950316162c25b86c10b0e41da0c5c14f085e5d420c1c2b3031e1ee43768601220905460158e9f26d23882084c5a1051903d675c93d31cad032604a8085010e03246e3848b085e49bcb2a80eb9caa4f4c75b40c9830e021c0428095015e032407f80e3829e55d415980e302a10326ab1825f0192092cab1821d2dee58ac76240af810a4cfc043949f01d502560428095015e367407a4103825a02e2045c073011503d601580f5010e040c747802b1c425aac0f1410381ea021c08196a71c3d040e043808501ea0254057851d020604240c1818b033738ac71386c7097d062e043808501ea0254057851d0212060c3e080832d5605ca0c1c51d06be5aac4638e2c821338640398e69093e0d7c2204103815e025407a8085010e040c547969b2a921f0470a41039c322a3cb4d87c0815f021c04280f5015e00ac08481030306078a084d363021251ac0b1d5231cc9040e043808501ea025405793630206042629695491c5d040e9b184af020651ac71897591cd1040e28b857c815f00ac07a80870212021c04280f5012a040c05780ff8f82595471540afad3602bc07f8e5c815f0a740c48a991c2e3864713811b02c6167405789d3138a069c2a383ad13b5060ea358e4a8207021c04280f5012a00ac081810983c6392caab8e208207020c084817303063974296939f1cd103fe72495571c3d02560438103044203fc04a95231d65025624f80952ca63ada04ac02b012a3a7a07fc087010a03d4081822125e24d8c71884a10896078c24a867101fe2b4c41d8e6500c21b04ac8412580e639a2081c08701ea040c09240af8312269c0578e651ca2058471e4183aaae06b2092c1251cc65924759412590765982081c08701ea0214081812526c607840c196eb1cc5060e24f8d35200214b2092c085020603d4043818726c604940c594970305062e73188c71d71060e7358e4119f2395a092c02b092a0a6c37689690e4604f41de87350f0e003c0ea8a790bfa04540928ca103363a7a092c5a10a71040e07a80871b664c0c0c58e1681eb03d4042930b010e021407a81250206060a10ece27007e3af20c1cb7d03061f0471396f71c55060e5be851d02863fb40a8d49f0156060c0a8412581ea02149858103010a021c09282d91c92088c70f828710e638da0cac6eb19ea1edc0224125acaa04920c1c6eb04e50496043808501ea040c0928e2b0922060c1358e2c83070e547134125859e4c0a081c0f5010a021c0c38183024a3f6c0068d9d0286145cad0821d2b7205c41c480a70f82065412081031c3509062db971b052e090493e93010e7a2f4c8f29620814f3f6c05385b70286124418b8b472d39) (q (ReplayFast.packedGroup 6 0x15a015c02b010629c2082c17903c5031e063802bacf200aa060c08b236e021479882af049e14a409e81630209015e25080e3097500ae042802b000a078c00e84a1011646dc0f88175097500ae06080850056022c00e82af29ba3cc42108057020e3c0477e868f2d36170a083c085007a0074938817701be12bc43d81068057022c00e82af010a5374127802b0106078c79a813d06b2108479d88a908ca56b20bbc08b003a46dc04280c103e205da083c08524e2022c157824f004619dc0ce83252aea4dac0e6801922d2109c0bd82ff047e5cf2060c085003a022c157824f0dda041c0608308827b1bb4846401daa92020c00e813d2942060c0e580710d821b541c383150115072e041801d209e52820c1c6cd0daa02ac814413d818e0072094c0ab0009031e041808514e2001200ec01d294204f4042808b29ba1b5424a80210ce20aa407d841f022a22e481f401da9421b0400e813d0daa3bc4045811d1e020b2c0948ef8803b0214a50813d03c6007401e86c10942022c33b819d095e21ec10c81e3095e021401e846308ba1844307869d09ca139c43d808b0cee067436a86d11de23c04063839a803b528409e86c10106022c042817529ba007426786d120f505d63668efc827b04f404181750d9a1b040c181ad810a022c00294dd03960a7408e97c704ba42347a98f4d03da36f20c1c08501160014a6e81cb053a1b0433b819d03f207bc7a78cd10876423428283051e5e14c416381150f0e4bb40c196932b4221b20bac08b0d820474042800529ba19dc0ce849104d607e466c81ad27aa12d416382c508c61a5a09ec13d01871b3436886c1010a022c00294dd0cee067414e81f303f65f1c12e93d5274a091c8468309058e0b140b18f4d19b236f41a99755018605d40068eed09a6494418f820383762f5a0fdc08b010a001414e94dd0cee067466893a31ead07ce789802f04ba423209ec08b0922021400294dd0d820a74053826b1afa04f439b87bd03aa17f405a86d119b10746a828efa835b022c248808529ba19dc0ce826d04d633620cfc4950ce203ec56981568337579477c4179ad36022a05ac08b0922021400286eb04ba5f1c33b819d053a029c9ea83bd274a0b1c162800f2ea9022e045965503360214617802b1f6a02d40f882df24ba05e205ac0852caa022c0cd80b5233e18b205ad655010a30bc04582d5000a00ac05a819f1dae3ed40329655010a30bc0cf808b05aa00147bd96e70ca9067eaa48085016a595404582d5000a3bfc042808b05aa00140f18065010a022c16a800509420fc425d40b582f259540428c2f03363b5c05a827325e23f1a05ad655016a3a620cdd54902f3021404582d5000a595461788291ef5022eb31808a816b04b4b2a808501b202e418f95490c59022e0428c2f051a1f041469655010a05e4011808b016a0ed431780f326e614b483781151b4502d6b2a8eff2caa021412782ab266e1b046178ed7094210bc66a819d2bca54147a58f51029e16dc0cf81c524823bac0bd80d5013e45a405a831d26bd022e042828d02f2093c0eb8c2f2caa3a640cd9373055a46ac08a849301163dec0f1906f094200f493880d50b4202140248203017212f426987930f320ecc59581fb0a01022eb2a8e990ee202148d5849326e60454b2a8049035a022c0e888591086141438d41d1810a30bcb2a8fc7203e4d0c8a141ad810a06e4111419bacaa3bfc74c8179051a066cb2a828d02f23bfc0d681d11e723d2c2d08085185e3b5c12781d7040604ec42c94ed09a61e4c7758f511eb205c4908843b0b722c645fa8b6707de1b343068236835b59547a585a1010a30bc5938ed68337595474c819b035a07460429655004613540e841adacaa08f20cdd655010a30bc76b84a12a0a3d4425b85ad1eb210ec0cd8eeb013e048405980d509ea49c4a9e803d1e7105e61468085185e59540f9817900420ed40e497b11ef505e60d68085185e595477f81790e6507ce14681f3054202146179655050e0a94b3c8f7a854b16841584287810a59541528c8f20dd07ce146828703e50a860428c2f2caa3bfc76b84a129820a840f941798d82021414c8179211a09741e542b18d820a84152808525fa595474c84d30562442c0619655063e080c3e287870f26408c81385b9087611ac5eb42b1acaa080c09d885910861e4c7f78505217204fca0b90b2854b021497e96551d3242b497e831f059a442c80f42a1acaa3a6478882a1054a3d2a061c50b01850a96b2a831f040604ec42c87c50f2602e47758f511eb203540b885b926e10a86b2a8f111d3259540428c2f1dae33540ce831f059a3bac0e08f51268e3ce411581d18d9a3d520e0c1430b6e3f6c0b8809b2ae607020d6c085185e59540d68f7b1dfe128401083b52bca41ba0d6c085185e59540e48ed7094206b20e4c0212b4906b6b2a95e51e9612dc0a7965519aa10bc0ce80850b1607440e296e5035a0722146d655010a00148224287acaa3a642d095e508e2210a0f9c085185e59540f98ed71f8e4bf47bd41f38942595474c828720de3d2c85684b72caa162c04585ad229610ec0f98725203d0a1e25084b7010a595414396551d3202141468c8f1dfd0a362d69655010a4bf40e88f5908760c7c0cd82cd1dd50a1e81b92fd1e2108c609a861c818f10a437785b505ba08c2032c02100ca) (ReplayFast.packedGroup 6 0x41920f6c01d2229078e00e8e9c83ab007484b41d3803a3cca0e8c01d2225073600e90c8839700746e241c3803a446a0e0c01d1d5106b600e8eb0834f007473041a5803a3a0a0cec01d2141066e00e9080831700748534183803a39ca0bdc01d205d05e600e909e82ef00747844175803a35920b9c01d1e3105be00e8f4082cf00746634163803a3dca093c01d1f75044600e8fbc820b00747c140fd803a3ee207bc01d1f5903d600e8e3881c7007476740c7803a3efa059c01d1f81023600e8f9280fb13846114069803a3b3c00b805507e5016618f818480ab007497e8005198e3b3c66184ad00aa118c975822b00d23c2477180d5013e01647a186691a1e3cfc84580b3095e16dc05681152b6210bc0e2861102f61a5a02ac01d25fa3ccc002825d00aa3c249a38f3f0b6e01f4217814f246a48c40e2407d83c2001202ac01d25fa00146618cc7268e015479f807d031602b202cc01d25fa001466197c70dd602b418f807d059a049c7718f450286090a02ac01d25fa001412e8cc3198e4d1c79f85b700fa02b4217814f24820714b72805900aa05ecbc7972a80fb007418f82cd03823b8a00dd269048900669968e1c802f007400b80191d524cb47dc4019803a005c830800505aa044200bc01d00323bdc00e8f7300fa40f400b93751cc1005e00e90651ee640f49a287af05860084046902f1b2602b400d82bb2bd214b4577801720c5006e00e906700364662046c01d0d9e0b0c11795ed02dd01f600e906503fa0074a6e810520cd006600e801925fa01f404690d901c63ef2046c14d0926498c00e807d25fa0a5404692951c71023603e808d265a007497e829504ca124c0a680c71d06326473986cf01ea03ec154867108de003ca028b2916c209f414186f70d2a0d549e580ad0b7610cc2ff408d803a4bf414a826508de0232063d263003a031c71c8fad1f7a36b47c140c7803a0a5406340e3a6ea3ab2063c01d018e46249ba90c8818f007474193451d39023600e86f316c21b0c36790da80fb0b5407e4019803a3b3c05a801900b7007478c800526ea388a00cc01d1d9e0fcc00e805b1d9e0064157969b0046093c79f813d1e8a207410b807d0fa6281c8e68a6a803300741f9801d1e823d0c3618669095a01b4661803d049e49c406a91990bba11e400c828111361e0416086830d7e023419183f90aca14043aa87d480b7007476783f3003a3b3c06384ad007a5a6c79f807d00b603dc771808d0a3a56840af8fed25ee070cb8e8f45103a00349e587d32636292c6ca8884818f00741f9801d1e123d047a185df0d8603b48cc83971486031c07182810de202b40b98258824b12bc28b84828223007486a8f3d225e3ee48308111236e537484f95771d51044600e912f226217748cc975d02223aa415b80db01da1dc40799011211602b2088c01d050207249bf80ad027e0ecc1669010820f1b1416b4105803a124c8d5902f1b8e069c05640fdaa620aa4a9882812616007486c919921b503de2888167003a027c07b80fd02420df457280ac80fb007401e84911e820b04135969b27c601f48e28f45103a3cfc00781d527963c243e9931b0bc24824636940318a9016e00e811502864d0c7714019803a3d0c7a085dd0d8619a4256806d1982331423c975d0ede00642db85bb1e7e3d1440e850d0f1a18cc3028868803300747a18669095a01b47a084790a06466414080e30d86331c00c8f3f1a1e3b8cad0863d25da1e0416092f51bee158c2ad8f45220213f200cc01d01c63d0c7a085dd2eba1e1c2a784370cd212b403684790a061544240847b0ede1b0c6608cc500324bd435e87d10c0a556cb9e91bf02e21c7c2898ee2803300747a18f4123320a0401e8cc7058219ac13c80c70032003c0e980ad2bc24c6c02d812481c7007401e81150286053c77180ad013e031c95b9270818f00747a18f41034e3c22061c5e12de5030600e8e611b5a40ba05ac01d057d024e00e8005207902162f8867a803b598c0498085016a0074062800500e2127caa58386803b598c00e8093010a02d4062808b800a2cd200ec0b5010a031c062800503c612c41b4801d139e024c0458f31091e1754814851d1cfe2ee429640b58182022c04280c71e62024c00e80b5018650bc10540c38182127c00e878514e2024a060c08b010a031c7988093003a02d4aab80c1233e4c0c7ae81310cae3e02060c093016a555c0458085018e3cc400e8a711efe3d7c32b82f8816b02140498a71000a2cd40b1409381c6030405a849f2a96021406280928183021404593d90182127c06186d52b8d030e04280b5018216bc0638c27010a02d406281a48183021405a80c5000a031c04581e303ea3bc436a857303a102d6b3180b5093e030c06080b5018e0074045808529ba1bac0d68ec6818302d424f80c10187058c36a8110818302d424f801d01160214a6e8ec71da203040618106816b598c00e8085016a00140b186d5020a09da05ac0c7003a022c33b819d010a537476380b50421058e00e8085000a3db205ac08b018e007404294dd195a02d47634111810a001404593d90335031eb3180c681c7022c9ec8084818f0214063800501c6513a083c01d04a5021e0438464818f021404594dd003a527c9ce40578eaa1f4c535401daa920072015c3c50222081a00ec0c703c60074042802b03e2)))) (q (q (ReplayFast.packedGroup 6 0x5a6c439827882eb4bfc3d740e185661f0c217814f2aea5a540ba81bf01c234248e897ca82eb06448e8865a824714a43e080128223029c2948013015a0a3c11d40a78a52004c0bd8111014e05d410940a78286147401780ad026e01dc3e082810cde3fb43388123014e062c3ed819d0d961d542cb87d3101e2b441d4880c822300bc11587c110e64bfc0ce969b03a9028e0a38193015a07a4051812d063e10440888ac88147051c05681e907250226004801d014607640a3819301ca03644c3812d011202b20f4c49306621ce439f96cc83b34cb40d8d46b03f90446b6896008147008408895ed015a028c0a380fb0313040c16e40a3825a18740514111804257b40568c8f0222057e16186c92ddd023e130808e817751ac11e408f811e02ec132829508de279205dc02127ae02ea088c19b020703646a440bb811e040c01780bb03f25bf417441038de603b4010810302221b3c2f08a5e82230b0432981408207066c16e81b105020a2c50d80ac81e357b4056408f81e25374047819301ca044407a810508de1784932864502bd023ea6e808f02c200a48cb810282c311bc0c980e503ea03642f08a870c8a2a32047d4dd011d03c60788c8f020a03b461a815f8326044407a846f046603745ae91bb1519050636189de81e3323c25680f0820f4cb40c140f181da0a6c08381472bd249bc00680ad0f9e057c0a0816101e24cb416f4161a6b607d20a0d2390305041e0c980e501da11bc0518103020e177c06c8a8c820f51ac11b40f1852203c2081cda903e903c62378200814751ac115408f9b52060a032c1611b4d007600e82ba80370a5c00d40558ce2123c62b93dc803b0024071805502e6005c03280e302e600740f8934503a501960bb80d902e651aca2282fb061a018c051405580aa0c0c99680e280ab0024032801d0046097407180552f2a074a02ac0d928d60bec14b81cf00aa081c056831d02050196004801d00ca038a018c2910bca19a4256806d00624d1ca6f87970f1611e4a9e921109be182c9958879011e058428a406582ee019437580d9167e028e6a480ac80cb05dc256830d0bca51ac17d8065015a48fcbcb84fe80cb0a441a84055a47e48c427f401d81c605bc00e806500aa05cc367934503a60c5c0b3946b05f6028c05ad1ff1a3e0e2400840a382de0c3437985dd14be10dc522406583260c0c237933080ab007405a8055062e059ca35806505f501a63e184910862360c0c7814080cb0abcac24055849e05bc18686690d86177406c86850502014699791fe803b05bc0718177003a05cc36786b9288a074c186969b28160a3200ec17702de17840b38051061a19a4361868505020a4405686830f0e0074a3582fa80a3038c02880ad016a1244071819304d6195c32d969b05f20cbc17d91a10b8606242d88161163901460b7805103a61244135969b05f20cbc14686cb0b6210543e9880e80a34bfc0b7401d870a052491f84ff2bc20f9c1f283ff058a028c6fa4017a6ea0c0a004c0170026015407e823f003a07a42bb81c100a20024032405181b601a2004c5770382036c014806d02f21794028822903d60a9408397492f1a02b414081d90f0e10bc0788009013e084200ec23f01fa00740f4c2bf000a02869ba81c0803b0074032c249056d00760e88031095a01b400e81c101b651ccb2784552312182c032806981e61dc4056908b04210196114830702f217940f582a52e925e340ec87890f1a0284004401d83a207240569347054206e4885801d059a084202ac2bb0027005c00982fd00d207a40328054824b08b40bd406583d2058c12982c30042019413c834d059e2bbca2a852c80cb07a424984af024a199c12c806502f5096612994070aba0b3a0f4c577034e124c6e391ab015a05ec06d831f04b20b3c14881e884b3124c8d5825880d301a417e41e98bca07a2034c1630f5e01a4129934502c5096615a849307a201fc0a383d680d300c464792f3034d0156129816326ea069a009c01700aa01a41a58012829b2db4ab28104802754c41548493029a498c08295310502031c33494df0bca1e1c34296c5241a1b0405980130b76367412c434ba65a0d2a12cc14d08762d0c12c434b86960aa4a98434b86960b7a1a6c4ad07c10d2e33484ad00da0534249953124c60d2c14081830bca1e1c23c96c50a064ca40d6434b829a124ca9892630502537c0c1401d803a0f1a1a1c01d11390a5600e8294868300741c04333803a33a2197c01d10390cb600e903886570074ba94329803a5aa2192c01d19310c8e00e8c9a8637007468b40ad803a02b218bc01d19850c5600e8cc086230074662430d803a3d0a183c01d1bb50c1600e8dd68607007471142fd803a3bda17dc01d1dc50be600e8f4485e300746f842ef803a34f2176c01d19e50ba600e913a85bf007475742dd803a429216cc01d22310b5e00e9136859f007483342c1803a436a15fc01d21a90aee00e8f3c856f007489842b1803a44ba152c01d22650a8600e912c851b007479f4287803a44e213cc01d20c509de00e8eaa84e7007486b4253803a40f2122c01d2029090e00e9068847f0074830423d803a3d8a11bc01d202d08ae00e8fe68447007468a4219803a404a108c01d2021082e00e901883fb007472641fb803a3fd20fcc01d21b107d600e8eac83e7007489a41ef803a) (q (ReplayFast.packedGroup 6 0xbc49c080b5041500ee24880051a0e0abc127813d008a008c25a8d4301561194625803b2566019c1e685f50d1a068424181cb25d100e600780050326020c004807100260abc1278069001a07cc97f81ed007a49c406a8050803719c4151934c802f47d4243801a801f005c02d800f00720b7c9ba82c08073020c0c980710012003402f8038801f005c00780250106064c0388009001a1dc49b995a50666045405694d126f60b5a007c05b0106064c00b80710012003400780390a0a05d416f82c1017e0b7201cc27326ea09da007c05b0106064c00b807100120034036803905ae0b7c282858d0a660454a1b8667053601e400787c52a7609f40568385046d00e6041819300e200240068039015a05d4937833280b7020c0c9801700e200240068005039202b402d93730ee2045419994d105ae0dec11b405b800a005c0e480ad0106064c0388009001a00e416b85050b1a092a01cc6690f3600e40ce858d2f3900e62f282910d11005e01c82d5000a016c00b4039807204a40c98083001a1f0408640398326020c0068039021b0a34004830d00bf14141f140398f82001200cc67105520c3c63d400d801a020c0c9801900e2002401c805f26ea0434056814b057a37e490f800f21ea07f43388ab2821b020c0c9801900e2002402f937505860034294803909a604ec42c81fd02e2148c09f9289021a2b0c137921e80bf0064006803900be122c094405f8106064c00c80710012003401c80ad0142017c0b885230371017e056832d030a46dc18f805e81432d8c0d2400d807200349ba82df0072020c0c9801900e200249ba80a1015a155c07581228143020c0c9801900e215fc004400d8106064c00c8071001200e405082c105be07e4056842f2b4a003487a811083f32164079823701361b62050d32d014106e609f810d013603ce09d90bc8143020c0c9801900e2002401c81a5014202b4ad2800d21ea03ac0fe40a18106064c00c8071001200e412680eb03061dc40fe405f9f5208aa00cc193010600649b480390326020c00c805f00b600e496680ad2aea028202dc2d526ea016a06fcc770159017e0c9808300324da40c980830032037c01cc083032600e40fc80f3004200148d58771048206e41569373049e11ec232803d10f6017a0fcc193010600e401080052b4a02b4a6e80710012442c19681f9005a03ac115402f805e093417441f990b208da0f8c61f04ce1b0c55541eb854e0bca031d59500c500b6148802c83d32a1413641e78046085a0ecc4a32885071e2b0867c832316ec0c8415189220542026c2f5009906ee2ab811c81ff125407f41a18c3e30720c8c6e90e31037e06f8129a65a069206fc0ab0f824cb40e0969b25fe078a01cc191003200e4034c61f025100e60c380130032001401180df039e00141278023015611946a187c125fe4a1c01c81cb00d1037e257803d10f6037a00cc019002e064616a800481d712b4b8f40198026061c0c881bb01d6006400e83030a52059c12882970bd606fc0b885232eea134c1a180db2ace0614997831d02262bdc0d041bf9f520bea075c1bb02e600742378303005212bcadb816f095a03ac96d830c81d712b403686690bba11e4bae850b0f0e1e6c17d80eb015906eea8792f3060506460c38013037607c4257803d10f6008c00280dfa4e24c6c06f8023039e01a40c881da8377061c00e801303760014798830d04ae0a5c335870f0bb2309417c41bb803a008c2948167000a11940e9816f220e181c1a3861b09a6304a0c8c77f16e210bc155824f039e5e3c2e3824f058a0b1cbaa9169086a071cacb85b90de1062e3cd842482eb12b49c8416b864e4d5a070c5a3181d022e15f9237056d016e0d2923705bd004e02d82fd00264da411f405b8026016c045800501c1048e13b977503f904469e982368117022c1a2805a80d319c414e964b28664dba02dc08b0026016c00e8069265a0c0a034c17704ba01a418697c7068602b4269831f053a1bac38793a50612091c17c8acd0b46080a045c0130116001402d80e1a6d2030605082be8117004c04580c10f824da40704107868654cc05640e1856254d405682b325fe07440b5883c81834da40bc408b802600740b781772aee022a053c3431a6602b2045c17702de0b540c3830309a6178497f81d3007a01a4186808b01820d0c05693af051a12bc05340c182ce10bc10f93d305f5029e14e867102760c7c1668549016e0bec23f809b000e05c492881e7022608a41c58389061242343ee81bb13a1022e0b786c10dda0be419785a30c6613ec30184dd08c212bc2de8c430732311a034c4ad00da19a41269377286e02b417d97750519004e034808b0a52004c083932d233e0692045c529002601a4045809280d301a42948345002501a60538069018207d49ba81f8818314a400980a700d20a5494a8183034a0b0c367828505d501a609180a7020e14a4009806903de54d405695750cae07cc439824480d3048c24880a7020e14a40098069034e0394060823301b6262c3d78c712d3609ac3f0827904861f4c4d24069aaee11bca9a80ad029e1f0c21782b32aea01a4a7083e904ee06b48ba8c3a814f14a400980a701c214a4009919f012503860028456814f038405386570245029e0538529002602b4195953281c314a40098111024603840f7852d02ea) (ReplayFast.packedGroup 6 0xac067852d0a1600e40f786cf06aa14cc27c9296807314a4231807b04861714070402b855214a4056819f050609e42df858d174d006e68f91c5039e00ac00d4031a65a007400681a6805f004c00e8007001a094c16780eb0a5a009e937857f0159004e00e80830026001c00681cf004e19c415191c518122bcc644802f05a60d3c19d803101060034003932d003a004c01391c5005e00e429482a309a6386419389f2807347140e782a30ce23024169833b069e32245798e5b0063008c9c44027801a007400382fd04a648dc167401d803a00ec013801d009e01c401d80310106023c1c88088804f51ac108401d809e01c400e803100720b0c01d932d000e003404180630552134c05681c101b2009c0bc8283170200bc53f404f8076020c028401d8076020c00e80310112051c5b640398076020c90d801d265a001c15f81a500720884044403d80b602b201dc083001a001c01d82c3007900ee2d28007007639140fd403b8062001c0418063000e39fc09a803b0a5200c4996800d0106069406c80271a66066a01dc03b0a52003400380310106018c12a815d1e4d00ee003942f29ce3b7a018c0070106015c038803b0a52023c0448221265a00c40278057007614a4038808301120194b6b8e5480b710442d295be80af020c01d852900a3486c00e404f800e020c0278071007614a404780891b260874018804f010600ec294815f265a01c40448d93092651acb6a8e48807700c41618007001a020c26980d90075013e0188083009e14a491b801c809f001c041804f01160072027c0310586001c0068083007b036401e404581ca54fa018c007058201140388007010600c4294808f011208840228031000e14a4038808301124cb4b6b80d08063011400382bf0b4a5b840fd803102c90116003921b02e500f629484d30077280c01789968073023c15f402f994a0b4c1a49716804b032c27f4007800e486c003802f004a01c404193f3002500be00380830156001c03880830026009415782d5030e00340d382ef0046093c93e831d25fe1ebc8ff80b50136047c05b4025966e001a00bc0db009629fa003c00701b64d4c003c007002e009401780390b4a14a400684d301ca03640978a950b8a00ec3768060807704bc53a85a505be03ac0fe81451aee02b2018c5a51aed00be00681a7001a53741679373022a0ab4075852d0c5e02b4680879b0bb25d7401d81ee804b005c0038083001200bc1568025038257a40d8402fa6e6045412780d904e202e200bc007002e0abc181824f0106007400682fd0b4a04bc017804f19e900be00682fd0106007409780d9004616940b794e9153602e414684dd063a08249af820725fe4f2400a942903a5005e00b861f061a001c041801d001a0bf40eb812f01b21694a7c80b90f1e1e6c0c687fe802f12b4041801d001a0bf42d2830d0cd25b8417d8529092e001c181824f004601b423c85031aee005c0564029a4de02b2003c029000e187c006802f0a52134c01880450306039406c812f14ea00f40d8824d028a02b2022c5a50c3e0974022803d0bca5b846128d77015a18bc10586ef04690116a6e85a505ba03ac11594f90c5e1e6c0564031801a015c0d3402f8052001c041800901120c141838179005e53742bb82b703a251ac0188045042100a6003817701060074009861f005200f609780d90b4a14cca7c80b90a120c7c3ff8099035100a609780d90a521694a358175014e00a405c82fb0a060be418e8431253e14e404d8787070a0a646a38112800f0034003818302c2069a017c08301120702003c00700a2015c01094dd2cde51b408a847b007a18bc056802f03e2062201ec52909a603b402d803d042a539c11b822b048a17940a080d9152e02e402e81dd16d1016e076846529ce304411b822b0bbe091202bd4dd001a05ec167824d01d6097c0564051800e020c004808902f251ac1088103008b18bc05640078106004c00e817702de4bfc0e9803d03a617842d28315062253a406c812f0a662a6c94f80b9051a11dc284850709ba001c04e8321095e138c23088670c06172c43b4039807200ee20d81e0807300340d58465007a49c420d81da805304bc87e400d801a4da401c400f9f520862006d32d00520014007800d060609dc0d282c300762db409f8aef03f900ee01c800d000a09dc2c681a50a52003c0c182a909a639140fe813f24de02b4141842c805300ec014800f095a4fc40078193010602a4009403b807214a4007800d0326020c01d8013051a0c0c157858d049e3cc409e832f03ce16f42698c4680770b54a6e848b014100e601d80390182020c0c9800900e200e401d800f00264cb433882a31a3e47140e78af308060b4c19d80950be211bc0fa81a50d9e4c0c51b8115023e1bdc28e8fec807700e401d932d038100ee0078083032600240388013007200ec16a8187001a06542378d1f05964f2c51e87d3265a06b201dc039001a4cb413b40398326020c00480710026003c0068069000a0abc127813d03ce00e401d82b1267a16f415284d3275100ee01c80050326020c0048071002601a400782af049e04f40f3800d007600f493880d501564e9c02281bd03660bfc8e680572702082c99792f6808b0014157824f027a01142cb87d30eaa318c8e68bc2808b001401e927101aa0abc127813d1a0e))) (q (ReplayFast.packedGroup 6 0x14b418d851b0a32196cac9804e805f006c01080c5000a0124617802f00f212443e185530d76153c28195570f860084062800505de17541538b3f29621bdc41697a8809f020c115401b800e00840628c2f009e0084062804502e601240438021018a09cc61786710126124404481fb003612c46a281cc8113008406294630125021e9b48078809f15cc013404587a6008201ec03d023e0bf201ec117023e0bea016ca4709ee265a014c173082e0be2010c07b000e00a400281630042038c01680ad02623724046402d800e00a4002802101c6058c0169557047900b60038029000a008407180070292058c04680d90256261c9a080e72c020dac1ba89b31352105c16d80b3135a1eecb764021800e008403f80fd2bda001c014800500fe03f4016803d047a058c0468007020a0364051403d800e01fc07e802101e2001c014800502c600b408d810501b24a3a016c00700fe098407e4029800e00b40719303000e00b4071812b005100b6003802d020a5374063803d015a093464780fc807b001c022402d800e4dcc10780fd005200b40a294e7047900b6003820f01fa537406380ad0f364dcc12780290326013c0ab4029800e058c0448105005a038c97e81c90ee200a2016c007068a022c0448105049e058c17687c1005a021c01e408b868a001c016800701120414155824f02c6022c059813d0f81022e00381630112041412793370fca079c378800702c6053c0448105055610bc3e19575031e0c62044c00702c60224059808b018e01ec047842f05665f1c3e1814f2aea5384b4a96170631023e003808b018e02b400394dd2a6a038a045c07b000e4bf401f80e28113001c0b1807b25fa038c044803f018d0226165807a8107001c9818119047a03148cf81fa80ff14a403dc007005901e603c82bf000e070406280fc80f3001c16a802680db001c07e4069a1ee5c7202dc05b1645019ea0e8ce501fd019638b87030bda1562031cb6d092a0aa43388ab700b73394a0e86a8809f49bca268d1324d6040439e920f23ca242c4d18a2b0332276a01ec023055e0b540c38b59201622bc84991eb26d60bfc3e18cec805b00b40078027001603f401e80f5008b072431780bb02c500f67d4926f047900b60078027001602b407e813b007a031c3cd802d020a216411e87710a7216940b1403da9ba013c07a402981fa08f442c80ac804f003c00580fd09a6016c11e802702c61694022803d018e35dc014403d811a033c01e4045808a058a013c05b047a0234002813f01ea036c0a68027018d016ea358163000a3ea407a400f801603f49b480e28017002c007936300b6074406281c102aa593cadc82a080b70aec02d9569243608fa02dc0c503820aec10880db2701003e0059363001d004e0aa82d8801f002c007801300be016ca17803880bf0bf4058830c80b750bc005800f0272208485b8181275e09e200bc0c501620b7a009c00f018a039402f82fd01b204bc00982b30606134c00b805b14ea0f6c0bb405f80be003c031813301b233ac009406380be003c06281a701b633ac09c8013818a03940ae801280c305540e9405f801e208417e8051a9ce0bea01cc1550f5d00c613c930703d9003e0288031019a56e4062800f037e0c0a007c0c5001e0b7c191804d26ae0a4c0c1400f82724ebc007403180a200e4ab495b9018a00c4181805d851a0166b2781d2806321f40568d63006100e602895b9015a0ccc01c818b0619014602895b9056610bc06282c9074e4edc99f80bd154e2e3407c86eb287e535cb1681b480a306bc1a1815b2b724cfc06283a70dda1bac91085bd08da2b8a01cc0ad018a21f499f80391ad6060a01cd27300d600e416b9393043100e6b278d6b03a9002e005803900a236fc0298051047e070406e82bf038246dcab2817880a308fc90d82ba80970a24abe40398016014c025803900a239649b4817280a3012c129803901ca014406c812f09a629d4a35814503f50146129942f02e5012e02c80510072012c9ec812f28d60beca2b93af0519012e15384d30b4a039406c8a7f152a17143dc805b00f61d6c24a8177060604bc025405b88de2a1a02cd42f00a300e40b582fd057a12549e181a71f52083201cc05300a2094c01c8173015a46dc118819a80af29d44498ad680a300f401c82fd27b202b40d3804fa5e6000c07940398072486c1294039815a0ca46e4400b801600e402782bb19a6014a027c05326061a4408f40398072014a01dd64f051900e600593690072334c00283031f523fac17d403999a605cc002830324b605da005c00b00a500c6038810705b9002e00591b700620d0c002964d060500c68db80ad01be0afc144834300ed002e0568031001605e40bb86af10b208aa005c03b015a001400583030d5e0c7c16681fc801700142338039092a1abc056867105521e9c187810900324f5c03f930d283a1c4c6ef80810016192ca3c84e90b7a488454481b7109500ee01d82e302ed00ee002803b05c60c0a01dc2e3007302b41a18058806302b40188c7702f100c60388106805f50bc59a402b88860d044f7401d800a09da00dc51d0905004e2698a74801b16642d88286800f020c00e80130012001c0068b34800f0074003800d04a5004e0098031004200bc24a8529003a001c0068083055203ec08a801b04a605ec26993450f5e) (q (ReplayFast.packedGroup 6 0x165c014946100d100a652e89a50a861c540de8318804b00cc03680250f6e124400785bb2d3a0026004808f28fe01e2010c029001201e401080ab0c3e11bc5174029805e00a4012800f001201e4019806d05020a2414280ad0112053c700865b143e213a017c00900b500960078009005d003e019806d001e00a402b80ad009a0094047404d81de013202bc08d001201e409880652a16015a032c03300da023400780290042022c01a80d701ca16644cd82cb0b85003e004808d00f2003c02580ac801f003c02b803300da195c026c009011a01e40459275011d003e004800e808b185438b870309ad000e019800300f2009c90d808c800300040268044807f0cec1b782268003013416f807300ca01c401f8e2500ce389c6408c8500024cfc710406580e20b240328071154610740fe81e300ce09dc288803f060601aca394071807e01e402687c080cf009c032404d809a019600b81a6809b01ec03885bb09221edcb4e8065015a019c0c18323007e0c0c01a804d039e0a8c0d283dd047101c60338183064601ec01a8027003a01340578a1f02390196033807b06460c940c187c3029e0ae403280711fda3804974873b1b5d01c603d806703060ae40a787c3006a009c00e94e1023a01c40d29167085e108418c407185aa019c0c1807b143e196a033c03f00ce01ec1818323002e0c940d38027003201c40d2828500fe053c558801d023a1f4c32d82a70c9a53845d2407f807e0c0c03881a5002e069c192832300f6019c0eb80ad01022ac400e841300fe247c318813715ad01fe00b81a7004e006400e87d3007e0c0c09b831f00fd020601f830300e20694142874480ff2b44ac48ac880e3005c0d3803508a6019e00b81a7004e006403380ad03ea01ec01a846f2826078c153865b154e4f246954067aa6a00fc18140638fa6165c5d9403f807e06949b18034808b014c01a403f806a004422240358042020a019c00926d201e2013c07f004e00cc0018078806700cc0318035004e00fc02b82cb005100fe0198027007e00a2019c0270066018c28b8035004e3fb4aba81430089018e013806c80b701d403c4035804e01b40018079006a016c0569575007e015a02dc02700b6539402b405b804e0014041969b1186021a01ac02700f200a401a833f008b02b46e8808e806b009caba8033a46e015a017c05700f200fc91b80288057074ca28816e804f12cc03d95b90aba014a011c2b9010a564c352401f8a7615d41d8401d835a005c0028242801f48dc03c4005801e001200cc01d001e09da008c023003e0e3c004867105524d8c8db8067004e064c00884110df20c3c0848019261a0204221802b14160ecc51540118022066c9c781fa804f0aa4013953100f5009e00f838f00ce00249b182a90ce24f64011849504a614b40d3817b0242009c031831f0506055c02d8265113214bc1a08b84804f049412940238b0601ea00fc07b07a202b2007c0c50041002603f8003801e01c4004400189c2128c2c68505262a11440ec856909f613f42988001000600cc01a83f90eda1c841b29651098a0cd42e486fc802f0044056801f00f6005c0108657185d007e0c9801f00e200f4981401f802e0044056807b0c92005c03d8011005e02b200bc083003e005c049401f802e014c0414017802202b490d830307a201ea008c01100f6040c0c1801f034a083c0088023003e069400b80828047004400f81a50206060c9db8082803f040c008818301060b5402991b700960c0a008c103004201ec61780450132009c20896fb004600842b08037018a0e3c0c982810512073c0748d1f1e6247140b3801f0962100c0b78c4b025a074c1d080110c0e054c56c4099804e1044b7d8021006e03141c781932afa03a468f8f31238a0a8c258840302de475c0e983a10c0e2e5a04ad68d0395009e0108095004600dc013838f039e0a8c00f9053099231e204ad6fb004203140b994e50581011601080c503360114025817681274d8c00b400f801e486c03c400f801e04b408b80ad24de023a007c02128ce020a003c007001d023e003823c811b001c0b1408b800e049a044c0070209021e00380f68107001c07a4079800e038a02bc007018d014600380b28053001c0464027804e02b40148115008a00840628005006e054c02b8079185e014430e817680f3009c01480ad022a372400d4057808a008406280050052045498182fc80a3008c0e7886e804f00a408a9303008a001c01080c5004e00be0108c2f018a001417e85730cae0a34a3182fa805301140108037009200bc18b8167185e015c1538aa700a200a40bb8023039e2dc40e386751a3e007caef82fb06fa0294ac9865b26aa01e2028c021008a30bc062800505fa04bc01e810b057500a60eb8057004201140178c2f0ce20a9c13d8aa702ce031400282fd062e006c0248abd01060d4c0148ad70e1a01440b79415045e2aa2028c2a70ce2059c18b86e90a5e07ac0288078805300840228c2f018a001417e802905ca0b845788aa90dd2098a041cabd004201146178167018a001417e833d01062b5c01482e10f720a7c5544083867a37d41b794191599015e01080c5000a011401782fd003602b4208812d01b2015a017c01b005e02b4144804f865601da017c007004203140138021185e00bc062800509221f0c08585530446) (ReplayFast.packedGroup 6 0x3d8053000200440028003000e486c01f81ee8007000400380410006036c37480250b86266c00682790b2e090a000c001000f006c008800500ea4c0c144811f015a14742c740018006001c019806900020b9c04140018922000c00380170022001400d832700d201ac019800100ca1edcaea80ad00ee00f452a801f2221001e0038011000a000c01280390cb60a9c04291db0036005c193827900121ba400e85c30fc2018a004c0170f5e07bc232916a800f004400280ad002e006c19395d4800b0014004800300ca012401385bb000e002cb2284cb008d002e0b781d3009200642708465285a0114606400780120124002800300ca16ec013816f00361b04035800b005e180c1128007018605da005c06900660134ab78046800b00240018049004e00140e980330106013424740058012001402440098012009402e40098012000c041803305ce01a2004c02b09220022003c4910066120c28c851b00e6000c037800701d10026021800a80072cfc33b8529001e004c0c98017004a017c3f2801501ba01044d1899f004220ac40f800313422694390876d0f3a22444418e330d6e262c4c6836f001100860c980170082037400d8011015a266c2cc804b05190056009801b015a104401440138026006c00880ad002a009c0164015802a004e0108557002202b408e80230b76004a011c01105fa008c0274021801e00840dd80ad0022124401882f9062e0bf40c8969d022a0bec04f80d310a605da018c00f06ad00860dd85570022003c2488021006200d438085f502b233743ae8a90806b124401a803721de056201bc7130a3633fa01acb03092220e441a8767066e0ce40b487e32ed2152a018c30b1bbe0564397876706720dcc9e8402da59a0a32010c051015900560128278801f1edc02f4009843600da001c05f0f6e000c00485bb02b21c4c380851b09ae0542004c00300be1edc00484910ce21a842f885e9283a005404481df001e00cc02a4015815a043c418400f8076022404581df001e01641fd83ff04fe0054033400380be1edc0088491004e000c2da8b4f0062054a009ca9905f1002600880ad0012004c013805a8027023402b801b144e004c36982f8801302b4008801b00c200242dd85b500da010406d899d133e01c41958021130e264c2a28035011600b401984ef133101c600d82fd0d661044014881f134901b600b80490046575201ac20500131edc2488401105e00d40128008806b1edc2488035090a07fc0ac854b0e765da2030c63b0e56017e0568011004a016e08e805185f2021caea404d86260202014c017032601040144049802e0bf2021c04908dd010602480e4806f01240214001806e000200fc541003d00fe950801a80770dcc01f40238046006a00cc027003100e602890c6805f00bc01984608037006c03d8053002200e401d947f00b500ee029851d007600cc247403b8a3a0004029804d25ae017c013807900e2050c03093cb03ca3fb403f87d30002013496b805f004e0184233807c806300ec01a806d04ea0102011c32705f900160028030800f001c01140038c82000a046c0070681022e00381f68113001c0cb4087800e28c2042caa70005020e1fa800281034b24001407f800e368203cd68b0005014e001800700a501ceb46800280e35bc4001406d9392000a035c41d000501a6921800280cf02440014065800e1bda030c00704e5017e003825280b7001c0fd4059800e10f202bc007088501461688002809b001c0e64043800e09a201bc0370005010604b8002807706040014039800e05ca01ac4b3000500ce2588002805f010c001402981ba264a007d2cb0005002e00184b12aaa34ac20e924306260322003c00b000e20f2005c02f0052003c005800280630004013803a8017009c14680c5000200a402c40098fc61df412d4007800600bc0188007001e490c0018031000e00bc01a800f09620024056800b05f20bf420a8181051a167c08e90f700661f4c60086610b8100d6001802f0062001c02f40318012004e1959302800f000cab4802f000e03140158000801f01840014009819a000a003c00300121abc003800316fa002600780090dd6000c01c802f00250026001800f007203140008009006200bc96b80408067000c17b841c801f000c02184b100f600cc1fa955508c218ec01797ab001d00ce001807b0016002401986eb248605f427593bb0e0a1c4c02b8a730f8d00ce00182c90006002464b84b1006601ec16a8187006a4d2427593bb02fe45540288611109a016c026805680b7000c03d84b1006607a2026c7130e0a002c3e3804d2ac10146001803305aa061c2588035269205fc8aa807b005e147402880570ba6003a02bc00b0012170c017922d0922003a028c70500f6002c00485c3005e00cc16a81870cbe1d941b9830100a234a400740518e2e068c026c7130e0a1f1c1e48a14806700cc0014041800600e400581c30376004a005c07b0006002c1659363001d004e00180b10025002e001816d0876002c0a185bb038900d6001833d069205f4020403382aa0252009c013000500be9b1800280534cfc00140258ae6000a010c2e500ed003e001805f00e6486c16740098006060425993668007000c019806d006a022c0078021004a01443e980db0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39588 : (runProg 6 (evenMask 217) (s39588,get4 s39588 0) p39588).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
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
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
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
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [4] 0 0 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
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
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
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
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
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
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 51] [58] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6673 := (m.poolC false [46, 51] [24] 0 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h10 h34 h36 h38 h44 h55 h72 h74 h85 h98 h104 h108 h119
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u34 (R u10 (R u1 Z44 1) 10) 34)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u44 (R u34 (R u10 Z2132 10) 34) 44)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have u162 := (R (R (R (R u34 (R (R Z1734 u2 2) u33 33) 34) u36 36) u38 38) u42 42)
  have u194 := (R u162 Z3632 162)
  have u195 := (R u162 Z3633 162)
  have u197 := (R u162 Z3635 162)
  have u199 := (R u162 Z3637 162)
  have u201 := (R u162 Z3639 162)
  have u202 := (R u201 Z3756 201)
  have u177 := (R Z3773 u202 202)
  have u180 := (R Z3799 u202 202)
  have u182 := (R Z3816 u202 202)
  have u200 := (R u199 Z3823 199)
  have u183 := (R Z3824 u202 202)
  have u198 := (R u197 Z3854 197)
  have u193 := (R u194 Z3866 194)
  have u196 := (R u195 Z3868 195)
  have u192 := (R Z3888 u196 196)
  have u129 := (R Z3317 u193 193)
  have u132 := (R Z3352 u196 196)
  have u134 := (R Z3375 u198 198)
  have u135 := (R Z3382 u193 193)
  have u138 := (R Z3417 u200 200)
  have u141 := (R Z3441 u193 193)
  have u144 := (R Z3470 u196 196)
  have u146 := (R Z3495 u202 202)
  have u152 := (R Z3546 u196 196)
  have u158 := (R Z3601 u198 198)
  have u163 := (R Z3642 u193 193)
  have u165 := (R Z3661 u193 193)
  have u168 := (R Z3690 u196 196)
  have u169 := (R Z3697 u193 193)
  have u172 := (R Z3726 u196 196)
  have u174 := (R Z3745 u198 198)
  have u175 := (R Z3750 u193 193)
  have good : Claims4 f s39588 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3278,(R Z7345 u104 104),(R u1 Z8 1)⟩,⟨Z926,(R (R (R Z4816 u8 8) u36 36) u72 72),Z926,Z926⟩,⟨(R u91 Z1586 91),Z5737,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2593 u98 98),Z6673,(R Z2593 u98 98),(R Z2593 u98 98)⟩⟩,⟨⟨(R Z298 u69 69),Z3859,(R Z7504 u104 104),(R Z298 u69 69)⟩,⟨Z1095,Z4980,Z1095,Z1095⟩,⟨(R u101 Z1892 101),Z5953,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2771,Z6820,Z2771,Z2771⟩⟩,⟨⟨Z647,Z4368,Z7718,Z647⟩,⟨Z1249,Z5183,Z1249,Z1249⟩,⟨(R (R u44 (R (R Z2249 u36 36) u42 42) 44) u172 172),Z6160,(R (R u44 (R (R Z2249 u36 36) u42 42) 44) u172 172),(R (R u44 (R (R Z2249 u36 36) u42 42) 44) u172 172)⟩,⟨(R u121 Z2931 121),Z6945,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z765,Z4724,Z765,Z765⟩,⟨Z1470,(R Z5422 u42 42),Z1470,Z1470⟩,⟨Z2430,Z6457,Z2430,Z2430⟩,⟨(R u121 Z3144 121),Z7084,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3301,Z7387,(R u65 Z62 65)⟩,⟨(R u91 Z977 91),(R (R Z4847 u8 8) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1632,(R Z5765 u36 36),Z1632,Z1632⟩,⟨Z2648,Z6722,Z2648,Z2648⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),(R (R Z3984 u8 8) u72 72),(R Z7541 u104 104),(R u10 (R u1 Z415 1) 10)⟩,⟨(R u85 Z1127 85),Z5067,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u37 Z1962 37),Z6008,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2800,Z6851,Z2800,Z2800⟩⟩,⟨⟨(R u10 Z677 10),Z4496,Z7786,(R u10 Z677 10)⟩,⟨(R u10 Z1327 10),Z5303,(R u10 Z1327 10),(R u10 Z1327 10)⟩,⟨(R u101 Z2316 101),Z6284,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z2947 57),Z6979,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z796,(R (R Z4748 u8 8) u72 72),Z796,Z796⟩,⟨Z1509,(R Z5468 u36 36),Z1509,Z1509⟩,⟨(R u44 Z2446 44),Z6490,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3181,(R Z7120 u104 104),Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3508,Z7429,(R u65 Z126 65)⟩,⟨Z1016,(R (R (R Z4869 u8 8) u42 42) u72 72),Z1016,Z1016⟩,⟨Z1655,(R Z5793 u42 42),Z1655,Z1655⟩,⟨Z2679,Z6747,Z2679,Z2679⟩⟩,⟨⟨(R u27 Z531 27),(R (R Z4048 u8 8) u72 72),Z7638,(R u27 Z531 27)⟩,⟨Z1148,Z5102,Z1148,Z1148⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u168 168),(R Z6069 u104 104),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u168 168),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u168 168)⟩,⟨Z2859,Z6878,Z2859,Z2859⟩⟩,⟨⟨Z700,(R Z4576 u36 36),Z7833,Z700⟩,⟨(R u91 Z1383 91),Z5350,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2366,Z6326,Z2366,Z2366⟩,⟨Z2998,(R Z7012 u104 104),Z2998,Z2998⟩⟩,⟨⟨(R Z825 u72 72),(R (R Z4766 u8 8) u72 72),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1530,(R Z5545 u36 36),Z1530,Z1530⟩,⟨(R Z2485 u104 104),(R Z6569 u104 104),(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3203,(R Z7151 u104 104),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3616,(R Z7462 u104 104),(R Z189 u72 72)⟩,⟨Z1036,(R (R Z4891 u8 8) u72 72),Z1036,Z1036⟩,⟨Z1817,Z5850,Z1817,Z1817⟩,⟨Z2697,(R Z6785 u104 104),Z2697,Z2697⟩⟩,⟨⟨Z608,Z4252,Z7674,Z608⟩,⟨Z1212,(R Z5149 u36 36),Z1212,Z1212⟩,⟨(R u44 Z2175 44),Z6112,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨Z2875,Z6921,Z2875,Z2875⟩⟩,⟨⟨Z726,Z4664,Z726,Z726⟩,⟨(R u27 Z1402 27),(R Z5378 u36 36),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2392,(R Z6370 u104 104),Z2392,Z2392⟩,⟨(R Z3099 u108 108),Z7057,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z898,(R (R Z4785 u8 8) u72 72),Z898,Z898⟩,⟨Z1548,Z5639,Z1548,Z1548⟩,⟨(R u34 Z2557 34),(R Z6610 u104 104),(R u34 Z2557 34),(R u34 Z2557 34)⟩,⟨(R Z3262 u119 119),Z7303,(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u33 33) u129 129),Z3282,Z7350,(R (R (R (R u1 Z18 1) u2 2) u33 33) u129 129)⟩,⟨Z931,(R (R Z4826 u8 8) u72 72),Z931,Z931⟩,⟨(R u91 Z1596 91),Z5750,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u55 Z2601 55),Z6691,(R u55 Z2601 55),(R u55 Z2601 55)⟩⟩,⟨⟨(R (R Z322 u8 8) u135 135),Z3864,Z7509,(R (R Z322 u8 8) u135 135)⟩,⟨Z1109,(R Z5013 u36 36),Z1109,Z1109⟩,⟨(R u101 Z1898 101),Z5966,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R (R Z2778 u38 38) u182 182),Z6825,(R (R Z2778 u38 38) u182 182),(R (R Z2778 u38 38) u182 182)⟩⟩,⟨⟨Z660,Z4412,Z7723,Z660⟩,⟨(R Z1253 u72 72),Z5189,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u37 Z2284 37),Z6237,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2935 121),(R Z6951 u104 104),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z772,(R (R Z4734 u8 8) u72 72),Z772,Z772⟩,⟨(R u85 Z1487 85),Z5436,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2434,(R Z6464 u104 104),Z2434,Z2434⟩,⟨Z3160,Z7091,Z3160,Z3160⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3308,Z7399,(R u1 Z89 1)⟩,⟨Z989,(R (R Z4856 u8 8) u72 72),Z989,Z989⟩,⟨Z1641,(R Z5773 u36 36),Z1641,Z1641⟩,⟨Z2656,Z6727,Z2656,Z2656⟩⟩,⟨⟨(R Z455 u74 74),(R (R Z4000 u8 8) u72 72),Z7552,(R Z455 u74 74)⟩,⟨(R u85 Z1131 85),(R Z5079 u42 42),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u55 (R u37 Z1972 37) 55),Z6028,(R u55 (R u37 Z1972 37) 55),(R u55 (R u37 Z1972 37) 55)⟩,⟨Z2804,(R Z6857 u104 104),Z2804,Z2804⟩⟩,⟨⟨Z681,Z4512,Z7793,Z681⟩,⟨(R Z1354 u74 74),(R Z5317 u36 36),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2329,Z6301,Z2329,Z2329⟩,⟨(R u57 Z2953 57),Z6986,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R Z803 u8 8) u144 144),(R (R Z4752 u8 8) u72 72),(R (R Z803 u8 8) u144 144),(R (R Z803 u8 8) u144 144)⟩,⟨Z1513,(R Z5477 u42 42),Z1513,Z1513⟩,⟨Z2450,(R Z6502 u104 104),Z2450,Z2450⟩,⟨Z3186,Z7125,Z3186,Z3186⟩⟩⟩,⟨⟨⟨Z141,Z3563,Z7435,Z141⟩,⟨Z1022,(R (R (R Z4874 u8 8) u42 42) u72 72),Z1022,Z1022⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5800 u42 42),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2683,Z6768,Z2683,Z2683⟩⟩,⟨⟨(R u91 Z548 91),(R Z4088 u42 42),(R Z7652 u104 104),(R u91 Z548 91)⟩,⟨(R u85 Z1177 85),Z5116,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u121 Z2100 121),Z6078,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u55 Z2863 55),Z6889,(R u55 Z2863 55),(R u55 Z2863 55)⟩⟩,⟨⟨Z707,(R Z4592 u42 42),Z7839,Z707⟩,⟨(R u91 Z1388 91),Z5356,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2374,Z6334,Z2374,Z2374⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7023,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R Z829 u72 72),(R (R Z4771 u8 8) u72 72),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1535,Z5591,Z1535,Z1535⟩,⟨(R u57 Z2499 57),Z6578,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3207,Z7162,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R Z193 u72 72),Z3739,(R Z7467 u104 104),(R Z193 u72 72)⟩,⟨Z1040,(R (R Z4901 u8 8) u72 72),Z1040,Z1040⟩,⟨(R (R Z1867 u98 98) u104 104),Z5857,(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨(R u55 (R u37 Z2703 37) 55),Z6790,(R u55 (R u37 Z2703 37) 55),(R u55 (R u37 Z2703 37) 55)⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z4292,Z7679,(R (R Z615 u74 74) u108 108)⟩,⟨(R Z1223 u152 152),(R Z5154 u36 36),(R Z1223 u152 152),(R Z1223 u152 152)⟩,⟨(R Z2217 u108 108),Z6125,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z2896,Z6928,Z2896,Z2896⟩⟩,⟨⟨Z747,Z4677,Z747,Z747⟩,⟨(R u91 Z1422 91),(R Z5384 u42 42),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2403 u175 175),Z6378,(R Z2403 u175 175),(R Z2403 u175 175)⟩,⟨(R Z3103 u108 108),Z7067,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R (R Z908 u2 2) u146 146),(R (R Z4799 u8 8) u72 72),(R (R Z908 u2 2) u146 146),(R (R Z908 u2 2) u146 146)⟩,⟨Z1552,(R Z5670 u36 36),Z1552,Z1552⟩,⟨Z2568,(R Z6618 u104 104),Z2568,Z2568⟩,⟨Z3266,Z7314,Z3266,Z3266⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3291,(R Z7371 u104 104),(R u65 Z23 65)⟩,⟨Z935,(R (R Z4834 u8 8) u72 72),Z935,Z935⟩,⟨Z1620,(R (R Z5755 u36 36) u42 42),Z1620,Z1620⟩,⟨Z2630,Z6700,Z2630,Z2630⟩⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z3876,Z7517,(R (R Z347 u69 69) u72 72)⟩,⟨Z1113,(R Z5018 u36 36),Z1113,Z1113⟩,⟨(R u101 Z1939 101),Z5982,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2784,(R Z6831 u104 104),Z2784,Z2784⟩⟩,⟨⟨(R Z669 u69 69),(R Z4436 u42 42),Z7729,(R Z669 u69 69)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5199 u42 42),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u37 Z2291 37),Z6257,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2939 121),Z6956,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z776,(R (R Z4739 u8 8) u72 72),Z776,Z776⟩,⟨Z1501,Z5450,Z1501,Z1501⟩,⟨Z2438,Z6472,Z2438,Z2438⟩,⟨Z3173,Z7109,Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3312,Z7405,(R u1 Z101 1)⟩,⟨Z1004,(R (R (R Z4860 u8 8) u36 36) u72 72),Z1004,Z1004⟩,⟨Z1647,(R Z5778 u36 36),Z1647,Z1647⟩,⟨Z2665,Z6733,Z2665,Z2665⟩⟩,⟨⟨(R (R u10 (R Z480 u2 2) 10) u138 138),(R (R (R Z4016 u8 8) u42 42) u72 72),Z7557,(R (R u10 (R Z480 u2 2) 10) u138 138)⟩,⟨Z1135,Z5085,Z1135,Z1135⟩,⟨(R u101 Z1997 101),Z6040,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u55 Z2810 55),(R Z6862 u104 104),(R u55 Z2810 55),(R u55 Z2810 55)⟩⟩,⟨⟨Z685,Z4540,(R Z7805 u104 104),Z685⟩,⟨(R Z1358 u74 74),Z5324,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R (R (R Z2350 u38 38) u42 42) u174 174),Z6306,(R (R (R Z2350 u38 38) u42 42) u174 174),(R (R (R Z2350 u38 38) u42 42) u174 174)⟩,⟨(R u121 Z2975 121),Z6991,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z809,(R (R Z4756 u8 8) u72 72),Z809,Z809⟩,⟨Z1517,Z5492,Z1517,Z1517⟩,⟨(R u44 Z2454 44),Z6510,(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3194,Z7140,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R (R (R Z165 u2 2) u36 36) u132 132),Z3572,Z7440,(R (R (R Z165 u2 2) u36 36) u132 132)⟩,⟨Z1028,(R (R Z4880 u8 8) u72 72),Z1028,Z1028⟩,⟨(R (R (R Z1786 u33 33) u36 36) u163 163),(R Z5811 u42 42),(R (R (R Z1786 u33 33) u36 36) u163 163),(R (R (R Z1786 u33 33) u36 36) u163 163)⟩,⟨Z2687,Z6774,Z2687,Z2687⟩⟩,⟨⟨(R u91 Z557 91),(R Z4156 u42 42),Z7657,(R u91 Z557 91)⟩,⟨(R u85 Z1188 85),Z5126,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R (R Z2164 u98 98) u108 108),Z6088,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u55 Z2867 55),Z6895,(R u55 Z2867 55),(R u55 Z2867 55)⟩⟩,⟨⟨Z717,(R Z4612 u42 42),Z7850,Z717⟩,⟨(R u91 Z1392 91),(R Z5363 u36 36),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2379,Z6354,Z2379,Z2379⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7028,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u65 Z866 65),(R (R Z4776 u8 8) u72 72),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1539,(R (R Z5608 u36 36) u42 42),Z1539,Z1539⟩,⟨(R u121 Z2523 121),Z6590,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3211,Z7169,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z247,Z3783,Z7478,Z247⟩,⟨(R u85 Z1073 85),Z4910,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u37 Z1879 37),Z5869,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u101 (R u85 Z2736 85) 101),Z6797,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨Z621,Z4312,Z7686,Z621⟩,⟨Z1228,(R Z5161 u42 42),Z1228,Z1228⟩,⟨Z2222,(R Z6138 u104 104),Z2222,Z2222⟩,⟨(R (R Z2906 u104 104) u119 119),Z6934,(R (R Z2906 u104 104) u119 119),(R (R Z2906 u104 104) u119 119)⟩⟩,⟨⟨Z754,Z4692,Z754,Z754⟩,⟨(R u91 Z1426 91),Z5400,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2411,Z6387,Z2411,Z2411⟩,⟨(R u57 Z3112 57),Z7073,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z913,(R (R (R Z4803 u8 8) u36 36) u72 72),Z913,Z913⟩,⟨(R u27 Z1560 27),Z5691,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2580,(R Z6628 u104 104),Z2580,Z2580⟩,⟨Z3270,Z7332,Z3270,Z3270⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3297,(R Z7376 u104 104),(R u65 Z31 65)⟩,⟨(R u91 Z964 91),(R (R (R Z4840 u8 8) u42 42) u72 72),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1627,(R Z5761 u36 36),Z1627,Z1627⟩,⟨Z2644,Z6716,Z2644,Z2644⟩⟩,⟨⟨(R Z352 u69 69),Z3881,Z7534,(R Z352 u69 69)⟩,⟨(R u85 Z1123 85),(R Z5026 u42 42),(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨Z1958,(R Z5998 u104 104),Z1958,Z1958⟩,⟨Z2794,Z6836,Z2794,Z2794⟩⟩,⟨⟨Z673,Z4460,(R Z7773 u104 104),Z673⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5278 u42 42),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2307 101),Z6269,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2943 121),(R Z6974 u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z783,(R (R Z4743 u8 8) u72 72),Z783,Z783⟩,⟨Z1505,Z5460,Z1505,Z1505⟩,⟨(R u44 Z2442 44),Z6477,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3177,Z7114,Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3316,Z7423,(R u65 Z116 65)⟩,⟨Z1012,(R (R (R Z4865 u8 8) u36 36) u72 72),Z1012,Z1012⟩,⟨Z1651,(R Z5785 u36 36),Z1651,Z1651⟩,⟨Z2674,(R Z6740 u104 104),Z2674,Z2674⟩⟩,⟨⟨(R (R (R u10 (R Z485 u2 2) 10) u42 42) u138 138),(R (R Z4032 u8 8) u72 72),Z7565,(R (R (R u10 (R Z485 u2 2) 10) u42 42) u138 138)⟩,⟨Z1139,Z5090,Z1139,Z1139⟩,⟨(R (R (R (R Z2033 u8 8) u36 36) u38 38) u168 168),Z6056,(R (R (R (R Z2033 u8 8) u36 36) u38 38) u168 168),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u168 168)⟩,⟨(R u55 Z2824 55),Z6873,(R u55 Z2824 55),(R u55 Z2824 55)⟩⟩,⟨⟨(R u10 Z689 10),(R Z4560 u36 36),(R Z7811 u104 104),(R u10 Z689 10)⟩,⟨(R u91 Z1379 91),Z5341,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R (R Z2355 u38 38) u42 42) u174 174),(R Z6317 u104 104),(R (R (R Z2355 u38 38) u42 42) u174 174),(R (R (R Z2355 u38 38) u42 42) u174 174)⟩,⟨(R u121 Z2979 121),Z7006,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z816,(R (R Z4761 u8 8) u72 72),Z816,Z816⟩,⟨(R Z1521 u158 158),Z5496,(R Z1521 u158 158),(R Z1521 u158 158)⟩,⟨Z2471,Z6522,Z2471,Z2471⟩,⟨Z3199,(R Z7146 u104 104),Z3199,Z3199⟩⟩⟩,⟨⟨⟨Z182,Z3595,Z7455,Z182⟩,⟨Z1032,(R (R Z4886 u8 8) u72 72),Z1032,Z1032⟩,⟨Z1812,Z5828,Z1812,Z1812⟩,⟨Z2691,Z6779,Z2691,Z2691⟩⟩,⟨⟨(R u44 (R u10 Z578 10) 44),Z4184,(R Z7663 u104 104),(R u44 (R u10 Z578 10) 44)⟩,⟨Z1205,Z5143,Z1205,Z1205⟩,⟨(R (R Z2168 u74 74) u98 98),Z6100,(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,⟨Z2871,Z6900,Z2871,Z2871⟩⟩,⟨⟨Z721,Z4648,Z721,Z721⟩,⟨(R u27 Z1398 27),Z5372,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2383,Z6365,Z2383,Z2383⟩,⟨Z3074,Z7035,Z3074,Z3074⟩⟩,⟨⟨Z884,(R (R Z4781 u8 8) u72 72),Z884,Z884⟩,⟨Z1544,(R Z5621 u42 42),Z1544,Z1544⟩,⟨Z2541,(R Z6606 u104 104),Z2541,Z2541⟩,⟨Z3247,Z7296,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z3837,Z7483,(R (R Z294 u69 69) u72 72)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z4939,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R (R (R u37 (R Z1888 u33 33) 37) u38 38) u165 165),Z5894,(R (R (R u37 (R Z1888 u33 33) 37) u38 38) u165 165),(R (R (R u37 (R Z1888 u33 33) 37) u38 38) u165 165)⟩,⟨Z2762,Z6802,Z2762,Z2762⟩⟩,⟨⟨(R Z642 u141 141),Z4348,(R Z7707 u104 104),(R Z642 u141 141)⟩,⟨Z1240,Z5174,Z1240,Z1240⟩,⟨(R u44 Z2242 44),Z6148,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u57 Z2915 57),Z6940,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z759,Z4708,Z759,Z759⟩,⟨(R u91 Z1430 91),Z5415,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2418,Z6398,Z2418,Z2418⟩,⟨(R u121 Z3136 121),Z7078,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z921,(R (R Z4810 u8 8) u72 72),Z921,Z921⟩,⟨(R u27 Z1572 27),(R Z5723 u42 42),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2589,Z6658,Z2589,Z2589⟩,⟨Z3274,Z7338,Z3274,Z3274⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3279,Z7347,(R u1 Z9 1)⟩,⟨Z927,(R (R (R Z4817 u8 8) u42 42) u72 72),Z927,Z927⟩,⟨(R u91 Z1590 91),Z5747,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2594,Z6688,Z2594,Z2594⟩⟩,⟨⟨Z300,Z3860,Z7506,Z300⟩,⟨Z1106,Z4991,Z1106,Z1106⟩,⟨(R u101 Z1894 101),Z5954,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R (R Z2774 u38 38) u182 182),(R Z6821 u104 104),(R (R Z2774 u38 38) u182 182),(R (R Z2774 u38 38) u182 182)⟩⟩,⟨⟨Z648,Z4380,Z7719,Z648⟩,⟨(R Z1250 u72 72),Z5184,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2276,Z6168,Z2276,Z2276⟩,⟨(R u121 Z2932 121),Z6947,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z768,Z4728,Z768,Z768⟩,⟨(R u85 Z1475 85),Z5431,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2431,Z6460,Z2431,Z2431⟩,⟨(R u121 Z3150 121),(R Z7087 u104 104),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3303,Z7389,(R u65 Z64 65)⟩,⟨(R u91 Z979 91),(R (R (R Z4849 u8 8) u36 36) u72 72),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1634,(R Z5767 u36 36),Z1634,Z1634⟩,⟨Z2651,(R Z6723 u104 104),Z2651,Z2651⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z3988 u8 8) u72 72),(R Z7542 u104 104),(R u65 Z443 65)⟩,⟨(R u85 Z1128 85),Z5075,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u37 Z1969 37),Z6018,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2801,Z6852,Z2801,Z2801⟩⟩,⟨⟨(R u10 Z678 10),Z4500,Z7788,(R u10 Z678 10)⟩,⟨Z1329,Z5314,Z1329,Z1329⟩,⟨(R u101 Z2317 101),Z6293,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z2948 57),Z6981,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R Z798 u8 8) u144 144),(R (R Z4749 u8 8) u72 72),(R (R Z798 u8 8) u144 144),(R (R Z798 u8 8) u144 144)⟩,⟨Z1510,(R Z5471 u36 36),Z1510,Z1510⟩,⟨(R u44 Z2447 44),Z6492,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3182,Z7122,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3509,Z7430,(R u65 Z127 65)⟩,⟨Z1018,(R (R (R Z4870 u8 8) u42 42) u72 72),Z1018,Z1018⟩,⟨Z1656,(R Z5796 u42 42),Z1656,Z1656⟩,⟨Z2680,Z6764,Z2680,Z2680⟩⟩,⟨⟨(R u91 Z541 91),Z4064,Z7639,(R u91 Z541 91)⟩,⟨(R u55 Z1158 55),(R Z5106 u42 42),(R u55 Z1158 55),(R u55 Z1158 55)⟩,⟨(R u57 Z2076 57),(R Z6070 u104 104),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u55 Z2860 55),Z6880,(R u55 Z2860 55),(R u55 Z2860 55)⟩⟩,⟨⟨Z701,(R Z4580 u36 36),Z7834,Z701⟩,⟨(R u91 Z1384 91),Z5351,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2367,Z6329,Z2367,Z2367⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7013 u104 104),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z826,(R (R Z4768 u8 8) u72 72),Z826,Z826⟩,⟨Z1531,Z5569,Z1531,Z1531⟩,⟨(R (R Z2486 u104 104) u108 108),(R Z6570 u104 104),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨Z3204,Z7158,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3619,(R Z7463 u104 104),(R Z190 u72 72)⟩,⟨Z1037,(R (R Z4898 u8 8) u72 72),Z1037,Z1037⟩,⟨Z1854,Z5851,Z1854,Z1854⟩,⟨Z2698,Z6787,Z2698,Z2698⟩⟩,⟨⟨(R Z612 u74 74),Z4272,Z7675,(R Z612 u74 74)⟩,⟨Z1214,(R Z5150 u36 36),Z1214,Z1214⟩,⟨Z2196,Z6114,Z2196,Z2196⟩,⟨Z2876,(R Z6924 u104 104),Z2876,Z2876⟩⟩,⟨⟨Z728,Z4668,Z728,Z728⟩,⟨(R u27 Z1403 27),(R Z5379 u36 36),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2394,(R Z6371 u104 104),Z2394,Z2394⟩,⟨Z3100,(R Z7060 u104 104),Z3100,Z3100⟩⟩,⟨⟨Z901,(R (R Z4788 u8 8) u72 72),Z901,Z901⟩,⟨Z1549,Z5649,Z1549,Z1549⟩,⟨(R u34 Z2558 34),(R Z6613 u104 104),(R u34 Z2558 34),(R u34 Z2558 34)⟩,⟨(R Z3263 u119 119),Z7304,(R Z3263 u119 119),(R Z3263 u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3284,Z7352,(R u65 Z19 65)⟩,⟨Z932,(R (R Z4827 u8 8) u72 72),Z932,Z932⟩,⟨(R u91 Z1597 91),Z5751,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u55 Z2606 55),Z6692,(R u55 Z2606 55),(R u55 Z2606 55)⟩⟩,⟨⟨(R (R Z323 u8 8) u135 135),Z3873,Z7511,(R (R Z323 u8 8) u135 135)⟩,⟨Z1110,(R Z5014 u36 36),Z1110,Z1110⟩,⟨(R u101 Z1899 101),Z5970,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R (R Z2779 u38 38) u182 182),Z6826,(R (R Z2779 u38 38) u182 182),(R (R Z2779 u38 38) u182 182)⟩⟩,⟨⟨(R Z665 u69 69),Z4416,Z7724,(R Z665 u69 69)⟩,⟨Z1254,Z5190,Z1254,Z1254⟩,⟨(R u37 Z2285 37),Z6246,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2936 121),Z6953,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z773,(R (R Z4735 u8 8) u72 72),Z773,Z773⟩,⟨(R u85 Z1493 85),Z5437,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2435,Z6469,Z2435,Z2435⟩,⟨Z3167,Z7092,Z3167,Z3167⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3309,Z7400,(R u1 Z92 1)⟩,⟨Z996,(R (R Z4857 u8 8) u72 72),Z996,Z996⟩,⟨Z1642,(R Z5774 u36 36),Z1642,Z1642⟩,⟨Z2658,Z6728,Z2658,Z2658⟩⟩,⟨⟨(R u10 Z460 10),(R (R Z4004 u8 8) u72 72),Z7553,(R u10 Z460 10)⟩,⟨Z1132,Z5081,Z1132,Z1132⟩,⟨(R u37 Z1973 37),Z6030,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2805,(R Z6858 u104 104),Z2805,Z2805⟩⟩,⟨⟨(R u10 Z682 10),(R Z4516 u36 36),Z7795,(R u10 Z682 10)⟩,⟨Z1355,(R Z5318 u42 42),Z1355,Z1355⟩,⟨Z2332,Z6302,Z2332,Z2332⟩,⟨(R u57 Z2955 57),Z6987,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z804,(R (R Z4753 u8 8) u72 72),Z804,Z804⟩,⟨Z1514,(R Z5479 u42 42),Z1514,Z1514⟩,⟨Z2451,(R Z6503 u104 104),Z2451,Z2451⟩,⟨Z3187,Z7127,Z3187,Z3187⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u8 8) u132 132),Z3564,(R Z7436 u104 104),(R (R (R Z162 u2 2) u8 8) u132 132)⟩,⟨Z1025,(R (R (R Z4875 u8 8) u42 42) u72 72),Z1025,Z1025⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5801 u42 42),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2684,Z6770,Z2684,Z2684⟩⟩,⟨⟨(R u91 Z550 91),Z4108,Z7654,(R u91 Z550 91)⟩,⟨Z1180,(R Z5117 u36 36),Z1180,Z1180⟩,⟨(R u121 Z2102 121),Z6082,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u55 Z2864 55),Z6890,(R u55 Z2864 55),(R u55 Z2864 55)⟩⟩,⟨⟨Z711,(R Z4596 u42 42),Z7841,Z711⟩,⟨(R u91 Z1389 91),Z5360,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2376,Z6336,Z2376,Z2376⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7024,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z830,(R (R Z4772 u8 8) u72 72),Z830,Z830⟩,⟨Z1536,Z5601,Z1536,Z1536⟩,⟨(R (R Z2511 u33 33) u177 177),Z6580,(R (R Z2511 u33 33) u177 177),(R (R Z2511 u33 33) u177 177)⟩,⟨Z3208,Z7163,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3763,Z7474,(R u37 (R u1 Z201 1) 37)⟩,⟨Z1041,(R (R Z4902 u8 8) u72 72),Z1041,Z1041⟩,⟨(R (R Z1868 u98 98) u108 108),Z5859,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R u55 (R u37 Z2714 37) 55),Z6792,(R u55 (R u37 Z2714 37) 55),(R u55 (R u37 Z2714 37) 55)⟩⟩,⟨⟨(R Z616 u108 108),Z4300,Z7681,(R Z616 u108 108)⟩,⟨(R (R Z1224 u8 8) u152 152),(R Z5155 u36 36),(R (R Z1224 u8 8) u152 152),(R (R Z1224 u8 8) u152 152)⟩,⟨(R Z2219 u108 108),Z6126,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z2898,Z6929,Z2898,Z2898⟩⟩,⟨⟨Z751,Z4680,Z751,Z751⟩,⟨(R u91 Z1423 91),(R Z5386 u42 42),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2404 u175 175),Z6380,(R Z2404 u175 175),(R Z2404 u175 175)⟩,⟨Z3105,Z7068,Z3105,Z3105⟩⟩,⟨⟨(R (R Z909 u2 2) u146 146),(R (R Z4800 u8 8) u72 72),(R (R Z909 u2 2) u146 146),(R (R Z909 u2 2) u146 146)⟩,⟨(R u27 Z1554 27),(R Z5674 u42 42),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2571,(R Z6620 u104 104),Z2571,Z2571⟩,⟨Z3267,Z7315,Z3267,Z3267⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3292,(R Z7372 u104 104),(R u65 Z25 65)⟩,⟨(R u27 Z941 27),(R (R Z4836 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1621,(R (R Z5756 u36 36) u42 42),Z1621,Z1621⟩,⟨Z2636,Z6706,Z2636,Z2636⟩⟩,⟨⟨(R (R Z348 u69 69) u72 72),Z3877,Z7518,(R (R Z348 u69 69) u72 72)⟩,⟨Z1114,(R Z5021 u42 42),Z1114,Z1114⟩,⟨(R u101 Z1940 101),Z5985,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2788,Z6833,Z2788,Z2788⟩⟩,⟨⟨(R Z670 u69 69),Z4444,(R Z7770 u104 104),(R Z670 u69 69)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5206,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u37 Z2294 37),(R Z6261 u104 104),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u121 Z2940 121),Z6958,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z777,(R (R Z4740 u8 8) u72 72),Z777,Z777⟩,⟨Z1502,(R Z5454 u36 36),Z1502,Z1502⟩,⟨Z2439,Z6473,Z2439,Z2439⟩,⟨Z3174,(R Z7110 u104 104),Z3174,Z3174⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3313,Z7406,(R u1 Z103 1)⟩,⟨Z1005,(R (R (R Z4861 u8 8) u36 36) u72 72),Z1005,Z1005⟩,⟨Z1648,(R Z5779 u36 36),Z1648,Z1648⟩,⟨(R (R Z2668 u36 36) u180 180),Z6734,(R (R Z2668 u36 36) u180 180),(R (R Z2668 u36 36) u180 180)⟩⟩,⟨⟨(R (R (R u10 (R Z481 u2 2) 10) u42 42) u138 138),(R (R Z4020 u8 8) u72 72),Z7558,(R (R (R u10 (R Z481 u2 2) 10) u42 42) u138 138)⟩,⟨Z1136,Z5086,Z1136,Z1136⟩,⟨(R u101 Z1999 101),Z6042,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u55 Z2811 55),Z6869,(R u55 Z2811 55),(R u55 Z2811 55)⟩⟩,⟨⟨Z686,Z4544,(R Z7807 u104 104),Z686⟩,⟨(R u27 Z1364 27),Z5325,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R (R (R Z2351 u38 38) u42 42) u174 174),Z6308,(R (R (R Z2351 u38 38) u42 42) u174 174),(R (R (R Z2351 u38 38) u42 42) u174 174)⟩,⟨(R u121 Z2976 121),(R Z7001 u104 104),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z810,(R (R Z4757 u8 8) u72 72),Z810,Z810⟩,⟨Z1518,Z5493,Z1518,Z1518⟩,⟨Z2455,Z6512,Z2455,Z2455⟩,⟨Z3195,Z7141,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R (R (R (R Z167 u2 2) u8 8) u36 36) u132 132),Z3579,Z7441,(R (R (R (R Z167 u2 2) u8 8) u36 36) u132 132)⟩,⟨Z1029,(R (R Z4882 u8 8) u72 72),Z1029,Z1029⟩,⟨(R (R (R Z1787 u33 33) u36 36) u163 163),(R Z5812 u42 42),(R (R (R Z1787 u33 33) u36 36) u163 163),(R (R (R Z1787 u33 33) u36 36) u163 163)⟩,⟨Z2688,Z6775,Z2688,Z2688⟩⟩,⟨⟨(R u91 Z558 91),Z4164,Z7659,(R u91 Z558 91)⟩,⟨(R Z1199 u119 119),Z5127,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R (R (R Z2165 u74 74) u98 98) u108 108),Z6090,(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R (R Z2165 u74 74) u98 98) u108 108)⟩,⟨(R u55 Z2868 55),Z6896,(R u55 Z2868 55),(R u55 Z2868 55)⟩⟩,⟨⟨(R Z718 u74 74),(R Z4616 u42 42),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u91 Z1393 91),(R Z5364 u42 42),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2380,Z6356,Z2380,Z2380⟩,⟨Z3052,Z7030,Z3052,Z3052⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R (R Z4777 u8 8) u72 72),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1540,(R Z5612 u36 36),Z1540,Z1540⟩,⟨(R u121 Z2525 121),Z6598,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨(R u55 Z3219 55),Z7171,(R u55 Z3219 55),(R u55 Z3219 55)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z269 u2 2) u8 8) u38 38) u134 134),Z3830,Z7479,(R (R (R (R Z269 u2 2) u8 8) u38 38) u134 134)⟩,⟨(R u85 Z1077 85),(R Z4911 u36 36),(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u37 Z1880 37),Z5870,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R Z6798 u104 104),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨Z622,Z4320,(R Z7697 u104 104),Z622⟩,⟨Z1232,(R Z5162 u42 42),Z1232,Z1232⟩,⟨(R u44 Z2229 44),(R Z6140 u104 104),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R (R Z2908 u104 104) u119 119),Z6935,(R (R Z2908 u104 104) u119 119),(R (R Z2908 u104 104) u119 119)⟩⟩,⟨⟨Z755,Z4696,Z755,Z755⟩,⟨(R u91 Z1427 91),Z5401,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2414,Z6388,Z2414,Z2414⟩,⟨(R u57 Z3117 57),(R Z7074 u104 104),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z914,(R (R (R Z4804 u8 8) u42 42) u72 72),Z914,Z914⟩,⟨(R u27 Z1565 27),(R (R Z5708 u36 36) u42 42),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2582,Z6654,Z2582,Z2582⟩,⟨Z3271,Z7334,Z3271,Z3271⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3298,Z7383,(R u65 Z32 65)⟩,⟨(R u91 Z967 91),(R (R Z4842 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1628,(R Z5762 u36 36),Z1628,Z1628⟩,⟨(R Z2645 u119 119),Z6717,(R Z2645 u119 119),(R Z2645 u119 119)⟩⟩,⟨⟨Z406,Z3883,Z7535,Z406⟩,⟨(R u85 Z1124 85),Z5043,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u37 Z1959 37),(R Z6000 u104 104),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2796,Z6838,Z2796,Z2796⟩⟩,⟨⟨Z674,Z4464,(R Z7775 u104 104),Z674⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5282 u42 42),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2310 101),Z6270,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2944 121),Z6976,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z784,(R (R Z4744 u8 8) u72 72),Z784,Z784⟩,⟨Z1506,Z5463,Z1506,Z1506⟩,⟨Z2443,Z6478,Z2443,Z2443⟩,⟨Z3178,Z7115,Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3339,Z7425,(R u65 Z117 65)⟩,⟨Z1013,(R (R (R Z4866 u8 8) u36 36) u72 72),Z1013,Z1013⟩,⟨Z1652,(R Z5787 u36 36),Z1652,Z1652⟩,⟨Z2676,Z6742,Z2676,Z2676⟩⟩,⟨⟨Z512,(R (R Z4036 u8 8) u72 72),Z7634,Z512⟩,⟨Z1140,Z5091,Z1140,Z1140⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u168 168),Z6058,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u168 168),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u168 168)⟩,⟨(R (R u55 Z2827 55) u183 183),Z6874,(R (R u55 Z2827 55) u183 183),(R (R u55 Z2827 55) u183 183)⟩⟩,⟨⟨(R u10 Z690 10),(R Z4564 u36 36),(R Z7812 u104 104),(R u10 Z690 10)⟩,⟨(R u91 Z1380 91),Z5345,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2356,(R Z6318 u104 104),Z2356,Z2356⟩,⟨(R u121 Z2980 121),Z7008,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z819,(R (R Z4762 u8 8) u72 72),Z819,Z819⟩,⟨Z1527,Z5503,Z1527,Z1527⟩,⟨Z2477,Z6524,Z2477,Z2477⟩,⟨Z3200,(R Z7147 u104 104),Z3200,Z3200⟩⟩⟩,⟨⟨⟨Z183,Z3596,Z7457,Z183⟩,⟨Z1033,(R (R Z4887 u8 8) u72 72),Z1033,Z1033⟩,⟨Z1813,Z5847,Z1813,Z1813⟩,⟨Z2692,Z6781,Z2692,Z2692⟩⟩,⟨⟨(R u44 (R u10 Z580 10) 44),Z4188,(R Z7664 u104 104),(R u44 (R u10 Z580 10) 44)⟩,⟨Z1206,Z5144,Z1206,Z1206⟩,⟨(R (R (R Z2169 u74 74) u98 98) u108 108),Z6105,(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R (R Z2169 u74 74) u98 98) u108 108)⟩,⟨Z2872,Z6917,Z2872,Z2872⟩⟩,⟨⟨(R Z722 u74 74),Z4652,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u27 Z1399 27),(R (R Z5373 u36 36) u42 42),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2385,Z6366,Z2385,Z2385⟩,⟨Z3089,Z7053,Z3089,Z3089⟩⟩,⟨⟨Z888,(R (R Z4782 u8 8) u72 72),Z888,Z888⟩,⟨Z1545,(R Z5624 u42 42),Z1545,Z1545⟩,⟨(R u34 Z2544 34),(R Z6607 u104 104),(R u34 Z2544 34),(R u34 Z2544 34)⟩,⟨(R Z3258 u119 119),Z7298,(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),Z3840,Z7485,(R (R Z295 u69 69) u72 72)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z4940,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u101 Z1889 101),Z5910,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2764,Z6803,Z2764,Z2764⟩⟩,⟨⟨(R Z643 u141 141),Z4352,(R Z7708 u104 104),(R Z643 u141 141)⟩,⟨Z1242,Z5175,Z1242,Z1242⟩,⟨(R (R u44 (R (R Z2244 u36 36) u42 42) 44) u172 172),Z6149,(R (R u44 (R (R Z2244 u36 36) u42 42) 44) u172 172),(R (R u44 (R (R Z2244 u36 36) u42 42) 44) u172 172)⟩,⟨(R u57 Z2923 57),Z6941,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z760,Z4712,Z760,Z760⟩,⟨Z1446,Z5416,Z1446,Z1446⟩,⟨Z2421,Z6400,Z2421,Z2421⟩,⟨(R u121 Z3138 121),Z7079,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z922,(R (R Z4811 u8 8) u72 72),Z922,Z922⟩,⟨(R u91 Z1580 91),Z5734,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2590 u98 98),Z6660,(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3275,Z7339,Z3275,Z3275⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3280,Z7348,(R u1 Z10 1)⟩,⟨Z929,(R (R Z4822 u8 8) u72 72),Z929,Z929⟩,⟨(R u91 Z1591 91),Z5748,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u55 Z2595 55),Z6689,(R u55 Z2595 55),(R u55 Z2595 55)⟩⟩,⟨⟨Z317,Z3861,Z7507,Z317⟩,⟨Z1107,Z5010,Z1107,Z1107⟩,⟨(R u101 Z1895 101),Z5955,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R (R Z2776 u38 38) u182 182),Z6823,(R (R Z2776 u38 38) u182 182),(R (R Z2776 u38 38) u182 182)⟩⟩,⟨⟨Z650,Z4404,Z7720,Z650⟩,⟨(R Z1251 u72 72),Z5187,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u37 Z2278 37),Z6233,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2933 121),Z6948,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z770,Z4732,Z770,Z770⟩,⟨(R u85 Z1481 85),Z5432,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2432,(R Z6461 u104 104),Z2432,Z2432⟩,⟨Z3155,Z7089,Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3305,Z7391,(R u65 Z67 65)⟩,⟨(R u91 Z980 91),(R (R Z4852 u8 8) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1635,(R Z5768 u36 36),Z1635,Z1635⟩,⟨Z2652,Z6725,Z2652,Z2652⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z3992 u8 8) u72 72),(R Z7543 u104 104),(R u65 Z447 65)⟩,⟨(R u85 Z1129 85),Z5076,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u55 (R u37 Z1970 37) 55),Z6020,(R u55 (R u37 Z1970 37) 55),(R u55 (R u37 Z1970 37) 55)⟩,⟨Z2802,Z6853,Z2802,Z2802⟩⟩,⟨⟨Z679,Z4504,Z7790,Z679⟩,⟨Z1344,Z5315,Z1344,Z1344⟩,⟨(R u101 Z2320 101),Z6294,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 Z2950 57),Z6983,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R Z799 u8 8) u144 144),(R (R Z4750 u8 8) u72 72),(R (R Z799 u8 8) u144 144),(R (R Z799 u8 8) u144 144)⟩,⟨Z1511,(R Z5472 u36 36),Z1511,Z1511⟩,⟨(R u44 Z2448 44),Z6497,(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3183,Z7123,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3510,Z7431,(R u65 Z129 65)⟩,⟨Z1019,(R (R (R Z4872 u8 8) u42 42) u72 72),Z1019,Z1019⟩,⟨Z1657,(R Z5798 u42 42),Z1657,Z1657⟩,⟨Z2681,Z6765,Z2681,Z2681⟩⟩,⟨⟨(R u91 Z544 91),Z4080,Z7640,(R u91 Z544 91)⟩,⟨(R u85 Z1175 85),Z5111,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R (R (R Z2086 u33 33) u42 42) u169 169),(R Z6071 u104 104),(R (R (R Z2086 u33 33) u42 42) u169 169),(R (R (R Z2086 u33 33) u42 42) u169 169)⟩,⟨(R u55 Z2861 55),Z6882,(R u55 Z2861 55),(R u55 Z2861 55)⟩⟩,⟨⟨Z705,(R Z4584 u36 36),Z7836,Z705⟩,⟨(R u91 Z1385 91),Z5352,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2368,Z6330,Z2368,Z2368⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7015 u104 104),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R Z827 u72 72),(R (R Z4769 u8 8) u72 72),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1532,Z5587,Z1532,Z1532⟩,⟨(R (R Z2487 u104 104) u108 108),(R Z6572 u104 104),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨Z3205,Z7159,Z3205,Z3205⟩⟩⟩,⟨⟨⟨Z191,Z3620,(R Z7464 u104 104),Z191⟩,⟨Z1038,(R (R Z4899 u8 8) u72 72),Z1038,Z1038⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),Z5852,(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨Z2699,Z6788,Z2699,Z2699⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R Z4280 u42 42),Z7677,(R (R Z613 u74 74) u108 108)⟩,⟨Z1216,(R Z5151 u36 36),Z1216,Z1216⟩,⟨Z2207,Z6121,Z2207,Z2207⟩,⟨Z2878,Z6926,Z2878,Z2878⟩⟩,⟨⟨Z733,Z4672,Z733,Z733⟩,⟨(R u27 Z1404 27),(R Z5382 u42 42),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2398,(R Z6372 u104 104),Z2398,Z2398⟩,⟨(R Z3101 u108 108),Z7062,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R (R Z906 u2 2) u146 146),(R (R (R Z4789 u8 8) u36 36) u72 72),(R (R Z906 u2 2) u146 146),(R (R Z906 u2 2) u146 146)⟩,⟨Z1550,Z5656,Z1550,Z1550⟩,⟨(R u34 Z2560 34),(R Z6614 u104 104),(R u34 Z2560 34),(R u34 Z2560 34)⟩,⟨Z3264,Z7306,Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3285 u192 192),(R Z7362 u104 104),(R u65 Z21 65)⟩,⟨Z933,(R (R (R Z4828 u8 8) u36 36) u72 72),Z933,Z933⟩,⟨(R u91 Z1598 91),(R (R Z5753 u36 36) u42 42),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u55 Z2613 55),Z6697,(R u55 Z2613 55),(R u55 Z2613 55)⟩⟩,⟨⟨(R (R Z324 u8 8) u135 135),Z3874,(R Z7514 u104 104),(R (R Z324 u8 8) u135 135)⟩,⟨Z1111,(R Z5015 u36 36),Z1111,Z1111⟩,⟨(R u101 Z1901 101),Z5973,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2780,Z6828,Z2780,Z2780⟩⟩,⟨⟨(R Z666 u69 69),Z4424,Z7726,(R Z666 u69 69)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5191,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u37 Z2287 37),Z6248,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u121 Z2937 121),Z6954,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z774,(R (R Z4737 u8 8) u72 72),Z774,Z774⟩,⟨Z1496,Z5439,Z1496,Z1496⟩,⟨(R u44 Z2436 44),Z6470,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3169,Z7094,Z3169,Z3169⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3310,Z7402,(R u1 Z99 1)⟩,⟨Z1001,(R (R Z4858 u8 8) u72 72),Z1001,Z1001⟩,⟨Z1643,(R Z5775 u36 36),Z1643,Z1643⟩,⟨Z2660,Z6730,Z2660,Z2660⟩⟩,⟨⟨(R u10 Z462 10),(R (R Z4008 u8 8) u72 72),Z7554,(R u10 Z462 10)⟩,⟨Z1133,Z5083,Z1133,Z1133⟩,⟨(R u55 (R u37 Z1974 37) 55),Z6032,(R u55 (R u37 Z1974 37) 55),(R u55 (R u37 Z1974 37) 55)⟩,⟨(R u55 Z2807 55),(R Z6859 u104 104),(R u55 Z2807 55),(R u55 Z2807 55)⟩⟩,⟨⟨(R u10 Z683 10),(R Z4520 u42 42),(R Z7803 u104 104),(R u10 Z683 10)⟩,⟨(R Z1356 u74 74),Z5320,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2339,Z6304,Z2339,Z2339⟩,⟨(R u121 Z2973 121),Z6988,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z806,(R (R Z4754 u8 8) u72 72),Z806,Z806⟩,⟨Z1515,Z5490,Z1515,Z1515⟩,⟨(R u44 Z2452 44),(R Z6504 u104 104),(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3192,(R Z7137 u104 104),Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R (R (R (R Z163 u2 2) u8 8) u36 36) u132 132),Z3568,Z7438,(R (R (R (R Z163 u2 2) u8 8) u36 36) u132 132)⟩,⟨Z1026,(R (R Z4876 u8 8) u72 72),Z1026,Z1026⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5803 u42 42),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2685,(R Z6771 u104 104),Z2685,Z2685⟩⟩,⟨⟨(R u91 Z554 91),Z4112,Z7655,(R u91 Z554 91)⟩,⟨Z1182,(R Z5118 u42 42),Z1182,Z1182⟩,⟨(R u121 Z2106 121),Z6084,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u55 Z2865 55),Z6892,(R u55 Z2865 55),(R u55 Z2865 55)⟩⟩,⟨⟨Z712,(R Z4600 u42 42),Z7843,Z712⟩,⟨(R u91 Z1390 91),Z5361,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2377,Z6338,Z2377,Z2377⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7026,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u65 Z859 65),(R (R Z4773 u8 8) u72 72),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1537,Z5604,Z1537,Z1537⟩,⟨(R u121 Z2516 121),Z6587,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3209,Z7164,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3776,Z7475,(R u37 (R u1 Z207 1) 37)⟩,⟨(R u85 Z1069 85),(R (R Z4903 u8 8) u72 72),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R (R Z1869 u104 104) u108 108),Z5861,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u101 Z2732 101),Z6794,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z4304,Z7682,(R (R Z617 u74 74) u108 108)⟩,⟨(R (R Z1225 u8 8) u152 152),(R Z5158 u42 42),(R (R Z1225 u8 8) u152 152),(R (R Z1225 u8 8) u152 152)⟩,⟨(R Z2220 u108 108),Z6128,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z2900,Z6931,Z2900,Z2900⟩⟩,⟨⟨Z752,Z4684,Z752,Z752⟩,⟨(R u91 Z1424 91),(R Z5387 u42 42),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2406 u175 175),Z6381,(R Z2406 u175 175),(R Z2406 u175 175)⟩,⟨(R u57 Z3106 57),Z7070,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z910,(R (R Z4801 u8 8) u72 72),Z910,Z910⟩,⟨(R u27 Z1558 27),(R Z5677 u42 42),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2574,(R Z6625 u104 104),Z2574,Z2574⟩,⟨Z3268,Z7316,Z3268,Z3268⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3294,(R Z7373 u104 104),(R u65 Z26 65)⟩,⟨(R u27 Z945 27),(R (R Z4838 u8 8) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1622,(R (R Z5757 u36 36) u42 42),Z1622,Z1622⟩,⟨(R Z2641 u119 119),Z6713,(R Z2641 u119 119),(R Z2641 u119 119)⟩⟩,⟨⟨(R (R Z349 u69 69) u72 72),Z3879,Z7519,(R (R Z349 u69 69) u72 72)⟩,⟨Z1115,(R Z5022 u42 42),Z1115,Z1115⟩,⟨(R u101 Z1941 101),Z5986,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2790,Z6834,Z2790,Z2790⟩⟩,⟨⟨Z671,Z4448,(R Z7771 u104 104),Z671⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5209,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2299,(R Z6262 u104 104),Z2299,Z2299⟩,⟨(R u121 Z2941 121),Z6971,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z778,(R (R (R Z4741 u8 8) u36 36) u72 72),Z778,Z778⟩,⟨Z1503,Z5457,Z1503,Z1503⟩,⟨(R u44 Z2440 44),Z6474,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3175,Z7112,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3314,Z7407,(R u1 Z104 1)⟩,⟨Z1008,(R (R (R Z4863 u8 8) u36 36) u72 72),Z1008,Z1008⟩,⟨Z1649,(R Z5780 u36 36),Z1649,Z1649⟩,⟨(R (R Z2670 u36 36) u180 180),Z6736,(R (R Z2670 u36 36) u180 180),(R (R Z2670 u36 36) u180 180)⟩⟩,⟨⟨(R (R (R u10 (R Z483 u2 2) 10) u42 42) u138 138),(R (R Z4024 u8 8) u72 72),Z7561,(R (R (R u10 (R Z483 u2 2) 10) u42 42) u138 138)⟩,⟨Z1137,Z5087,Z1137,Z1137⟩,⟨(R (R Z2009 u104 104) u119 119),Z6046,(R (R Z2009 u104 104) u119 119),(R (R Z2009 u104 104) u119 119)⟩,⟨(R u55 Z2813 55),Z6870,(R u55 Z2813 55),(R u55 Z2813 55)⟩⟩,⟨⟨Z687,Z4548,(R Z7808 u104 104),Z687⟩,⟨(R u27 Z1377 27),Z5326,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R (R Z2353 u38 38) u174 174),Z6314,(R (R Z2353 u38 38) u174 174),(R (R Z2353 u38 38) u174 174)⟩,⟨(R u121 Z2977 121),Z7003,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z813,(R (R (R Z4758 u8 8) u36 36) u72 72),Z813,Z813⟩,⟨Z1519,Z5494,Z1519,Z1519⟩,⟨Z2464,Z6517,Z2464,Z2464⟩,⟨Z3196,Z7142,Z3196,Z3196⟩⟩⟩,⟨⟨⟨Z176,Z3589,Z7443,Z176⟩,⟨Z1030,(R (R Z4883 u8 8) u72 72),Z1030,Z1030⟩,⟨(R (R (R Z1788 u33 33) u36 36) u163 163),(R Z5815 u42 42),(R (R (R Z1788 u33 33) u36 36) u163 163),(R (R (R Z1788 u33 33) u36 36) u163 163)⟩,⟨Z2689,Z6776,Z2689,Z2689⟩⟩,⟨⟨Z565,Z4176,(R Z7661 u104 104),Z565⟩,⟨Z1201,(R Z5128 u36 36),Z1201,Z1201⟩,⟨(R (R Z2166 u74 74) u108 108),Z6092,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,⟨(R u55 Z2869 55),Z6897,(R u55 Z2869 55),(R u55 Z2869 55)⟩⟩,⟨⟨(R Z719 u74 74),Z4636,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u27 Z1395 27),Z5370,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2381,Z6357,Z2381,Z2381⟩,⟨(R u44 Z3069 44),Z7031,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R (R Z4778 u8 8) u72 72),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1541,(R Z5615 u36 36),Z1541,Z1541⟩,⟨(R u121 Z2529 121),Z6600,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3234,Z7293,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R (R (R (R Z270 u2 2) u8 8) u38 38) u134 134),Z3833,Z7480,(R (R (R (R Z270 u2 2) u8 8) u38 38) u134 134)⟩,⟨(R u85 Z1083 85),(R Z4912 u42 42),(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R u37 Z1881 37),Z5871,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u101 (R u85 Z2746 85) 101),Z6800,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R Z639 u141 141),Z4328,Z7704,(R Z639 u141 141)⟩,⟨Z1234,(R Z5163 u42 42),Z1234,Z1234⟩,⟨(R u44 Z2230 44),Z6145,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R (R Z2909 u104 104) u119 119),Z6937,(R (R Z2909 u104 104) u119 119),(R (R Z2909 u104 104) u119 119)⟩⟩,⟨⟨Z757,Z4700,Z757,Z757⟩,⟨(R u91 Z1428 91),Z5404,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2415,Z6390,Z2415,Z2415⟩,⟨(R u57 Z3118 57),Z7076,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z918,(R (R Z4806 u8 8) u72 72),Z918,Z918⟩,⟨(R u27 Z1566 27),(R Z5718 u42 42),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2585,Z6656,Z2585,Z2585⟩,⟨Z3272,(R Z7335 u104 104),Z3272,Z3272⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3299,Z7384,(R u65 Z33 65)⟩,⟨(R u91 Z971 91),(R (R Z4843 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1629,(R Z5763 u36 36),Z1629,Z1629⟩,⟨(R Z2646 u119 119),Z6719,(R Z2646 u119 119),(R Z2646 u119 119)⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),(R (R Z3976 u8 8) u72 72),Z7538,(R u10 (R u1 Z408 1) 10)⟩,⟨(R u85 Z1125 85),Z5060,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u37 Z1960 37),Z6005,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2797,(R Z6848 u104 104),Z2797,Z2797⟩⟩,⟨⟨Z675,Z4468,Z7783,Z675⟩,⟨Z1307,Z5295,Z1307,Z1307⟩,⟨(R u101 Z2311 101),Z6276,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2945 121),Z6977,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z787,(R (R Z4746 u8 8) u72 72),Z787,Z787⟩,⟨Z1507,(R (R Z5464 u36 36) u42 42),Z1507,Z1507⟩,⟨Z2444,Z6482,Z2444,Z2444⟩,⟨Z3179,Z7117,Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3341,(R Z7426 u104 104),(R u65 Z118 65)⟩,⟨Z1014,(R (R (R Z4867 u8 8) u36 36) u72 72),Z1014,Z1014⟩,⟨Z1653,(R Z5789 u42 42),Z1653,Z1653⟩,⟨Z2677,Z6743,Z2677,Z2677⟩⟩,⟨⟨(R u27 Z518 27),(R (R Z4040 u8 8) u72 72),(R Z7635 u104 104),(R u27 Z518 27)⟩,⟨Z1141,(R Z5093 u42 42),Z1141,Z1141⟩,⟨(R (R (R Z2035 u8 8) u38 38) u168 168),Z6066,(R (R (R Z2035 u8 8) u38 38) u168 168),(R (R (R Z2035 u8 8) u38 38) u168 168)⟩,⟨(R (R u55 Z2829 55) u183 183),Z6875,(R (R u55 Z2829 55) u183 183),(R (R u55 Z2829 55) u183 183)⟩⟩,⟨⟨Z691,(R Z4565 u36 36),(R Z7814 u104 104),Z691⟩,⟨(R u91 Z1381 91),Z5346,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2359,(R Z6320 u104 104),Z2359,Z2359⟩,⟨(R u121 Z2981 121),(R Z7010 u104 104),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z822,(R (R Z4764 u8 8) u72 72),Z822,Z822⟩,⟨Z1528,Z5505,Z1528,Z1528⟩,⟨(R (R Z2482 u104 104) u108 108),Z6530,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3201,(R Z7148 u104 104),Z3201,Z3201⟩⟩⟩,⟨⟨⟨Z187,Z3614,Z7458,Z187⟩,⟨Z1034,(R (R Z4888 u8 8) u72 72),Z1034,Z1034⟩,⟨Z1814,Z5848,Z1814,Z1814⟩,⟨Z2693,Z6782,Z2693,Z2693⟩⟩,⟨⟨(R u44 Z583 44),Z4240,(R Z7666 u104 104),(R u44 Z583 44)⟩,⟨Z1208,Z5147,Z1208,Z1208⟩,⟨Z2170,Z6109,Z2170,Z2170⟩,⟨Z2873,Z6918,Z2873,Z2873⟩⟩,⟨⟨(R Z723 u74 74),Z4656,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u27 Z1400 27),(R Z5376 u36 36),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2388,Z6368,Z2388,Z2388⟩,⟨Z3091,Z7054,Z3091,Z3091⟩⟩,⟨⟨Z894,(R (R Z4783 u8 8) u72 72),Z894,Z894⟩,⟨Z1546,Z5636,Z1546,Z1546⟩,⟨(R u34 Z2553 34),(R Z6608 u104 104),(R u34 Z2553 34),(R u34 Z2553 34)⟩,⟨(R Z3259 u119 119),(R Z7299 u104 104),(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),Z3841,Z7487,(R (R Z296 u69 69) u72 72)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R Z4943 u42 42),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u101 Z1890 101),Z5918,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2766,Z6805,Z2766,Z2766⟩⟩,⟨⟨(R Z644 u141 141),Z4356,(R Z7709 u104 104),(R Z644 u141 141)⟩,⟨Z1245,Z5176,Z1245,Z1245⟩,⟨(R (R u44 (R (R Z2245 u36 36) u42 42) 44) u172 172),Z6153,(R (R u44 (R (R Z2245 u36 36) u42 42) 44) u172 172),(R (R u44 (R (R Z2245 u36 36) u42 42) 44) u172 172)⟩,⟨(R u57 Z2929 57),Z6942,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z761,Z4716,Z761,Z761⟩,⟨Z1447,Z5417,Z1447,Z1447⟩,⟨Z2425,Z6449,Z2425,Z2425⟩,⟨(R u121 Z3142 121),Z7081,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z924,(R (R Z4812 u8 8) u72 72),Z924,Z924⟩,⟨(R u91 Z1584 91),Z5735,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2591 u98 98),Z6662,(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3276,Z7340,Z3276,Z3276⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3281,Z7349,(R u1 Z15 1)⟩,⟨Z930,(R (R Z4823 u8 8) u72 72),Z930,Z930⟩,⟨(R u91 Z1592 91),Z5749,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u55 Z2600 55),Z6690,(R u55 Z2600 55),(R u55 Z2600 55)⟩⟩,⟨⟨(R (R Z321 u8 8) u135 135),Z3862,Z7508,(R (R Z321 u8 8) u135 135)⟩,⟨Z1108,(R (R Z5012 u36 36) u42 42),Z1108,Z1108⟩,⟨(R u101 Z1896 101),Z5956,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R (R Z2777 u38 38) u182 182),Z6824,(R (R Z2777 u38 38) u182 182),(R (R Z2777 u38 38) u182 182)⟩⟩,⟨⟨Z656,Z4408,Z7722,Z656⟩,⟨(R Z1252 u72 72),Z5188,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u37 Z2281 37),Z6234,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z2934 121),Z6950,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z771,(R (R Z4733 u8 8) u72 72),Z771,Z771⟩,⟨(R u85 Z1482 85),(R Z5433 u36 36),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2433,(R Z6462 u104 104),Z2433,Z2433⟩,⟨Z3158,Z7090,Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z88,Z3306,Z7396,Z88⟩,⟨Z985,(R (R Z4855 u8 8) u72 72),Z985,Z985⟩,⟨Z1640,(R Z5771 u36 36),Z1640,Z1640⟩,⟨Z2654,Z6726,Z2654,Z2654⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z3996 u8 8) u72 72),(R Z7545 u104 104),(R u65 Z450 65)⟩,⟨(R u85 Z1130 85),Z5077,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u37 Z1971 37),Z6026,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2803,Z6855,Z2803,Z2803⟩⟩,⟨⟨Z680,Z4508,Z7791,Z680⟩,⟨Z1351,Z5316,Z1351,Z1351⟩,⟨(R u101 Z2322 101),Z6296,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 Z2951 57),(R Z6984 u104 104),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R Z801 u8 8) u144 144),(R (R Z4751 u8 8) u72 72),(R (R Z801 u8 8) u144 144),(R (R Z801 u8 8) u144 144)⟩,⟨Z1512,(R Z5474 u42 42),Z1512,Z1512⟩,⟨Z2449,(R Z6501 u104 104),Z2449,Z2449⟩,⟨Z3184,Z7124,Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3512,Z7433,(R u65 Z130 65)⟩,⟨Z1021,(R (R (R Z4873 u8 8) u42 42) u72 72),Z1021,Z1021⟩,⟨Z1658,(R Z5799 u42 42),Z1658,Z1658⟩,⟨Z2682,Z6767,Z2682,Z2682⟩⟩,⟨⟨(R u91 Z546 91),(R Z4081 u36 36),Z7642,(R u91 Z546 91)⟩,⟨(R u85 Z1176 85),Z5115,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u121 Z2093 121),(R Z6072 u104 104),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u55 Z2862 55),Z6886,(R u55 Z2862 55),(R u55 Z2862 55)⟩⟩,⟨⟨Z706,(R Z4588 u36 36),Z7837,Z706⟩,⟨(R u91 Z1387 91),(R Z5354 u42 42),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2371,Z6333,Z2371,Z2371⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7022,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R Z828 u72 72),(R (R Z4770 u8 8) u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1533,(R Z5588 u36 36),Z1533,Z1533⟩,⟨(R u57 Z2490 57),Z6577,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3206,Z7160,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R Z192 u72 72),Z3718,(R Z7465 u104 104),(R Z192 u72 72)⟩,⟨Z1039,(R (R Z4900 u8 8) u72 72),Z1039,Z1039⟩,⟨(R (R (R Z1866 u98 98) u104 104) u108 108),Z5853,(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z1866 u98 98) u104 104) u108 108)⟩,⟨Z2700,Z6789,Z2700,Z2700⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z4288,Z7678,(R (R Z614 u74 74) u108 108)⟩,⟨Z1219,(R Z5153 u36 36),Z1219,Z1219⟩,⟨Z2214,Z6122,Z2214,Z2214⟩,⟨Z2879,Z6927,Z2879,Z2879⟩⟩,⟨⟨Z739,Z4676,Z739,Z739⟩,⟨(R u91 Z1421 91),(R Z5383 u42 42),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2401,Z6377,Z2401,Z2401⟩,⟨(R Z3102 u108 108),Z7065,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R (R Z907 u2 2) u146 146),(R (R Z4795 u8 8) u72 72),(R (R Z907 u2 2) u146 146),(R (R Z907 u2 2) u146 146)⟩,⟨Z1551,Z5659,Z1551,Z1551⟩,⟨Z2563,(R Z6616 u104 104),Z2563,Z2563⟩,⟨Z3265,(R Z7312 u104 104),Z3265,Z3265⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3289 u192 192),Z7369,(R u65 Z22 65)⟩,⟨Z934,(R (R Z4831 u8 8) u72 72),Z934,Z934⟩,⟨Z1606,(R (R Z5754 u36 36) u42 42),Z1606,Z1606⟩,⟨Z2623,Z6698,Z2623,Z2623⟩⟩,⟨⟨(R Z326 u135 135),Z3875,Z7516,(R Z326 u135 135)⟩,⟨Z1112,(R Z5017 u36 36),Z1112,Z1112⟩,⟨(R u101 (R Z1904 u69 69) 101),Z5974,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2781,Z6830,Z2781,Z2781⟩⟩,⟨⟨(R Z668 u69 69),Z4428,Z7727,(R Z668 u69 69)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5192,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u37 Z2290 37),Z6249,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z2938 121),Z6955,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z775,(R (R Z4738 u8 8) u72 72),Z775,Z775⟩,⟨Z1500,Z5443,Z1500,Z1500⟩,⟨Z2437,Z6471,Z2437,Z2437⟩,⟨Z3172,Z7107,Z3172,Z3172⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3311,(R Z7403 u104 104),(R u1 Z100 1)⟩,⟨Z1002,(R (R (R (R Z4859 u8 8) u36 36) u42 42) u72 72),Z1002,Z1002⟩,⟨Z1646,(R Z5776 u36 36),Z1646,Z1646⟩,⟨Z2662,Z6732,Z2662,Z2662⟩⟩,⟨⟨(R u10 Z471 10),(R (R (R Z4012 u8 8) u36 36) u72 72),Z7556,(R u10 Z471 10)⟩,⟨Z1134,Z5084,Z1134,Z1134⟩,⟨(R u101 Z1995 101),Z6038,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u55 Z2808 55),(R Z6860 u104 104),(R u55 Z2808 55),(R u55 Z2808 55)⟩⟩,⟨⟨(R u10 Z684 10),Z4536,(R Z7804 u104 104),(R u10 Z684 10)⟩,⟨(R Z1357 u74 74),Z5321,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2345,Z6305,Z2345,Z2345⟩,⟨(R u121 Z2974 121),Z6989,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z807,(R (R Z4755 u8 8) u72 72),Z807,Z807⟩,⟨Z1516,Z5491,Z1516,Z1516⟩,⟨(R u44 Z2453 44),Z6509,(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3193,Z7139,Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132),Z3570,Z7439,(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132)⟩,⟨Z1027,(R (R Z4879 u8 8) u72 72),Z1027,Z1027⟩,⟨Z1765,(R Z5805 u42 42),Z1765,Z1765⟩,⟨Z2686,Z6773,Z2686,Z2686⟩⟩,⟨⟨(R u91 Z555 91),Z4129,Z7656,(R u91 Z555 91)⟩,⟨(R u85 Z1186 85),Z5123,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2112,Z6086,Z2112,Z2112⟩,⟨(R u55 Z2866 55),(R Z6893 u104 104),(R u55 Z2866 55),(R u55 Z2866 55)⟩⟩,⟨⟨Z713,(R Z4608 u42 42),Z7845,Z713⟩,⟨(R u91 Z1391 91),Z5362,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2378,Z6340,Z2378,Z2378⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7027,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R (R (R Z4775 u8 8) u42 42) u72 72),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1538,Z5607,Z1538,Z1538⟩,⟨(R u121 Z2519 121),Z6588,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3210,Z7167,Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3780,Z7476,(R u37 (R u1 Z212 1) 37)⟩,⟨(R u85 Z1070 85),Z4908,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R (R (R Z1870 u98 98) u104 104) u108 108),Z5865,(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R (R Z1870 u98 98) u104 104) u108 108)⟩,⟨(R u101 Z2734 101),Z6795,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z618,Z4308,Z7684,Z618⟩,⟨(R (R Z1226 u8 8) u152 152),(R Z5159 u42 42),(R (R Z1226 u8 8) u152 152),(R (R Z1226 u8 8) u152 152)⟩,⟨(R Z2221 u108 108),(R Z6137 u104 104),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z2903,Z6932,Z2903,Z2903⟩⟩,⟨⟨Z753,Z4688,Z753,Z753⟩,⟨(R u91 Z1425 91),Z5399,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2407 u175 175),Z6385,(R Z2407 u175 175),(R Z2407 u175 175)⟩,⟨(R u57 Z3111 57),Z7071,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z911,(R (R Z4802 u8 8) u72 72),Z911,Z911⟩,⟨(R u27 Z1559 27),Z5689,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2578,(R Z6626 u104 104),Z2578,Z2578⟩,⟨Z3269,Z7317,Z3269,Z3269⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3296,(R Z7374 u104 104),(R u65 Z27 65)⟩,⟨(R u27 Z954 27),(R (R (R Z4839 u8 8) u36 36) u72 72),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1626,(R (R Z5758 u36 36) u42 42),Z1626,Z1626⟩,⟨(R Z2642 u119 119),Z6715,(R Z2642 u119 119),(R Z2642 u119 119)⟩⟩,⟨⟨(R (R Z350 u69 69) u72 72),Z3880,(R Z7531 u104 104),(R (R Z350 u69 69) u72 72)⟩,⟨(R u85 Z1122 85),(R Z5023 u42 42),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R (R Z1957 u98 98) u104 104),(R Z5997 u104 104),(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,⟨Z2792,Z6835,Z2792,Z2792⟩⟩,⟨⟨(R u10 Z672 10),Z4456,(R Z7772 u104 104),(R u10 Z672 10)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z5268 u36 36) u42 42),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2304 101),(R Z6264 u104 104),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2942 121),Z6973,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z780,(R (R (R Z4742 u8 8) u42 42) u72 72),Z780,Z780⟩,⟨Z1504,Z5459,Z1504,Z1504⟩,⟨(R u44 Z2441 44),Z6476,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3176,Z7113,Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3315,Z7408,(R u65 Z115 65)⟩,⟨Z1011,(R (R (R Z4864 u8 8) u36 36) u72 72),Z1011,Z1011⟩,⟨Z1650,(R Z5783 u36 36),Z1650,Z1650⟩,⟨(R (R Z2673 u36 36) u180 180),Z6737,(R (R Z2673 u36 36) u180 180),(R (R Z2673 u36 36) u180 180)⟩⟩,⟨⟨(R (R (R u10 (R Z484 u2 2) 10) u42 42) u138 138),(R (R Z4028 u8 8) u72 72),Z7563,(R (R (R u10 (R Z484 u2 2) 10) u42 42) u138 138)⟩,⟨Z1138,Z5089,Z1138,Z1138⟩,⟨(R (R (R Z2032 u36 36) u38 38) u168 168),Z6054,(R (R (R Z2032 u36 36) u38 38) u168 168),(R (R (R Z2032 u36 36) u38 38) u168 168)⟩,⟨(R u55 Z2815 55),Z6871,(R u55 Z2815 55),(R u55 Z2815 55)⟩⟩,⟨⟨(R u10 Z688 10),(R (R Z4556 u36 36) u42 42),(R Z7809 u104 104),(R u10 Z688 10)⟩,⟨(R u91 Z1378 91),Z5340,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R (R (R Z2354 u38 38) u42 42) u174 174),Z6316,(R (R (R Z2354 u38 38) u42 42) u174 174),(R (R (R Z2354 u38 38) u42 42) u174 174)⟩,⟨(R u121 Z2978 121),Z7005,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z815,(R (R (R Z4759 u8 8) u42 42) u72 72),Z815,Z815⟩,⟨Z1520,Z5495,Z1520,Z1520⟩,⟨Z2465,Z6518,Z2465,Z2465⟩,⟨Z3198,Z7144,Z3198,Z3198⟩⟩⟩,⟨⟨⟨Z177,Z3591,(R Z7453 u104 104),Z177⟩,⟨Z1031,(R (R Z4885 u8 8) u72 72),Z1031,Z1031⟩,⟨Z1799,Z5824,Z1799,Z1799⟩,⟨Z2690,Z6778,Z2690,Z2690⟩⟩,⟨⟨(R u10 Z576 10),Z4180,(R Z7662 u104 104),(R u10 Z576 10)⟩,⟨Z1202,(R Z5139 u42 42),Z1202,Z1202⟩,⟨(R (R (R Z2167 u74 74) u98 98) u108 108),Z6098,(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R (R Z2167 u74 74) u98 98) u108 108)⟩,⟨Z2870,Z6898,Z2870,Z2870⟩⟩,⟨⟨(R Z720 u74 74),Z4640,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u27 Z1396 27),Z5371,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2382,Z6358,Z2382,Z2382⟩,⟨(R u44 Z3072 44),Z7033,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨Z883,(R (R Z4780 u8 8) u72 72),Z883,Z883⟩,⟨Z1543,(R Z5618 u42 42),Z1543,Z1543⟩,⟨Z2537,(R Z6605 u104 104),Z2537,Z2537⟩,⟨Z3240,Z7295,Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u38 38) u134 134),Z3835,Z7482,(R (R (R Z272 u2 2) u38 38) u134 134)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z4914,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u37 Z1885 37),Z5890,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2753,Z6801,Z2753,Z2753⟩⟩,⟨⟨(R Z640 u141 141),(R Z4332 u36 36),(R Z7706 u104 104),(R Z640 u141 141)⟩,⟨Z1236,Z5171,Z1236,Z1236⟩,⟨(R u44 Z2233 44),Z6146,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R (R Z2910 u104 104) u119 119),(R Z6938 u104 104),(R (R Z2910 u104 104) u119 119),(R (R Z2910 u104 104) u119 119)⟩⟩,⟨⟨Z758,Z4704,Z758,Z758⟩,⟨(R u91 Z1429 91),Z5414,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2416,Z6392,Z2416,Z2416⟩,⟨(R u121 Z3132 121),Z7077,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z920,(R (R Z4809 u8 8) u72 72),Z920,Z920⟩,⟨(R u27 Z1570 27),(R Z5721 u42 42),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2588 u98 98),Z6657,(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3273,Z7337,Z3273,Z3273⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3300,Z7385,(R (R u65 Z34 65) u69 69)⟩,⟨(R u91 Z973 91),(R (R Z4846 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1631,(R Z5764 u36 36),Z1631,Z1631⟩,⟨Z2647,Z6720,Z2647,Z2647⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R (R Z3980 u8 8) u72 72),(R Z7540 u104 104),(R u10 (R u1 Z411 1) 10)⟩,⟨(R u85 Z1126 85),Z5062,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u55 (R u37 Z1961 37) 55),Z6006,(R u55 (R u37 Z1961 37) 55),(R u55 (R u37 Z1961 37) 55)⟩,⟨Z2799,Z6850,Z2799,Z2799⟩⟩,⟨⟨(R u10 Z676 10),Z4472,Z7784,(R u10 Z676 10)⟩,⟨(R u10 Z1324 10),Z5297,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R u101 Z2313 101),Z6277,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z2946,Z6978,Z2946,Z2946⟩⟩,⟨⟨Z793,(R (R Z4747 u8 8) u72 72),Z793,Z793⟩,⟨Z1508,(R Z5467 u36 36),Z1508,Z1508⟩,⟨Z2445,Z6484,Z2445,Z2445⟩,⟨Z3180,Z7119,Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3465,Z7428,(R u65 Z125 65)⟩,⟨Z1015,(R (R (R Z4868 u8 8) u42 42) u72 72),Z1015,Z1015⟩,⟨Z1654,(R Z5790 u42 42),Z1654,Z1654⟩,⟨Z2678,Z6745,Z2678,Z2678⟩⟩,⟨⟨(R u27 Z522 27),(R (R Z4044 u8 8) u72 72),Z7637,(R u27 Z522 27)⟩,⟨Z1147,Z5098,Z1147,Z1147⟩,⟨(R (R (R Z2036 u8 8) u36 36) u168 168),Z6068,(R (R (R Z2036 u8 8) u36 36) u168 168),(R (R (R Z2036 u8 8) u36 36) u168 168)⟩,⟨(R (R u55 Z2830 55) u183 183),Z6877,(R (R u55 Z2830 55) u183 183),(R (R u55 Z2830 55) u183 183)⟩⟩,⟨⟨Z699,(R Z4572 u36 36),(R Z7816 u104 104),Z699⟩,⟨(R u91 Z1382 91),Z5349,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2365,Z6325,Z2365,Z2365⟩,⟨(R u121 Z2982 121),(R Z7011 u104 104),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z824 u72 72),(R (R Z4765 u8 8) u72 72),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1529,Z5507,Z1529,Z1529⟩,⟨(R (R Z2483 u104 104) u108 108),Z6532,(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨Z3202,(R Z7149 u104 104),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3615,Z7460,(R Z188 u72 72)⟩,⟨Z1035,(R (R Z4890 u8 8) u72 72),Z1035,Z1035⟩,⟨Z1815,Z5849,Z1815,Z1815⟩,⟨Z2695,Z6784,Z2695,Z2695⟩⟩,⟨⟨Z596,Z4244,Z7673,Z596⟩,⟨Z1210,(R (R Z5148 u36 36) u42 42),Z1210,Z1210⟩,⟨(R u44 Z2172 44),Z6110,(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨Z2874,Z6920,Z2874,Z2874⟩⟩,⟨⟨Z724,Z4660,Z724,Z724⟩,⟨(R u27 Z1401 27),(R Z5377 u36 36),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2389,(R Z6369 u104 104),Z2389,Z2389⟩,⟨Z3096,Z7056,Z3096,Z3096⟩⟩,⟨⟨Z896,(R (R Z4784 u8 8) u72 72),Z896,Z896⟩,⟨Z1547,Z5637,Z1547,Z1547⟩,⟨Z2554,(R Z6609 u104 104),Z2554,Z2554⟩,⟨Z3260,Z7301,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),Z3858,Z7501,(R (R Z297 u69 69) u72 72)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R Z4957 u42 42),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u101 Z1891 101),(R Z5922 u104 104),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2768,Z6818,Z2768,Z2768⟩⟩,⟨⟨Z645,Z4364,(R Z7711 u104 104),Z645⟩,⟨(R Z1248 u72 72),Z5177,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R (R u44 (R (R Z2247 u36 36) u42 42) 44) u172 172),Z6158,(R (R u44 (R (R Z2247 u36 36) u42 42) 44) u172 172),(R (R u44 (R (R Z2247 u36 36) u42 42) 44) u172 172)⟩,⟨(R u121 Z2930 121),Z6943,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z764,Z4720,Z764,Z764⟩,⟨(R Z1469 u21 21),(R Z5421 u36 36),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2429,Z6450,Z2429,Z2429⟩,⟨(R u121 Z3143 121),Z7083,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z925,(R (R Z4815 u8 8) u72 72),Z925,Z925⟩,⟨(R u91 Z1585 91),Z5736,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2592 u98 98),Z6669,(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3277,Z7342,Z3277,Z3277⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39588 ok39588)
