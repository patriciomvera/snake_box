import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1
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
private def s38418 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260709) (lf 8191201133424225517600) (lf 57349)) (node (lf 55528357437477) (lf 963886881576763476) (lf 55528357437477) (lf 55528357437477)) (node (lf 5436465223) (lf 1112518859460280328) (lf 5436465223) (lf 5436465223)) (node (lf 128108608659657) (lf 720654015100354574) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 9740061028098481635332) (lf 3162451) (lf 882808885621522474) (lf 9740061028098481635332)) (node (lf 1466515) (lf 8264952076524132401176) (lf 1466515) (lf 1466515)) (node (lf 103367511432038389123694614) (lf 98415820488718) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2056437) (lf 1044938477039059004) (lf 2056437) (lf 2056437))) (node (node (lf 10671562903) (lf 3408255) (lf 8191345275000580702288) (lf 10671562903)) (node (lf 33539064438813) (lf 1134993975837818910) (lf 33539064438813) (lf 33539064438813)) (node (lf 8265136760400524181660) (lf 1071971072536854608) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 16980599019) (lf 738668407033200654) (lf 16980599019) (lf 16980599019))) (node (node (lf 1302559) (lf 136348770959400) (lf 1302559) (lf 1302559)) (node (lf 125908377247941) (lf 1144024268998164538) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369789603) (lf 9445453616455050592264) (lf 15369789603) (lf 15369789603)) (node (lf 70926889590881) (lf 7674566195271317061658) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 1597573) (lf 3391797) (lf 8707800039481580060704) (lf 1597573)) (node (lf 125356406513796) (lf 1035953271707844708) (lf 125356406513796) (lf 125356406513796)) (node (lf 14966972559) (lf 135800693030948) (lf 14966972559) (lf 14966972559)) (node (lf 16040943843) (lf 846761401736724506) (lf 16040943843) (lf 16040943843))) (node (node (lf 9961593097067773902854) (lf 3293533) (lf 1044956066809085994) (lf 9961593097067773902854)) (node (lf 1564857) (lf 1026930676404617240) (lf 1564857) (lf 1564857)) (node (lf 8120868889) (lf 1062927584633184270) (lf 8120868889) (lf 8120868889)) (node (lf 8121131109) (lf 1062958373106712646) (lf 8121131109) (lf 8121131109))) (node (node (lf 828750302635278472) (lf 954870333587488792) (lf 8781713149551467921500) (lf 828750302635278472)) (node (lf 103916399665309) (lf 109963242799148) (lf 103916399665309) (lf 103916399665309)) (node (lf 140202833862871) (lf 846753704886894600) (lf 140202833862871) (lf 140202833862871)) (node (lf 70926889492573) (lf 1044913185855193102) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 122606352326799) (lf 13423370286) (lf 122606352326799) (lf 122606352326799)) (node (lf 114912455614661) (lf 1117015866312949856) (lf 114912455614661) (lf 114912455614661)) (node (lf 59930162274341) (lf 999873890375516168) (lf 59930162274341) (lf 59930162274341)) (node (lf 17249018081) (lf 7231970438291049119770) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 303109) (lf 3195197) (lf 9445804910420125663264) (lf 303109)) (node (lf 89464347826474012186542088) (lf 900805697581842456) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 6107619411) (lf 135803645821008) (lf 6107619411) (lf 6107619411)) (node (lf 1135037413930598604) (lf 990879888347725856) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 1155209) (lf 3539303) (lf 8707800054874742849596) (lf 1155209)) (node (lf 8120639541) (lf 9298167903037351002136) (lf 8120639541) (lf 8120639541)) (node (lf 6107586587) (lf 1112497970349654048) (lf 6107586587) (lf 6107586587)) (node (lf 16443547861) (lf 1071978766501003358) (lf 16443547861) (lf 16443547861))) (node (node (lf 102814874558611) (lf 878304192388087836) (lf 102814874558611) (lf 102814874558611)) (node (lf 4228243487) (lf 139651399532588) (lf 4228243487) (lf 4228243487)) (node (lf 6510338129) (lf 7305550239107557474312) (lf 6510338129) (lf 6510338129)) (node (lf 139104664527069) (lf 8191237152325639897102) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 53328528793629) (lf 107214866481210) (lf 53328528793629) (lf 53328528793629)) (node (lf 745551) (lf 9372063005305799114848) (lf 745551) (lf 745551)) (node (lf 8707908163813707907236) (lf 8560172030501967134728) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3326217) (lf 8191291202118238208026) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2617368583) (lf 3227975) (lf 8781541981979301953572) (lf 2617368583)) (node (lf 61026049810471) (lf 1143997876691861528) (lf 61026049810471) (lf 61026049810471)) (node (lf 6241820741) (lf 130851279847475) (lf 6241820741) (lf 6241820741)) (node (lf 17248936169) (lf 1153011673956614180) (lf 17248936169) (lf 17248936169))) (node (node (lf 5704687635) (lf 3424627) (lf 8560280149878373056580) (lf 5704687635)) (node (lf 94905178124558541550665754) (lf 810733699129049116) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12839492374438441861204) (lf 936852081955274803) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 8658034745) (lf 8191048001141289992206) (lf 8658034745) (lf 8658034745))) (node (node (lf 51131384602653) (lf 837756396606275614) (lf 51131384602653) (lf 51131384602653)) (node (lf 565315) (lf 1008905279020466228) (lf 565315) (lf 565315)) (node (lf 123710025212113) (lf 8191047997842755108872) (lf 123710025212113) (lf 123710025212113)) (node (lf 141304358985967) (lf 9445669792535699652622) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 15100813471) (lf 136348770959424) (lf 15100813471) (lf 15100813471)) (node (lf 1794243) (lf 1112477078017802248) (lf 1794243) (lf 1794243)) (node (lf 131407143526599) (lf 8191345235418162102280) (lf 131407143526599) (lf 131407143526599)) (node (lf 3244315) (lf 7674584212968361459744) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 155655) (lf 3408169) (lf 9445579730438756728864) (lf 155655)) (node (lf 88255274414894044227608610) (lf 1135023667417153620) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 6375989319) (lf 78074721787918) (lf 6375989319) (lf 6375989319)) (node (lf 15638241481) (lf 882783601685987342) (lf 15638241481) (lf 15638241481))) (node (node (lf 13490004101) (lf 3211609) (lf 936856480001851434) (lf 13490004101)) (node (lf 4094074917) (lf 900822190256504856) (lf 4094074917) (lf 4094074917)) (node (lf 1108007568553951382) (lf 882783596854009870) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056439) (lf 891820487754694724) (lf 2056439) (lf 2056439))) (node (node (lf 14429642899) (lf 3211649) (lf 9445723872015111913552) (lf 14429642899)) (node (lf 35738221977629) (lf 3087368232) (lf 35738221977629) (lf 35738221977629)) (node (lf 9298167940976408625308) (lf 1153057309057876060) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 17114816699) (lf 7674584203072756809742) (lf 17114816699) (lf 17114816699))) (node (node (lf 52229017165851) (lf 13086605356) (lf 52229017165851) (lf 52229017165851)) (node (lf 8412670170696942895236) (lf 136352864600128) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8634112179769926238370) (lf 7305649318299359805448) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 14167680482238421467232) (lf 7305649328194964455450) (lf 14167680482238421467232) (lf 14167680482238421467232)))) (node (node (node (lf 1597575) (lf 3359031) (lf 8560280130087163756576) (lf 1597575)) (node (lf 3154436131) (lf 1117019164512288870) (lf 3154436131) (lf 3154436131)) (node (lf 184724396580942) (lf 103366106644540) (lf 184724396580942) (lf 184724396580942)) (node (lf 59930565189677) (lf 990876589812842522) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 10671480967) (lf 3244383) (lf 7305793462074738245692) (lf 10671480967)) (node (lf 1564851) (lf 1144024266716463128) (lf 1564851) (lf 1564851)) (node (lf 12691900407449786155032) (lf 1071934784022142990) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 8389566549) (lf 999913475881549904) (lf 8389566549) (lf 8389566549))) (node (node (lf 101165808427144) (lf 1008913529116033048) (lf 101165808427144) (lf 101165808427144)) (node (lf 138551150198964) (lf 1135006070465789996) (lf 138551150198964) (lf 138551150198964)) (node (lf 140202699579551) (lf 990868892963012616) (lf 140202699579551) (lf 140202699579551)) (node (lf 68727329366077) (lf 7231970431693979353102) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 122606218076303) (lf 125357412614190) (lf 122606218076303) (lf 122606218076303)) (node (lf 114912455614601) (lf 1117018065336205412) (lf 114912455614601) (lf 114912455614601)) (node (lf 128108474425509) (lf 7231970428395444469768) (lf 128108474425509) (lf 128108474425509)) (node (lf 3227907) (lf 8781496940485470027802) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11074084997) (lf 3375425) (lf 1153011673150603300) (lf 11074084997)) (node (lf 58827026571307) (lf 9150287705672744402968) (lf 58827026571307) (lf 58827026571307)) (node (lf 14698586323) (lf 122055186694195) (lf 14698586323) (lf 14698586323)) (node (lf 13503584176538450182222) (lf 1071944681640542240) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 1712269) (lf 3244397) (lf 9445795918614033694780) (lf 1712269)) (node (lf 8120639529) (lf 9150620972045170425880) (lf 8120639529) (lf 8120639529)) (node (lf 14832853203) (lf 999897534305124384) (lf 14832853203) (lf 14832853203)) (node (lf 991351) (lf 1153049057351958632) (lf 991351) (lf 991351))) (node (node (lf 8043618172539944263818) (lf 954870333855924252) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 17114325179) (lf 1135043453861691436) (lf 17114325179) (lf 17114325179)) (node (lf 53332689952801) (lf 8559928836122088685576) (lf 53332689952801) (lf 53332689952801)) (node (lf 9445872513900345131228) (lf 9445615749340171108366) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 35736342732825) (lf 1116994971498381370) (lf 35736342732825) (lf 35736342732825)) (node (lf 876611) (lf 98415687041032) (lf 876611) (lf 876611)) (node (lf 1892455) (lf 7674737322161552801800) (lf 1892455) (lf 1892455)) (node (lf 3260687) (lf 9445669799132769419290) (lf 3260687) (lf 3260687)))) (node (node (node (lf 13355786375) (lf 3162443) (lf 8781587017975575740452) (lf 13355786375)) (node (lf 61026049777679) (lf 954846689523761176) (lf 61026049777679) (lf 61026049777679)) (node (lf 120960574963908) (lf 140749501988992) (lf 120960574963908) (lf 120960574963908)) (node (lf 1958097) (lf 114358605185066) (lf 1958097) (lf 1958097))) (node (node (lf 5704687645) (lf 3375481) (lf 8560289157077627813956) (lf 5704687645)) (node (lf 1126004373065261234) (lf 837755296893321244) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 12839492374438441811996) (lf 999902483382517820) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 9445854497302812360888) (lf 6051252710184853962766) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 121506840682651) (lf 954849991749959710) (lf 121506840682651) (lf 121506840682651)) (node (lf 1614019) (lf 1008916279774150708) (lf 1614019) (lf 1614019)) (node (lf 141302345490593) (lf 9445426594857286320136) (lf 141302345490593) (lf 141302345490593)) (node (lf 9445881521099734106334) (lf 8781641049076476379150) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 15100813465) (lf 139651063988288) (lf 15100813465) (lf 15100813465)) (node (lf 1925259) (lf 846775145363636232) (lf 1925259) (lf 1925259)) (node (lf 9076870067985174806694) (lf 9445723832432693313544) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3490077) (lf 8707601881097975398432) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 286739) (lf 3195179) (lf 8707745996286051516448) (lf 286739)) (node (lf 88255274414894044227608580) (lf 1135024766928781398) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 6375989263) (lf 84671791554586) (lf 6375989263) (lf 6375989263)) (node (lf 7449976939) (lf 999877191997833230) (lf 7449976939) (lf 7449976939))) (node (node (lf 221195) (lf 3440987) (lf 1062957271447273514) (lf 221195)) (node (lf 134702859460773) (lf 9150422813661565763608) (lf 134702859460773) (lf 134702859460773)) (node (lf 6510272597) (lf 891790799531458574) (lf 6510272597) (lf 6510272597)) (node (lf 2056419) (lf 1044942875085570116) (lf 2056419) (lf 2056419))) (node (node (lf 18143619768329) (lf 878287699444989976) (lf 9445795929609149972560) (lf 18143619768329)) (node (lf 68723839311901) (lf 954862082686615592) (lf 68723839311901) (lf 68723839311901)) (node (lf 69825498701855) (lf 1062977067421630568) (lf 69825498701855) (lf 69825498701855)) (node (lf 2072701) (lf 8707601871202370748430) (lf 2072701) (lf 2072701))) (node (node (lf 52228882915343) (lf 13423370284) (lf 52228882915343) (lf 52228882915343)) (node (lf 12027664488512300269574) (lf 1144037459110920256) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 59930162520101) (lf 8560027915313891016712) (lf 59930162520101) (lf 59930162520101)) (node (lf 141304359002361) (lf 8781388854094412939290) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 1335443) (lf 3522871) (lf 8707863089876363362336) (lf 1335443)) (node (lf 22542605918217) (lf 1144050654123114616) (lf 22542605918217) (lf 22542605918217)) (node (lf 22549364817) (lf 135802840514628) (lf 22549364817) (lf 22549364817)) (node (lf 1639378441399517228) (lf 1071941383105658906) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 1171597) (lf 3514795) (lf 8707746011679214305340) (lf 1171597)) (node (lf 1564823) (lf 9298113859841822457880) (lf 1564823) (lf 1564823)) (node (lf 1794139) (lf 98416625795098) (lf 1794139) (lf 1794139)) (node (lf 7852433461) (lf 1153035863212425296) (lf 7852433461) (lf 7852433461))) (node (node (lf 50031738707987) (lf 1116999920173121560) (lf 50031738707987) (lf 50031738707987)) (node (lf 138551150149788) (lf 123151745286188) (lf 138551150149788) (lf 138551150149788)) (node (lf 9371954918371161129118) (lf 1071933686255829000) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 141304224768189) (lf 8191201123528620867598) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 7010483411371519295630) (lf 107214463828020) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 128106595131529) (lf 1135043458961997944) (lf 128106595131529) (lf 128106595131529)) (node (lf 134705812644037) (lf 8191201120230085984264) (lf 134705812644037) (lf 134705812644037)) (node (lf 3326211) (lf 8707745992987516633114) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13221798021) (lf 3547567) (lf 8707709969688055742500) (lf 13221798021)) (node (lf 90068884532267570048622602) (lf 9150296712871999160344) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 8043744303020015894674) (lf 127552744914995) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 17114718443) (lf 882795696313892900) (lf 17114718443) (lf 17114718443))) (node (node (lf 936836692953890952) (lf 3211631) (lf 8781541999571487998020) (lf 936836692953890952)) (node (lf 16711622809) (lf 900806797361922076) (lf 16711622809) (lf 16711622809)) (node (lf 16846151899) (lf 1153019921635999776) (lf 16846151899) (lf 16846151899)) (node (lf 2040055) (lf 5903651735997144842254) (lf 2040055) (lf 2040055))) (node (node (lf 2214830107) (lf 1116999920441557020) (lf 2214830107) (lf 2214830107)) (node (lf 70922862567457) (lf 13422297134) (lf 70922862567457) (lf 70922862567457)) (node (lf 6510321697) (lf 5903651732698609958920) (lf 6510321697) (lf 6510321697)) (node (lf 9445872510601273245884) (lf 8707754993589701623822) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 10625756950164884652056) (lf 1144021520219095098) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1679555) (lf 806222407751811080) (lf 1679555) (lf 1679555)) (node (lf 61029942616103) (lf 8781541966586139164680) (lf 61029942616103) (lf 61029942616103)) (node (lf 3195157) (lf 8707863086577828479002) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13355901063) (lf 3293515) (lf 8781641061171104284708) (lf 13355901063)) (node (lf 11142328850567594819598) (lf 1134990677302935576) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 134155184283844) (lf 693632415926796302) (lf 134155184283844) (lf 134155184283844)) (node (lf 2105581) (lf 129751768203306) (lf 2105581) (lf 2105581))) (node (node (lf 10182981059645284696068) (lf 3539321) (lf 8781713136357328388164) (lf 10182981059645284696068)) (node (lf 1548349) (lf 1026906483658850332) (lf 1548349) (lf 1548349)) (node (lf 139103322218709) (lf 1112516664463523908) (lf 139103322218709) (lf 139103322218709)) (node (lf 2056315) (lf 7305631307199385174030) (lf 2056315) (lf 2056315))) (node (node (lf 103914654638221) (lf 1116999920575774750) (lf 103914654638221) (lf 103914654638221)) (node (lf 1613893) (lf 8412670159695316156468) (lf 1613893) (lf 1613893)) (node (lf 9445746397716005126304) (lf 7231844327605877866504) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 9408965512754617893054) (lf 8781650056275731136526) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 2886000675) (lf 123158725681248) (lf 2886000675) (lf 2886000675)) (node (lf 14832738501) (lf 936847137911209992) (lf 14832738501) (lf 14832738501)) (node (lf 66527500754985) (lf 9445732839631948070920) (lf 66527500754985) (lf 66527500754985)) (node (lf 3178785) (lf 936836688792338464) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 1106053) (lf 3408175) (lf 9445624766435030515744) (lf 1106053)) (node (lf 125356406513826) (lf 1117015865977405536) (lf 125356406513826) (lf 125356406513826)) (node (lf 14966972615) (lf 87970326437920) (lf 14966972615) (lf 14966972615)) (node (lf 8255266859) (lf 1152999579328708622) (lf 8255266859) (lf 8255266859))) (node (node (lf 1269899) (lf 3178845) (lf 999913472794427434) (lf 1269899)) (node (lf 1098981675319574692) (lf 1008889885857677336) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 6510272537) (lf 990890333842407438) (lf 6510272537) (lf 6510272537)) (node (lf 1859763) (lf 936857583540109382) (lf 1859763) (lf 1859763))) (node (node (lf 204809) (lf 878300893584719896) (lf 9445732885811436437596) (lf 204809)) (node (lf 68723570745373) (lf 136352864600104) (lf 68723570745373) (lf 68723570745373)) (node (lf 105785658228184424664186958) (lf 693631317556019208) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 68727732019261) (lf 891790796242894862) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 86441664369572064459407374) (lf 136352529055788) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 7896134315035445444742) (lf 1135024767264325718) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 64328477483045) (lf 882780298319052808) (lf 64328477483045) (lf 64328477483045)) (node (lf 17249067233) (lf 936833390257455130) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 1089541) (lf 3473723) (lf 8781695102167609573408) (lf 1089541)) (node (lf 57727112224777) (lf 702645107706527768) (lf 57727112224777) (lf 57727112224777)) (node (lf 1712329) (lf 135802974732358) (lf 1712329) (lf 1712329)) (node (lf 16980484331) (lf 846764700271607840) (lf 16980484331) (lf 16980484331))) (node (node (lf 14026924169) (lf 3375461) (lf 8781541995173441486908) (lf 14026924169)) (node (lf 9076653869361316282518) (lf 9298122867041077215256) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 6241869851) (lf 999897533902471194) (lf 6241869851) (lf 6241869851)) (node (lf 16712114357) (lf 1071977666989375580) (lf 16712114357) (lf 16712114357))) (node (node (lf 85232590957988797898440714) (lf 711654512359882780) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 8523358271) (lf 123158724870188) (lf 8523358271) (lf 8523358271)) (node (lf 6510338141) (lf 6051171642093026263048) (lf 6510338141) (lf 6510338141)) (node (lf 141304224719069) (lf 9445579720543152078862) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 8191210140627843072142) (lf 1026927929504596020) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1044945627757707400) (lf 9150548947436481200212) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 130307497435301) (lf 9445579717244617195528) (lf 130307497435301) (lf 130307497435301)) (node (lf 3211529) (lf 8560181047596826542106) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1543577607) (lf 3260741) (lf 8191237164420267802660) (lf 1543577607)) (node (lf 59926403964965) (lf 109961363652632) (lf 59926403964965) (lf 59926403964965)) (node (lf 7852499029) (lf 129751768203315) (lf 7852499029) (lf 7852499029)) (node (lf 1144045712696983758) (lf 999889286625738788) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 679955) (lf 3342703) (lf 8707800059272789360708) (lf 679955)) (node (lf 33539064422427) (lf 837755296490553372) (lf 33539064422427) (lf 33539064422427)) (node (lf 1810525) (lf 1112518861339328548) (lf 1810525) (lf 1810525)) (node (lf 2039929) (lf 7231817309306648477710) (lf 2039929) (lf 2039929))) (node (node (lf 6241361947) (lf 107212987269150) (lf 6241361947) (lf 6241361947)) (node (lf 96718788228421268288241696) (lf 1117015860944044078) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 8657838161) (lf 7231817306008113594376) (lf 8657838161) (lf 8657838161)) (node (lf 69827243663455) (lf 8191291195521168441358) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 10625756967207516209176) (lf 123154631229504) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 1695939) (lf 1112473779482869768) (lf 1695939) (lf 1695939)) (node (lf 131407277777123) (lf 8560226073697495678984) (lf 131407277777123) (lf 131407277777123)) (node (lf 3326229) (lf 9445795899922336022554) (lf 3326229) (lf 3326229)))) (node (node (node (lf 22541666164743) (lf 3244369) (lf 8781695104366632828964) (lf 22541666164743)) (node (lf 417811) (lf 6862999526919656341528) (lf 417811) (lf 417811)) (node (lf 6376054855) (lf 738668407637180430) (lf 6376054855) (lf 6376054855)) (node (lf 2105553) (lf 891816089708183612) (lf 2105553) (lf 2105553))) (node (node (lf 2080579607) (lf 3391869) (lf 8781641079862801956934) (lf 2080579607)) (node (lf 68723839311931) (lf 1117002669220626460) (lf 68723839311931) (lf 68723839311931)) (node (lf 139103322218653) (lf 1062958375723958342) (lf 139103322218653) (lf 139103322218653)) (node (lf 8523833435) (lf 8560009904213916385294) (lf 8523833435) (lf 8523833435))) (node (node (lf 846764701413228684) (lf 13086752808) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 11953940565910645915652) (lf 1008908577555349562) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7181492323) (lf 8191075019440519381000) (lf 7181492323) (lf 7181492323)) (node (lf 70927023841345) (lf 8781713106670514438158) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 1017911383462019235) (lf 136352865214584) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 14832738445) (lf 990866692798906376) (lf 14832738445) (lf 14832738445)) (node (lf 1621361843598311464) (lf 8781713103371979554824) (lf 1621361843598311464) (lf 1621361843598311464)) (node (lf 3293473) (lf 1153009474127347744) (lf 3293473) (lf 3293473)))))) (node (node (node (node (node (lf 155653) (lf 3309861) (lf 8560136014899087638560) (lf 155653)) (node (lf 55528894308389) (lf 1008922877850550356) (lf 55528894308389) (lf 55528894308389)) (node (lf 6376005711) (lf 1071931485487259656) (lf 6376005711) (lf 6376005711)) (node (lf 16712016103) (lf 738668413609869326) (lf 16712016103) (lf 16712016103))) (node (node (lf 1188972293469052932) (lf 3408215) (lf 891816085010481194) (lf 1188972293469052932)) (node (lf 1482805) (lf 9150395792063801491480) (lf 1482805) (lf 1482805)) (node (lf 122609976631495) (lf 135799215833102) (lf 122609976631495) (lf 122609976631495)) (node (lf 2007267) (lf 1062952875548573756) (lf 2007267) (lf 2007267))) (node (node (lf 10268893319) (lf 3441023) (lf 8560280156475442823248) (lf 10268893319)) (node (lf 68723570860077) (lf 900822190659158046) (lf 68723570860077) (lf 68723570860077)) (node (lf 9298167940976811344028) (lf 1153035865829670992) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 16980599003) (lf 6936714440123032567822) (lf 16980599003) (lf 16980599003))) (node (node (lf 18144022454295) (lf 136352529055784) (lf 18144022454295) (lf 18144022454295)) (node (lf 8412670172896167502018) (lf 9150593969139103825978) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15772475619) (lf 738665108498317320) (lf 15772475619) (lf 15772475619)) (node (lf 70926889590849) (lf 8707583863400931000346) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 1138823) (lf 3424565) (lf 8781587015776552484896) (lf 1138823)) (node (lf 1368103) (lf 1117018065000661092) (lf 1368103) (lf 1368103)) (node (lf 16040714383) (lf 9395658794) (lf 16040714383) (lf 16040714383)) (node (lf 16846282987) (lf 882790198755754010) (lf 16846282987) (lf 16846282987))) (node (node (lf 9961593105863866925062) (lf 3342685) (lf 1062970465587003434) (lf 9961593105863866925062)) (node (lf 1515687) (lf 1035937875659374616) (lf 1515687) (lf 1515687)) (node (lf 8120967193) (lf 1062947927880466446) (lf 8120967193) (lf 8120967193)) (node (lf 8121131093) (lf 1071965572361470022) (lf 8121131093) (lf 8121131093))) (node (node (lf 87971199107208) (lf 963877532842246168) (lf 9445795936206219739228) (lf 87971199107208)) (node (lf 139100906021045) (lf 954862082686615596) (lf 139100906021045) (lf 139100906021045)) (node (lf 123710025162911) (lf 882782501905924104) (lf 123710025162911) (lf 123710025162911)) (node (lf 70926889492541) (lf 1062927584633110542) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 122608365609119) (lf 117657073008686) (lf 122608365609119) (lf 122608365609119)) (node (lf 128106595147973) (lf 1135030264822464608) (lf 128106595147973) (lf 128106595147973)) (node (lf 107598678076773038304280612) (lf 1044909887320309768) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 1157564759124410592) (lf 7674692296060883664922) (lf 1157564759124410592) (lf 1157564759124410592)))) (node (node (node (lf 565253) (lf 3244349) (lf 882795691481841700) (lf 565253)) (node (lf 10920940896786378440712) (lf 7822122132363240767512) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 6107586579) (lf 120955675050035) (lf 6107586579) (lf 6107586579)) (node (lf 1957999) (lf 999887087602483232) (lf 1957999) (lf 1957999))) (node (node (lf 14026907785) (lf 3309929) (lf 8781587031169715273788) (lf 14026907785)) (node (lf 4362543145) (lf 9371954879332323426328) (lf 4362543145) (lf 4362543145)) (node (lf 8255135771) (lf 936847139521822752) (lf 8255135771) (lf 8255135771)) (node (lf 16443547829) (lf 1153043559793819742) (lf 16443547829) (lf 16443547829))) (node (node (lf 102815008776339) (lf 107212853215260) (lf 102815008776339) (lf 102815008776339)) (node (lf 8523341871) (lf 1135030259721961516) (lf 8523341871) (lf 8523341871)) (node (lf 8657838175) (lf 7674485120582419595272) (lf 8657838175) (lf 8657838175)) (node (lf 139104664527037) (lf 8560172033800502018062) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 35736342749209) (lf 109963645575226) (lf 35736342749209) (lf 35736342749209)) (node (lf 876623) (lf 9372081019704308629600) (lf 876623) (lf 876623)) (node (lf 9003056068993060733092) (lf 8707745983091911983112) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3162383) (lf 8560226083593100328986) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4764852231) (lf 3260743) (lf 8117504231320823922724) (lf 4764852231)) (node (lf 34637770743823) (lf 810731499300421656) (lf 34637770743823) (lf 34637770743823)) (node (lf 121510330785989) (lf 130853897338990) (lf 121510330785989) (lf 121510330785989)) (node (lf 1958121) (lf 103363488743466) (lf 1958121) (lf 1958121))) (node (node (lf 3557007385) (lf 3506547) (lf 8707854102468317904964) (lf 3557007385)) (node (lf 105016045559963) (lf 900818891990007836) (lf 105016045559963) (lf 105016045559963)) (node (lf 12839366271999406669852) (lf 936852088599216188) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 8121032761) (lf 8559982882616152113166) (lf 8121032761) (lf 8121032761))) (node (node (lf 6241624093) (lf 878304192522305566) (lf 6241624093) (lf 6241624093)) (node (lf 581699) (lf 1035926877187342388) (lf 581699) (lf 581699)) (node (lf 141302345490653) (lf 8559982879317617229832) (lf 141302345490653) (lf 141302345490653)) (node (lf 141304358887647) (lf 8191345238716696985614) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 10805813401) (lf 136352529055808) (lf 10805813401) (lf 10805813401)) (node (lf 1925315) (lf 806234502379896840) (lf 1925315) (lf 1925315)) (node (lf 131407143297191) (lf 8560280116893024223240) (lf 131407143297191) (lf 131407143297191)) (node (lf 3277083) (lf 8117306070738196004896) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 286727) (lf 3457321) (lf 7674728328156437577760) (lf 286727)) (node (lf 88255274378863047984037892) (lf 1144030866671910996) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7449731143) (lf 135799216635918) (lf 7449731143) (lf 7449731143)) (node (lf 16712016073) (lf 891790800940744718) (lf 16712016073) (lf 16712016073))) (node (node (lf 13490135177) (lf 3227993) (lf 990899676335603754) (lf 13490135177)) (node (lf 7852171301) (lf 7822257240352062128152) (lf 7852171301) (lf 7852171301)) (node (lf 1108003719927611542) (lf 882803942785318926) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2023651) (lf 936856484028481604) (lf 2023651) (lf 2023651))) (node (node (lf 10671546503) (lf 3277185) (lf 9445732879214366670928) (lf 10671546503)) (node (lf 68723839311925) (lf 125351036813352) (lf 68723839311925) (lf 68723839311925)) (node (lf 1826911) (lf 1112516666208354398) (lf 1826911) (lf 1826911)) (node (lf 16846250171) (lf 8117306060842591354894) (lf 16846250171) (lf 16846250171))) (node (node (lf 18144022421519) (lf 107214463729708) (lf 18144022421519) (lf 18144022421519)) (node (lf 8412670172895966150788) (lf 139651399532608) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876069) (lf 7674584199774221926408) (lf 1876069) (lf 1876069)) (node (lf 14167680482238421270592) (lf 7674584209669826576410) (lf 14167680482238421270592) (lf 14167680482238421270592)))) (node (node (node (lf 1204363) (lf 3408183) (lf 8707854082677108604960) (lf 1204363)) (node (lf 6912598055) (lf 1135033563021803622) (lf 6912598055) (lf 6912598055)) (node (lf 22549241934) (lf 107761535320115) (lf 22549241934) (lf 22549241934)) (node (lf 68726792429613) (lf 999883789067599898) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 927828394254614662) (lf 3277151) (lf 7674728343549600366652) (lf 927828394254614662)) (node (lf 1466535) (lf 7896161310237346398232) (lf 1466535) (lf 1466535)) (node (lf 1549304248285167640) (lf 1071955127135223822) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 8389566517) (lf 1044949472155336784) (lf 8389566517) (lf 8389566517))) (node (node (lf 1269787) (lf 1026927927625547800) (lf 1269787) (lf 1269787)) (node (lf 1135011022429913244) (lf 102258876825644) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 9371954918371161194702) (lf 999876092217769992) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 68726792364093) (lf 7305757407988951777294) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 122608365592731) (lf 136352529055790) (lf 122608365592731) (lf 122608365592731)) (node (lf 128106595147913) (lf 1144039663100477540) (lf 128106595147913) (lf 128106595147913)) (node (lf 130307497681093) (lf 7305757404690416893960) (lf 130307497681093) (lf 130307497681093)) (node (lf 3260675) (lf 7305793443383040573466) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13221568645) (lf 3408193) (lf 7231970443788607258660) (lf 13221568645)) (node (lf 58827831877675) (lf 711652306961285144) (lf 58827831877675) (lf 58827831877675)) (node (lf 14295916691) (lf 122057804316766) (lf 14295916691) (lf 14295916691)) (node (lf 13503516619794991923246) (lf 1153009474933358624) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1319049) (lf 3260781) (lf 8117459212916736180292) (lf 1319049)) (node (lf 8120639513) (lf 9298275989428408090648) (lf 8120639513) (lf 8120639513)) (node (lf 16846135515) (lf 1071944679626792992) (lf 16846135515) (lf 16846135515)) (node (lf 1040503) (lf 1071986463082397804) (lf 1040503) (lf 1040503))) (node (node (lf 8043618171440365453450) (lf 963877533110681628) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 17114325151) (lf 1144050653250650156) (lf 17114325151) (lf 17114325151)) (node (lf 70925010329633) (lf 8707502788712033533960) (lf 70925010329633) (lf 70925010329633)) (node (lf 9445872513900345131196) (lf 7674737325460087685134) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 53330676293661) (lf 1116999922454822970) (lf 53330676293661) (lf 53330676293661)) (node (lf 876635) (lf 76974941724680) (lf 876635) (lf 876635)) (node (lf 61029942616163) (lf 8117459179931387346952) (lf 61029942616163) (lf 61029942616163)) (node (lf 3293455) (lf 8560280126788628873242) (lf 3293455) (lf 3293455)))) (node (node (node (lf 10134610055) (lf 3195211) (lf 8191345250811324891172) (lf 10134610055)) (node (lf 61027123585039) (lf 1008889885857513496) (lf 61027123585039) (lf 61027123585039)) (node (lf 134155184283858) (lf 140754065391744) (lf 134155184283858) (lf 134155184283858)) (node (lf 17248919785) (lf 120955675050026) (lf 17248919785) (lf 17248919785))) (node (node (lf 10182836931263069306884) (lf 3408249) (lf 8707863109667572662340) (lf 10182836931263069306884)) (node (lf 9224227824150620029082) (lf 7822257242551085383708) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123709890978005) (lf 1112497972765573188) (lf 123709890978005) (lf 123709890978005)) (node (lf 1153058410315284664) (lf 720654008523685902) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 103914386186381) (lf 954870333990141982) (lf 103914386186381) (lf 103914386186381)) (node (lf 1630403) (lf 1035937877538422836) (lf 1630403) (lf 1630403)) (node (lf 141302345474257) (lf 6051252706886319079432) (lf 141302345474257) (lf 141302345474257)) (node (lf 9445881521099734106302) (lf 9445723835731228196878) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1008894837821505688) (lf 116561655914580) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 8634058124478226382986) (lf 846751504722788360) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 1908841) (lf 8560289124092278980616) (lf 1908841) (lf 1908841)) (node (lf 3359007) (lf 8781388857392947822624) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 548883) (lf 3244331) (lf 8781532972581023940640) (lf 548883)) (node (lf 125906229436579) (lf 1026943873429831776) (lf 125906229436579) (lf 125906229436579)) (node (lf 7449731087) (lf 135800021942298) (lf 7449731087) (lf 7449731087)) (node (lf 7315742763) (lf 1044913188271620110) (lf 7315742763) (lf 7315742763))) (node (node (lf 352267) (lf 3473755) (lf 990900775847247914) (lf 352267)) (node (lf 9002857885867424759972) (lf 9297996766251510611992) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8120885333) (lf 936847138313863182) (lf 8120885333) (lf 8120885333)) (node (lf 2056403) (lf 1062957273595084868) (lf 2056403) (lf 2056403))) (node (node (lf 2214797321) (lf 711652313336627224) (lf 9445804936808404729936) (lf 2214797321)) (node (lf 33538661785629) (lf 123158724870184) (lf 33538661785629) (lf 33538661785629)) (node (lf 69825364451415) (lf 1112518865902731368) (lf 69825364451415) (lf 69825364451415)) (node (lf 70926889607277) (lf 8781388847497343172622) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 52228882882575) (lf 125357412614188) (lf 52228882882575) (lf 52228882882575)) (node (lf 12027736546106338197510) (lf 1144030867007455316) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 64328745951333) (lf 8707601867903835865096) (lf 64328745951333) (lf 64328745951333)) (node (lf 17249067261) (lf 9445471640749164757018) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 1597587) (lf 3359035) (lf 8781650066171335786528) (lf 1597587)) (node (lf 57727112241161) (lf 1144050657881211000) (lf 57727112241161) (lf 57727112241161)) (node (lf 15101206735) (lf 108861046964275) (lf 15101206735) (lf 15101206735)) (node (lf 13429788191944845590572) (lf 1153006176398475290) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 14026924173) (lf 3162467) (lf 8781532987974186729532) (lf 14026924173)) (node (lf 2023615) (lf 9371900836136794882072) (lf 2023615) (lf 2023615)) (node (lf 6376104027) (lf 882803943590625306) (lf 6376104027) (lf 6376104027)) (node (lf 16980582645) (lf 999920072951316572) (lf 16980582645) (lf 16980582645))) (node (node (lf 85231410240267290920763402) (lf 1134990677303123992) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4362592315) (lf 136347495432236) (lf 4362592315) (lf 4362592315)) (node (lf 9371954918370892693662) (lf 1152998479548645384) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 139105067180253) (lf 8560136005003482988558) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 8191075032088930599054) (lf 109964250480692) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1044949476249747652) (lf 1144050658216755320) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 128108474179749) (lf 8560136001704948105224) (lf 128108474179749) (lf 128108474179749)) (node (lf 3547567) (lf 8781532969282489057306) (lf 3547567) (lf 3547567)))) (node (node (node (lf 882795696314450053) (lf 3178821) (lf 7305793448880598712356) (lf 882795696314450053)) (node (lf 90068884532266470469812234) (lf 83565836828696) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1744981) (lf 127555362455656) (lf 1744981) (lf 1744981)) (node (lf 17114718439) (lf 891802895568650276) (lf 17114718439) (lf 17114718439))) (node (node (lf 1204243) (lf 3260783) (lf 9445624786226239815748) (lf 1204243)) (node (lf 136351858458776) (lf 8264852999531353325596) (lf 136351858458776) (lf 136351858458776)) (node (lf 14967070875) (lf 882803944261713956) (lf 14967070875) (lf 14967070875)) (node (lf 2089207) (lf 6051225688587089690638) (lf 2089207) (lf 2089207))) (node (node (lf 33537319477275) (lf 1135014318951071772) (lf 33537319477275) (lf 33537319477275)) (node (lf 70922862534689) (lf 123158724870190) (lf 70922862534689) (lf 70922862534689)) (node (lf 70925010313297) (lf 6051225685288554807304) (lf 70925010313297) (lf 70925010313297)) (node (lf 2089087) (lf 8781541969884674048014) (lf 2089087) (lf 2089087))) (node (node (lf 87046201075363972919820312) (lf 13423370304) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 1794253) (lf 639585921863368712) (lf 1794253) (lf 1794253)) (node (lf 57731273252903) (lf 9445624753240890982408) (lf 57731273252903) (lf 57731273252903)) (node (lf 3227925) (lf 8707908122574102265882) (lf 3227925) (lf 3227925)))) (node (node (node (lf 13356032135) (lf 3342667) (lf 9445723847825856102436) (lf 13356032135)) (node (lf 434227) (lf 109961363701784) (lf 434227) (lf 434227)) (node (lf 1761367) (lf 1112473779885522958) (lf 1761367) (lf 1761367)) (node (lf 1941713) (lf 130851279847466) (lf 1941713) (lf 1941713))) (node (node (lf 10182981059645553131524) (lf 3187075) (lf 9445795923012080205892) (lf 10182981059645553131524)) (node (lf 35738222026805) (lf 963880281889751068) (lf 35738222026805) (lf 35738222026805)) (node (lf 123709890928797) (lf 1071964470836232243) (lf 123709890928797) (lf 123709890928797)) (node (lf 8523849851) (lf 7674566188674247294990) (lf 8523849851) (lf 8523849851))) (node (node (lf 121506840682637) (lf 1135014319085289502) (lf 121506840682637) (lf 121506840682637)) (node (lf 1459221260487139394) (lf 8265105214304626065460) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1153045214564843680) (lf 7305631303900850290696) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 2105473) (lf 8707908115977032499214) (lf 2105473) (lf 2105473))) (node (node (lf 6644129827) (lf 125357748936804) (lf 6644129827) (lf 6644129827)) (node (lf 15906480325) (lf 1112503466297262088) (lf 15906480325) (lf 15906480325)) (node (lf 66527500738601) (lf 8707908112678497615880) (lf 66527500738601) (lf 66527500738601)) (node (lf 3211553) (lf 990879885126090784) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 1138821) (lf 3440943) (lf 8117504229121800667168) (lf 1138821)) (node (lf 125355399856260) (lf 1135030264486920288) (lf 125355399856260) (lf 125355399856260)) (node (lf 16040714439) (lf 90169349136420) (lf 16040714439) (lf 16040714439)) (node (lf 16040960235) (lf 720660612170121242) (lf 16040960235) (lf 16040960235))) (node (node (lf 10537246853) (lf 3195229) (lf 1044949469739221034) (lf 10537246853)) (node (lf 516153) (lf 954873082366558232) (lf 516153) (lf 516153)) (node (lf 8120885273) (lf 1112510063769780238) (lf 8120885273) (lf 8120885273)) (node (lf 1728691) (lf 990900779068653638) (lf 1728691) (lf 1728691))) (node (node (lf 31338296188937) (lf 837753098071392280) (lf 8707908158857985982556) (lf 31338296188937)) (node (lf 95507501207548606221221916) (lf 139651399532584) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 105784551419033653416149022) (lf 720652915320291336) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 68727731888189) (lf 936826793187688462) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 88521357615255) (lf 138551552344108) (lf 88521357615255) (lf 88521357615255)) (node (lf 8486430125394151096454) (lf 1144031966519083094) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 57731139018789) (lf 891787497708011528) (lf 57731139018789) (lf 57731139018789)) (node (lf 17249050873) (lf 1044919782924959770) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 73733) (lf 3506491) (lf 9445777888822361391136) (lf 73733)) (node (lf 57728185999369) (lf 6641530511643681980440) (lf 57728185999369) (lf 57728185999369)) (node (lf 1843409) (lf 114358605185075) (lf 1843409) (lf 1843409)) (node (lf 139104127639781) (lf 882793497290637344) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 1319055) (lf 3391845) (lf 8117504244514963456060) (lf 1319055)) (node (lf 1515577) (lf 9371909843336049639448) (lf 1515577) (lf 1515577)) (node (lf 6376087635) (lf 1112518860668239898) (lf 6376087635) (lf 6376087635)) (node (lf 16980549861) (lf 1153042460282191964) (lf 16980549861) (lf 16980549861))) (node (node (lf 85232590957989897410068490) (lf 878288799225069596) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4228341807) (lf 125357748158508) (lf 4228341807) (lf 4228341807)) (node (lf 53332690051153) (lf 639585916695986184) (lf 53332690051153) (lf 53332690051153)) (node (lf 141304224719037) (lf 7305793436785970806798) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1318945) (lf 1116999922052169780) (lf 1318945) (lf 1318945)) (node (lf 1044949476249747592) (lf 9150593983432754987092) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 134705543946405) (lf 7674728314962298044424) (lf 134705543946405) (lf 134705543946405)) (node (lf 3227913) (lf 8707755000186771390490) (lf 3227913) (lf 3227913)))) (node (node (node (lf 2617319431) (lf 3293509) (lf 8707745998485074772004) (lf 2617319431)) (node (lf 59927477723179) (lf 1026904284635398168) (lf 59927477723179) (lf 59927477723179)) (node (lf 761941) (lf 129754385711212) (lf 761941) (lf 761941)) (node (lf 16040960233) (lf 1044925282899525668) (lf 16040960233) (lf 16040960233))) (node (node (lf 10403111059) (lf 3482023) (lf 8781587035567761784900) (lf 10403111059)) (node (lf 34638576050203) (lf 85766202294300) (lf 34638576050203) (lf 34638576050203)) (node (lf 68725718605909) (lf 114361222430762) (lf 68725718605909) (lf 68725718605909)) (node (lf 8658034805) (lf 7305604285601620901902) (lf 8658034805) (lf 8658034805))) (node (node (lf 51131384569883) (lf 810734803673841694) (lf 51131384569883) (lf 51131384569883)) (node (lf 11806492703664705601568) (lf 837768491032854580) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 6510223393) (lf 7305604282303086018568) (lf 6510223393) (lf 6510223393)) (node (lf 69826438225983) (lf 8560226076996030562318) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 123705863954589) (lf 123158389325888) (lf 123705863954589) (lf 123705863954589)) (node (lf 1794255) (lf 720650710592782344) (lf 1794255) (lf 1794255)) (node (lf 128108608643271) (lf 8707800026287440527368) (lf 128108608643271) (lf 128108608643271)) (node (lf 3277079) (lf 738678302637850656) (lf 3277079) (lf 3277079)))) (node (node (node (lf 9740061028098481635332) (lf 3260753) (lf 9445777891021384646692) (lf 9740061028098481635332)) (node (lf 1482931) (lf 810731500105793560) (lf 1482931) (lf 1482931)) (node (lf 6376054807) (lf 806234502782550030) (lf 6376054807) (lf 6376054807)) (node (lf 1153052362330144976) (lf 936852085981970492) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 5838725143) (lf 3416479) (lf 9445723866517553774662) (lf 5838725143)) (node (lf 33539064504365) (lf 1144024266984898588) (lf 33539064504365) (lf 33539064504365)) (node (lf 139103053717661) (lf 1153057307581481030) (lf 139103053717661) (lf 139103053717661)) (node (lf 8523833403) (lf 8707583856803861233678) (lf 8523833403) (lf 8523833403))) (node (node (lf 990879889489084556) (lf 13423370280) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 125908377215173) (lf 1135009369000771642) (lf 125908377215173) (lf 125908377215173)) (node (lf 106993846205060452603936802) (lf 8560009900915381501960) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 70927023808609) (lf 9445795893325266255886) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 1351717) (lf 138551888470140) (lf 1351717) (lf 1351717)) (node (lf 15906480269) (lf 999897532694511624) (lf 15906480269) (lf 15906480269)) (node (lf 1621361843598295080) (lf 9445795890026731372552) (lf 1621361843598295080) (lf 1621361843598295080)) (node (lf 3326241) (lf 7231970441589584003104) (lf 3326241) (lf 3326241)))))) (node (node (node (node (node (lf 286725) (lf 3326245) (lf 8707709967489032486944) (lf 286725)) (node (lf 55528894341157) (lf 1026937276360065108) (lf 55528894341157) (lf 55528894341157)) (node (lf 7449747535) (lf 78074721230862) (lf 7449747535) (lf 7449747535)) (node (lf 15638257865) (lf 78074721157134) (lf 15638257865) (lf 15638257865))) (node (node (lf 13490004103) (lf 3539287) (lf 936852081955274794) (lf 13490004103)) (node (lf 4094107701) (lf 9297969744653746339864) (lf 4094107701) (lf 4094107701)) (node (lf 122609976533143) (lf 846775145766289422) (lf 122609976533143) (lf 122609976533143)) (node (lf 2007251) (lf 1071960074803331132) (lf 2007251) (lf 2007251))) (node (node (lf 14429659287) (lf 3473791) (lf 8707854109065387671632) (lf 14429659287)) (node (lf 68723570860061) (lf 963880282023968798) (lf 68723570860061) (lf 68723570860061)) (node (lf 9298167940976811278492) (lf 999920075568562268) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 16980598971) (lf 7231862345302922264590) (lf 16980598971) (lf 16980598971))) (node (node (lf 18144022454287) (lf 138551552344104) (lf 18144022454287) (lf 18144022454287)) (node (lf 7822338331541218279556) (lf 9298167921729048674362) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15504007331) (lf 6936714436824497684488) (lf 15504007331) (lf 15504007331)) (node (lf 70926889394241) (lf 6936714446720102334490) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 1204359) (lf 3473717) (lf 9445669802431304302624) (lf 1204359)) (node (lf 3154452519) (lf 1135032463510175844) (lf 3154452519) (lf 3154452519)) (node (lf 1712209) (lf 12013633578) (lf 1712209) (lf 1712209)) (node (lf 1126030764565946594) (lf 891797398010511386) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 9961593105864873598986) (lf 3162463) (lf 1153042459476590634) (lf 9961593105864873598986)) (node (lf 1515671) (lf 1117002668952191000) (lf 1515671) (lf 1515671)) (node (lf 1549304248956272724) (lf 1062927585371848718) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 8121131061) (lf 1153030365654286406) (lf 8121131061) (lf 8121131061))) (node (node (lf 101165808427158) (lf 1008889885857349643) (lf 8707908159957497610334) (lf 101165808427158)) (node (lf 139100905971869) (lf 1008905279020367916) (lf 139100905971869) (lf 139100905971869)) (node (lf 140202833862815) (lf 891789701160681480) (lf 140202833862815) (lf 140202833862815)) (node (lf 70926889361469) (lf 1071934784022069262) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 87421577519247) (lf 123154631229486) (lf 87421577519247) (lf 87421577519247)) (node (lf 110514274869385) (lf 1144037464077221984) (lf 110514274869385) (lf 110514274869385)) (node (lf 107598678058756990325784612) (lf 1062924286098227208) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3162371) (lf 8560136011600552755226) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630814725) (lf 3326269) (lf 936838887815594020) (lf 4630814725)) (node (lf 25841543503907) (lf 8264843990133075312664) (lf 25841543503907) (lf 25841543503907)) (node (lf 102157552558725185994768402) (lf 120958292688988) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 69826438324271) (lf 1044923083876270112) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1319053) (lf 3178861) (lf 8707854098070271393852) (lf 1319053)) (node (lf 8120705081) (lf 8486529178191163850776) (lf 8120705081) (lf 8120705081)) (node (lf 104576584825608357357961242) (lf 1112503467907874848) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16443416757) (lf 1062977064804384872) (lf 16443416757) (lf 16443416757))) (node (node (lf 6862900449933387776138) (lf 109961632899100) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 8523341855) (lf 1035953265466703916) (lf 8523341855) (lf 8523341855)) (node (lf 6510338081) (lf 8117206978352254140424) (lf 6510338081) (lf 6510338081)) (node (lf 139104664395965) (lf 8707745986390446866446) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 53328528793625) (lf 954870335869190202) (lf 53328528793625) (lf 53328528793625)) (node (lf 647179) (lf 16577036339) (lf 647179) (lf 647179)) (node (lf 9003074083391570215076) (lf 8781532959386884407304) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3211535) (lf 8707800036183045177370) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4764917767) (lf 3293511) (lf 8560226089090658467876) (lf 4764917767)) (node (lf 61027123585067) (lf 837753097467297816) (lf 61027123585067) (lf 61027123585067)) (node (lf 134705007206597) (lf 130851279921262) (lf 134705007206597) (lf 134705007206597)) (node (lf 17248936145) (lf 107761535320106) (lf 17248936145) (lf 17248936145))) (node (node (lf 5704491033) (lf 3539315) (lf 8781641078763290329156) (lf 5704491033)) (node (lf 138001394393243) (lf 7822230220953321111580) (lf 138001394393243) (lf 138001394393243)) (node (lf 12839492374438441861148) (lf 936852084572684348) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 113643749955258445950943288) (lf 8707556835206096961550) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10478164998020239958042) (lf 107212987432990) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 680003) (lf 1135006070465888308) (lf 680003) (lf 680003)) (node (lf 123710025212065) (lf 8707556831907562078216) (lf 123710025212065) (lf 123710025212065)) (node (lf 140204578824415) (lf 8560280120191559106574) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 123705863938201) (lf 138551552344128) (lf 123705863938201) (lf 123705863938201)) (node (lf 1925339) (lf 98415417835528) (lf 1925339) (lf 1925339)) (node (lf 9076870068535266394310) (lf 8707854069482969071624) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3293467) (lf 8191093047033168429088) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 548871) (lf 3522857) (lf 8117450185926272122912) (lf 548871)) (node (lf 88255274414891845003001860) (lf 1008923977362178134) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5302181903) (lf 84671790997530) (lf 5302181903) (lf 5302181903)) (node (lf 1117020816129425608) (lf 936826797214531598) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 900803497552822404) (lf 3277145) (lf 999906875724562474) (lf 900803497552822404)) (node (lf 93091568025198314593337380) (lf 7896044216647034552344) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1108007568553853078) (lf 882783600276701198) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2023635) (lf 990899679557025860) (lf 2023635) (lf 2023635))) (node (node (lf 14429708439) (lf 3309953) (lf 8707908152260916215888) (lf 14429708439)) (node (lf 35738221912093) (lf 126450682658856) (lf 35738221912093) (lf 35738221912093)) (node (lf 69825498701911) (lf 1062971569863491678) (lf 69825498701911) (lf 69825498701911)) (node (lf 16846119099) (lf 8191093037137563779086) (lf 16846119099) (lf 16846119099))) (node (node (lf 34636831121423) (lf 107214866432044) (lf 34636831121423) (lf 34636831121423)) (node (lf 1630279) (lf 1117015860944044096) (lf 1630279) (lf 1630279)) (node (lf 59930430972003) (lf 8117306057544056471560) (lf 59930430972003) (lf 59930430972003)) (node (lf 14167680482238152835136) (lf 8191093043734633545754) (lf 14167680482238152835136) (lf 14167680482238152835136)))) (node (node (node (lf 1335435) (lf 3424567) (lf 8781641058972081029152) (lf 1335435)) (node (lf 15503515811) (lf 1144040762276560998) (lf 15503515811) (lf 15503515811)) (node (lf 184724396580942) (lf 107764153155652) (lf 184724396580942) (lf 184724396580942)) (node (lf 1639378441399517284) (lf 1044919785341386778) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 9597722761) (lf 3318163) (lf 8117450201319434911804) (lf 9597722761)) (node (lf 1466519) (lf 8265096191712208519192) (lf 1466519) (lf 1466519)) (node (lf 1549304248956272664) (lf 1071934784626606094) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 7852564565) (lf 1062963870664851536) (lf 7852564565) (lf 7852564565))) (node (node (lf 32437673631771) (lf 1035911486507892760) (lf 32437673631771) (lf 32437673631771)) (node (lf 138551150198940) (lf 109963645501484) (lf 138551150198940) (lf 138551150198940)) (node (lf 8265145767599913156766) (lf 1044912088491556872) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 114852675792889672658419772) (lf 7674692289463813898254) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 122606218043535) (lf 138551552344110) (lf 122606218043535) (lf 122606218043535)) (node (lf 128107132035269) (lf 1117019164847833190) (lf 128107132035269) (lf 128107132035269)) (node (lf 125909316706469) (lf 7674692286165279014920) (lf 125909316706469) (lf 125909316706469)) (node (lf 3293443) (lf 7674728324857902694426) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11074117765) (lf 3440961) (lf 7674692301558441803812) (lf 11074117765)) (node (lf 90067113590792198824411146) (lf 6862900447727854010392) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14698602707) (lf 122055186899038) (lf 14698602707) (lf 14698602707)) (node (lf 13503584176538449985582) (lf 90169349062692) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1712265) (lf 3309933) (lf 8560181070686570725444) (lf 1712265)) (node (lf 12416622745) (lf 9372062965723380514840) (lf 12416622745) (lf 12416622745)) (node (lf 14832853147) (lf 1071955128343183392) (lf 14832853147) (lf 14832853147)) (node (lf 974951) (lf 1153051256375214188) (lf 974951) (lf 974951))) (node (node (lf 8043618172539877081226) (lf 1008913529384468508) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 70922862583841) (lf 1144052852273938476) (lf 70922862583841) (lf 70922862583841)) (node (lf 6510321745) (lf 8781289765007005958152) (lf 6510321745) (lf 6510321745)) (node (lf 9445872513899808129212) (lf 8117459183229922230286) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 53330676293657) (lf 1135009370007896122) (lf 53330676293657) (lf 53330676293657)) (node (lf 12175328519692063621130) (lf 135799082385416) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 57731273482311) (lf 8191246156226359771144) (lf 57731273482311) (lf 57731273482311)) (node (lf 3326223) (lf 9445723842328297963546) (lf 3326223) (lf 3326223)))) (node (node (node (lf 11208351879) (lf 3244363) (lf 8560280132286187012132) (lf 11208351879)) (node (lf 11142112669538808283150) (lf 1026904284635430936) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 134154714497220) (lf 693632411363393550) (lf 134154714497220) (lf 134154714497220)) (node (lf 1941737) (lf 122055186694186) (lf 1941737) (lf 1941737))) (node (node (lf 10182981046451145162756) (lf 3424633) (lf 8707908145663846449220) (lf 10182981046451145162756)) (node (lf 1126003273486450842) (lf 954848888547180572) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 121510733455517) (lf 936856486645727300) (lf 121510733455517) (lf 121510733455517)) (node (lf 1121531563521933496) (lf 6936696425724523053070) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 121506572230797) (lf 1008893187278503966) (lf 121506572230797) (lf 121506572230797)) (node (lf 1728707) (lf 1144024268595511348) (lf 1728707) (lf 1728707)) (node (lf 141302345474209) (lf 720650709988802568) (lf 141302345474209) (lf 141302345474209)) (node (lf 9445881521099733975230) (lf 8560289127390813863950) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1335331) (lf 117661167542358) (lf 1335331) (lf 1335331)) (node (lf 14027432133) (lf 882803942382665736) (lf 14027432133) (lf 14027432133)) (node (lf 66527500755045) (lf 8707863076682223829000) (lf 66527500755045) (lf 66527500755045)) (node (lf 3440927) (lf 846764694902751264) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 548899) (lf 3309867) (lf 9445615759235775758368) (lf 548899)) (node (lf 125906229436549) (lf 1035951072684589152) (lf 125906229436549) (lf 125906229436549)) (node (lf 14027448519) (lf 87970325880864) (lf 14027448519) (lf 14027448519)) (node (lf 8255299691) (lf 1062927586781134862) (lf 8255299691) (lf 8255299691))) (node (node (lf 1155211) (lf 3490139) (lf 1062958370958917674) (lf 1155211)) (node (lf 1098981675520925874) (lf 109961363849240) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 5839167513) (lf 1112503466699915278) (lf 5839167513) (lf 5839167513)) (node (lf 2056371) (lf 1071964472849842244) (lf 2056371) (lf 2056371))) (node (node (lf 3825475609) (lf 83572212219928) (lf 8560289170271767347292) (lf 3825475609)) (node (lf 68723570810925) (lf 125357748158504) (lf 68723570810925) (lf 68723570810925)) (node (lf 52232909938719) (lf 1153057310131617900) (lf 52232909938719) (lf 52232909938719)) (node (lf 70926889607261) (lf 846754799298101262) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 52231030431759) (lf 126456924258348) (lf 52231030431759) (lf 52231030431759)) (node (lf 127008023060679) (lf 1008923977697722454) (lf 127008023060679) (lf 127008023060679)) (node (lf 59930430971973) (lf 8781388844198808289288) (lf 59930430971973) (lf 59930430971973)) (node (lf 141304359002337) (lf 882790193923702810) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 1597603) (lf 3391803) (lf 9445732852826087604256) (lf 1597603)) (node (lf 31338833158153) (lf 1144052856904466556) (lf 31338833158153) (lf 31338833158153)) (node (lf 15101206729) (lf 108863664783430) (lf 15101206729) (lf 15101206729)) (node (lf 1639378441399468076) (lf 738678309214519328) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 10805698697) (lf 3195235) (lf 9445615774628938547260) (lf 10805698697)) (node (lf 1368215) (lf 8265105198911463276568) (lf 1368215) (lf 1368215)) (node (lf 6241869907) (lf 936833392875012122) (lf 6241869907) (lf 6241869907)) (node (lf 16712114405) (lf 1044956069225103452) (lf 16712114405) (lf 16712114405))) (node (node (lf 85232590831888008332066826) (lf 1135014318682636312) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4362592303) (lf 138546787123244) (lf 4362592303) (lf 4362592303)) (node (lf 9371950412022486253726) (lf 5682236760618164142088) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 139105067180221) (lf 8707709957593427836942) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 8191210140627843104918) (lf 954870335466537012) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 936859236700815496) (lf 1144052857240010876) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 134706081079493) (lf 8707709954294892953608) (lf 134706081079493) (lf 134706081079493)) (node (lf 3383707) (lf 9445615755937240875034) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1105927) (lf 3195205) (lf 7674728330355460833316) (lf 1105927)) (node (lf 90068884532267569981440010) (lf 83565971046424) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 696403) (lf 127552745037928) (lf 696403) (lf 696403)) (node (lf 17114718415) (lf 936838891842437156) (lf 17114718415) (lf 17114718415))) (node (node (lf 188435) (lf 3285391) (lf 8117504248913009967172) (lf 188435)) (node (lf 1531963) (lf 109961632088092) (lf 1531963) (lf 1531963)) (node (lf 14698569883) (lf 1112496871106445348) (lf 14698569883) (lf 14698569883)) (node (lf 2023655) (lf 693632410759413774) (lf 2023655) (lf 2023655))) (node (node (lf 51129505521691) (lf 1144021518205829148) (lf 51129505521691) (lf 51129505521691)) (node (lf 11806208975238779568160) (lf 136352864600110) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 53332555735073) (lf 693629112224530440) (lf 53332555735073) (lf 53332555735073)) (node (lf 70927023726687) (lf 9445624756539425865742) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 10625756967207516225564) (lf 116561319460928) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1925325) (lf 693629112828510216) (lf 1925325) (lf 1925325)) (node (lf 61029808365639) (lf 8117504215927661133832) (lf 61029808365639) (lf 61029808365639)) (node (lf 3277077) (lf 8781695098869074690074) (lf 3277077) (lf 3277077)))) (node (node (node (lf 7305658333200028598407) (lf 3178833) (lf 8560289139485441769508) (lf 7305658333200028598407)) (node (lf 483379) (lf 1008889885857529880) (lf 483379) (lf 483379)) (node (lf 6376054867) (lf 806232303759261710) (lf 6376054867) (lf 6376054867)) (node (lf 2105577) (lf 140746884644906) (lf 2105577) (lf 2105577))) (node (node (lf 10182981059645553180676) (lf 3219847) (lf 9445669823322025230406) (lf 10182981059645553180676)) (node (lf 35738222026797) (lf 1008916278163537948) (lf 35738222026797) (lf 35738222026797)) (node (lf 139103322218701) (lf 1112519962998456388) (lf 139103322218701) (lf 139103322218701)) (node (lf 8389615707) (lf 8117288046444081840142) (lf 8389615707) (lf 8389615707))) (node (node (lf 121508719763613) (lf 13086588968) (lf 121508719763613) (lf 121508719763613)) (node (lf 1459212463387459588) (lf 9150593965840568942644) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1153045214430625952) (lf 7674566185375712411656) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 70927023841401) (lf 8781695092272004923406) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 11208532131) (lf 126457260564582) (lf 11208532131) (lf 11208532131)) (node (lf 13758931085) (lf 990866690986631176) (lf 13758931085) (lf 13758931085)) (node (lf 1621361843598311524) (lf 8781695088973470040072) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3244321) (lf 1044923081459843104) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 1204357) (lf 3457327) (lf 8191291205416773091360) (lf 1204357)) (node (lf 1026919682161262724) (lf 1144037459983581280) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 13893165199) (lf 98417297686564) (lf 13893165199) (lf 13893165199)) (node (lf 15906726115) (lf 738675010679635994) (lf 15906726115) (lf 15906726115))) (node (node (lf 918820095354028164) (lf 3244381) (lf 1062963868517138474) (lf 918820095354028164)) (node (lf 93696104730989123072213014) (lf 963880281621315608) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 8120967253) (lf 999877188910473230) (lf 8120967253) (lf 8120967253)) (node (lf 9224480056518695862450) (lf 999907978323411014) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 2214797321) (lf 107212584779800) (lf 8781695135152958406748) (lf 2214797321)) (node (lf 95509714830349899919622172) (lf 837768490630152236) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 105785658228184424664121374) (lf 738667313829806088) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 70926889558125) (lf 990869989521440782) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 105014166282395) (lf 139651063988268) (lf 105014166282395) (lf 105014166282395)) (node (lf 8486466154191170060422) (lf 1026943873765376096) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 64328745918533) (lf 936823494652805128) (lf 64328745918533) (lf 64328745918533)) (node (lf 141304224751841) (lf 1062934181702877210) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 2483101701) (lf 3522875) (lf 8781713116566119088160) (lf 2483101701)) (node (lf 10920724715757726105608) (lf 6862891440528599253016) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1728595) (lf 114361222922320) (lf 1728595) (lf 1728595)) (node (lf 16980484325) (lf 891800696545394720) (lf 16980484325) (lf 16980484325))) (node (node (lf 1712271) (lf 3408231) (lf 8191291220809935880252) (lf 1712271)) (node (lf 4362543157) (lf 8412724187497681911832) (lf 4362543157) (lf 4362543157)) (node (lf 8255168603) (lf 1071955127940530202) (lf 8255168603) (lf 8255168603)) (node (lf 16980549845) (lf 1044957168736731230) (lf 16980549845) (lf 16980549845))) (node (node (lf 87421711769747) (lf 107212853018652) (lf 87421711769747) (lf 87421711769747)) (node (lf 4228341791) (lf 126457259802668) (lf 4228341791) (lf 4228341791)) (node (lf 70925010329693) (lf 6936615357632695353352) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304224653533) (lf 7674728318260832927758) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 18144022470681) (lf 1135014320561684532) (lf 18144022470681) (lf 18144022470681)) (node (lf 1044949476249731208) (lf 9150593984532266614870) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 9003074085041039229124) (lf 8117450172732132589576) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3260681) (lf 8781541976481743814682) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4764803079) (lf 3342661) (lf 8781532974780047196196) (lf 4764803079)) (node (lf 59927477723173) (lf 1035911484024356888) (lf 59927477723173) (lf 59927477723173)) (node (lf 696389) (lf 129751768293484) (lf 696389) (lf 696389)) (node (lf 17248936173) (lf 1062939681409040420) (lf 17248936173) (lf 17248936173))) (node (node (lf 14161240211) (lf 3359091) (lf 9445669822222513602628) (lf 14161240211)) (node (lf 67623924883483) (lf 1134992876326207516) (lf 67623924883483) (lf 67623924883483)) (node (lf 68725718605853) (lf 120958292295722) (lf 68725718605853) (lf 68725718605853)) (node (lf 8121131113) (lf 7674539167076483022862) (lf 8121131113) (lf 8121131113))) (node (node (lf 4093911069) (lf 878300893987373086) (lf 4093911069) (lf 4093911069)) (node (lf 11806492703664705568800) (lf 8264979113515059462196) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 8657838113) (lf 7674539163777948139528) (lf 8657838113) (lf 8657838113)) (node (lf 115457138711704186634616894) (lf 8707800029585975410702) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 10805829785) (lf 125357412614208) (lf 10805829785) (lf 10805829785)) (node (lf 1925327) (lf 806232303356608520) (lf 1925327) (lf 1925327)) (node (lf 131407277777095) (lf 8781587002582412951560) (lf 131407277777095) (lf 131407277777095)) (node (lf 3162395) (lf 6936714450018637217824) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1188963496369373188) (lf 3293521) (lf 8781713118765142343716) (lf 1188963496369373188)) (node (lf 1532083) (lf 900818891721572376) (lf 1532083) (lf 1532083)) (node (lf 5839052823) (lf 738668412200583182) (lf 5839052823) (lf 5839052823)) (node (lf 111830139851395718072385586) (lf 990895281510514748) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 84023517438318590189256710) (lf 3539325) (lf 8781695123058330501190) (lf 84023517438318590189256710)) (node (lf 33539064504349) (lf 837756396002181150) (lf 33539064504349) (lf 33539064504349)) (node (lf 139103053652125) (lf 1044949474772582480) (lf 139103053652125) (lf 139103053652125)) (node (lf 8255135803) (lf 8781370833098833657870) (lf 8255135803) (lf 8255135803))) (node (node (lf 990895282853224602) (lf 123158389325864) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 117111478853765) (lf 1008916280176803898) (lf 117111478853765) (lf 117111478853765)) (node (lf 15504023779) (lf 8707583853505326350344) (lf 15504023779) (lf 15504023779)) (node (lf 70927023808577) (lf 6936696432321592819738) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 55528894275619) (lf 139651399639166) (lf 55528894275619) (lf 55528894275619)) (node (lf 8707854109071898083468) (lf 1112516660436992008) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15638257893) (lf 9445804897225986129928) (lf 15638257893) (lf 15638257893)) (node (lf 3195173) (lf 7305757417884556427296) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 90119) (lf 3375401) (lf 8781496943784004911136) (lf 90119)) (node (lf 88253503491431971867082756) (lf 1117009268907638868) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5436465167) (lf 98415821291534) (lf 5436465167) (lf 5436465167)) (node (lf 16712016101) (lf 846754804666957838) (lf 16712016101) (lf 16712016101))) (node (node (lf 10268778629) (lf 3178841) (lf 1044938474622779434) (lf 10268778629)) (node (lf 3825639461) (lf 837753097870065688) (lf 3825639461) (lf 3825639461)) (node (lf 1108007568553951430) (lf 1112492471583473678) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2007219) (lf 1153024868096147516) (lf 2007219) (lf 2007219))) (node (node (lf 10671546515) (lf 3539327) (lf 8781641085360360095824) (lf 10671546515)) (node (lf 35738221977645) (lf 1144024267119116318) (lf 35738221977645) (lf 35738221977645)) (node (lf 9298154428528259072156) (lf 1044956071842349148) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 17114816747) (lf 7305649321597894688782) (lf 17114816747) (lf 17114816747))) (node (node (lf 34636831121435) (lf 139651063988264) (lf 34636831121435) (lf 34636831121435)) (node (lf 8412634141899923931268) (lf 123158724870208) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15772442787) (lf 7231862342004387381256) (lf 15772442787) (lf 15772442787)) (node (lf 70926620958785) (lf 7231862351899992031258) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 1335431) (lf 3522869) (lf 8191345248612301635616) (lf 1335431)) (node (lf 6912548903) (lf 1144039662764933220) (lf 6912548903) (lf 6912548903)) (node (lf 184724396580942) (lf 16577036330) (lf 184724396580942) (lf 184724396580942)) (node (lf 1941613) (lf 936833394284298266) (lf 1941613) (lf 1941613))) (node (node (lf 81605370723245044522893318) (lf 3211615) (lf 1153051255569743914) (lf 81605370723245044522893318)) (node (lf 2023609) (lf 1135017067461705752) (lf 2023609) (lf 2023609)) (node (lf 1549291054145634328) (lf 1112518859862933518) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 8389566565) (lf 990906276626792528) (lf 8389566565) (lf 8389566565))) (node (node (lf 828750302635278472) (lf 1008889885857701912) (lf 9445795937305731367006) (lf 828750302635278472)) (node (lf 103916332548252) (lf 1026919677798285356) (lf 103916332548252) (lf 103916332548252)) (node (lf 122610245099679) (lf 936825697434468360) (lf 122610245099679) (lf 122610245099679)) (node (lf 68727329366109) (lf 1152999578522697742) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 105014032031887) (lf 123151745310766) (lf 105014032031887) (lf 105014032031887)) (node (lf 128107132035271) (lf 1035953272043389028) (lf 128107132035271) (lf 128107132035271)) (node (lf 128108474425541) (lf 1071931485487185928) (lf 128108474425541) (lf 128108474425541)) (node (lf 3195139) (lf 8707709964190497603610) (lf 3195139) (lf 3195139)))) (node (node (node (lf 9463472261) (lf 3350935) (lf 990882084149346340) (lf 9463472261)) (node (lf 32438747504683) (lf 8412417942723020161048) (lf 32438747504683) (lf 32438747504683)) (node (lf 14430150867) (lf 120955675271260) (lf 14430150867) (lf 14430150867)) (node (lf 69826438291503) (lf 1062937482385784864) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 14027071629) (lf 3195245) (lf 8781641074365243818044) (lf 14027071629)) (node (lf 3825541145) (lf 9371972893730832941080) (lf 3825541145) (lf 3825541145)) (node (lf 14967087323) (lf 990890335050367008) (lf 14967087323) (lf 14967087323)) (node (lf 9298276040562678857908) (lf 1071984264059142248) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 8043492070650799079562) (lf 109964250284060) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12819325087) (lf 1117018059967332396) (lf 12819325087) (lf 12819325087)) (node (lf 70925010329681) (lf 8190993954647226564616) (lf 70925010329681) (lf 70925010329681)) (node (lf 139104127525053) (lf 8781532962685419290638) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 53330676293663) (lf 1008913531397734458) (lf 53330676293663) (lf 53330676293663)) (node (lf 745539) (lf 76974941167624) (lf 745539) (lf 745539)) (node (lf 9003074085041038983332) (lf 9445615746041636225032) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3244303) (lf 8781587012478017601562) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4765048839) (lf 3342663) (lf 8707800041680603316260) (lf 4765048839)) (node (lf 61026049810447) (lf 109961363685400) (lf 61026049810447) (lf 61026049810447)) (node (lf 1098999269653364932) (lf 135805659086958) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2105583) (lf 108861046964266) (lf 2105583) (lf 2105583))) (node (node (lf 5704687641) (lf 3252619) (lf 9445723865418042146884) (lf 5704687641)) (node (lf 855787295844221082) (lf 9150395794262824747036) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 12839492372788973043740) (lf 1112503469786923068) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 1153058410315284712) (lf 8781343811501069385742) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 103914654638235) (lf 109964250300446) (lf 103914654638235) (lf 103914654638235)) (node (lf 811075) (lf 963880283500363828) (lf 811075) (lf 811075)) (node (lf 141302345490641) (lf 8781343808202534502408) (lf 141302345490641) (lf 141302345490641)) (node (lf 140203773386943) (lf 8707854072781503954958) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 15100813469) (lf 139647305891904) (lf 15100813469) (lf 15100813469)) (node (lf 1794187) (lf 846751500763291656) (lf 1794187) (lf 1794187)) (node (lf 9076870068535266394278) (lf 8781641045777941495816) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3326235) (lf 8560027928508030550048) (lf 3326235) (lf 3326235))))) (node (node (node (node (lf 155659) (lf 3162411) (lf 8560172043696106668064) (lf 155659)) (node (lf 88255274414894044026257412) (lf 1117010368419266646) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 7449862223) (lf 98416626597914) (lf 7449862223) (lf 7449862223)) (node (lf 1925227) (lf 990869992743075854) (lf 1925227) (lf 1925227))) (node (node (lf 122891) (lf 3342681) (lf 1044942872669356074) (lf 122891)) (node (lf 103916265447589) (lf 8264979098121896673304) (lf 103916265447589) (lf 103916265447589)) (node (lf 9076798001593970114710) (lf 891790796242968590) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023603) (lf 999906878811783236) (lf 2023603) (lf 2023603))) (node (node (lf 1253401) (lf 3342721) (lf 9445777915210640457808) (lf 1253401)) (node (lf 68723839311917) (lf 139646432804904) (lf 68723839311917) (lf 68723839311917)) (node (lf 53332690001951) (lf 1112518865231642718) (lf 53332690001951) (lf 53332690001951)) (node (lf 9372081034554964132026) (lf 8560027918612425900046) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 52229017165839) (lf 13086752812) (lf 52229017165839) (lf 52229017165839)) (node (lf 12027736550504854511682) (lf 1135030259721961536) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 59930162520133) (lf 8191093033839028895752) (lf 59930162520133) (lf 59930162520133)) (node (lf 14167680481138641207360) (lf 8707601877799440515098) (lf 14167680481138641207360) (lf 14167680481138641207360)))) (node (node (node (lf 1597579) (lf 3473719) (lf 9445723845626832846880) (lf 1597579)) (node (lf 126455045701766) (lf 1135043458626453624) (lf 126455045701766) (lf 126455045701766)) (node (lf 184724396580942) (lf 107761535737924) (lf 184724396580942) (lf 184724396580942)) (node (lf 1639370194860933164) (lf 1062934183850901530) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 10805698701) (lf 3342687) (lf 8560172059089269456956) (lf 10805698701)) (node (lf 1564839) (lf 9150539907251877609496) (lf 1564839) (lf 1564839)) (node (lf 1549304248956256280) (lf 806232304564568090) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 7852564533) (lf 1071971069919608912) (lf 7852564533) (lf 7852564533))) (node (node (lf 50031738740763) (lf 1116976279800709144) (lf 50031738740763) (lf 50031738740763)) (node (lf 1135011022429913244) (lf 1135009369000722476) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 9371954918371161194654) (lf 1062926487001071624) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 114852675792889672658288700) (lf 8117414147233648443406) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 122608365592719) (lf 878304193998700596) (lf 122608365592719) (lf 122608365592719)) (node (lf 114912455598217) (lf 1144040762612105318) (lf 114912455598217) (lf 114912455598217)) (node (lf 130307766132933) (lf 8117414143935113560072) (lf 130307766132933) (lf 130307766132933)) (node (lf 3318163) (lf 8117450182627737239578) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221601413) (lf 3522881) (lf 8117414159328276348964) (lf 13221601413)) (node (lf 90068884478223274941366282) (lf 900806797093486616) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14430134419) (lf 135804585345118) (lf 14430134419) (lf 14430134419)) (node (lf 16040943847) (lf 846766899294863396) (lf 16040943847) (lf 16040943847))) (node (node (lf 1712289) (lf 3342701) (lf 8707755023276515573828) (lf 1712289)) (node (lf 16711622837) (lf 6862900449926877265948) (lf 16711622837) (lf 16711622837)) (node (lf 14967070931) (lf 1112519960582537248) (lf 14967070931) (lf 14967070931)) (node (lf 974935) (lf 1153052355886841966) (lf 974935) (lf 974935))) (node (node (lf 1286173) (lf 1026927927893983260) (lf 1286173) (lf 1286173)) (node (lf 35738222010401) (lf 1116994970222805038) (lf 35738222010401) (lf 35738222010401)) (node (lf 8657838173) (lf 9445372551661757775880) (lf 8657838173) (lf 8657838173)) (node (lf 9335178535360133824700) (lf 8560181040999756775438) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10625612834976808796184) (lf 1135014320964337722) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 1695949) (lf 639585917299965960) (lf 1695949) (lf 1695949)) (node (lf 61029942616135) (lf 8707754990291166740488) (lf 61029942616135) (lf 61029942616135)) (node (lf 3178773) (lf 8560289133987883630618) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13355835527) (lf 3260747) (lf 8707854084876131860516) (lf 13355835527)) (node (lf 11142328850567594852390) (lf 1116976278525018136) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1098999269653364932) (lf 806229005224329230) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 17248919761) (lf 127552744914986) (lf 17248919761) (lf 17248919761))) (node (node (lf 10182981059645553180690) (lf 3449251) (lf 8781695121958818873412) (lf 10182981059645553180690)) (node (lf 1126004372998078618) (lf 1008892084880932892) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 123709890928845) (lf 999906881429028932) (lf 123709890928845) (lf 123709890928845)) (node (lf 1153058410315186360) (lf 7231844330904412749838) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 121508719730843) (lf 1116979578335592478) (lf 121508719730843) (lf 121508719730843)) (node (lf 1859779) (lf 8265096207105371308084) (lf 1859779) (lf 1859779)) (node (lf 1013431976714698912) (lf 6936696422425988169736) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 9445881518900173848766) (lf 8707863079980758712334) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 2885984291) (lf 123158724870211) (lf 2885984291) (lf 2885984291)) (node (lf 14832771277) (lf 891811141637423112) (lf 14832771277) (lf 14832771277)) (node (lf 57731273498665) (lf 8781650052977196253192) (lf 57731273498665) (lf 57731273498665)) (node (lf 3490079) (lf 882793492458586144) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326251) (lf 7674737335355692335136) (lf 77978150488493595035746308)) (node (lf 98967120789636) (lf 1117015862219309152) (lf 98967120789636) (lf 98967120789636)) (node (lf 14966989007) (lf 98417029251104) (lf 14966989007) (lf 14966989007)) (node (lf 7449960491) (lf 1071934786035892238) (lf 7449960491) (lf 7449960491))) (node (node (lf 1171595) (lf 3539291) (lf 990906273405468714) (lf 1171595)) (node (lf 1098979476296319140) (lf 954846689523925016) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 8120967255) (lf 990869989521514510) (lf 8120967255) (lf 8120967255)) (node (lf 1859795) (lf 1153029266142658628) (lf 1859795) (lf 1859795))) (node (node (lf 270361) (lf 810731500307120152) (lf 8781650099156684619868) (lf 270361)) (node (lf 68723570810909) (lf 126457259802664) (lf 68723570810909) (lf 68723570810909)) (node (lf 69825364451359) (lf 639588122027474952) (lf 69825364451359) (lf 69825364451359)) (node (lf 68727732019293) (lf 882783596853936142) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 86441664369572614550798358) (lf 136347495456812) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 8486466157489772093634) (lf 1117010368754810966) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 59930430971941) (lf 846751500763217928) (lf 59930430971941) (lf 59930430971941)) (node (lf 17249067257) (lf 891797393312661530) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 7158066364012550996100) (lf 3440955) (lf 8707908125872637149216) (lf 7158066364012550996100)) (node (lf 57728185999397) (lf 702645107438092312) (lf 57728185999397) (lf 57728185999397)) (node (lf 15101206729) (lf 108861047365702) (lf 15101206729) (lf 15101206729)) (node (lf 15906726117) (lf 87970325807136) (lf 15906726117) (lf 15906726117))) (node (node (lf 1171593) (lf 3228003) (lf 7674737350748855124028) (lf 1171593)) (node (lf 2023575) (lf 9150548914451132366872) (lf 2023575) (lf 2023575)) (node (lf 8255152219) (lf 990890334647713818) (lf 8255152219) (lf 8255152219)) (node (lf 16712114389) (lf 1062970467734618204) (lf 16712114389) (lf 16712114389))) (node (node (lf 85232590957989897477251082) (lf 1144021517937393688) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4362592287) (lf 139646432968748) (lf 4362592287) (lf 4362592287)) (node (lf 1843297) (lf 5903597689503081414664) (lf 1843297) (lf 1843297)) (node (lf 139105067049149) (lf 8781496933888400261134) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 8191210140627843104910) (lf 1008913530995081268) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8560226109437932765320) (lf 8265105231896812109908) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 134706081079461) (lf 8781496930589865377800) (lf 134706081079461) (lf 134706081079461)) (node (lf 3178761) (lf 7674737332057157451802) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1006706695) (lf 3227973) (lf 8117450188125295378468) (lf 1006706695)) (node (lf 33538124898341) (lf 810731499300388888) (lf 33538124898341) (lf 33538124898341)) (node (lf 6241820741) (lf 135805256433768) (lf 6241820741) (lf 6241820741)) (node (lf 140203773485287) (lf 990882087370981412) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 221203) (lf 3309935) (lf 8560226106682844512324) (lf 221203)) (node (lf 34638710399019) (lf 810733698323677212) (lf 34638710399019) (lf 34638710399019)) (node (lf 16846119067) (lf 936847139790258212) (lf 16846119067) (lf 16846119067)) (node (lf 2023639) (lf 6936669404126758780942) (lf 2023639) (lf 2023639))) (node (node (lf 4093878299) (lf 86870747086878) (lf 4093878299) (lf 4093878299)) (node (lf 11806492703664705601592) (lf 139651399532590) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 70925010313249) (lf 6936669400828223897608) (lf 70925010313249) (lf 70925010313249)) (node (lf 70927023726655) (lf 8117504219226196017166) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 10625756967207516225560) (lf 117660831105088) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 1679499) (lf 806229004821676040) (lf 1679499) (lf 1679499)) (node (lf 108203214782563847118798886) (lf 8191291192222633558024) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3293461) (lf 8781713113267584204826) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1122313) (lf 3211601) (lf 8707863092075386617892) (lf 1122313)) (node (lf 417827) (lf 1116976278525034520) (lf 417827) (lf 417827)) (node (lf 5839151175) (lf 1112477078420455438) (lf 5839151175) (lf 5839151175)) (node (lf 1908945) (lf 882808890453426236) (lf 1908945) (lf 1908945))) (node (node (lf 1237015) (lf 3375485) (lf 8707854103567829532742) (lf 1237015)) (node (lf 35738222026781) (lf 1035937875927810076) (lf 35738222026781) (lf 35738222026781)) (node (lf 123709890863261) (lf 936857586157355078) (lf 123709890863261) (lf 123709890863261)) (node (lf 8389615675) (lf 8191075022739054264334) (lf 8389615675) (lf 8389615675))) (node (node (lf 121508719730829) (lf 107214463729704) (lf 121508719730829) (lf 121508719730829)) (node (lf 1459221259480481796) (lf 9298167918430513791028) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 6913040483) (lf 8117288043145546956808) (lf 6913040483) (lf 6913040483)) (node (lf 70927023841377) (lf 9445777878926756741134) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 15235063971) (lf 136352864755832) (lf 15235063971) (lf 15235063971)) (node (lf 15906611405) (lf 990890333439754248) (lf 15906611405) (lf 15906611405)) (node (lf 1621353597059760168) (lf 9445777875628221857800) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 3277089) (lf 1062937480237760544) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 1335429) (lf 3375413) (lf 8560226086891635212320) (lf 1335429)) (node (lf 1026919682161262724) (lf 1144037463741677664) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 16040845519) (lf 90169349693476) (lf 16040845519) (lf 16040845519)) (node (lf 16846266603) (lf 84671790923802) (lf 16846266603) (lf 16846266603))) (node (node (lf 1171471) (lf 3277149) (lf 1153035862406725674) (lf 1171471)) (node (lf 1515699) (lf 1008916277895102488) (lf 1515699) (lf 1515699)) (node (lf 6510256153) (lf 999877190588547086) (lf 6510256153) (lf 6510256153)) (node (lf 8389599349) (lf 1044943974597197894) (lf 8389599349) (lf 8389599349))) (node (node (lf 3825475609) (lf 109964250251288) (lf 9445777921807710224476) (lf 3825475609)) (node (lf 95509714830349899516968988) (lf 98960341893164) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 105785658228184424395685918) (lf 76974941093896) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 70926889558109) (lf 999877188910399502) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 122606352326811) (lf 13086752814) (lf 122606352326811) (lf 122606352326811)) (node (lf 8486466157489704943750) (lf 1035951073020133472) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 64328745918501) (lf 990866690986557448) (lf 64328745918501) (lf 64328745918501)) (node (lf 17249050849) (lf 1153006175592464410) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 4630585349) (lf 3178813) (lf 9445795903220870905888) (lf 4630585349)) (node (lf 10920940896786378440740) (lf 702645109048705048) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 6107603027) (lf 114358605504592) (lf 6107603027) (lf 6107603027)) (node (lf 16980484301) (lf 936836692819181600) (lf 16980484301) (lf 16980484301))) (node (node (lf 10805682313) (lf 3457383) (lf 8560226102284798001212) (lf 10805682313)) (node (lf 3825639465) (lf 9150593950447406153752) (lf 3825639465) (lf 3825639465)) (node (lf 6376087579) (lf 882803943993278496) (lf 6376087579) (lf 6376087579)) (node (lf 16980549813) (lf 1062971567246245982) (lf 16980549813) (lf 16980549813))) (node (node (lf 102815008792731) (lf 878300893853155356) (lf 102815008792731) (lf 102815008792731)) (node (lf 8523341883) (lf 136352864600108) (lf 8523341883) (lf 8523341883)) (node (lf 53332690051105) (lf 7231763262812585050120) (lf 53332690051105) (lf 53332690051105)) (node (lf 141304224522429) (lf 8117450176030667472910) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 35736342749213) (lf 1144021519816441908) (lf 35736342749213) (lf 35736342749213)) (node (lf 647235) (lf 9298276029010826690656) (lf 647235) (lf 647235)) (node (lf 9003074085041039229092) (lf 8191237149027105013768) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3293449) (lf 8117504225823265783834) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1543626759) (lf 3162439) (lf 8707755005684329529380) (lf 1543626759)) (node (lf 25841409253391) (lf 1116976278524985368) (lf 25841409253391) (lf 25841409253391)) (node (lf 958549) (lf 135805524869228) (lf 958549) (lf 958549)) (node (lf 1958125) (lf 1071946880663797796) (lf 1958125) (lf 1958125))) (node (node (lf 945853788618670227) (lf 3391859) (lf 8191345268403510935620) (lf 945853788618670227)) (node (lf 94905178124558541550665770) (lf 6862999529118679597084) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 68725718556701) (lf 122057803939882) (lf 68725718556701) (lf 68725718556701)) (node (lf 8658034793) (lf 8117261024846317568014) (lf 8658034793) (lf 8658034793))) (node (node (lf 6241394717) (lf 837756401438113822) (lf 6241394717) (lf 6241394717)) (node (lf 11806492703664571351072) (lf 9297996781644673400884) (lf 11806492703664571351072) (lf 11806492703664571351072)) (node (lf 70925010214945) (lf 8117261021547782684680) (lf 70925010214945) (lf 70925010214945)) (node (lf 115457101795695841518534718) (lf 8781587005880947834894) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 123705863954585) (lf 126456924258368) (lf 123705863954585) (lf 123705863954585)) (node (lf 1695883) (lf 720650715156185096) (lf 1695883) (lf 1695883)) (node (lf 131407277777063) (lf 9445669789237164769288) (lf 131407277777063) (lf 131407277777063)) (node (lf 3195163) (lf 7231862355198526914592) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1188972292462395396) (lf 3342673) (lf 9445795905419894161444) (lf 1188972292462395396)) (node (lf 1466531) (lf 7822230218754297856024) (lf 1466531) (lf 1466531)) (node (lf 52232641470535) (lf 1112479277443743758) (lf 52232641470535) (lf 52232641470535)) (node (lf 2023669) (lf 999902480765272124) (lf 2023669) (lf 2023669))) (node (node (lf 10268893331) (lf 3383707) (lf 8781713137456840015942) (lf 10268893331)) (node (lf 68723570860085) (lf 109961766338590) (lf 68723570860085) (lf 68723570860085)) (node (lf 9298167940976811344076) (lf 1062963873282097232) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 17114833147) (lf 9445453619753585475598) (lf 17114833147) (lf 17114833147))) (node (node (lf 990895282853224588) (lf 125357412614184) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 125907571875973) (lf 1035937877941076026) (lf 125907571875973) (lf 125907571875973)) (node (lf 15772459235) (lf 8781370829800298774536) (lf 15772459235) (lf 15772459235)) (node (lf 70927023611969) (lf 7231844337501482516506) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 29140078370853) (lf 139651400097918) (lf 29140078370853) (lf 29140078370853)) (node (lf 1695823) (lf 1062947927477813256) (lf 1695823) (lf 1695823)) (node (lf 136904835916005) (lf 693632417336082446) (lf 136904835916005) (lf 136904835916005)) (node (lf 3227941) (lf 7674692299359418548256) (lf 3227941) (lf 3227941)))))))
set_option maxRecDepth 524288 in
private def p38418 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ee2932c58b0435498e02883f108ca16ec1c5526188360faa922c4cb2489497e1e783db0a01235e45688d6a4bb169c2d8869ca4b70fc41b483bb070d49663aa864ca4af0b1c46d52558b9e17d2929c41f098e1594296524b8076492a928c8c90c5d493e08c887f00fa1f0642387c0a49b156473d524b823201f2924c6bb0e95453e08e855103b1088602e923284330a7433e914f1055007e110801f0431491e0d282b8a48b132434e5243a38a18ca914d2291c7d48963de807ca31b20543f24831853a214441847df91ea1f7a3fbd2250fed226e8c6889aa4830124110523f86d20fb41c2523d80ba48ee01d9232a16b0da40288386a15b42b439090b485d709f4175523993b627a43bd89e2913f227c46a8858a41b1cac318480fa41a203a91bc45b01d948d63dc9233823a01f28f4c3c307821cac8f452318aae1392917c2d91fed1f763ee80ed11e61f3a916c4470d3947a68f48630939b273440748df91be19f2915c02704351fbe45887eea453054c71352278b1618ba912c8d50f79488e22d84e2a4431544271521f8eca1a7290ec189243715148a2521989c6485e8f68876918f231c47a8876a4230fc490852158f721f4647a87d0a32b459c2ca9194a4230da490884fea42711942319202a42311942319204a28f1b5c8a3520f822e03b23e9c8e70fa548364798852a4170464041c03b01050ba613e82e8a4131f7447987f0a357131c8d5520790fe1fee42387faa40b480c1f549e78dae279a901c6230c421a72900c113007647fe06b80eaa3fb153c27051cd80660faa2b4c569239947ee3b38530a3f31c1417451f786de1a728fac54523e704740ec431d85b20c72420c8f5108147c68b588c4a32f05441e2c3c50782465a8f7c8d50fed47b647a889a89171b5c24551eb8ab610c28f4c8cb22ca13928f3c4c70a61479626387630ac614c28f1c55f086147860b084e4a3bf0da41fa804f0b660e1a8eec5590861476e44f88d510f610c28ecc6d70da614d28ebc6d70da614aa8eac2ab0d32179a461c03f0b3608e44618376a3a70a0c10e47e391aa1f8a8e8c2d91fdd473e2ad8e3aa39b1d8c29851cb8a9a383a39dc04b01191cc6398873b0d39472603483a50735471e55484a3176547168da88a0a3870a0413f8036919b22b44668630a38315342ad9026a37f153475951bd8bba0e8c1cd51bb90fe228c21483c109c500ae015801d07f602728dcc227225146de2aa8430a36b22b446651b387ea0272299c051071114be29983db0a5d19561ee83e50a59194632a865107d546c60848488a30b1b4c1a491848edb1b4c3b651af84f60b3414a42e784fa0b9a4e6c8f30f6e01f24e4c9cd0f0627228d6c07d0f871f0c47987b6a3571594282487390e60f328d4c85510ed0b9e1a382e68dd71b4437547bb91ce1eea377c6d10ddd469e47a88c6a2a31b448a851a585a245428d1c10102490b8613a812d05c1468613a82e0a33f026404b919d854a0a840d8519b820206c41508124a33312fc0c88134a32f035c09a485591ea21528cac8c906ed451e08689e7888e122a4f0c86111ce1f1a4ecc8a511e621d2411c8ef104520ce47f8832904f209c4f048db847e0a748a38806904f27644f347b38f66209a3b4c6d30dfe1da20bdc4f302f5202e46d880a943b38dc73581551c3d279e4f387871439464e42688ed91de23b214cc27b053127663bd877d13b1464637f874a836f208447541b383660ac40db518f82b2386a8c6c8f50fe5462e3488748a3130b644e4484f8f66213a8c3c57d0b7922fe46d88be91bb1b4435c82cf0dd11ed63da88dd0cf9208647d8820a30b1c243b648298f6a20a414e513384fa44ca8c1c27d0da61c2434e429384f60a4a14bc27b052d460637b82df84ea0b7a899c709226508be0fa822ea2ff21643eac8d50fa945f6223846c8ea313340a3474d8ea21a043a6517b84fa1c1417651798dae04142238488a2ef09f41734abb8d7a1d3a1aec35d053a451c42446838da22aea2e3c6d5045a16142f345c18d021a4c23541298b821a0c2e3412382520a9409151758d8216f2461c85b0bee1ebe3d788c2a2e7459c8b488c99192215e4738856a2e3215447a8888a25f013c8974ab784e228c614e881b11de20b21cdc36b073527865188a170efe2782238cab705621dba234c4690d0a11c2482c905103b236c40e4ab78da612243498768956b2ad45578ab709222afa8b7c2d10ddd2aee16886ec956b2aac55a849315592aae24b849d15552ace5668abb09262aca8b6c6b50dcd093e049824ea2d723cc407516986c2165401f8376a2cf1654317516591aa227a8b1c3610b420dda8b0c3610b4201141bb515f807a08e403f48158f5e20528aec61b07d5456e022836106ee083c42d8803915a200a8acc7410d39204647a8810a2af028c89dd13b1021455626983eaa2a7017403f51518d661baa051c08f0145453e47d88de90bf23cc42f514d8ffa23d43dc514b851a452614e881f228f23fc4145145822607428a1c06301452cf62e78b3ca26b0d2c37f9134a28323cc3e1513f91e61f7289ec7df227723d43e247ff91ce1ffa89cc5970c5d44de1998275048e0bd416f51358da614943ca876ca2670d2417742eb86921c241755131884602aa897c3f5070d44b615e8273040a0c1c146512b820a12225a7c333066a2d3a894c5770bad) (ReplayFast.packedGroup 6 0x35c997448d821a12328b8c37522e2129a9aec6bb0b7d4d6e207882aa6b31174997917f06e94d5e3ec88a2a6ab06b40d782b8889f113c24552c58a7e4b129a9d3151ffe06040d481d10a8a42f2949c22100ba102423c9292a6a30fac0a5870b05d14d3e26384fea69b120c228534ba34220f641e867ca693062425f8134a68f185c127527380d601b415c5247881649ca0d3c1a7248d4d1625c8185026a4d0e90481d0a56312e40c292b10269090e414880704854d069019154a67f14d4296933d8ec615d2907c45b241d4cee89d80a4a61f0dac9875339831e151499bd329266b07448f787c8a667027c06853318f6e4504994532f88ba483a996c04901194ca62089328878b06141e280a0a657035c0765329831e0282993c34705d14c96308862ea647186c8aac09922a94c861ff841307d6186c861531f8a0e052c458c34711614c7611c9152a63704748fd53198f7648ca47dc41b11f54c5e29e84e0a62b031473d531387f64c46026809ca61f186c930530d8fa61f82985c6b925d54c261f985af24c54c1e23c9302a60b15b428253038816173c1c753018c3e187434e52ff8d860a6297ec1810ea14bee01880d3042e0a0c07852f988f20e42944c61703de4a228acc3f707d6141430f9158a5ef491434e861f07d54bd630b882ea5e7162c1bb52f186d20fcc1f552ef8dbe1e22973c3f325cd4b7620892dca5db07dc2ed8588a5d70b3c37552e98062086a973c5b921694b961678294a5c721548fc52e189aa1a7296fc8bd115a168a96ec19101414b6e1f983a50b72498a96cc0510b720e2a96bc3490e121dc296ac57d0bcd4b4e38884e6a5a3111c24452cf8cda170a966c7e307994b2e42a9286a5931b148d752c7897204e2962c4b309c54a8e25992a2a587217c42952c18b360dda95fc85f0f6d4af642b928ea577112c06f52b98ec614aa95bd1b50f594ad606b81590269042e083810b006d4ace8a080a0a5631f8c3e480a0a55f035c09a52ad8f8a0282070c3610ffa21543d3820f01c20de2955c6c10b894aa60f7824ea54f17741cb52a590a612e441552a38a72138a8aac41f22a94a862c58386a53f1b042df529d88a60e2a94dc069006d4a668bc8398a52f184c0f787b110e54a569338376a5271edc42f8390a523222c44e528f80864a1a946c81710e517660fb85d8a51722d445e528984ce093a943c45706e94a160fa8036a50717842c452818796139293fc5ad0b761a722b4c4d30ad149f62308378a4f344fc25c9279026949ee89f84b9027249e6009882aa4ef116c274527581ae04e2939c5cf072549c61c9926f8c9649b646b8864a3f7015c03e51f988ba0dd28dec47911e946e602b80a0a333106c1cc45d98b5217642c4512980ae028a555c41d00de02aa486c70906920ba2485c19111c223fe00480a091f717741cd48f980de224247ac063072123ce8618267210923be8a080a291cf0fc493148e5880210aa2b4c41f0ad1238e20f91fa91c302448cc48df8d9a46e246ac6c508d911c636984709177128c555424d81260932129c09304a522de36691288baf1b342eb437586c20dd212ac09304a90946049825086f30d841bc437386c20dca1bbc36106ed120636784808dcb1b24372475d8d961d723afc6cb0ebd04ee048813a826702440994139812204e209bc091026d0e3e1b1838e87270d8c1c94135812204d2052c08f01490a36139828c814f023c05340a1811e02821c8c363072122c613e91f89123106c8de4851883e479241ec85110792036428880c908f23bc44847db91de1f6a3d8c8470f6121164238844902f211c40b4805908e20123f3c8470fcd1f6642387d88f9b211c3e6457b91ea15ea417c8f5105d1e9e47a87a68ffb23d43fe486d916221b23f4c8b10fd122d647d88de916723ec47c48ad91f622ea41ac8fb10691fae47f87ea914b22b448640fd91aa03f244bc8d51215223646a888c9103239c44047a991ce1ea2445c8e711152186473886090e323cc438444591e61112415c8f310551e9647987a4912b23cc452467d91ca19f2449c8e30cf92246470867c8af722d42bd4881916e15ea438c8b30af5131644b84c490df224c262486d912a1312435c891098911164408444879b21bc1e6486990da0f32417c86b079920b643883cc905721a41e6429d905e0a723edc82d05391eae415829c81fb1f6c07e40178f56005a3d3c7a7002d1ec63d880168f5b1eb400b47a98f52005a3d2c7a5002d450e206808f2285498e0258386a34b1b448d251b3812a46ca8d8c44f236114ce1b485328ea302643a8516f8da245ba8b6c6d122d9052604c8148828b02640a2414b8132052a0a6c09902990e7e1b5839e872f0dac1cb5131812e44c2055c09701550bbe13e82ee85db09f417647718da61dc23b5c6d30ed5051e04c814688a30db4228409d812a0272376c6d10dd91ba636886e88dcf1b44373438586d20e123b7c6d30edd037e14080de852b09ec14a45e98daa17a22f2c6d50bc944b6357912c8bcf1b542f3439d86d60e721ccc36b073116261b7858887070da41c1438b86d20e2a1c4c36907110e1e1b4838683f309fc0fc512b8dae44aa243c6d7090d123e36b848e89131b5c244448d8dae12328eac36924c51a3e34791d4a25f0da4897526b88a61402455c8d5115549a61b0811908ba01f41ba926790aa)) (q (ReplayFast.packedGroup 6 0x19b46da8613022e024c214887710ea21fc3e8882f10be1fec8d98beb03e546ce0278003008236142d9838b2366007c229814f050603ba5f5c063098702c469e41f3809e0d8c1c8847d08ee46cc3e8811701262fac5f3814f02da07440ec8d57030e035c26187a701da03ac0f981f108be0af410c53e1a77a10a29efc7c323714f5e9eb80e11c424f7c2ad803b27c621e43dd923300ae4f829f1c429080e4f860588f2aa7bf4f5407053dd88024f662ad803b27b14f6e2ad93d99ffa48ca9ebc0e11c4239e49eac03b27a710042ad93d184423ff69d584289c4338847fe80c51add4f3e266814a9ffb38849e780c51ff94f3e07093cd80ba493c47253cb8f76492a9e4c05d24954ae620f92b8a5674acc3db539d879a45942704e219a4239e41dd83b501c24e7471053c7a54612cc9be53c58d2e1892926c0510b660e2a710c0e11cc6388402e803b01c238e405d81191c0e01f43db87bb2282217c43c80a301420e4421482670302143c9268e851cfe15a47434e219cc6024c02e83630076388406b811900fa1ee43db87bb0fa21e9c42f887903da07bc1c884291c9e124402885b323a7474c07853c38c3e187423284630d394f060f787a6a49f00ec92753bf823203b29dcc555030a101c9dc8428a77b1f3443f53bb905621d29dcc875228246e29dbc0d709724a5a9d8c2592761161606b8584a76b061405053b38aaa10a29d8c6130b2e18bc1058805900a233a9d7c875084d4eb601e931d11ca4eae3e0887ea7374e6c1c953a988a233929d3c73d09fd496e2dc925aa73b101c9ce420b83de082a9d2c86110f14e8e90b84e8a7431084296539f897220ba9cec4011ffa02ec795531980764c629cdc5ef22a54e661b585810afa00dc1ce839b083246c29b9c5630a094d9e20c9178a6a70dac9a9480f808a203c8b1531588320e6a855c2cd024939ee26981b881c339ec07093669fff00fc94340e1a6e60382796c03f24d121ce3e6887281c33cb47ff885501c242ac91ac03f23f13ffe02b93151ffe0384855803f2469038673d80e1029e4ab29cbc37710b6217440187c10416002c03f5395801248ca9c9d2cd02714e461dd912ea71f4534105538d807a4a4a9c5c4790a354e2619d8ab6a5eb102c97a5387808a16841bc422d897208b29c2c61310554e0e031840d01414dee4308868a6eb08b444c889d227e215c09a800306e94d963e69328a6bf04749b253598c2620ba984c3b126114d4e20d9204a58b184c12748b1829622c40a3522188c24a3c44f92c481c3488407053498e42155c274532185821b92933c267228536b6407837687ff035c85d40e181c20ffc85593151ffe36b4089846100864a3c85fc85910ba1f543e090bda17e03b285bc04300ba499a7d1c5050a021af4380869c81c3038485e8fa3216e2aac07093151ffe36b408983ff2156010c9a987f30fea1f443dd932f217f002403e50bd81ae4c547ff83ff215642ee0219358a16f42dc73d90bb01c242fc85e8421264205b40d48751004a02aa990d0b7262a3ffc1ff90ab1b5a017402192330f721f449af50bfa62a3ffc1ff90ab1b5a010c949508581ae4d22826c70906921daa070d3151ffe36b41ff90ab1cf63cb485f801d0042013482693751e5a015c98a8fff011e0ffc85580431cf602541fc937b082242f4263932121821684842825903de038491a537b9e5a39ec02b93151ffe0ffc855804326f63e8c0b6875103024e068dc93190f8d4dee98a93711ffd42fe6d68f2d262a3ffc1ff90ab1cf642fc1fc9375a6d642ea85fd3151ffe36b479690bf21760ffc855936b80ae010c933d23324ce4a3a861c26722ae4a2285fcdad1e5a4c547ff8e7b26e24daa673c8b30e590ffe91083fe99c7223443143ffa6e60ffc98a8fff1b5a044c01d9375217639ec02783f506d202546718ce71e5a015c99b90bd08324dec7d184d307d642fc89783850d82430c9018447072e154432b8535030248cc3fb81d0a1874dd46d683ff1e5a42fc98a8fff0226430c842812326ff099c53950bfa62a3ffc85d811300ae4cdc1c6803b074648cc85f87b90f7a116c2a887d123de223407680f503a2453c25384af01b2035415e818d09021b7c442884f06ad4dee98a8fff0226035c2a89344a66f063c29f933687ff4dcc1ff44d589ae135467252258faa4892672c5ab0b6a1a72670c7630a6923ce02e803b248e4afc91943ffa6ea36b485b83ff1e5a4c547ff90bb00ba10344798fa3022600ec6708ce524661ee43db87bd0fa247b48a0885f23de2234051932923720e441c990bd0302062c0c684730456134c29685350a6e07649bd90c30baa116c23b84af01ea138c35282c5096e08629bdd31526790ffe85b8dad26f60ffa9bed16507994dee21090bd00764c549498ffe87ff42dc1ff8f2ca5634a2489d914291e7035c95843ff9b5a4c547ff83ff00ba00ec91987b72282028c99490bd083e23ca9bace7b01824dd29bcc18101494dde46b87caa6eb39ec9ba816d255a39ea1e2c05707894dd67d18dad262a3ffc9b88f2d26e702c473d53718076015c91987b90f6e1f7c8a083c4a6df06148dc536d822600ec8d6536b9f464da60b6809ca6cf03046d6536580ae4ce29b1c5b304394d860b692ad809e46ca910c0c11cf51616048836300c606143d392ac845b115c91041f9845a16140fc535f9f46) (q (ReplayFast.packedGroup 6 0x10dc27a80c115da449c7234aed81822bb474183511c8d13d6065843789f21af435f808709ea02bc3a086bb0e8a10dc0f091f306260e2c00e804f28123a0c6978e5d1c5e04641448157147547ce06280bb1d26010c6978e1500ae49a27fec05724952c861b59260886f13e427a8b2106260e0c1c58437009e391c7fe912782ba3a0a7fed1f30a6e449c7fe51f3a182376c8338113239b0a2451d512790fe1fec7418d2f06a247ca7fec53708612c865908ffd1afa404408c945c9ffb045c5218ffd08ba42c27fec351147d2c868648537164235f472380c90162408477d8057080e10a443b887910aa1eec5de80e5288d2c8629b815d1d0636d40898b21086e03840588f3500ae101c7fe9446964305746da81131d06449c0648b2101c1449e53d80e9152d4326858815d20212eb6037841d07312b9e20d92a6810f1d1435d87410d7e02bc27c84f50e22021c5734b2186a236d401f8431003e21dc43c905110aa1eec1bb8083040608045904af1820a122a219c39908661ce620c8572810f07a404380c11c8d021e043815d15d5021e0458087021e14dc39c8aeb81823a0a39cc35103b21fcc4208ad515e21ce404e801f1cb91ce61008203063d02be3a08739015e518251bd1cd029502be0578a3700ee2b9e0f4812295a7015c20380c79ffa01f2057ca370e8a1d0439c86bd0d762b9c7668dfb021e2b4c81f80af018e2eb47bd9111098e133402b8407224e3f640c891b90f8e1eeca2a944721e52b4e1fc8dfb219206ec0ae80c9222202c47bd8aeb0a02131c266912703663f640c4854915a52bae0b693711fb12b9e3a0873928bd2b961f8838a94ff0e4c9d2842a948f06048984a378e821ce453f8a3702e63b3251bca7f0e8a1d0439c90c90d7a28dc76680bf015e37ec7bd803b00ae046403e87bb10f2516a51bc7410e721af435f86bb15ca28dc51d8a43148e080c83f91d508ba43ca572c7410e721af435f87450d761a045728aeb023237ea572c6bf0d7a1acc57284a115cd29fe3a287410e72432435f903f14fe0574993811714754c9e3a287410e72432435f86bb0512007c83f4aeba1920a2483f8049043a00c457584cd02964c9c0a34aeba14e43247ec82ed05b22bac0738a3c94ff1d0439c87450d7e1af435984f928de29fc83f547188022a0e2ad842894ff4324144903f022e29fc541849d150151be35f86bb003d51b6018821ca8d71524214546987e2519e025838aa8cb11cca31c40d11e951866fd945f81823b32576ca3f15c2039c576545d88ba290aa2dc3f9029e055c0ae8fd9207e133405780c70a023dec888853728b3101c2145457832246e2a2ac3f10716013c766545387e20e0aa28c7470e8a16f2a27c4f10d7a1d22a26c52528970d2c3b75449a8923c1478785951e215126a24859b0b423dcaa24cf450b2e3d0a98ac3f902ee027258fc48b262a122245dc48911752b6e93f831380a20e2a180c30d06260c045ad4ad995b20bf456b82f315b50bf656c82f705fa2c7a94ac057256601fa595c54108512b6656c8b1d06122caa597c17506592ca694a8b3516520bcc5975295a52a2cac17f8b1ea52b0be41858b1c820700fc94a944681ff040c07f8036a88f00fc03e5445880e028a8d6c40700ae46b4051544390ea10aaa1ece5d1d060a24a1e490ba27e4504208890aa8831f8c43d543f8b2a0ddaa1ece5d1d8a3a4c22e859b16e150ee02b80631a4950e603193f0a86f17841cf48c386c2230aa1ac6c5052d50ce72d85a11d89240639788b3120150c620380a4a85f018c20680a6a85b1504a15c403085d50a6203842aa84f46a42155321a3520dca5dec04306e92ee6352932091fb1ecc47e4bb780ae01fa038c07107352ad602b93f091c344f447048bb956a22ec5db8499092a2eea5dbcbb9093e2ef245dc4a11176126c5db54258c221014415542390ee4ecaa10c18108e6147aa0fc1810a595076a0993b2a57b138c95e889ca83712e4272541990ee5042a0bc4b3080620ba9acc09326b15056a08941390ee2154947450980c60e4a281c50307a61422a08c54d08514dc60a89370a81f4594274540d8eaa1472a05d13f026550260b48750a56b12e495a540788b64a8a273c89f09cd50161ba889f09c5500e3098252a80301741c853ff8a9a115c21493fda3520dd21e2c11302a2035c07687cf228244fc1e253fb842e086c30388dca7f3134c0a447038e021c0c1f553f78bda22da47dc3ab00d223ea9fac36907e20faa5d6c3f902e614023cac6ff0f2a1d2237dc6fb23411aa635484df0e5d0d663bc833906b12ea6329876e974f19443b54b19864a46ba58bcba716322c5c2f68b14974f2ea42f985f1174d2ea65d685ef17514fce8b4917310ae0f0c43c842aa7e3101c21593bd01454fbe263841f07d5496e028925aa7db101421553eb80ba4fa69f292468bef17dc9f3c7af10c94f969d288e483e707cc1b883b48ee30d2c3b853e38aa6109a9ebc71109fd4c7e13380a2a3670f7432a852b06961daa0f8c1f10456093a404c80b1049168e11f88090b45388698f8146915b05a42668500901322b440441f381c20eec71093d71b5636a46cb84011a4207cc6d7845b02be045c2ad85eb085246ec43b88790fb21fec8f6888b236607440ec84e9095e03d419b86ab058a1e0c372919306ad2fae2b192b883e70d8c200855b1a42) (ReplayFast.packedGroup 6 0x1ec443f4cf38fa61fd2665c7d910fd300e665803b1805332e66580571805332e6658c038182300a665ccf3029e03146658113244a5502679c08f04f209dc9568cf306c21e943db9233018a332aaa0c27904e654fe08980eaaa7b0e94931553b89963392a23c05d288d50f6200943caa7313340b78506a443057c9105537833e134c0b38146aa6b00243f987d101d954ce16886eaaa63101ca084e878ae614026dccdb91d0d54be2ad94b2aa5b10541cc5441a8d651048424f3988320faa6dccf39018236e2a95c7ff102551ae201946aaa5311cc256552780ae4ca247bc05524651cbe3da88f70e5d54961f591f786da47da998c057266248ca1ffc15107fd48d691a8876a10b0544842551b807e4ffaa8bc3c1085154562aa803f08c2044c0af9009a3761f043ec90bc9e733a1c80495172a2a0384a8d8e870162527c79c5517aa2a038474384072a2d452e358914aaa47054499553b1807a4ec2a90c6b70dcd48161b4846309d648121d6c3ad0b6642d2a8fc36309661024415551d8b160e0a9d8c2392761546e3dd88791505546602e92f8886f138c2019165086d545e0588f38aa2b032474352d987e64b62a89c04b074a0e12a88c239007a523291ac8552469543e42e87c1246554368a68206a0130314804550b880e4eca9efd3df2475542602b8f2caa0f111c243550589664d6a8cac361232906dea7b81b71771540e1fd809ca727024416c861727254a161b5807325094be620492f8aa03170c1f985be87030e042de83f708dd53fe08281249efb3df40c8900082f7026404a817aa9fb1a842f982c90dc953ee33480d0a9db026404a809729d953e6112823ea9ef1a9414654f5a33e53ce0808126a9e31b7c76254ef9dd63bb416c8ed0a9db380c0c28e1ca9d7096472352b78c2607bc95b862ea9d305d4a6c54e7805a006c10d54e58d661b9aa71ce751d9a096473054e18ef2537e379875ca9bb00b400d94dba61608729dbc041276d09368b5913f04a209341e5801102714cee209933b25115276209949ca9b31cfc28254d78d8a45f2376c6b90dd951d63ed947480c3017c03087da8ddb0b3c3764293859e1ae414954d583de081aa69c7db103609baa68c8c70c61533e00680a2a99b0dac1b68af0a99711cc29548af8f9a22baa64c8f510e94e2e259938aa98f01241478216a98b05dc98854c3a952129aa60c7450d3952fe2638417297d2bb602c8aeca97f158429854bda282510a9e5d3cb0f8d515e2089456a977057c8a254b98f7652de43c91eaa96b4eac218548b80ba522c47254b3822e0742a3fc06f10fa51fc46b83cb0c915276a4e80a2a96311cc1cf54af80c6491a420c09105b2185c93d431b81ae1f443ef884101d604cc0e1831aa95b116c25354aba42e13929c0c057270152961f18036a2a7454c86cd0d9294752948088e9301623d14203842b01623d1443c87bb294552a64458878a94f017c0c580a0a94b031474952b3a56601f2a51c0c1293e370aa50c0c11b85527e02b923aa2a710ec21c86690cf2033c05e90111e8a527c878915316a5527e2ae90f297131dfc5c4522b803248aaa4ec7cb11ae1932a4dc0270b8e0e6a98ec03d26395266205943ca4df102c937943ca92f192c46cc81711b15256034839aa92715f42f254918102523e90a80eaa57f4afc040548d880e015c215948ba75601faa44d31910f1521e25c8185026d520e19a8ab6a2a7099c84843c980ba454c95f9246878f0f1c00983c929060b643f29485902a094aa41c2d902b604e20cdc0db0336051aa40c1f5042d51fe20e8875112a14740c080aaa85714eca15547d84ce46b2a3dc04b07114a560c79294a73700fc43b887510f2215442f87bb27360ddaa3cc405085928de04c84d705ca28da47ac40d11e951de2ad811d15a542d61f690b4a8eb240c3ae5427a84e50faa39c21b003e07dc148869c905b0244309825b05b20f3441687e3102a04e40089402a2c701148b1885b102a46d42d081ef04b2184c8ad94030c660a0c16a8711065d4d968de806326ca219aa37c4b902aa04d2a30c42d28bf231c317545d807e0dd2a2dc3b124c523d642f914100c623d40508473283d07c60f888b6a8ab0fdc1f286390a0d50f602e8392a74f1c44316538990ba1f0404153278aba2a7a934c10d091143261f683a10709430606e8450a0cf1af42354b7590ae0dca5b9c4c70ac64e9a5b8d38904a52dbe1d190b49623148c54f4abd87ea0e12057c1a90299021e5888087015e1afc3a086bd0d761d145b790b107e20c4c1c5946720a200e46da8119157a15642ae80e1019e401255ecdb5157a048c05d80cf1e6a2b4c8604abd95022af41028a6a96df2c4404380af0d7e1d0435e86bb0e8a1acc3428b7116de3a4c06280c10162432480881231b863d1408b9371148a05b47d84b6f87e20c4c1c19467224e3974697828902322dbc5ba8a8109261b7c5b98ec507462bc25b8c5590aba419c5b883f1224e391a833c5590aba43640679010885f15642174b71818a033c7564b2381c203247414b118e8a1aec35e87410d7e02bc021845d24d2117499390c1003e419c1448b2316e2080458853278cee03241b8801f28794a9e26384190a5549a62ac926186ea47ce42b88790861449e027838a95db016c41444f5807e4c6a21bc87b0851021e05786bf0e821af43a284f9010e)))) (q (q (ReplayFast.packedGroup 6 0x1eec98d45e380de178c1175285a50a069ab4ac1c528b15a4e2039426ad2305bc97487508bbf05bc0a3406d80da177ab47c2d928060044099568d8dea18c29e5c85525e50c7e3918351063d44a69e59128a5c74b8c215568b8c224652b44c7110651562eac588e4ad0f1c8c96f5685ac3a235cb41c87d27d923264649672ad035704ac9567f8e424b7ab3ec8dd043959ee0c093f8acf321643ea80f4acef1b0c8d7567580d20e72952d2a5251d59ce308862cace31c8c31a566f8e4218b2959c057256559b625984e0acd71e1431652e3a5c621da793c7231e4d59a6191814aaccf115c6c65665896636c2b31c4c711e95986ae09428acbf18448b953fda7fa10aab2ec06f073148c63909230acb710ec54f46cb8d961b343245659899a05bc282534f87de15849a752fb803a4beaaedc5452bb5595e81085a11fc1474e00881ed23a5140e39f8502acab0a0c00f55a582d25692b29c33b043159460d38aaaac9f0dbc0fb8036ac9b0a3c15c46158c2a12f441556458d761712169c28f05a55876202964481b3036406b961cac97002c9625649881e5612b23c11902b203b2471c565098e238ab22c6110c95590e20293fea75f10149d75641a85a4e9497c563f918e109a9c2c093270958f62ac95c8ac771cac0ad84e4ac734d64737563790ee4d6468f56358c26347ab19c879285958c64638634ac5f12e4416562dab9a3afab14c25d007e044c144815d2c52456a8ffc15302260a248ff562b86ee232431956278312589ab14c01101d5589e0a981ceac4b1844205882eac471174a915621807e044c947846102be42faad6c1172b59587e12d8630ac3b21b4449561b880a5762b0cc03f284d585e0ae8a4091871724461561580ba3cb2b09d28f08c2057ca07d40f10b1584638582eca7a3156c01f840127a155fe0a982d92afd583e22b854d24c148d691a842aac1b07dc2c4535b81264d6aafbc11d2bed582e79680092175291e02a8a46a517110494555f9812257e2b04c54d0861581e29d8d78a6e7131c9b956058bba0e7a96fc6110c61175e2bb92df0bad580e02a923aac03148c2b955878122561a46fc8b5117a237aaffc4730ab657eaa2ec85528b923a63da88e8901f203c95455fd88f257ee08b95f0abf312e4a1255f788ae45c2afac30b036d57ce2d095d0abe3010c22e9170abdf01149ff55ed8c2e192aaf5c8e5235253daaf4c2b52bcf0a8c09255e58802577aaf1c8511d9957868b0885710f251c2aefc55b2bbb570421455db88f256a2aecd5c10855575e20095c2ab3f041cacf532b829e4caa954c61304b24aa2aeac4051505574e8d49160aba31844928537588ae12e40aa9374ab9f12e40ad882cab9b5704a1654b78a924702a1fc043287e215ca5b55cb808650faae4c45d24c1571e0c08aaaab8b00c410b55c38086509aae0c87710aa4d92acac41d2b2956fe3918630a55f054495755bb897256ea44dc1d9113613a2adec845119d56ee0aa84e2815300940b680a90ea156e608080db0ea14da61fc9368ab6f44fc84255b5835e44c2ad9c09109724ecca128874ab634ecc93c8874ab5f05b42668506ab5b05740ec45df8bbe08baad5d1b50c6556a60c484bf0a354b3604884bf259a4212ad3c16d2b4b13340a455a3851e04faac2c0912b0956867d183ea8a0705bc281559f868e050c0da555d87f255720eac55706a20752974c01d25d1567613d827f043d566e0a6828101ba4c02accc1a92262565e012814cab2b1b5436b806f073d51561fb94550c814af623092bcab2710142175591897212cc6b050358a76154c81a558f8daa0e7a9a3c1ef268d4bde1fb92f6ab1b102ca00558b88024e6e02e939aab13556ca3555878806561625f882aa6b712cc30b935aab07044c91d800901d5560602e9246aaff12fc0c48136aafb09ec13e832eaaf70a0413e814aa5c315242af911889af135c970557988064ffaabbc3d307ca1902abac877285555ce36f84aeaae30ef41cd556f804200d410b556d851e007aab5c3cf07ba190209fc329027e0cc2ab4d52b040d554e2cd9552aacf0fdc3a3939982ea46aa92cc40f24b14d9622e8bbc8c8b0f0c322484182b62102345c68b273116162068584a68b05549a2527b812249ea93cc09124f14cee133933aa52b10349b2430188224a5217ec30105f9559620093b2a5eb024c97a53e3880a4f8a997c043265d550601f9232a9bb00ecaa041b7858206daa43c155290d0f1e8b694dc802b00541e351bd881a46f21e2c03b078953de02292c091030d9c440487186ce21c22bdc3670af511161b28444a4fb010c93e45878b0e552aa70c2c129ed52060249480a86f0ce4a704509881a142237dc41b286d0cfe19f86fa8ad3067c2b448df8bde237a928d25106ed53161fc94c4a34b1e748d24abd809e2af2893c3f5224d50d6166943496331afc58c49e7820a279a2ecc6210bb146c636b91b09953300c65455638c2e094aab0c4072abf556c215555d899a2c82aadd1a906ed556626681690a09555e2ad9458aaab1d1ca9c555386ee55468d493ecaa9f136c316554d8966146aaa5c70b0c491916259853b0c8a50ac4ecc9d90a3955261338254aa8f1b0c2de52c784f209d496355458faa1ef49254c0398063182aa1c4c70aca1402912c40727fd14ce2d985328f63101c1b0808f04f209dc02b803f0856) (ReplayFast.packedGroup 6 0x169412d821b1a4207d4ab6947326aa1c1c29a45a5a64a18c42d287750aee19220ccc1170ab6057c22d94072bf207640e884e9094e12bc162833701f6066439387210dca23b43f648e9a7aa147245cc3f123aa0144572858b0b5a18b492293d68a3b02dc28e8d1a8b4b4c9431886f50d4e1ed445c85a490870eec973400f801e210c72a80b71a3a4f4471a4843801e0dc4b2b8843001e0dc41c680b702460ed49e883710ab6045cafe968108ba2a7c6958d331536158c23448458816577a421c00f016e585468d478f87ee5b52007c00f1caa02dc28e8d1c802f162c9d3400f801e147400b4729a7c6231cb3f4635899254ea28ec05d0983492c1a6d3ab27d9005e00b8e3e863f062484284bf0a3907f60ae828904ba1c8c31a4017801e00f408e92bf002e3aac336811d1d5a5b8c3088ea7081639a401e805d06c6024c9db937b1c4e3aa426981a908422734acb4017801e00f408e92bf2e32005a06cc45328a5005e08e80b7024600f475680d9002e053c0a88e2703fa4a4c75441fd807a06a49fc82211cd20b543dc825910225bba00bc05d06c65b8c0fe8e270122035c734803d03de4adc3d380170f721f54040820301d507f60b78a3881b300f495f8eab1d5a03840ae825d051219d4758831f0aba0d4439188451086219c48787d32b1a1e3c24980f4801f5c74b8b80d9016e346c007838d016e048c6948555022e19b41dd8a9f03a719c42ba40d9ae3a5c5c05b8d1b001e0fcc1c686430246045c06c87470cda34b41dd85cf1546524c2f2861d0c81036605b8d1b022e048c007838d1a420a241a6866d0775003e05b800f1a3634bc5e38bcb1a5215540af80410816045c22d842710ee21d443c91ed0fa2217c44584e909c603b407a84af0e4e1c5c39084b500120a1c1c992470dca1754474400f816e0fc468d8d2f001e02dcade840b0ab6109c43c888b10ee20448d381171a422f2c5e384d925be1c4406c8d19099a54e422984a708f234ac21081a92b2e347a06cc40b0ab6109c43b91a7264a167c2c892df10fe1fec3e88875022e01041b1809102a2035ca1280eb0dea130414381fd0e5e22d43d2806700ca074c3d5400f97962f1c26c825d08160d8c2ad8ccb084e0024007887710ea469cb12885f25be4c9437a92f90e52164406c571f8b5e0e0a1a6c3f314fa0a642da86c50705074e1a6818703a5565e0f7940305aa565c055571d9ca25b0c20580b72e3a0174b2b8e3b022601f43dd887927663a348f18e971c76044c1c68123076a156c9498a9f0ac63a3ab8ec0b71a4522ae20584792a321d5443188ab0a31595e0589656ae27095cb89571bac423a9ab8ac4d30352051ab2bd7152cae5c5c7568e3f008a044c95f97198cda3aaab8bc0b71a4d5c560588e8a879300f41e4571385b25bbab85c4b902aa48c21e4c23907914dee1b184b326f65462961d16925865602b7bc7212ce556f612c8d1ea933004412a45f78b9e08e42cb85f729314afe02e8239257e491a31ac31f2b7a18d2a82d50511314ede04993b6acaf5bdcb8580bd2cad5c3e0b1970d8e5613a2b2bc6271fc2595c8b0885b2e1a3fc2b7bd70f2ded58a68b088590faa1684b14570f817a5c3ab88c7070c495c3e05b804326ca217405887c10442349ab86c259236a4c92b7bc0b702460e3405e80b7076a045cb7b8a66ae1702f480557098802109c43c888b10ea217c1b1887726b2469c3098093282e12f425d8479071e129c25685cd08be17b436f862f0c5a096c397570784b639e2b57d3012d5d518612c94609997156c08b842719965bd2a30c6130b2e5182b82c87728d55c0e1b4804b23855c0693c8898ac6758cc98356ff8a261922a4bc617292e4d1ab19c8612c655bf6b788e509677165c59d56fb9316080c4c956f98d261d2ab7bd05504b24222b7ac04102ba5bce14480eaade3096473256ef83de558ab76c289041d5b0e0208e50ab53231c99248a984b2082a26dc4db06e5229e23c81892b5212fc0a988a711521f7c43096c302695bae12d968eadd3463409956e7808a554ab72c2d917055546aa89160aba3168402282592ba15b8e12c8e688573304c60782b8adc3309c61282b8adbf0124b52451d8fbe229c28e56dd984a095c61456db8abe109a6d6c0451b5a4d1ab6cc5550a76390a447c7d9111d2d1eb408e4a968b10142018ec096172d1458585f1168d456e144915aadaf235c32456d58e8e5962a60c73729815b4e0b795b8a5c3155497056d18aae440231dc63b09fd5b3e34b85c2826f04cc09b80110796094ab66d1750d2e11b2b65c5592ae55b262a79572acd3007c9749668ad8f104c95948ff830a23fca37552d83024aca1d4c069075254b2a2ac37706ea162c229945495c70a2457156c5880210a2b61c00925f15adeb5b9364ad83046422e8a9a80f3081c004807901d509163dc82450f4d598e20b85612cc55afe1e083c3027304e40088252ad7b0b54ab156bb87ca141ab5cc4051ee15ade96191bcad6b1c9427456b388224acab58c3ab073147ce8f98376ad5f1d1c1fb8640a81b104c25f819128195ab60c79382ad0f0b440925593ad0e231cac956aba2760942248c49128c55aa616891a2ad4f0bbc19456a584f609fc10b56a389e611a2b50c85710f2555ab4fc67d0dc220c22b5c56b2cb15a76229934ead3708e41055699a2a21bac35b8506ad2f)) (q (ReplayFast.packedGroup 6 0x1ac69348aaa8a7f51e443f87fb022614fa226c60101b2044c20e8611016e0e8cb2e855b28f2161c43b814f234e2aac08681230912113422386b10ade2a7a358c3f10a0e005ca294587a8f221fc3fd853fab8e074206cc0b71a4e003c74c803b02260364753815f0a7e116c55581810352389c06b87dd256914fe753815f0c2202dc754853f217d0df6a038927124a541206cc0d90c0202dc0918881155606a471381510c02036405b86430c4e044c75581231102107404b84c727ea2aac0d48e2701ae060461f8c3b00de00ec308837d073e17242e3910b0446161c0e887f30ff21fd43e887df11ae1eec07680eb255e04cc8cb864b010648ec358845505060afc37e833b0472002c02c8e551062014410e867d0b1615ea2c3c06f083a0e7c2c184c70a6e5c44295437d8906121420e8097098e4fd405b812300de06a4291852901be30bc1cd8a390cf6107404b93f500de0fc41b4873f09fe1e8c1be86ed006e161c1944c2f9d560da42e38395006e014452c82391ca922061f8806f083a044c1b486270c86025c440814f02ba05440708e27099a4fd4617839f0b061894381870b065930be754854507e230bc555873f021a4b4428348819d523aac61f8c3b00de1074440839f0b92571c90d840f0076044c30887f30ff21fd43e888d70f7642f43258649010648ecac186b108aa08943ad87590476002c02c88310cfa16342bd48819d5230fc61d8611155611cc2a2840f0076044c0c0810d243612243f987f10fea10f43e888950f76222c85e851b0a3e020c91d9583095a1ac425e875b04660afc00580590be617c441888810cf9442e2c185e695831a1434b84470b7e514a06cc0b71a4e18041b48627001e190c04b8c41187a3a641d1841d00de59741cd85db01b2053c0af81511d4e389c1f884cd27ea189434987030e163e8c283814b0292148c06d92d081b300ec08980d891d31a4c31240d9816e18040078e99083a0e8cb2e88e901b23a9c88584830246116c33a8ac0a6fb1b0c34e4ac19d4e3ac42ba8721155a419c560510b9d4e02dc47486111d5242fe20784b31cd2024c091856f124e4df4a0340d98c02003c74c88e9217e107403783a307362aac0c081a903a2389c3f980d70bfa1f4406c80eca17f02dc0078e99083a0e8cb2e88e9024619d4617cea90c863ac42b984710eaa2b0a128c2f904a130ae37c94748d47442429f910a8a3b16cc28e4601816e42fc30086a31a46010c20280b7284e34b2351c6a3001e3a2408986a3217e18042028611016e10740378e91185e30ac9f6887710fa21e443f88d70f761fec91d8083000e003411d882f02460ef4b2e839b0ab6172454f8aab2aea148c74755758a92044c20286112c3a19241a185170eaa2bb40e881d7109205741ab46a3ac3642fa300d0bf016e1804b0d8d228c0342fc00786012c363a22300d61b080a1844089803b085621dc43e887510f221fc8d387d11022235c3dd888b0ff648ec041800b000e003402d8059105e180472882350eae560c0a781510d46388aa9dc15f1d191a8e25884050d463a3c0d481492de25af47324757840607fc99246a3985630bc308861509765bc4732862f0c62558c96286a70b22594a300c05900b630ac61781130bd607ec3008e8d02be155446d460183f6016402d8c2d185630bc08995950bd610142ad88db02ba054473b8e230c02399423984ad094e1a8c164823f100e203457688f104ca1b943ab864ca7af4ba40a348db83b20744161833711b542fe00790bf1d314e269c49168a17f02dc69390bf016e3a2c75581130b2a3a2c20e8123077a2a84b60965d0d8245f285fc0b71a4e4f5c7458e55022600ec2d0953b1d4e057c23090bf24f954ee72a8e8b2a7603841ff8e2702de458c734553b9d1658a472a53d7816e349c9eb800f1d163a64b8d8c3d18820ffc713860108e657ec474c55d0cea3ac2300c06f083a59741cf860111d14f5e05b8d2701c24f5c12d8e68a7af03843088e8b007e4944089815d0b16007c22e828303314e9e8da887d28214e8641884c4a6f71c941a8878aa57f524c95bc5c7043542deb6b8864801f02c40074dada82e55d2665d325236a5a0a552c87727d928f61ff8d56939b095c6d6490f84b64b7a0ccd67906e9003e05b81991c7e349c00788f31d55003e0cc80b7001e27344878d272c2a3a2a474d22b11d21814117490f987a38fc62080510b662b94231890f029e05740a880e11c4e51cc17284cd25d2052a487c05115ca114c05b8d27121e38fa51cc0e11cd2389c0bc82d92c2228f24e6c199016e349c71f8ea7139a42dc74549cd83323a9c00785b31c7e02dc693845b02be243e01d8113003e0a0c07a87d50f7a0882422c1a90155147602883f1070d06660cc80b70a3a211468d48e9aada069cb48451dac2a06621a6c4d303524e820ccc00f071a190c05b851d03320d346918d2d0b9e210c09183bb0ab6045c54f8aa3292619ec3d08a59154217cc552434d80ba0d3491d45a58ce23b220ccc51d001e23a40cc41f590f64eca0ccc0b70cda34bc2f5840b06c6027c2ad8117084e21dc43a887910fe47b444587fb03ea066469441f5816e348c68f840b06c6109c43b9359096221e4445887d11ae469c30b85b300a22f2c5e48bc7179a17ac0fd809715ca114c23184a7095e11cc23b84791a5610849fa86751a66) (q (ReplayFast.packedGroup 6 0x2fa40ae8c2f15ae2f8a617c04315822fa40ae827f04f60134989821f02da162c5eb8377030a035c16c940b10a52b5e144825715ae2c740b682d917ad305e0608c1719162fb4203805727be09f41408181030a063c6598c2f19dd305e60b8407080a197c6554c17809e02541b491c300aa4ab4060827d0502305c5e88be5195e2f5c0b68bf72a1621d48a09329014242fc5fd4caf97a20ab4027809506d2470c02a82a9053e09f40958185036202848a088752a162fdc5608be902420b6408b8a4c982f0ab4060804f012a0da48e18055255a0a7c13e827b182e32046578c6f246e32645608c850242047416c855b14ca29e4547831509f22a4a657c16d246e326260bc2ab055a0304027809506d2470c03a8055255a0fec60b91b926de4ca40518181195e1eec43c950b197e05b465c8cb1098e099c9878cbc997f09f41408cb7185e3412657c04f012a541260bc04f012a0da48e1805526d9022660b837f011131d620394bc97bb101ca0a408998ea022465f80c12a122f72593c6270d321a1c13d81fb051209742d085c5164d30d601f922481130da404a804f2386015463a840705560aa41568089198e4ab4060816d17ba01d40d88caf023200ec9598ad3098206442ac8ccd1992334420d91e494b70a2408c8a7c811331d4203854d06d2025402791c300aa03040448bdc94af09fc13d93628d371094068437f86fe1a6a529c23924151a6e0588c1686ff02dc94d80b1278a2f241b4809704fe0a0461a806f006e014460e837f0aaa02dc156829f06d2025c13f8281186a01bc01b81210d36047452983a3175a558c2444a5394a6314a3eec3f307465c7a1bfc0b7055a0a7c1b4809704fe0a0461a806f006e0484028841d04f6312c08e87dd183a294c1bf8c5307462a8453e820314b10dfe1f9836904fe0a0401b82ab0b5e0dfc683839b098e4c3c96a4a5384f608e4529837f14b11f761b4809704fe0a0461a806f006e047405b82ad053e048402886990d0e09ec3ee85bf2aea3074529c23914ae296c1028a52aaeb314c3eecc4b016e0ab414f8c3502421f72ab1c7f9155530d661a93d5016e2f229e2c0b1253602dc9e28c2d186a4f445e453c5a78a02dc6168c452a2a2f229e2cc4b185a131c156829f084a0aac154827d278a316c06c8c632b320ffc15c53c5898e025c9e28c632a971014aef53c587ee4c3a94dd29b01625c1415582a9053e0ab43ef908505714a6e9e2929b28eb50ac43b91ed28e954161b49603238551d60af9406a8a7197c63153c5816e09f414084cd162205340a7816d030215245e4811303a247bc43d946aa53702c4622528584fe0a041b5929aa4d705b458852698802017491bd4892765465e01d9476a17f0604617c4d3029902269278428810b021404491c296231334abd4ac182ee1d1cabe4a39823a236e11c80828c0359946d7458782aa56c228bc30f03b10df6003800d28490afe3f881d0835b0584b8640ed8016558a06cc00f016e06b469281ad01b21014300800f022600ec15f855b098210a402a800900b6016443b887910fe469c3e887bb0ff6020c0768e9b02be48da076c421016e0fc40768151108a3892076c55b186630dc07580ed0eae114c72988db00a217ac1dd8384857f003c0d6860101b200ec0898c33186e184405b8e9d0a9251ac43b887d10ea21e443f91a70fa21f7c46b87bb11161fec8428e2502461304041800700120034a1294171d360fc41be815d1cf2145c3b9873f2a72114c07884af0eae06dc15f85f12ae9145e74e86431d4a15cc3aa96590ed22b0a1bed46b10ea1304003800d284a016402d811310f21eec041887f0ff6222c43e88d710ee1f448d3854900761014308921b2b06145c28a87570c9212b42f888da835b03640d6837d022e28e42ad8586947302dc0a88aab0352346229fc3a30a390df60d680d90c2202dc091855b1a56045c29f8d290ade057c1be453f816e06b430080d9022e34ac2ad8bc9080a189c32195d510ee1f7c8428d19147234b42c3814f02ba2aac6908d1f28c23474028853f0cf528e605b8d2b2baa21f446b806f083a101430883a307361724324875511d319d4699453fab2a025c39f8331065a0a3c0a19284872b2a7c33a8572835b03643008395035a156c29f815f02a22aac0d48e28835b02dc03781230fba044c20e83690c4e190c04b83f1098e0fac2ad94790a7e21e40a7815115561eec44581a9035a38b490582391c3a0144440839f0b8e160c01b88e901bd220626384730a4649ac25347f9883a2c44b2e47dd822610741d1965d089b156c5888aaa872b0364089806f083a101430880b7089a048c2ad947910fa21d443c887f11ae1eec44587fb0d9614fc0af83950ade3ad47598c43124e2494260920b04765094aba84558b9217c4a94839e872b036405b8601089a048c2ad8aab28f221e43dd8875083a025c3ee839524764fd4003800d096250921cac06f083a189c3218395073e0434244869327890e562ad947910f21eec089808310fe1fec0c081d7058621d491d8007001a509402c805b09b214fc0a8815d080a184443e88d70d96222c2e483950b06587432483350df21fe475e8c4915da1f6c424886b06ae1154b6547f98c22101432486cb0226189c32195750a2609d4aa58a8c8fbb01bc20e83690c4e190c04b965d293646c401b80511582) (ReplayFast.packedGroup 6 0x215441784db2ce527864f094629cf752bc9368e5b8b9e1844205864a9b231aec8c585c49a1b117422d8e8c9a0f1dd43bd8b8e9a0b3a240318e0899df50cc2ca859b1cb933a62a294b297f700ec9494bf79cb62fdc5fd4cdf82be4cda66ec7d3265d334602e9519199b219c3e0924a990b54f41d280690d162fba607c43110f21eec7fe4bf7990a303c83a8541007604645698bf6999305b4027809c998f150421493a5237932fe39e9304997b162c8934c0f981e2fde5fb8f0e981f303c642cd910182396a607cc8520ca32f48368c0f00ae504472d8879018a1eec91d8fe6997b396c0608d91007603147f381130192419460791fb15a64acc3dd855f030221e483d93ed10a241e265cc57f0b7d2f8e30f83dd00d2544c5f18447073132de05d800e9967099c658c0a3195f00040af8009241d32ae0bf93f89947134c04c836b1e71326689d82549917116c80448ff8fbe450447f4c858192396a640d3c327e901ce00c807325aa0e1a63dd13d026531d60cf940898df0d442af95ac989706a42984c45807e015ca874c2f812a2af460bd21317a1303e72d8bf71e1e101c5fdc0c920c92fde0588e5a97df54f494f951297db1014a084be982d64c425b9c3f716e52f960c2938295d34a043194ae18f0657d2120c28d1012090256fc2a30bcd2b66303916c91bf1b342bb88de85fb2b6417e8ae915be0bd45704ae9860e0bec5744107820e04f495d4be399ca54f25ebc4c72572451c4284bd186d20fc49f748179c8a057c75a47e78b72014410d41398fce205c09c4b7f81261f7c40896bf105d2c9e9f2943c963b257c31380850d2a1a1c13e827b12d205d43a4832896232314002916b2805295e0288a56960700649504aff80de10741cd4aef96fe091c93749618fbe04d24afc96112be02140628c2c92c3258451f8aef183a011432f866d18c6554c6294aef810a031413d96df179200fc05d8c07080e10ac43b93cb003d2b5e9de926695a305a45884acf8c360fdc9f74a9985b22c72543caed109128fe062808492d309f413d832692bf257c4b0c085018a316a4afc66d010a0314629896112d225b42038a3f00ae2a1c8af87b72282028c04280c512bd2a1e04280c51582307251fc085018a2f224b6c0cb0109258e1f9896292d3021405d8085018a301a4b1c5af07460e1a4b0c04f12b2301c203804b009e316c5e480572252257ea2982ab05520a7c156895b84ce5b8203cc00b00f1256605d808492af0f049d949338aaa010ca0e84610fc70f04a02437f880250720e0c1c1038a06f457741c19532070451f420b80fe45341054249809e2b02044c2ff280502161bf8089049202143f180c1180d23de04a8369009e470a3f1c0851946301c0fa8c7b17a200f404a827f050247ac43b887910aa1eec8b08c8b06d2013c47b803683eb0134b52414580ee0342042c1f50182255c8a087e3010a101c0a28bf700ae30bc8dc4145810a07d43f1814512ae025420386950d0e0a7c13f82ad050225640b581210e9e24cc02a806300ae2fbc5ff8be906d600dc027804d17da2c9c5f14933a282023c13e828101424ca40c0814d0962134c66f8bfb19d23434309872b022624cc4154959810a2f5c02b94892a1505160a28cb717ae4ab4a8a8cb292af1f8c3db887512ae542ca4f8bf692af03040fa493983de244e02096ec8fc707d4042926b0182465c5eb41f5810a101c6078c17013205140a781f5228202848dc805500122f24b8190bb185907d63f8952e810b101c04281f5188a0f3656b82b990ea542a0fac185080e035c15c946f0fc607d215cd37101822fda0bdc8752765021615482ad025606c4042817b26e203045ff417b82f603049b88be482f709f413d817b02ee0c9a0bdc0c1030a101c0bd82d917d246e43e491ef04970544a97417b830a09f40bd8be923721f143ef824b02a22b3a125c14f01ae04ca0bdc25b15f9021662d82a9055a0aac14f96e102a205ec15482ad025606c40c28425127224ec068808515a105ee15482ad025606c40c2842502f6092c068417b853e0ab413d895b0ab625b40bd8969024a039c489424b830a5b7c60e825912b10926044837f05560aa414f82ad04fa09ec54382b9025606c460396e1030a1a6c124824b0e8e0ca2125cc2905b2257a124d6df183a06142038c450aaa09244ab8958849312e40c282a9053e0ab415596e1012209f4b6e824b290e25843f187c9079a0924052424b897205540c2827d04f6092c93c88992d1213924afc27d12be2c0c4b1808492b325640428afe95af450489f88fe85732a1c044837f05722b5c60bc18104fa0a046038c0f031e05342698c4a95af301c6228407182e057c56b4c1785520a7c15682ab2dc202941339452828b0aa4156827d0502051473d957a85730dfc0448a8704fa0a0415c8b11099a053c0a681810cbe301c15482ab053e0ab420396e118c6099c0528ad78f9247bca9742b985560aa414f82ad05712b0613f827b0b72087a543c08906fe030460b8ad7150e32049b88cb124d6545466e4a8786fe02240608c1715ae0a7c156827d04f6044ca8a812118de4dc464c8ac1190a0b6453c8a65060e2a1a637c0c115ae044c01f8c7524d631bca3e865f197931d6a8a8113007e3264203805718ea4acc617d329030232fa56bcbd117ca101c56b941d17ed2b5e13e827b1582))))) (q (q (q (ReplayFast.packedGroup 6 0xaac47b896d80a25a9247bc67300ea316c33b807518a601d4abd861111ee45cc61648f780ea2f22155c677053e082c34786870cf21ba433986990b7e01d4aba8c5280eb1a6434382ab055a25b402788f700ea5a945858677074244bc33985be961725b402796a512b6335c4ad8c9312da55ec20988f700aa430c66d496d92b655ec4b6866d0cee07d46498ced19fe335c30885a10c5e23148b5928919b525b64b680c919d925b6105868f0d321a1c14f896d0dd255f40fd92cf1a2219cc5858cfc9a230a7cabe868712da1ba4105868f2af63444585c59b1615344602295f31a2155f64b6820b2afa19cc0fa8cd697ff2fc43398bfeaafb032433d496daaf619e43388bf119fa597c67f495b810a03144b6957b05560aa414f82ad1792301c02b895b27e155ee1058c63041655ec51f8d00aaf7082c0648c62aaeb10e458b49598b9e27d2105c65f041619a467f420baaea256433186692af602145f88cfd19b6184c8b98ced009e5a9447b805519fa335c01e82390b2e082aabdc0c512b155d60608958a27744eca2249598cd2197c4ac866719fe30f46038c25080e55d24acc66912b230f2abac61318d215642138877163a469cadf8c2895c30d8c2068ae0aac7046483d45298a520d2c086876d0d26123aaaec34101f220a2098c81103de4d643d381312805554e021963caa77015c08155358aa6155c8054cb98c6e32e250eca1d29d6055470e82591c5d4b3e96785c4867710d42b942df848e0cec16f5525aa7638ea8c7d18f1c52054472055159c460564746468d8d1a11aaa87d1410f9d463e0af918eaa0b101cae1507b880e41eaa52c3e9294953aea758e34a9bf133426480de95f30f441f18640928f0fcc1c542e1867a0b82288c511068a537a4a2c945128e00da56acad515f1530e26684fea38315048e043d3879e0f4c29854bd88320e7aa5bc0b71c2552ce0078d72a9230f54b5d5229a4520382a43c3cf073551feb3a83990836171a57bcaf7215a2baa57bc7250e46438a56acad50be22bdaa39ce7704b6399240cc835103151be01d845b2c8d514e47a87b6a86723949d29462857f061448582bea853188c1f5542588ae530ca08541f80ba493aa0ed24f085518ee1fc93c30c76449a674c18f267254d46745415811e450441580a10962507aa05c18f2d654a8603192a1248d50162038185057302848a082b8a7cb101c42988572282217c43c938328c6143c21453df9cee038474095d71cf116062c08036a79713c423447e388ae1f8c9ff53c5880a4eca9dbd27f15b61a74362821e946328c4136515d812e108c8ae53af8aaa4e8c9d948eb8d4a2ee4108cce711d501ee01e807a841308440028208a71f16842cb90e0a6db1f7c408968ea31b0b64abf81ef231a500a453c409114d4d8e7e8818f1dc94d461338e7aa687412c7c382d9208548be5bb82f3171d4746291848c95d347b48d38ae89f0747c41294f7fa3a23dfa55ccaeb245e3e0a558cacb1562124c55c5337820206d629281b4a653063c0c28fce9efb3df4776530f84062fda982c139119d228e09c88a2a5eb05543fbd345030a000c0e887f726350f3620383cca5a34e0c9de96c48c731ccc31c87412a494aee1f99512a57350949d752a1a74a50a279ac0d7097200ec79a529fab5251e294dc15f1915031e02e80c6a5334e942185297a4062f42949c03b2d2e2272940c25925112b8603193b68893112c224814a86bf0cdc8c9435d8be6080c570435b8d9a0b0c113835c85370d7c14d835a96b70c541818b5aa4f30f6c1ee870ea3270d5c8c98bb896bf0bd4187830716bd49be5758e4f04b2398a093c2a3056a049a936c06324d532160258c84a4d74ca49de946aa46f012c1d280690119488e2d08bf6a28f06248a34d078efa341a664c3fb199132fe1fb8cbe9583014456052058132557281ac1bb296d3c3e2aa903492d30d8c97a48e382e225a20d1c1a311c5113e0868f0e821304242274cc3810a330a67fc95f19fd13be2779204a42702649a851c381264a5a862c40f28fd0c6e0ae831aa17b00eca4850b1807642f2828d59d28e53e8e1f28fa2a00b1c1c1f54fa78f5e1efa591c117095d2bae5758b229e6b116c74193572c8d3a0e2a6922295d72bac90990050ab610c474191c3216248dc86283f12426401443a914120a24c44058816d1e6a3e9c203936ea0a321e43dd9051007a4c6c9355237a4264014741923720a200f4a3b926b81623cd291bd1c321620fd48f59310a427031474151eb829e322a8f2c6c108d536d601d854d02322b4a595c40310ea2caa575caeb1b69470e8e18e828923217c24851c3818a40142ad80c5200a02c479a945910f21eec8e1949f1b69470e74180b71e6a02fc80291bdab82555a663c407198d462e208808f228220ac0069328a28f42142a4815102264d0a73fc42d08a648626d8cdb11cfd44f6a9e947b079e4a6285fc1852a5d40261d891de91ff21dc47f88749b6303046d850018b3647ca798c04f12c536c673f8db1018a40026d8d00901c242fc79891971b6144a62aa803b0226031a85fc0b11cfd41ee21593ab23f541e601e9476a0eb1554569506d807a4e3c5db506580ae0284b4a91fa818f10040634c8b8076153408c8c8aa013032473f4fe781024534b4d4ccd999a560279cc07125a13c3e29192d089b716543088361234e) (ReplayFast.packedGroup 6 0x3af2424c3512b59202608b952c8fd7151445347b3a99251623d1c4891946122a3c8d5811d391aa636f855d174116061b785808d43100425394a908511a0e1d18ae68bff102c938435b8dfe1acc3c8874a86671dd437986a8861b1b04b664309935a1e0c4d5429b817a32da10ac4d30842312a109cb7510d107ae3608b4883c71aac0ff828d101253e20eec7b31109072e5a081e317660c245b681dd11e2213c5c58ba50f0e0b140f582130f4636e40e58afb06422e041998356842707ac58c829a83d70c3c1868bb516322bea0f1d1c7174907765d2868317162e943c3849d17261b144ff89fd059a50d496482f1163653f45d58213042a125c07f8b9b03ba078c223917903d60f4c8d5846a86132ecc5d28309093a2e4a184cbb3174a2e2c3c385ff092e2e6c36b84a315520c24223917913ce106458d8bb3177217ac3528283058a27fc4fe835b0be22eac5d786c10afa01d434e8b5709a2143c4268823051a07ec65c950107d517fe5c585ff17490a6e57d81cb83960a6a2ffc8f1109e2ecc1848787058a143c5ab430986120c2c57d8bb5093a2e4c24b84fb0d7a17fa341c4a3155117fe23584471735143e19a835686b72e2c5b68203176617cc35082c906b60a34412880b29f22d5a1adc307168107ae35e8afb0a6e06ec58381eb066e42dc5cd850f01f6125c5d988c90d061dcc14d884d1092208c3f58197025a2e041918b4116da09cc8968bab0bfe2c6c1ad8baea16f1af44f39179088e10648f3846aa00b131c2824ba7a00a2e9a7c0d2730155253e07480e5123124f649e893f0406253a120c6af04060902768ce3b02a2388a70dc4351aa318241d94d1197ca543ca914243866a089416182429a07438c9c790569a0316549114b37809648fa599cb33166d1a2e1a482ee87cf15b4a6c43db87e2544c23184652a7a01a41d2804b07b60f9c2658ced250a1a2c34e4cffa2da54845724cfd87e2012c1d8945b070a169c2d88463248a53042824cf98b9e42dcac04cf788c64914ad04ced8dae1b541cb46358c6a55da66dc453095d335e1f884c9099649741c1846507b60f9492285db0b12009c1cd4bc397822f0c3c18b90998301448ea85b30bb22b945a6d24508c6480c9fa4b4b854a0a840dc4b4986f645f2599cb49166a1dd45994b498efa1de45a44b37969a2cdc3c18b4a98d3131c2b18bd709fd318e30982590c5d2be639a8af88e8738043a180c11a6d1d0e1b58ef100ba0da47968eee88cf1af423347358e6a1d0c8fb4c5b879618b2629c4b30e424c5a616c03f272d30a60b592ac8fdf0fe404e433d867a46840cb87ef1075309626394e88573101c15c4c0790b2215c8b288792a2e13825ffcbff018a3f725ffc0b11e06032407084070182361402b93d897e300f49e94bc989a6051a090c04101ae048221bc53b096610da5aac26704b24ac25a8c4532a392cf603483ab01192c7e9c193bd11c92c76a758e3692c3515c0c884bf01ae25843e24b1790a6215c47a88790a6e5b12587c483073d2c2e63b959519812c2690c842695df108c2764ac18e563ffc22b940e94c31534a304a3f947e386a07fc0ff024914761d8851c947f28fc0608d50947f28fc7c08e1b01623b4452ec40700ae507252bc61304b6483252ac057098113b627984ed09f64842277c46509dd28fe0648e1a92db08e47f4495b8106126c2fc48f784e60cdc8a488e38d560c2c14648c98d6e54ca2b8c4f30ae11ae635c92e4859f1ae416782969157111c58f41418896050406f46e98e564b7a34cc2572ddd1a5698983f90b724b649e184fb0c811a3e2298cbc8d0f150c4554647880e101470b42ad89e6119a154c4f108cd0a0606b934484ff015c13393f0841707bc12c85a122b502be13e828109a602ba0fac0d728dd04c643a942a8243023c12c81ef238604c43d487c510260284097940280eb01d4090867303ea082c4648c5a84170484339867704fe082c5fb427f824219dc14f86870cf21ba4334868f0ce61a6421c820b0b7e2c5a105c6990d0e09fc13d8217003e01442de41f58192048603a869505520a7c15681f50416189c336865f0ce2257c3478d010ed6336c67e8cd704ae30f407080c111c62fc466181210472044c52e8a610c8e2952105c1f500ea33fc47b8a3f041523de0fa8c1d00ea33fc464c2591849082e66b825919b507d613f827b0416198c33a866d03ea295c67f8217003e00e42c58c3d163a318c6168c6918520ddc39188c8841723dc32f868f041523de67f895b11ee0214b528039009a014405d8c2d2d26301a4adc96d0d321a1c13f827b0b7a087c0268c5291ef23dc4b68cec91ef1a64343827f04f60dc42de8c3d009a087a105c0752dbe1a5434382a9053e09f4313865f0ce22b044af8bff0ed61ba46818cdb1a0233f41058cf7077a340466d8aff1926099c5ab8b550efa2d42105c617071a173c1db8aee80eb082cabd8075016e256c4af88f719fe19b43478cfd16122b0458783b7167a2c2a587c95b11ee33fc03a80b716122b04105866d0d1e2c36037841d2ae12c2647b895b12be33fc338866d05521a54105876b19fa1a3c03a80b717fe55ec66b8239161a2c3c3238b089617256c4af8cf70ce633e24adc8f700ea55ec05880bb01b2330a47bc0bd00e90aae2f7930e80eb0aac0668074855701d44ad80c1187901d64ad8075187a)) (q (ReplayFast.packedGroup 6 0x406649887831239405624989d69f9b194c2f24fb58a42121a682c6d30dfe47da675c9e30bda2772471c2bd11c532e621c83b295f317c44fc499f8612267a31ecceb15f218f41b5866d06de197c2f28cb901720da42e18ddf1a0a42bc1818fb51f9a263c3c1899a9f9b0dbc1b69015139e2794183877d137a3f3451a501586de0db418a830f0eea26c44e089e91f9b1b0c8c14fb59f9a2662682cfb51a0a17c47e64ddf9bbe26127e6ca2f061e278a682c36906d642a42e790b299d719cc1b5866d06de197c2f28d048b870dbc1b4803500424fec35a85c295f30dac336836f0cbe179465c8ceb15f219cc682c36906d60ecc4fa4ceb86d200d4010836b215e43bc866829b19d6086c847898904ae2fda57cc66d1a0a19cc32f8cb915f237c601a802104353416339836906d603041db89f30bde25ea57cc3691a0a264c57c8e769a0b0da41b585ef1a0a02dc1db897a99eb00d401088dd042d33ae877908f04ce3d0a65cc66d01720da465c8cf119d6197c67a4ceb86d20dac67586d30da21b542e78a29145a1df44ef4cb98cda32e46f84dc79b8e28aa682c36906d63a247328e951a0a38226f8c3e307a201d439a864106d20dbc2e186b50d860dac32f85e50ce60ecc6f84fb5933226542f889749a0b341430b82670b9e17fa7aac3691d2137c64c8897b13f226cc4fa85f103fe2fda65cc66d00ea1cd4339803500424fec65c4ddf92f21e0c4c14dc794521e0c4ef4cb986d60da465c83b313f532e61b5836919720ecc4fc4cb981720da41b587830766274a5c5c9d313f21e0c4fd4af99ca2095c7324959aa6a43542af900c838b26dc3bf89be81730da40e28e97038a2564766866d12b202e40e2836906d63b347648673076e0dac05c895915f20dbc5c5865f0bca27d42e791132b1637f25c5d1112b1637ea4acc1c506d200d40108e9712b2162c2d0821b1cc125661b481c51d2e02e4699803f06ee21743e08369038a3a5c57c80b91a6600fc5c582211c9502e61b580b912b132de3ef88112dd5312e48691e69703125c4f647b3923e128c4fc40b9838a02e470c87b306d23a5c5c58e4b252a3b0c62585611d622e049b24c4b838a2e2c72580b91c324a5476183e107b223d443a9471019a3ac205cc369038a3a5c5c58e4b0172579475847b3838a312c0e28b8b1c963aec2a883e107b24a5476180cd1d6215d43d94c4b816e386257cc36b12b3071475247438d7e08720e2c1c501921d0c0588b8b204a0f4401080c11bbe027457c8db912b2427a57cd31502d62be24acc0c9038a2564888836b01820da412d8c4a92b30dac0e280c921ea0dbc1b480c10cda197c88783b70bca25648894bb590a62c5e8a0926695f358847e693711ed51d0e0e2836921ba030c0e2836921ba1d0c0598f488e870da46e38b8b202a0dac869840d07c200cc01d937102263ed49598181028e05b4873812308d2116c49041c597160da401080c10162071480a8dc71e924dc40898fb526d2439c01d9074838b2ed405880c106d61d0c0e28f551a9e00fc02e8af910ba1f0491d41c5976a0304058874306d6101c0e28dd3007e2be4429885d10ae45043e0887920c907165da80c101621d0c0e2804315f10716031926b07c20f64429885d10ae2c5c8a087c110f237c49c196c5038a511a57ccbb5018202c43a1836b084a189c1b7836906ee0dd4356865f0cda2be42f283b71b7226444e9897b13ea0d3c10082270aee17bc2d1474386d62e2c80c8d810e86015c32f90410cda4fa481d4bb587a20da41b58bb5016232dc98880c11972434c6e38f49209205b49b88fb4a093371c7a490e7207f55947fcc8791a131eeca4f4cb987a232dc988814f018202c45da8cb91266342265cc3d1196e030498880b1176a00d4010836b02da32e47aa8d4f00ba044c932810299730dac01a80211ff2374c6b48be500861f1442a8cb89ff300d40109265022654ea684c36b07c200d401083d921f63dac6f48063007e49ac88c8b1719734bcc10d4cb781622ed41e883690042030465c9315013a053c0b58d09196e24cc891907304b24292684cdc71e92439c9dc8fb499f70af48c94cb99b7232dc65c825d04ae429a65cd07f04b6412265bc36b084a03041b48c4b876a2642181c30305ea0be44cd4303931e0c0c4f24bb99772263c17d89b097730bd4179898a976b2e2c81f8bb501623bfa5dacb8b06d240541b5901908023fe45da8267208210ac43b88550cc640ec8b480c11b012ed65c5836b287240625d9c49b13ad2eae022926095f32e2c042802106d64c54a81814f17562be42c58bb3126643ea5d9c401175f010caaf4bab99f60dfc6844b8b819e0dac06280bb1d623a9470c806317164fc45c9c2671ce92e2e0628b8b019e3ac41b58ea5019634cc05d8e19007e2e041bb8b931d92198c7674b9baaba201c11f4b9380c616549f48ecd0cbe3b3a5c5c369018a3a5a5c0c36b1d4a0f841ec93e5162e3b0a5bacb1726c92db61b5836907652d5e4f694cd123d2d2622e89ea96831844680925095e3280c5038a0186da0dac251849712422bc45004b1b86d211a2182c94313820c144f24b198842025c2689428960f01a4b584afb90ea4504573943095532aa475c4ae784ce39aa554cb551cd527f671381591d4d26b634296f8935712e40ac8e82914f215c43c96c4910b154cb5a4869ab9a) (q (ReplayFast.packedGroup 6 0x71436c835b12fa1dfc4c346d98da2087c1b7836d29820a7c8a841c5867e1e5410f84f90526162c148863d01720da40e290c319a5071635986d106de0da41b694c123ee0d6c38281c50406412c17989c70efe274219fc293067e26f44fd8985043e080c36c860b17ed1b661f083d10bd654842e284fe867f0a4c148821f0f2a18f405c83690f0a0cfc8a9872312561b644db492b8c7a0da48a982930c5624262e289908db30da4101904b02ee394219fc29101721e144be85c512f50a4e148821f0f2a18f405c829306de0da427c833f2c8a284c3c38a22867f0dbc1b686d1067e284c3bf917d144d0a4e14880b9052628943c187851446284c4f985c586d20dac305843507650a4e05c83690c7a42dc09442918c7a02e41b7836905220a4c2e281290d7642da149c97913ba24ac4f2863d06d2454c03a8291043e1e541b7836d05262424a6090c319a90a4e3ca821f1256279427d89d509f2276c36c8369052224ac4f28795043e13e44ed82931362080c825863d0d661d2c3828bb913810a4e31e80b90d7e0a4c3a589e30dfe1dec4f4492b8c7a0da449d4909864a24244f242918522277431e83691256279449dc90922a524ae148821f0f2a13e427d89db13aa00d4010892b093a59f44f1492ba1ba1b6624e89e28523087c3ca863d01720dbc1b482910db213e435d874b13b616f437f89e90ef6181c4f146d98c7a02e485b89e506d2454c391836f215e16f435a86df13c50a463ca863d01720dbc1b486d92ade0a4485b85bc8db30c94ab7421f8f2a18f401a8021043e1b644f2874d064a085c36c89e50c7a1d344c7832513620da46c8911913ba05c40b5820505191b6631e80b906d21b64495812913ba340c3909152925702e431e83690e22454c48490b713b92426315898e8db302e4388803500421b6448490b70435242605c863d06d21c448a9872113c61dd44f490e11f9a277c2f88dde8db31c449858cf501721a9601a8021216e087210fc6a5043d1abe1b6836b1f691a9635286af0c7a0cfc05c836922a61c8482b86d9059e18ac861897e8db30da482b863d067e25d498590c28d5f02e43c1863d06d226648a987212116096482b46a586d202e431e8af70e2200d4010821b216e43d2314c2591fde422c7ca80c1019202c46cc908927723c5a146c3690d49087e31487950c7a1d3401a832505e2087c05c83690042085c6c8828d223205ac36c81710d5d1b6601a8021042e0da44bb897f040a250482d46af86d2430c352d0571fbe3e1c06080c90162361c82a93b91e090a364cc898b12ea264c16286a5218617cc14688251312202ca7c4629843e18a43ca4303933607ec05c8a2f0efa28d436982c500ea18f41b78369006a00841b689850436085c36185bd23ee460c2f585fd0de2273c6e38303044e08fc403883305be267a314c0b9214a286c0f391108b0f0dbc1b481ff040226f451286c30b890cfe1b78369067d087e10f803500424fea10fc63d06de0da4167821f067f1ad42e2421f843e28944cd87950c7a02e41b489bd060e081482d89412095087e3ca863d01720da41b6874d0d661d2438283251276242436c821f1372284c8d2892b08de039c502421f864a00d401086b31212087c1b4836b067e26dc4c591a522a64464314891912ee05ac0b890c31f0e10ec7ef905320ae41540e184010b0d0cfe192803500421acc484821f05e20da415e86af127a25044c689752186415c821828d0c26207c318883311960cfc8b2941a92830da41b59119040a05ac0b890531f0e415c7ef84b924622264058914117ca3c1249ec36922a524261b783692ade171236cc6b30c7a1d2437f87950e9a0c944df899d006a1b6405c836900421e24484915323da4fec4c396fd03fe05ac7c3941b20ad24ee359863d0e9200d43a686ff01720da4010877f133a454c9fd96fd02e203244ac47958c7a02e44a1893b0f2a254449e87850efe254c4aa86b30dfe1d2249ec79512a224f4985893e927b25343ca895112760da41b68283127a24444a089530d6611bc889494185061e544a8893b128618f405c836f06d20db4388877915ee255419591830d6e444a49ec79512a224ec31e80b906d200d401091a52a66254c35a91530e42087449e90568f2b24ec4a1863d01721e0c3c3877d12a625344aa87950d7a25242508911222207a44a6493b928602e41f0836f06d20db401483d90066456c4a589510f0e1df44a6895509e21b4c89a86ff00ea25240558147127653048fb82eb0d7e250449f82f31f423ca42508185122207a47fd494b9286456c31e80b906de0db4368894b129a1dfc4aa917d80ea53041ad494b9286456c8d2891109e225241f083d106da0dacb4c82a5091612544a5515b81720f841e8836906da254c283878312a2452635b846c8e8700d401086bb0e854466b7e8e92a227039c4a45111887615d2887c52523093f361b7836b1f9943eea398e92a1eb0dbc1b48035004204a42de8291042d439e35e846ca1bb182c4e950d3825a3e82861d6fb03fe08044dc50b78c12181c5c550b3a16628d43bf8a1aa1671e143bc8a1ea14b1e143c38a2ea07740ec51787871435427e2498a0c85531af4154508f94661de45175075817240ec3c18779289a28ca839c0b913ca278c3ba878113d251344ed506589262752824c78113b540ee3c187851431) (ReplayFast.packedGroup 6 0x7140a7863d07c60f441ec874d0e9228dc2c3429f936e03a45014291847e0a7c14889b113ca087c0e2814f0c7a02e41b7836906da0bdc57b832b23061adc352429f843e07140a7863d07c20f4435986ff1a0a1d2414f96988523087c0e2814f0c7a0f841e883690522232428382eb038a08fc10f8291119226f4181c0e914110a4611f81c5052207140a7821f05ee18f41b482eb85d6454a17bc3e107a20da41b691490a0d0bae0e28311047e053c1b4833121590a4649a80e3137908fe985821f838a18f405c83690ef608fc10f830905d60a44517915305ee0cfc3c38a2285ef40ec4e582f70066053c1f0814b06d20dac19586b5215247442928a0f08f236c2175c309043e0c0c175827b0d7e3412181c30901721e0c10f877b06d20dac81d8fcd1b8e0c0c2f68a251c362e2a181c77b06063d52184c21f006607140a783e1047e052c3bd863d01720dbc1b4836b13c6270436482750612279418291531f9a1a7c38987210f02371c4ed883312ca41cc1a585290a4a190c4eb876d133e1a0411585bd13ba33ac2bb88b7219a43a445e847f11690c264f1821f00ea341435f8742843f00cc0e2814f07c208fc0a583690606545410f83091362278c05c89e90eea1b1c4f243098172087c18189e313d21dd43a589e486071e540e2421f8172071411f877b06d2202c10f877d13a20bdc03a830306121b7c857430986de0da41b694c128a21b546788a270bda28b2181c033038a053c1f0823f0296161a10fc0b910160d6c01981c5029e0f8411f814b07a20da40108303043e071211fc1c50c7a02e4495835b1276202c3828309289e0bac11f493b817224ac1ad81c50c7a278c4f4877513ca1c14184944f0d4a26c21adc35b247124ae05c836f06da460c8c2892b127640ec4f1904913c924ee0e2814f0c7a0f841e88369004200cc35e85010e9a0274a8a95372a4924ae0e2814f104a44ca3bdc1c5029e02e4148877b13c627943ba878113d2276c4129133038a053c3bd80b9052227944f1878113b61dd44f488250c7a0da48a987210e4620cc4b2866320e520ce4e0814f07c20f441b4836d025a3e847d7832306551dee0e2814f07a2008404e81c5029e02e4148903b10162094899877b052207140a7832b10651dee0e2814f01720a4481d880b104a1dea419c1c5029e02e4148903b1016209435a866328991ad61b488330f06272c35a897090670da44e786b512e520961f080330296443c0a3480ba11e1e0c3be8a348ef7053c1f083d106d20db4a8a832391aa141a148c1c5029e18f405c83e106d200cc148874304f61afc184814b1a0a1dec3be835b0f2a545419184f1126e12845054795829e0f44010809c8ef707140a783d1004202743a5c0b904f61afc68289e90ef6276c01981c5029e0f8431e830902960da41b6836b2a2a3b4419184f10aca24744ea8487092a275a3a1c2eb13621b1c1b4846913aa1284249891d299a275a363c0b9038a01d436389e90ef6276c27886a48d8f1bfc36991f70d7a1a9607489d485d702e41b4836d0efa439c0e2814f0c7a0f441b4802105d61d3416786a5013a5492352c1c5029e0f840198587029654dc8c24587829e0f441b4802106050bae0e2814f07c20f442808587029e0f841b48033059e44d40a382eb0d4a1ad44d780e913891ad617b90d28d4b2574074896a8b0f0dbc1b682cf0da601d4a6042cf941603a44df4291838a02e44f18291059e087e2788a07043e02e40e289e3052213c4503832308cf039449843238d7e09ec0a783d106de0da41b682cd235e0a5ca60931118610c2635f870506461d2a167c36906da119c31e874d038a053c1f183d106d200841ec82cf146e0c0e04e9514859f281c31e81c50e921afc10f429186b61b4c37f807523ee1af435f823f940e087e07489ba838b02e43ca821f05220714167823f06061a9427c835b0dfe1b4c03a874323ed0c0e11f82cf038a07ec148863d01720dbc1b485870b7a1aec81d8303137628bc84782bd11c63f344128dc70612202c6ef822b06d20daca7c823d15f201dc21a83b6860718f41b480b9059e161c1b785bd0d760a440e287830605161e11f81c5006a008410e423f838a18f401a8021047e086c19fc36f06d2551a11fc1c5006a008411f86c3043508fe2f5863d06d202e41678795043e0a443639153038a07ec1b7836d1bbe0b0c6f885fd0606371c3c18713044e423c4cc9183139608fc4038833226e267a167c1c50c7a00d401094db06de0da435a86070b7907160e282cf038a0a4410f87950c7a02e41b48021067e1e0c3be86c7146a266c88c931502da24344e789850b0e4d0a363c0b909f20c94495433f838a0a4410f87950c7a02e4363833f09f224ae35f919106b51b1e1b481772232266219fc0b90c7a0da48a98a2f0e46412c4cc829384b242020e2c63d06d20a4c0e2833f22a61b1c51787878c562662363c1c50526162c19f8795043e02e4148903b09e61b1c1b7836d0f061df44de8a352306273c179832906d2412c1018984867f02e414881c50f2a087c27c835b0da613ec149836f06da01d4a6086d90f0e26ec4958203067d24ae1ad83d106d2412c1a882f31fbe272c45682ea8db3280c50c84a1092624a4a668a0c86b70d6c50f877d14310d6e3c3877f14650cfe4be878713050716148821f0f2a18f405c833f09f2)))) (q (q (ReplayFast.packedGroup 6 0x122c07b447f84f61afc34e446f860e2632181c30315e2533424e909e88771b44369835a87cf1acc68242a986d20db415443e38d7a34121c0ce5f04ae39ca1aaca230be228821a5c36f06d20dac30285e50cca0eca1a4c36906d619ac33783b28677260c2f6897e866b11740cc430395e20c0c250849f14310c0e494830312610c8e19a833b064628342518a0e867724a4498849712450cd61f0836d07b20dac243848b021a14c2195c36d06d6043424743238936126450c40e381c603a44f243099cee1cac746430587ca46ca181c49d14010bde0ba83e685d7158c612424984921a52170c3fb0c810b7e034947e859f0c3c5ad42c182b23cd2157c4092bb5078e08b81e285571ddc288429f8b524bb214ec5b316dd0a461d78b3681d31c4407442758a825c2203cc00100f109ce12c959684e30f545f1419980860662120c3d51f4508fe0af920e8447158c5eb421f82be24ca0ffc03b2a7d03660dd80d883d3103c30a41e5807a47fa0f1c0432c4507861b1962483ab0f94acd41bd82c207520dcc6c10701059604583b48203430c4bf8977040a25d2074c0e301d206e407480e3020103a605c80e302ca278c3c089db01d20cec5c5412d832228fa074c0e30172278c3c089db025a26c4160827303c627a4290852513ae25940de89c10dee0bfc07441df893624720dec0fb01c6278c36480b903c627a41b7836d230641343218653133e371c1a0822b053a22fc9fb849313ba1b044ea40e981c6078c4f480b913c61e044ed852113ae14941b480e92d464192074c2d501c6259405c89e30f02276c09689b1038a250c19582e1106e208c21d94e101d22eac070412d81c64c2c4f1812d13ae088c832412d86da0dbc0f180e313d207848c1930b13c602e43c089db03be250c1b585210a5244ac4b2812d037a24720f0c0e302ca4c2c4f180b90f02276c0ef83e107a21b142838b8b086a15d20efc0e303c627a40da89d513c61abc80a41b586d20db427981b482cb038c0b281df0373276c0dc82d113a6182c37741b9923a06e424f89d4837306e44e941df81c605940ff81e313d21abc4eb81e913aa125448e40e781ce246449f80e51369039e10f894901ce24420b2c0b9047e1e0407189db03c2038c11f80b90f02276c0ef891d02ca078c07189e9230a14845d941df817208fc3c080e313b6078c4f481bb03be07944129133025905960dd81e7025b038c4b289c10dee0da44a1830505c204b441d87e902ca136426f846913a908fe07189e283c7078c07180b9047e1dd44f1423f81c62792111c36906da2352101c1ff13d5078e3a980e301720c24080c5c513a5038e05c80e30ea61de4184880b0b8a27ea071c0b901c628d40f18a2f0446289408085eb0bda3f346e3410181c628d405c81e3207628bc1628223144a1abc508836906da040411f899f118220342498a0911aa377c4de820329f104060718a350172078c81d8a2f058a088c5128b8b0d5e284421a836906da0dac82689cf09260ed41d98a0900ee181446a8dc71bbe04044de423f8c86194c4cf8dc7045622da111c0b903c62e2c0f180b920760da41b58e1a83c7076c0f141ff86d20db48a441e381c6078c30589fa83c7038c51a81e3145623744de8a25006a00844c2821d0555078e3018fcc8373182ca9041018bde089c179824081c7038c08080b90f0a06e485981ff03c6076c50941ff8c1627c20f1c58b12fa00d401088dd1f9a08744db82ab142906e607181010372076c18785c503fe17ac3018223135225fc16181e3261626e2111c6a70c5625ec4d089f50586089410085770b4507fe07181b90202076c2e288dd13e60c3c4ff897b134226cc7e682c303c617bc4fa41db8c0e170a0dcc0e31212040605c878312a240ec405810112e206e40ed89cb0e1246141a485210ed6267c507865301f6371c115899910161e0c486832113760af447b81ff1bbd076e08080b90f061bdc17c81db0586377a0edc0b92076202c0dc81db04ea25c419b836f06d6267c4cc824705be20dc41c8835103a212c1aa823f044608ac2f48dc6847f1f6c0c5826c83b725c419b880b0c86194c6e3899f0456266412382df103209ba0dcc0b906de0dac36686cf1b8e283c32985e90a420abc3b741018172202c81d878306d6076c83a910f0a4a14a432189cb141e267c5a786f705f204044988495140e10ec2b84101817240ec405852506962ea46e3822b047e040409581b92342027c41c881d04e108fe1a581df266d03de24a89ec81c7038c98580b90f06071407b823f08ba281a11fc36906da06d6362846e81ef053c1f083d106d20db419140e38622053c05c878307c20f441b4836d06d608fc282850705ee202c4dd882501c640644f38a0f08da1b04511899f1bbe0cd436782bd04e6080c11288e3103e2084414884b01ee03ec1aa897103760d2c0da423f81721e1411f8b1b053e07142e28b48847f1e0c1b489bb01d211a4503421f929e26d40718920838b0da40e2814f043e0a4411f82eb05ee0c0c23482ce860702e417583e3038a08fc3bc89bd0606038c49a4303843e0bac11f89bd038a232418143e3838a087c11f89b101c603a448e88c913a90c2685989e913ca1ddc4ed42eb843e1b440e2814f07c20f441b7836900420db401986b305d601d48fb94c10e0a052c04e8e7702ae388a175c21f0d66) (q (ReplayFast.packedGroup 6 0x35ea21dc43b24ce1f1442a8969097228fc614928f1ae10f9e06082771aee02c469b8d6f07ce35f46b68443880e0db2044c289008207bc12d836310ee21d43fe93590112217c10384b7096a167c46f85088877197c6bf43e7818209dc32f8d7f018209dc6b980b11a6e018c9f4866d1af50f8e1f0861304b6018c200836311ca4fc443b887504be469c9ac885f0c5e18c48b3850928c6163c2ce88b70e324a2a1f0d267277a4fb2154c37505520dda1ecc613011e10041b1842910ee21d44089359282e450442f8253096e4e0ca3180fb06790f462c5945e876f10042d080452abd0ed643b91ed13550ea623084e287275ba4a01436f80420fd48ae865b0992132c672939086db4e9c52b436b8e1a0bb200ac0152b9d094612892de86d300848ea83f10846025c1c383850b5a2bbc2778cf686bb22741adc7d301dd0d66986813286ab1bd49d0434b8cbe39221a4ca3f02ae258219fc25704f90ceea8890388667095c49c432b877630ba156ceeb055a3bb2192d33d0a690c8e1dd8abc858f2c9c115948b20f60b1c5cd4311a6aa3e02181c6670ae90bf6200955f27fa2394ac58b27291615dc3568879044e1eec2d182c7288d0b26264846321810ab6309825b0c5d0aae2638bea84ef4f3413b42a98d5a175a149c1ef04b2184c5b892a8851b153408c80c684df1cac31891e92c7d022630981ef234e1ff440886330112083a118c1190a822b4a07cc057080e023c01e948d20f610ac9f88231046a21dc43a91a71022450405080f906821eac3ed881b04de07bc12c8613280618c431786f70d4e164445a83650f4e110c9ac427d84ce44ec944427b830206a495a8a3e84f3015c203887510f245043dd80a301422edc8fd826304be03e492b42779c7a00ec05895631de1087605b94b31afd07de10d801f03ee1b1434e421184ee09e43d2420384ce50c20e1cf0520a641749339042838307040e381c3037e29120f3c6c12459077e1d4829122f248da0edc45b03590736229947a81eb1c8407a8453039a18c41e183cb085a485c27041cd919646d48b2887d12ae138207ad1270b1658c48f140ef81ea000c07741c588e60ea20b9c40114fd05c62f7850882cb1034a53938322860634a694035963e50cca1c80fb006903a62cb8cca81cb469c9924073882a0fb41d0839900e60e5a01ac34129a500a6185820280430dac1b480290042182c65c402f879243c2010c173005200bc0e2834b01d22654017836922a600d401080e502e103a6014836906d603a421c8d5081d300a421c8165005e0da41b580e9076e03047aa4171843600bc1b481cd02e20a4c825417187a2008401783692232027498a817102d618a414641cd805e0da412d825d208505962e4816506750396014860901c905ce014802f06920712080c40111ea510a074c02f0cea0712073c4012d8a4e941c940e381823a82017c36906d600a421c83b3005e19d407140e586d2073205cd11b21ee173c890402f805e10e4014402f8e220f841e88369006a008401783d906d600a407480e501ce02e41ad843b0c16076c0ef8075076e237410e810102e6084431c8735209e0ab407041df84fa1c1415540e780520da41b580e7076905961aa85f30bde28a2073c02901ca022c3cd80e681ef35946f28d7d079a352a073c0e90645039601480e903ce039c0b282a90f3e171405c80f7059203943be846681cb039449b40e781ce00a40b282a90d7e24744ea81df25d612844f141df82ca1afc13d836f06da0dac3ce89e303be275c36b848b0e620a9414a41e781ce13e4192802906d20dac1da81e7018205fa073c0e709f2079c3cf857481cf00a40b283692796039a164ca0b140e1df44ea42ab8da21acc8fb41739772270423789ae81d30b2415586d30dfe03a401483e107a201d43c986090c160f8cab780b902020bf4188874d121a140418181730db10c0e5dc8303139505ce070855f1fba05cc727431185fa1b4c37f80e900520aac30481010f2602e4ab7807507c6182c1b7836d29821b642ac854f20c50bf636986ff01d21e4c03a836f06da0bf4a60831103ce15d2188c8250d160c9a17ec6d30dfe03a401482ab0c120404ab78793059200843a6890d09f21fbc17e8e4e859319b4155416586d20dac0b242ad88c24a3c2a98c0685572db4014421197ee0dac0608e5d1ca6575c72a42038d56238c47e872c839b04a419f956e836b05aca8140f792aa25443be894281d30dbc1b6847e80671a7c16282110dc900a603a8029006603a43cb83e701c503a601480e913e100ce4e989f113fe00cc074c9f90f6627c41b5849d13d6279c5c040338efe02e43cd89fb00660bc418586b9136500ce3bf80b90f3627ec0198907109e03a41ac81bb038e07344b396a9123d03a6161897a806750dc155850b0a1a259c19589ec805325ec07b89f9059200d40108029006606d41ae89fb01d21e644e989ff06222514101836906da1b04156431186721bcc07487730d3e0dbc1b4831106ae213442588ed11661b94199872d0bd627ac313917486bb01d43cf86bb017234144ff877d13a506d607b89f913e6123c0da82a913f506d61648035004200a401980e90ee61e64a7e89d313fe23c41ae8339109e26cc1ab81b506222512247c0f713f2080e4f5849309422d5a07bc36d06d61e8410180e913f646948a8891f054a) (ReplayFast.packedGroup 6 0x380c3bf812b0b23198c70b412b88024ecc43b812b181230142aa85911c090d7e20093b310fe1fec43c888b10ee47b42aa815f022e116c377952f03b212bc9a4835e8b23469c372881104b225a4b779347253e12dc25a82650b22167c9a5477f88020d8c10e8dff09724ecc43b93591c091dee399814c8eef02dc10e849501ea1ddc68b8bf11c051dde10e876d0e96125407a86630aaa10940078d3118c2397c632805d2aca00f443b887510f2031c408885f0f76046c088943d00fe089c1498e728edb125407a821d1c1e1db405b8d288edb2fc472b474b892a03d410e8e151cba2fc405b8d2e8e8730a45ff47098c26096c384473590ee21d4408914128064e0c16a967a8e67034c020823e8cdf16843374731816e3c12396c0ad1e2d1c6605b8f128dff057c37f471390ee21fc8f687d10ff613a4077830b03b11c161bf905a8e0721fc3fd952e8dff0a2437746e9815a3c42280c0b71e89126e5f281850a0103d606080f483b7004448940f5843a076c5fb849b0dfe018c5f88df30dd250146e08d63185236cc6d18bf10aaa097407a8df716aa199c6fa46ff97ee1ab40588d488dd3340433746ad97e20872304c09304220a4a24dc1db17ee08745f88de283b70874304849b0aaa076c81f86ad0dd21bfc3818c290e0a2d54a3c8877234e1b946cb4705985208742aa84010e0a0974395816128b24ebc43b8453197a2ba2384c72b009e0fd455e838708a6162c92181ac8e0b198c6db470380c650143318d6716aa355237fc6ff16aa366237fc6631b890226200808928b11bde047840106c612cc43996ac8dd3087435680631b861ba43318df918522bac19f8da48ddf155422d811723761f6407746e9813e03da356cd871b26100403194051aa630a45ff81610e56116c9d741db843a126c30492690d5a076c35946e584ba1ba2363c425001e34e20edc21d0802508c0ed86c68db3057c74146cd8e5647820edd1ed0aaa10041b1861307c602c469a8c2903b634f2363c0b11a751ae60588d4c8d6f1b34367838e8d6b02c469c46b3816234fa356c21d093649a4355c0b11a95126e304821d0d561ab45f88dbd1bca555c5fa8bf9080221dc43a887f0ffa45043fd8be52286529c6af8c291b5e367c2ad811704ba057414481ef0082126c0ec46af80c65222356c6ad0cc641c2356c3e1208d1aae10e86a517e21a9e0588d448d4b02c47854609843a0dfc304466b9a9618ce0078df88c331864417460ba7a23652304c21d0c161824a3842c780c64fb443a93f122820b1c9c1460990ee21549e891611bc9125610e866b092a030405b866d17ee384c3048e9107e61a943198ec68d4b02dc0608e132a621a5643a91410d29182610e9565008a4b2c43b4495843a19ac24a86090d4a197c76346a5aaca21d48a08425001e384c34ad2671cdd18263358495043a196c20084250c1234c40078d1f27662b5c68b4609884a559443a914117e2397c0078e0324ce393224ac21d0aaa1004212866d17ee0eec9d9887723da125434a92ad157a053c22993af2b762fc46b18c290ce2182234acbf11b81180e0a784530c051a2e1bf821c8cdf5594022955a8cd719ac060866d1d6919ae10e866d0ccb156c332843086bf0a1c1af46659bc6194602e94888c7b48f46a24633a52a0f3475e85c51c5918a6144845b0c2b045c077460dabca0872305d3d11b1918266d987251bed180e38893ae893b05840aa8d56863b054c18e43e381224e7a10ec3e3043a38f21a5c04b0c0d09de031849c843b08741a583e30c0609da303c3f125b216e423193c30c821ccc0fb4603816e012c2008363084a306460a8e451c02180c04780630cbe391c71b88e5163e184ca1c943302e621dc43e8181105e0d0412f847301f6173445284b10a2a1104721841f0a5a14d429b87530ec6392c2ba86df07e233fc3c4878d0e261c7445a87ab0a420b0c4c0460582ae28fa301c0b71c9239149508e0084ef09dc1f18d1a843b198c10e44df8ec615d447a421d84ee109410e83e309be39222ffc6d50da21832010c021163117a60108ba68217008408540ff804203fa2ebc02122b9171601093228b87008456745bd80424bda2d4c0210e05168e01093ee8b0f00849094577804245622b8c021268114a601091548a43008432843eb80420faa01bc021006d144630992a923e244e21a5c34b07c638ec28695d71c891436aa986751c9514069b687c489bf38041f08e3689433c3c817434b87c6391c1f182771a360d2c05b8e0100c619b472285cf1c6e127613386170bfd126e1218206892f095c9444495880257ba247c9390bde081a23fd28923e24b7a21dc8e125b90f9eae68ef687c702c413b80c11a6e35cc1f383e3298a05dc98a8d6b255a00e46b8843b0cbe0edc6be443b9afe55446be874728aa2ed46b643e3818209dc0588d371ae60f9c6b7843b07c635c42128d6d0cbe35f412d861308fe4e441e888e488ff35b41b18063080e2f8404a8085198e35e42638bd108ce480c231912708de16cc51f81211ad511be1fc816d01ba3882233c4650b62449a1f1c65f1afa35b45ed8bdf07c510ee06082771afe35b413b80c11ae602c41f08d3687cf09dc0608d73016234dc6bb83e71ada0d8c203808f087635f430984671ae230a49568a3f029e12e441588991d05119e1f08d7f087635f420386632b86))) (q (ReplayFast.packedGroup 6 0xec4a2d8abd0b4e114c2318041022e491434e8d1124063f441f5816d0d8e1e1a37ec09f007a047411092b30f7206040c293630fa205b461487850ea11ba610e9295009e1004212865b262a36c437480c11bd51ba603b803d023a0eec9599329024605b4b0b46c799fa5304356c2e50ae61d8493c4633a52a1ab4874460b818236fa1b7cbf70cb64a5483b40ad83e2183410e860b0d8e1ba41b791251ee64e340568df286df013c0f8860d043a021421293150c660dbc7b68f330fd64d84771436f810a10940568bfd06dd18ce03b938d0c663db2374c21d0c1a07c430586c717e2196c0588467043a156c1fc8085084a3dbc6538d4b08f20ec4a2d8abd0b4e510408b84632a0e3b9434e8b95153a05b4378857309e256e4855968715e61dcc5cc8b67172e057447546c78dd23d0c874938d0d8d1ba6356938d0cb61402356c65b21d5182e5fb86ad0dfa334430593090dd11bf632d90768d5b196c82d41f18c1a025410e8085098e107c35687310f6207c402793152aae21dc43a87fd2282217c47a8be52706518c0c0847323b214d4277890d15ca569c2c586631f361dfc7d241f1811e0fe404a85a30c1e142c32184d908020d8c5f8955710ee21d48d38811105e450442f8be528c6142423b879d03de0964a0186fd10de22fc0f8862e8f63198c5fb47318d5a02542e1860d043a021439887b12942013c98a80c1012a170c2638df31b4a300423381ef0082161494b8d6508c611ba3d8c21d0c1a1ab43988063011e025420f85c3098e10041b18085084a01dc01e87b3009e4c54575855b023a088495987b90f6e1ef40c0885f23de4764a318c2f08e60eec42487b08f6700f4031808f06c6424408e822103de4acc3dc87a7030206140698fb102da2f22398c0950b86131c0428bf720b633642338c2f252e0ec42318d9326e23e3c614846e8d5b183410e86ad0e622fc43d0804f01624c54060879b9a92048c23381170f351e8605880c11a7d1cc60428bf727aa1cc435a80b70f411cc63988d868f430ec463f8c2e8d5b02542e1860d010a10943d086ad21da3dcc6898c2f015a0eea356c0950b86021435685010fb202dc3d947d9812a170c35545018a02370a3d9c3b1194e30ba3d8c2ab012a170c26390f3214e345423381ef252e1e9c23180d308a11e8604a85c301623c4209bc7df102204da3cfc41f098e2dd2363c0ad1b811ae690a81e48937096c24d46339a160dbc874460b8cb6364a28bc07f043a18cc30586b90a2e1b1c5aa8bf10f3e555c43a914117ca030402793691aa91e7e5aa879d81823662363c0c100c60f842608d828a2f030410e860b0d72145c363804f17e210940918117001e352423393150f3734f414c825d0f330a2453147958ab64a7a363c21d17e20304212800f1a7d145e35c8611043a182c1fc8bf727aa1e5402786c728b6162c056855b022e51e494f887710fe469c3fd92ad262a18b40a785171e051e567828781815a361a35cc21d0c161ae43c08bf101821e523cbc66f2aad1e566e292952aae37bc43b8875098e1f448a08be52706359c0c0816d1852051c6db879381a6045cb7a478180c6555c43c87bb24761c660608d948d73087438c8bf101821ae238cc401043a3c4c2ad842910f21eec91e80ad1b29182eb0d860a858f184420093ed10fa235c3659551007e1ec4163460ba37a578438c860a8923010c031923b02261ee43db8ad310aa12445de477f84b224e2319c07f043a18cc3bf860d0f02030483c8dc3009e045c98a936915d635945f280d70f8a1f44b7a478795d60a640ae8ae28f03465c3c0478595d6034cb7a47818182364a17ec04305f91dfe03f8633043a10943bf878101821e143368cc917ee0eec6b18abd0082045c2298d108f0b19b46e04781843a41e43368bf68eff01fc3198777a37a0872337d3bd17c918ce33787770d5a18cc0608d4a8c67109405b86328ef71f440f247778cde1094788800f20f919be338866e8dcb0114aad94708cdf19bc05880c10cda3522337c21d27a201dc09183f9043a109433683bb01623d0c7bb8117009e4ab41c2855f09e62a7a304c4c708420faa24ac8d924b1046e43b885502350d7e9d591e282371d1c98a817700725152088c0ad1e1903d67c8800f1da501fe10e8425092a03d403f811102360d7c30486e50ade2fc43378555252a3a3c6958e6d04b23af41d88b388dcb018ca0286e50edb107c2698667084a15d4a6495308dcb198c7164661879648c2304c063280a10945fb8e1d252a54c472c8875083e134c47a86610ae90d7e03f821d0222046c24a80f506be1db226fc721040259ca1afc55509be51e443b91a70dca0d7a26fc063280a137c30484d31ce654c40f782590c260ae443b81810fa2204412982d50ef51db672f874b87c23932304c0630c122d5430986f71d8118269358e6c8b3f34c45aa8d1e89bf38c45aa8e1e823701fc24a80f5043a109408d9295044f555c7598875083e450442f8be52706518c714818108e6134c095c4df0a69046e24a80f51cae0444554807e822301fc24a80f51d8a198c75b8ecb2a62031e43a914124ce39c203fc49501ea08743a5876d02562fdc709807f016e34b203fce1318aa15541b1842500ba559401e887710ea21e4063881110be1eec007811b022250f403f82270c1239ba095c21d0eda1d2c24a80f50eee) (q (ReplayFast.packedGroup 6 0xec4a3d84532456007c0af808d0506043c07746e98dd21bf4398855528f221d48a0926706fe399237eceb907c239aa374c6e91c1d0b1e10e82c70dfa0fd43c280630f0e1554a02879b28f221dc43a91ed234e45049338f9b17d21a3c843479b818244a46fa4787818219923c2c3f508020d8c7ba8f652b6615549d98ee310ee2fa48f691a71e661a3e294868f03591bf63c287870dfa03042aa947910f21eec031879386fe48ec6e04787a23a0f8485047858dc23d92163c401043a109416383f50b6640248ef831308a61e1403187870aaa50149d9887710f247b43dd81ad0f260f8498881f3029e30a433a93491f3d1e4e80483f5247613ba3c3d0090f0e0f849ea8d9e8f0f4f546f347858b660fd4189845323be4024200821d084a1e142aa93b310ee47b40d695bb03e630a49ea8d348f0b40249ea8d448eef4f546cc46b5a7aa3562163c6b5058d1b6e031837f22523712163c6db0eee030416383e121150b1e16383e11b3d1dde87293d10182379a36dc6db0eee03042aa94790f0321e43dd837f247a34fa3bbc37f1e8d1b6e79f961b1ed11a5691e8d16818f01fc1b786db043a031c3368eb51d8e384c34a9564818f3b2c75b8e15018e5592398c37f1d291ba61bf8e088db7087436d86e90eee1cc47b98063018244a46f9477f822e1c4a3bbc401201219b49d9887510f245043dd874b0ec2018c933923b1b491d86804923d1a951d2e20093b310f21eec91e8df88dd31b6c10e86e922361cc697380c1084a0eea374d0090cda3d9c8cb8de48dc30dfc7a146db8db61b8437487308e6b0dfc8764731818208741bf8dc08dfb0dfc87746e9843a19b4060837f1b851b8636d86e10182378a370c21d0cda44847b3947110ea450493390a28db7087402e9129043a1b6c9e890e08db7087433693d121c51ad60fd845b04e51a8601f958886df0874350836f0162109406c9269016e34c2350c36f0162087421280d91d71194600291d286df02c421286a10ca20dbc0078ec686df109435a836e8d8f12dc01446b5884a4c240078d308ca3087405892690ca11a8605884250d42003c74a46a1843a02c41bf8651884a16160078eb88a531cac62d86cc84e7156c200842910ee47b40d688791116057c08b934904e61bba277cd6717d236da15bc55b0ca210a2139c1b7095d07c61fd83f521c504461bf8d9e80ff100410e808500fe02b408895e50ab607c4214887710ea469c8a0827317ee315c7488bf107e234b405b8e13252a2f9475e8e2d098e107c47a80990a5213bc3078e6f28ce096491342af8ab61a8470841b1856e0acc0d891d884e7198c08841f183e23b141fb82731c264a5475e85c50f2e38b2139c3f7012e175c2e184cd1d7a510471641f1abca021421281f104e60abc0a28585261238542ead2951d7d161669592951a2d145e94a8e58855f3a3c94a8e0884e702142128273055e0fc45f8851718be38547388d2f03de012c1d8945b070a16c423180410b0a15c471742af8cb63a4a139ce5d0a2e39420f8c097084619b462f8e5d1d260fc40f88ebf271a34bc02583b128b60e142d88aef09de33f43c341f19d260fc462f809f012e305c0f882af03c107c604b8c5f1d26305c21183f11ce207bc049802108020d8c02e803d04421ee43db87a710be500423980d3098e317c228925d15ca006406b80ab035238ba0f0cd2f1a2e025c2e14111815a01fc10e811103e2078413985a59c260f8473741e18222087403f80ad03e210042ad842910fa235c30886cb10f2222c43a885f228221dc8d383630b4a1ad4363808f00c64a545f294630a12078423b85d50db60fc4308855b09b2012c1d8945b070a162c229862d0dea21b40208117042212bc34f88928db72fc42cf46c7843a2fc41f8855b04e6345ca2d858b253e096470246b5843a01fc056811103e257941398e0907c239922d2c2730e96380a139c42501b107c6200855b085221e4445887510be450443b88110fa257940428c6118ce397c7638c651d2a2fc41f88d3100960ec4a2d83850b16169c2d884530082045c92284af094e548c23c8e311d8207c470b91430a1208ac33a8ecf03fa1b84742816502de07bc12c873483e306a421082731ce50446056807f043a02140f886b502223b2c62f8c5918ba3b1472e8e9320f20fc4697804b0762516c1c2845308c6045c92e86f10b4a19d476645a58ab610048f1887510f2450442f888b2706450ca5394630a1212bc0c6826908ee175436d969e8223044433685a50d2a478a088c09f084a044406846b58eee07c605681f1043918ce2af85491d8507c621295e503e2384c70a8e090a2f4c2406841f1884a07c41b7c00f1d950abe02583b1070907c6212800f0cda3b1a088cec726123a52056c07f043a145c30681f1015a044415792952aae2fc443b88750fa245045f29383030203046b0816d18521d443c98db0855f4a545f8860a82234a54aab88790f76527c0608d8e815b0304056821d0ab610042148875112a04445f8860d03e20dbc0588d47055e34d4614879a86df03045f886b2822307c4306821d17ee0dbc2ad863307622af422981110d4311e408b86a08c67156c200842910f21eec9e486b486df100478290590ab610a443a885f2a321e02056c1f10c1a0fe404a8401043a021421280ad06de18cc94a86e9224a343c23386fd1bda) (ReplayFast.packedGroup 6 0x359a126c0c1045203141c680ad1aca355432f84ef1acd08a639693d50e5a06ec154850108020e34163822902ee4c54a6280c1255a02c401c80ad284e34fa114c2c70162030469d82a90e5a0b1c05880c11a7a2f3c5e9825b05b208a44728877000a204407693e884531404154872d058e093405880c11a7a2f3c5e981bb08020e346a480e70c8608a2126c0c103760e3405688e510f21eec43b87fd016234ec3b08d3904b2165c49c42299506001616c825b0c26054443b887510224db41268253030e060c1148005156e0a1418d443ba40e092a191c61304b244e2163c7970e590aa6060877b0c7a1cb40dd8501084a10ec154866b11e602c47bc42a98a021cb431e877b087617ac2008425071a1aac02e923b058e562c3db87bb08a6217c43c940123c611cc19190f305560aa221dc15101ae2f949b8843b0f8e45046f6886110ea52bca3191e31bf211cc1558dfa8ef718f42f5872d0a0210941c680c10f3a013c3c3939101624c542da82990f2e197c3cd805d247623cc3dc8f130ef63cda3cdc5eb071a524c2128d4d1a721e6c69e479d8c7a1cb432f80b10f2e1e74ac588f31e8d1e76060879707fe34fa3cdc2890b9e0eec5b5463d8e5a06ec28083f9084a0e3403f804d0c7a02c406087870f2e352c7b982c70b664a723c3c0c10e6b19b492d463d8a021cb405887350c7a1cd4058866d07fe3d0a39ac3f903760e3403f80c12622053ca628be5030a1f143ef873515d6035c9b8813305b2369239acbe50f8a1f7c0c283f903760e3403f80c12622053ca62866d01ae4dc40998db305b2368a396c38d0e691ad62d98c170715196e04a85c30cb63b8c9368fce8d170e346b1865b01cd18f61ff8f448a0303041c680c5043a0b84472887510f245043dd80b10c7a2f949ea8d5e89df173c13b436f8f5a0f2ca4242e1880210941b1838d05c214041fa80c5043a031c0608555276617ac43b91ed234e02c434586b50e260dbc309946126b212c49348d351aa6564403182b907c250cc277818108e6107c29a8763272235a42c5966e8d6b49a46b2468b818a02c4200838d043a4ecc43b80c105c20d8c25c83cd0d164d649348d3a8d170e3410e926901ed1406170868b071a031410e850101821ad2280c3cd097210049d9887706c649a43c3850126b21cb2170c401071a0b84062821d018e4ecc43a885f24d202c40608d35295e197c6b34735818a0872170c0c108020d8c1c684b90f360314058821d018e4ecc1e6887710f20b843dd865f24d235344b487348f370304345838d018a02c410e83cd24d234fa3c9c38d018a031a3c3cd9926b2370a170c4b923da0f8c30782e08f0b155410e46c38d86449a3c0c04127810ed61da842a85c34c4c96c85b9029e114c96982e08d170e3406280c70d16562c3c080c10d4d1e06060838d018a031c03193e9013e10043458043284e562c07b865f1bcd1a2e1c680c50d151db60ab80d7012207bc16c87a90fc249d221dc06308751d865ff931d1a791cd6780931d1a751cc669f93ad1e091c4e2aa868e8e13156ca3046f783de41b2337d5eb20dd19968d386132a9e4d6230ac59524f908ae20f822a89a313441f540e7880208741fc80e70b660c4c2299311003e053c141842b10ee1f4430a449b88422112248c7ef09e629aa163c05d0076044c163923a81cf531402683f9043a02c49889369029e19b433286f709221ad43bb849b01cd1246248870907c24fb4337836e8e13369c6b3849b1b6d1bde05886f727aa34fa37bc0b1009a4da4a62840127a2353469a8d3d1a764fb4021825b05b2557c43b831b0b165952332c21d15d6199437b93d126e23ec237bcdf91b4a359493382d9030a035c63d46e1a7aa34f2332cd4b27a23d12154cdc31f62451c87540e7a7aa36a2063c07f043a031c07382a90c06198c05b865f1cde384c762861300c6501437b8e2d0eda3af230dc41f09a64cfa301c2a900fe031c073821d0c0649a469646038cc6031a154c07f018e039c139c6631d69039e06082a9043a039c301840104e6198c30d93b3043a018ca028555084a21e43dd866507761c22332c665185248ec6d94665a476358a30dc06308024ecc43c87bb0f250dfe91d8da884e70aa410e860300c609cc8948da284e70aa4073821d04e60aa410e860300c60dfc8948d988c070aa4073821d0182180c058827324d23522301c0b10f025592139c5b3224e114c0fd827286df4f546aa42a9843a0304331866481cf08741b780e70cc60aa4200860300c64ecc43c87bb247603046f942a98cc608741b780e70cbe1cd2073c0e722360fec031926b222a171432e8fcb223e06142af92d081cf196c07390091bca156c35784308457134431183ea81cf196c32181fb0ab6018c871945901ce21dc43a88552282450c115804305510dbe200821d06de02c437087131ee6180e30d93130b724b6430182e08e271554200865b085221e43dd87608dc302c410e836f0dc2196c1bf8f448dd3045c1c4c45b0e250dbe0588f670cb63d92163d2152a45031e03f821d06de031c16386e90e621e142aa878728f221dc43a91ed2282499c3cd8e6f00a216cc1d8838908a619d40af93491ce91e6e2aa947910ea450493393d51a3d1e1e10e807f1d8e16cc0af801f05061bba3c2c6fd0e631ba40288e0f1c2e384c2aa94790b6621dc3e893d51a2e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x570c060838d018a0874050811127aa36f2088c0a1071a1404062821d018e239443b91a70bd6109461493d51b5e367c309825b244e4e42050c0c10141036e10f821c814305c41c680a1018a087430182e1043e036c2008555085221d442f91412d5a52bc36d9269042102860b880f308020d8c1c680c5043a180c47282e110ee215405081f30b2a58641b98665022107ce1c680c5043a036e93486b281431004ae1838d018a0874472887510be52bc36d91410802018c28485c90142060443c87bb10ee01d402683630eee0db49ac837f09622fa40b5814702920f3c1ea80250062036c17186590da6085c117964c82e303040b880f3084a0e3405880c5043a180c2f582e124d207cc4218d4a83e710940628401071a08742aa842910ea217c93491410bd65ab403180a128c652bc0c0847310860fd45f4895f012a10941c6874b180237b4269822b083e14d49c8890d24fe03740a6417181820fd40798401084a0e34062821d0c062394170887710ea2fa48f691a72282217c38980b1262207cc370814f157a5ab403180a1286652bc2298db1030211cc9a484d31b7249a46db8115883e3382079c0c10f2605c4079811501624eb46a2417181e6045435240f3822a10041c680f3041a1e4c062821d276621dc43c88550f7653dc98e87a081e704543c98171041a0304200838d015a031410e93b310f21eec98e88770fa230a42f5804f0d56540c0a780b10ec20104144865f1a9a4fa42e7800901e6114c89385b529260a643388d4f06a22d8a106c115071a031410e80c1016249a469c41718f2604540568401071a239443b91ed234e031410e85550d1e05c4a308c2901623c520b8c8e510ee469c1c680ad018a08742aa91ed0d1e1d0a08ac0ad071a031410e80c7022a05c4106824d07f60c040608229065623ccb738dbc86574394ac58de686030e3406280c7022a05c410e820d049a0fec03180ad0b8a030493582a8858f00eca0542a9a1be562c6f0424d8cde438a106c06327d2083406086da841b10049d9887710aa018c93580ad041a2fc4a7b8211a9420fec2e2860a841b10049d9887710aa018c93580ad0e0a0fec2e2928f20b105c608a838d018a031c10e8063015a013c108824d02e202e461480c12a06053c10693e91bcd0836020806311e6527c0898239218e1ee414487d10ffa42f4077801108a632f410640b98bd60e3489080b904ee428a0b8c65f02e10a1e020949f047254320b8c0ad018a0454108824d18520e34063821d15d6010414490a303de095caab887710ea1ff442f820702e2244a126c21107ea04541c680c5018e0874056906f049a41ac2e2907111e603046c6424d871a031410e80632d5a1f1c3dd80c124763632114c06324d64fa483585c520e1084608a838d018a031c10e8063015a100415c93b324d64fa40c0887d10ea21e4452885f0f76518c239821117e230a411486ff018236da114cc29071a0874063818110fa229443c87bb08e608441fa86ff1b621714575421180c64fa41fa923b18522ffc38c8555042203042e28d8e842341dc269841f0a6a1d4c3b1937b20fd04561c680c5018e0874114824d00c605cc2e988e510fa1ebc43b87fd0fa2469ca19887527d2045420095c3042109361c680c5018e018c0b985d3286611cc472887d0f5e21dc3fe87d1234e087458f818110ea4fa493580ad084a093408a90710c3641aa126c0ad1852018c0b985d311ca21f43d788770ffa1f448d391ed286621d49f48713022a2ffa114c38d018a239443c87bb293e0872108c0c11b0d02260f7808907b102b6200838d045202b4062821d0162030415b8d3481eb47542ec85b3169a0e2a073d4611aa902b6031838d018a08749ee80ad00c603d41148501071a0314060821d24d635841088d6727d2039c6b1421187f203045ec804d018a021404a8401084a0e341088d632b860cac6ac421197b21e7c35a8d58815b018c07a8229071a0844062821d015a23949f4887710fa21d4a1981731f22469c3e887fd0f5e174c08a421180c603d41148501071a190c062821d015a49ac4728b1f10ee21f443a887f286605cc0c091a70fa21ff43d787fb0ba609340279315022a3e147c6885118de3e4a08ac6cf2282018c04783630082165c1088c6302ca04541438237041a17ec008849301e109364728877234e1004ae18f870b2e318c7ca40f584521404212838d049a0aa407a80b11dca1e1c76c866d2b163b8a07ac2a9049a08a421282c70602031432f80f5079202c4773430181623b9217ec28904ae081a163c38d018a01fa154c24d04521404212838d018a087416382fd05520c043c388f31fad0c06ac588f31f650aa617e85eb071a031410e824d00ee257c1148501084a197c65d803b0226562ca0582a885fb0b1c0fd838d018a0874126807704521404212803b02260c040738fd31faa496c17e947d1f290c061c680c5043a1404114809f0cb6198c7e942c7871a031410e824d00ba01dc1148501084a02b42f582c7007648ec089958b11e61ee47d98f910fa21ff4027939104724c542c58fa905125bd4008820c858f03141c680ad0bd60874126807712be08a428084250cbe3e3c65d80410472562c18082a99f620cac7e8424d8452093406080b11a6909361c685010452031410e809500c609340608d650d1649ac9f48d610b86) (ReplayFast.packedGroup 6 0x2f94a198509030253b470e84730b920f24269852d0ea61d8c29b8e610682395cae186df1ca21e343c483f1182e0d4438895391c9d0d0639087890f1617b40df86610c5909b6126802f006a239443a914104d9093603f802f006a0cac72e88e510ea217c43e88a508020e3410e80cb1a3a4fac59394011cbe1724239824d1cb202ec7018b1f0302494c1e48e570ea61d8c730855306d10936017803501760932195c65f05f909b6b56826c85fb00d403f802f1cbe4fac9f48d1d00c609b605b8e0281a707bc17e403580fe4eb401a865f01a508de22d8b2281a701fc06984010a9a10a443a885f04da52bc017838d006a0cac8a0938322860d041db8e9528c611f423b85090b9a174c065821d07e6300c047887706c608dc26f8e72846f31942a6842910f2222c43e87af043213ac11b87ab116a116459144eb8432162c2cc9467023f22d422987ab023e12ba10cc6e30dba086226fc4b70c3109b619580b700fe034c200854d085221dc3e8802f071a385c9f480010012032c13644cb995e4fa2195c0d3006a00bc19584878cbe34c21ecc3b51a310cae03f84010a9a10a443a885f005e52bc14d8d1681a700d403f85eb005e10941c680d31a520eec19583d91a62121c69184cb1a56170c32e801b1a6633fc36f89f68997331c1954487abd601fa1ecc07f005e0e0e2e782771a3d0cae069838d084a01fc2f583bb005e00d469483f7179a189c4af8d170656175c0f084cb099234ac243854108f22e5427583b71a4633941c143b7914e53da195c09701a60e34212807f0bd60eec01780351a520fdc5e6862712be34c4b7396331a4634ac21084c725e24f0c31b838281a700d41db80d3005e0cac32f8eb881a701fc1c680d30b361b9411440d38cbe018c047862712be01fc017840106c60e34b2083d90096137c26380cb043a156c218887710fa21d443c87af2282217c44593832286529ca5794630a120d046018c6718ca11cc23b85cd0ba6045c3388ecf2d96114c22f89470b1608dc0b288310f0219f406986f12751137e031807f005e4fa476043d980fe00bc74a85cf04ee39921dbc02f016e383c01a80b700fe00bcaf58e090cbe00bc05b807f071a0bdc3388e190ab21b7c218887d10f21ebc44592550b1651a422996cb022e08a2180cc691c3100d603f802f08020c0401a8d2f016e385403193e91d9654c466388751d7e450442f93832286518c284818101f60d0423984770b9217342e983c90ea61d8c76686df016e3854a98887d114a153462e8c590f121e3438f8715116a1eac1a983b68793107c29a83e50cb10ede2a68c5d18b21e2438a88470fda0ed40cb426d847e087201ac30100fe00bc472859710ee21f443a91a70f5e217c631823704da00d21b4c72125dd0bde69880b71c2d09b6472887510be21f446b8877234e10042e794af0c224fa417b96732dee396c32480670e2e0d0c3ae890504d90c0601783011a5e0da475b437f90a20aac0c0847313c24e0a1b4c02f016e38541b48ecb005e018cb208ebf083e131c03f838d11ca50cc080887710ea11cc2b2856310aa450410e94f727062f9474981811c5e0fc429a80990ece17a21b4c02f016e3854195c06327d201fa180c07f060201fc2cb88e510ee469c631887d0f5e08dc43a885f005e00d619594330a121b3c2e98c2300690cae03f859711ca21dc8d38c63005e347c03f859711ca21dc8d38c63005e02dc7024237846e1b8c2fd430191ca21f43d788d710ee469c43a85970802173cb19861127d24c94b398e5b24aa19241be825d0dbe1b7437c834312021d7217bc8e510ea217c43e88d70802173c30893e926061924289837c8257217ca31847322824e0c0c0841f02550a3638e8846849b331c701407fa79a01fa05cc02f051a383a044c4df2cfd01fe044802f071a01fc0658d1c81130e3403f8089005e0aa2044c089049a00bc1db80b885c702ec68b42e188024b8a044c38d00fe00bc04482a9819634b2044c089005e093405cc66d1a5d02261c6807f01760e3403f802f08020d8c1268d231a2e018c6638d2b011234a41f88d1f0b3e048468c8099017102260178bc7037610041b1854d2a6221dc68f825916aa184c1f18088849b0e34065807e845f00bc37e422981960872108c0bb0439083626682f683e7331c69541cda7fe3ae20e1ce05016a347a088c6c508d502b62c581cc8143240c3af402f814200bc0268110805f00bc1c680c50c1900be05081f3045208341c680c5043a01fc06080ad04221334060838d013e08bc12687c7270606040a3801d2a06070c0178dc2849b1eec43094af293e3712117c65f22a508a6050816d01590836200838d018a01fcae1838d018a01fc0f9820d018208460588730841b028405684cd163e06040a3801d0fdd07ce050804f02234da405640f5884603d41b4410982da13341fc878f0a0a00ac45840f581ea0eea079d299248d02e663a85a30aca067c084865481430304088850101420e343c980c5043a02e407983fb03e602c4353958b1e7d07ce031820d27d249ac0f98de6841b562c479803b02264394a0581f38b8a0aa2079cde52b16438a05cc38d018a08743c98111014202c405c86a71ece197c4798f68817303cc1c687930bd61094421838d018a08743c981110142379405c86af02e3478c333912282230e3406280c70802)) (q (ReplayFast.packedGroup 6 0x2d40dd8085005e317c76691e310ea450442f8be528c638bc239812b813215c460b90c0822b03ec031865f016a00bc2008115025649acae18e8e825749ac75f411581f617ac32f80c7016a00bc2008425071a131c1bf841f022a2394080887f0a6e1fec09593df2b86212474b412b816a197c07d80c706fe131c20f81150202018c0b985c9163e0604a19847307921d4c29b81850bd610941c683b311ca21f445280c7016a00d40178401030217acae18e971c461b7c0b796910f1a45b40df8ad4822b02d401795e51d2503ee32f80b5005e045470a8e0501f638446028c09025503ee0638115005e100432f8e151c0a239443b91a72b8638241f88613071a03ec703825b0c621c44391830081f700d40638115005e100405a865f1c2a38144728877234e570c70483f100a2184c1b18093105e12c443f87fb0fa217ac2ad811701f600b404c94e7042e37fc2c582830dda0544125862d01de07640c0812f0e22114c42885071c320c844e440fb816a00bc0638401006a045432f8e151c0a239443b91a72b864f5408b855b1c120fc48ea861306c6024c41784b110fe1fec43c888b10fa1ebc6028c0b181206ec04281fb182e4a5c07d8313087a38642c596cb0dbe18b422f85f50bf61c4437a85cd0ba6141c3da814f100e07641a9823c822b00d432f80c7016a00bc2008097084602dc0f0827500a2475416288e510ee21d442f86b7022a4f548d3840106c634840e18d1e822b031c01a80b5005e0e349ea91d50846025c0dd80851a562f34a2081151a310b161f88051012e06ec0428425071a317c07a42758cbe02dc16280b704e90b1605a802f08023a4c75f8d2f273651aa15cc25b2805078601780b50376021406381e1016e00d4212838d055e4f545e642af812e0fc402880f483c302dc0f08275816a00bc20095c3044f4f5469141e18cbe031c05a802f1d264f440f041c384b64d6425881bb010a4fd430786210c5e162c5728b4d178a313c613812b822e09d208ac4cd02de4fd43109203169a0374228848d028d03ee20f84c70556158c39f86d72421031e1c680b50376031c08a8063005e03ec09593e91d9605cc2e985cd08023ae49d9887911160ae40c6818b10ee15546308c65011e0d8c0e18e7281f704ac08a8063071a02d40dd80c7005e03ec1c680b503760b14063412b822a018c05a81bb005e10949358227071a02d40dd80c7022a10049d9887510be14242e985cd0d6e21e4445887700c60ae40c6818b0aaa00bc32f926b011e0d8c0958ebf189239b40e1c4df26b212d410c8236825702d40dd811508024ecc43a885f28c611cc03183cd005e197c2128363083e199c095857509a6505471786131c3d04561c680b50376031c01784010386383c9d988770fa204542658e16822b00bc0e18e0f05c6385405a8401276621fc3fd8879111621dc8f6855b005e057c08b845b2a5e3a0c9a484a7055e06042588e1908e60452171c0b5071a06ec063802f0386383c162c62708024ecc43f87fb10f2222c43b91ed0ab600d40fd815f022e116c3778e8303b24ebcb6586c6838702d40dd802f084a070c2c280b5005e070c2ad838d0376031c2f58425016e34a41dd8b270cce15d416241c3838649a405a42c5962617bc2f88b9d15b22e820e1c0b5037600bc21281c30553003c17b41c3816a0e340dd80c708024ecc43c888b005e02dc08b845b2d96065e3338d3281f74fa475c40b591ca507c05a40b98176381205ac38d043a032c017838d043a02d407d8d2b0aca00bc1c6821d017202d407d8d2b05c6107c263810081f7331c1c6821d005e02ec0658d16816b0e3410e80cb016a023c0e1859901720e3410e802f08020d8c5e58bc71a3e34a40f98613083e1534a98887710fa21d441783e3114a450442f8667096234648a1938328c634cc0cf825f04c611cc07d87210a6a065c3a987ed0f121e2c16287da816b070c2cc803501720e3410e802f08020d8c15482e3016e11f405a86130a9a10a443b91ed234e4d641f184b11bfe067c2b484eb08b61c84274862d029e162c9eb41c38b320e3410e802f08020d8c66382a9096650ac43b9359038516662d2806301720e3410e802f0bd217142eb8599198e16922f4c5a5005e17142eb8db51d6d175e32f80b88b8b02e41c6821d005e197c0658d2e8b4b02e432f838d043a00bc05d8e148b3f573469545999d7e492c20f84c70aca514a2a9c09707e201445e680f4816b02d4708450188ae4c820f9c02f03e513ae05a8e1889a314ecb36447d816a3812154ce0f016a34a214dc4b92c7502e601780b9071a087447288790f760a6c03180cb249634c214dc02f10f21eec9e482f681730aa414d80b9006a4fb443b885505c2147423e83e126ca00d428e802f1cc911f601793651c110b869f688790f764f2423e422f80860b8205cc38d043a0a6c05c80cb08f902e614d80b91b6a08ba23ec02f1a2e0f8468f4459a6ca348a1dbc16706d30b940a442a9871a0874017829b0b4a0a6c9f582a88683118c96c432b8696496a05cc03b01710aa601782a9005e032c9508d1685fb131c640426d803a51b2126c61f09a101fe30b8d1e806b00d4017807f1a3a017447288790f7648ec126407f849a01fc017803506563974472887510be450443e88a510ee469c8f68c21183a100417e826d1cb2107c05b8e03163e) (q (ReplayFast.packedGroup 6 0x3a7a360c02f21951ade20c94948d6b1cdca6081e70daa59d2137c26f23d20f2ca5584268d6700bc72946af880e100c70846ab880e382a217d5c1085d1a9e2ca91f28d4b00bc7a646a3805e5984705444b87e6012c98483a52a2654f403485b508d6111c22583df07311a5620396b88d1b504c214468b807e4cc233fc6d5073919be1ef857d239119ae0178e0a8ccb000496e46618836581232ec02f1d11196e01790f688df481431083f50836133404a94c523aa4d4c5a6846e8cb3045c6be46558cfe1a32329ce7f224d18f69ac8e66889701a4225844705be00da31dc3cf2a2518e60ae91cc8c6f2d2c8d1408da86a0232319c4532161187e40282088c370e8c2ee841b1e721a0a0edc1db2de918663a78abb0b760e2a306c58d0fba1074640438187023a12305d1ef10f6478a301ce071c9e4a2473145ef816239222f6c41d00de1d54201854710ea431444a85c9155650841cf40798512095c25f876d05b2055c93a87e500f21f8224ac61704ce125424b45e980ae0cfa2ecd457115e50322ebc2671cc90ea61d4917701320faa2ead52125b1137eaca96508993024c26f42378aa208da1a5d6df069511be264846e88ff102c67c427b84b211fa0d0c1a104f500ce3c180328b2702442c944d5a2da13520f3c6d703cd144612c8510899f133c9a641f187f207c22e9c051276d171626c8a1c8b4b01d431c4599857a23da1f2c3e50c75164e1b092a48b1b0e8c66b45858a9a1f8a2a9c259231909c61d282708a7b4ebc10e44379b6210dc070426d8ca658320e5cba1170e1df40e54111822209b2284c21d202d13ae0e584eb1a0e2e22275cba517461dd45d044cba9ae13fa262c6331c86150c72543c7878e131426596d12039135646e801e878f0f1c35190248997152c29e901a898b157c7878547204d128600e95c488a3114423ecbc31a0e2efc3bc8b8c88db1b5cac7445188a236e217cc2f9245e2e1217cc2f906160bfc5bc42f996ba0be45b043c987922ca41678b6505f62dea228c45108da2ddc1838b8e88db0c541878b6088a32c945a1830b16610f865b48b39062a2e8a1e4cb5f16510f1e97084a0851b166c14643b38f86028a1d4c70d05d107860f0942a80f3200c3e9807886ff1554b03436fa4164eac8ee4355880627642144353808a40021a7c8790f76294a195ceab0dbe3ac2190c6dd19ce220a180c59b2abd0b8e0658e0085c3045c25342c5921a32aa15bccaf2889031e1f980c72a790aa64858b2a851b49f444f83a884eb0a0c198423d8cce3862117c8670f9a029a0f0c87723da134206fc69301bd05ce2a081630966116c5844165812601040f782d904ae1db406b836e825b1b04b67846c823f063c0964101878e27da07ad215010503ce66d9126818f026426a83ea816b022c55f4035a6ea38ba017c02f084a02d40dd8101013e034408f810100c6031c01a802f0a3a03cc1f093e91cdd03ce05a8101005e031c08f80350a3a018c079926b01ea13640dd808508020d8c6328c6118ce3b1c2ad9557163e05cc2e9943310ee21d443f8181031606340c28477234e45043fd8e3102923a14ad6834f02ca20c4309935904b65a3426240f3805e031c08f80350a3a040403180f5016a06ec04281e1045e3b142ad80f2845f14741a58c5709de309a0f0cc6706963b2a08fc02f023e04041f0822f1cc906fe316830f2b59047e07a80b5005e579474a410181ea031c01a802f0202078470b811f1c261474170411f805e03d40f08e17037e4fb443c888b10ea217c43e87af11ae21dc05a855b0c22301460480350202014406384010b9e396c9f493030c920d0c005806700ca0df423b86f9044e162c2c6859315ca086408f42278bea07ce2bd821883c303d405a81bb005e100421282b7055106fe0638101006a02d40dd8085005e10941c681bf18163854336832a837f00d402880f5018e02d40dd8085005e10940078c670c0e3b2a08ac3f72aa903ee12d8e0481eb031c05a8035005e100407d811501ea018c0df81c30a3a4f640f941c3a52a3af20dfc0f5018e00d408a91d500a202d40dd8085098e06fc2ec85b315ca118c20f8401085621d48a0885f2706518c284818108e617248ec921f079106fe07d802f18ae03d40638035022a475405a81bb010a10041bf8ec92db621d48a0885f17ca518c7168473025503d60638035022a03d428e802f016a100421588790f761a540638035022a03d4200802f016a06ec042842b10f21eec1c684250a3a48f42a940f5805e00d405a81bb010a031c07d811507e20144212838d1c26315c04b80b701e9040605a802f020202dc05a802f045e089a08ac0fb016a00bc33195e51d210406af28e0881f7197c06384d9016a06ec0428035005e10041b180fb00c6045408081bf11ca2c7c935943302e621dc43f8181031606340c28c4d1892313c2e991a70ff638ac2ad84771cda184c9ac81491b62096cad68631069e0d520a4c4cd07e201440b796910ea205242d6803101ba0b949db41bf816a00bc2ea4101818e045401a91d501f6018c26c80b503760214017840106c6142c263837f083e06fc4728b1f286604040b9887710fa06040c284730d9e14dc2e485cd114a47641e48753025630347198e1f0dbe11dc9ac87890dea0a34435412b898e0fc409541bf818e03ec1bf84c7022a0fc401a91d50cbe) (ReplayFast.packedGroup 6 0xc1614d8a3e82e703141bf8405085a21dc8f691a709b205cc6b786010db105ce1bf83050d1e05cc6f6430582e635e213dc04f09b20314a81817d018a09ec2a683f5009e540c0a78405194610a41828d3d0dd234da182c0c50a9a10641fa8095049a013ca81814f0c86136421283b50b724b6432a867103a60c1424181f6876b101421683b517fe1ba46b543b590ea450443b87d100820ed46b78d97047e10de133800901450ed643b8811092e1ba46b6433d9b662fdc24b8da284f7101413d8d3d02e6351a13dc0c506fe013ca81814f080a1094216827b0b724b643718453086e1dfc6bc427b818a0dfc0279503029e1014216887710ea47b4408827b1b1e1bf46c1427ba80e36c424b8da08343063c0d0871880bf345c04786ef00be34bc13d8d1909721534a3c92b910ea00348a0944504ce347a13dc42500ea1bbc68b833d01a2017c69787291a5610641db86751a3e3474699872104f50cf603a86ef1a2e017c69787291a561014696833d1a364ecc43b88750fa245046598d1e867b106420283b71a3e298468e405f85e210141f987291a5654c443b8875076a1f4440891411a32328c3078d1f04ce080c051800b00020024006805f04aa08fc264833c8e531014a1588751a3e1bf68a08267299e4d6a377cd2102c61bbc697872b0a9a116c9d194788ddf34840b184050a9a116c216887723da2214322c6711a65078633894111ad2360447f8d4e802b005468f41a18c8a50c2009c6f103c2004c05886f10342078229dc70b0ddd0b060d48aaa83430b04009853b25362aac5f688770fbe0682372c11d1c8d14ee21282c1002602ec26c856f238210140918119124e2494555818114ea506429d8645282d14ee94d8e4289a338bc72391471d7d0ea6174870b0751004e37e8012867f3db40448f0c84eb231c31641ada8f2485c0d641679fee0cfc7f440d397ee3fd419f90028027004c06984051b6a1dd470340d38026059c6da8e151c26381c5f6887723da1ff470280d31c06058c96c8453110a19c470c40d3807a08e406941679b6a19b470a4013884a004c0684089823a1cc2009c2c1080a01d429d8611011236d47098bed10ee47b43e88e050a9a024ca308e030076116c08c86e502ce004c7088419076d004e6d684d100261c4413a80f0811314ec16080750e52381403a84d905820a7c04486751ce902269f18877234e393401e808929191ca626c829f04fe380c12c87290ed914ee29d8db51c0914ee29d877b0e5a09fc5f688790f76222c3c3878b94a6380a3c3d2d908a619c43bece1902325b2a396c72d1c251dee13f8e148a7719b4738872d1c290b063be853b080a1dec10e93b310ee469c8f6802f0f0a1e1c705868f1e5630a41608eda8f0f10143bd821d276621d48a08877234e47b4017878527721c74733868f210600bc6148f968f070db4733477b805e29540628e0a8a7710943bd821d005e1e0c1dd853b17da4b9c43c87bb0f0e3d3c51c8f068f0f0d5410e47838cda00bc6da8f508ef700bc0628e0b1cce1cb6a9893bd0e3914ee0178f5106ab3fe49f641e183c202ec1aa853a8bff4e14739453ba53617ba1aac6f103c202ec3bd8783253602c455583551c8606a4396435591f201bc0588e45182a306455581810846027c26c84250a16100c29d84b328560d5443b887d10ea21e43d788950f7617fc239839f0ade172423d895b047608cc71b9359134e0d0c55b478383c21df605d877c8f03199c7524135823a07443f987f50fbe1eec9ca81348efb4a6c10e477b8cbe02ec058929b1c8d1de64b690368eef04749198a4703a10d6e1ad88128bff100c29d954c87ab38749d88e1e83c336d40f0429f853a0f5414f85b3074617fc29983cf003e48ac2e083990d8a48b237fc53b285627bc37f43b7833e134ca9b91d9076e037493f870da5d254da0f0c6f10e1a1bf470b81e10cc6384a3bac36d1c090786b04887723da1f4443c87bb111607823b3c7210479078601d89ab1916492c08c845b1bfe053c0b1800901e25b2c70382831c320cc42b4871103c23842386cdb50ecd1b3638686cc8ecf1bf43b3476d8cea38623b3cc8b02be38023b0cf1927623c1a3afd5bb26ae548a3aecee70cbe3b923a7cf530cbe3d423a5cefb0cbe3bf23a1c3a3225e169c55e83f5012a1a0c30d822b03cd0d760af835d03591cfe43b8715a3da469c34746fda3d64ab2378c6f10e2a1bf406280b11b3235c469f8267080a4ecc43b88750fa24504658472d858228fa393c61109721014a3c92b910ee21d41b3836523da49ec27291810e4e1cb2398d3ed2756236a396c71710791c7e0158bc921191c7602b8267288909f612c827c8e2b1bc437e8dc5018a198c38a47198966462a38acd7109b210941de84690246045c389c45b15351c3616c88a28dfb1bf4378470597924fe406e84a125d20b949be46fd8162031437e46ffa82e21da37ecdb525363bba00ac25b00291bc626c86f1037654946458d228de3348c71d80bb1b6a3822377c70d07d5139e39585a1270e139c42d83cb2b55139e27393868ddb05d426391ab0aca107c8eb94c08dcb0ed46ff42eb87e20baa106c3f104191b8e29d84b30ca51b860178e9a8c770e9403491c92cea22ac31d46dd8e56153413746db880e4f8405346d58c8e576234ac4030d291b3e03494952cea22ac92f46c7805e)))) (q (q (ReplayFast.packedGroup 6 0x1396263856523ae0e021b6d47720510bae11a8292840f109403a820706da383c0688e1709ca14fc70981190aca184426383f118164fb443b8879234e1f443dd888b1172114c85896cb1c0a053c70c850505d61c444878e0689cb10940688e031c0a0fc45528259234e204496f84e50e224e64703436d80ae191ca0e4207840e383c6058e171c2a0e0420c8c0b098e006c7098e051c0600f411c85e906da38022f4c1ef2ace381c14482572ad2139200dc3f112c61f7400d93c307d5139634c971305aa37fc1bfc19f2b49081e272820706fe3b2c633838086ff109406884c7083215948eb83810bd20dfa1c0c0510c0d081e32386411d96397c01e820728ee3922103ce5f083239cc0f7803d098e015c2b295671d0a0e0408c924b05124acc3dc81810ffa14c4103890d047256947638e310746059416c89c286db156c1b646418c822ad4133866d1ce119061b685e98ab22ad41338e710ce239d21cec39d090f19ac0178a551d450e760098075090e109403a85e90d1e19040688e111c2e50b443a889510fa235c2a086110c4e1a540ba867f1c321d5432485c90d9a0e8c2608055001a0e74ac38473236237fc97e851e8d9b109433d468f8d2a109403a86411c2e3844703868f1c3219fc0684275a85a21fc3fd85410c224a7c13a8319061e47d2347c0fb2b2519fe2b68675285a21d4260837d023221e444587bb10fa235c43b91a70a8218446058e1306da482c45c8453095e129c2f896fe8c83190402b924f2859190652a8ec08bab0fc41a091d525b216e42ea93010c821da42788bc08a7b1b5c33f4487890e14f432ac3d906fd17667228e2d228e3af229ec5e9084a0344336867102ea1d1c32a853d06da0d048ea85b92d5e1764609465587e614dc32a86350a0918067f9827f205917a670784e59d7209fc7354487890e38547658e710c021c72264c6412ad611b49804487890e132427280510ce2195430344e58a8236c47608e111cda17a472c44c98cda10c443a914109921a3c229867109c917666058c67189e1764635468fa5b20db232acc4f0a8e31aa272c8790f76222c2724487890e450443a83890861194e2a0855b206118068a0887507b210c22dac0d702ae0a2485e453d886221d443c91410f76222c2438169099a0db465f92d908a61324272cffd0ef913267378ec70e3a384a243ce0f1d721c7473543d98a823afa1c4c541237d0dfe6078e1486db10c443c87bb06423ff47094321a496015c3c543059ffa385215ec03d10f221fc3dd87fb0eed0a5e1e1827b82aa12e412d86cc8007000c00493da84eb09d4218405f82c2056c51f40138de2004c02f827b016205ca00acd211a320054697427b82e609ec0178d41052e3504203865f1b9e0314614821d1b560584395845b0a7909ee017827b02e6350414bcd5b018a0f3410e427b82e600bc0628785043a30a46e88dab04f6373c39f947884f7031410e8d41084a30a46d5866d278a21dc4088d9b092e210c6c441a1a28206820f0c02f1ba105ce0178d2480bf004c378805f01621bc4009817303c2153414b8d1883c3017c0379131017606a469594751a3505ce00981731a6210141ec41738de2004c02f82c100be05cc698406180c234ba0b9c0bb080a0dfc6958d1b0966116c0af8b0880c3036468d405f80be01840f080c50a9a05cc69b827b098630a469a8297a3b626aa13dc29702c21b7412d8d3a82e703140f082bd185215343318173080e10b443c888b10ee47b413d83cd022e116cb6586671ad10af620380c503c20a5c1ab854d085a21dc8f691a7057a35bc22d93490cce36e215ec68f14ae35b214bc65f09b2031414b8c2901ed0a5e32f8d4b0cbe03145758d7d02c215541c4955683c3353420381e1052e36dc0628c291afe0f346b34297818a35fc2aa873f276507866a68407009e37e479880c52a0637d46bf814f0aaa0f349d98d6710ee21e461487fd111636dc6d381e11b2a4b64229877e83c30a2412b81ef00820ccc10385f3046d0186212806101a105ce6bd83cd1ac5018603a805f00c2121c6988d171a5e106c33184071a5a05cc695854d1a3e518468e83b707b105cea15887723da116c629819680c3121c68b8d21080e34bc1b68d1e80bf017c0b982f1018a30a4956814f03c2153420282bd085a21dc8f683050a9a1014308842d10fa235c365887f0ff621d48a088770fa247b413d83cd17aa01820f0d2ad029e031461482f1080a0e343138f3103c2142c2a6842d10ee47b413d8297060b26ac69a4297885a21e44458875228221dc8f683cd294e358c08b845b1d06129c11b96cb09d212d425b8321090109ee4d58a3e83c30314614959106fe4ab40a78405085a194c43b85b50b7247b42728711084a13642b7837f080a190c0f0867115b211f496b876f06520a8414b417380be101403a827b02e603142a682bd076a10b443b91ed234e0c121dac4c31ade0f346ab42bd857a352a182c68f06090af66be83cd1ac905ce02f807504f605cc20280c50a9a0d5c21682bd10ee34f46a587151a6d0d5e0b1815f1add0af61fa8ca30c1e1014216887710fa21d443f91ed0fa2235c8a087fb0d960ed45f38d6f15d6018620294a7022e116ca9780ef03b24d240c682bd06ae213403087db04d251121dac405085a21dc8d391ed076a1a3c1c4c65907110ed66be872b24ed) (q (ReplayFast.packedGroup 6 0x2aac0c0819d087e099605d855b086221e43dd924b00b2016c43f87fb1556060404f8643084a0474529808303ae307c60d823b0215067604f8643084a3154628834f1d7a391408e840328d600ec001887910fe21ec9ed80fd0f761fec02d808303ae0b0c085d483017229d2010caab030202ec32f81a90042391c0ce8e2e8043025c5e883f100422aac0d49595182e23e405d806f0846042c56d848303d7193c1cf410b830207ac310843f02160f541cf8657254e14dc21d843083d73914716819d8ab600ec0a8824b026a47bc1e0887b1505041e0178e9b11f2109475a80bb1c8200bc74d8aab0302310c623809f0c86156c08e843110f221fc43d87bb0ff6020c0e881d7046608ec0838eb30ade100c00180fd290629d4333916f1d761b7c5ac40fd80b211ec07e4107955606a48c740318062041a0bcd13f22d65baa083ca5d0cd500c6018869a8173199c2b9403180ea041c32f80b90caa067405c86af0cc6106c1f88179085621dc43a887922821eec445832123aa07ac04c84cd041a4fd43118621006250240c091b9181638649a98b4d0ab21b7c08c9529218100c6012803101ba11b42e9419d8172197c32a80b90d5e198c20d83f102f210ac43b88790f760c848ea81eb013213340b48265033a161c01280dd08da4d4a132c4cd0132106cad2940907520374159935283d71abc7fe8e051bfe384492580930c2612fc006882e82f3384c1a78c0e8173106c1f884c70aca475c05c81752356550c3a28463182e1bb49018023005a178437d858903d60e6a05cc17907e2106c0d183a906fe02e20bcc65f1c2a101c182811900761eec959887903024774af140b9817200ec0bc40b9877e0f041e184070172381c6ff80fb02ae0b645bf866710ee09868ee8e1882f3106c1f881a3075215943318179085621e43dd832100a2199c67f82612496099402b8dfe84cb492c36f855900ae2e0c05c82d91c0d09867fe8e1882f3558c709410794ba383a03cc01300f209940bc405387ee10740378097098e120c12683eb0c3a4c0455587410a4609842658577020e079ca52801f00a509962128e8d1d2a02ec71d800f01b23a24749826506de3a3c2a484310bda19c474b436f87ee107404b8425098e2c341f5910b155638ec21291cf077a049c08e87f884cb109474a80bb1c7603643368e9284834f6c808417980f205e2103d1cf086105e67048e95023200eca3e8e6480f3004c10380790dc205e405d84250e6a08740178e530ab6047433685051d3d05e621280bb043a00bc75080d91d45037e0178ea080f3081c009838901be01d412081792b2a099405d838102f209041f980791cbe3b1c11c836f0ce23b3a1f9c671098901e61f89595083a025c2128079099a4fd49e186710ae61694a61407987e2565420e8097084a176403c87470c6a4fd49e184ff0ce215ca03cc3f30ce201e42f691dc87e7390c2f48e5880f33b0c7308e751c6636e411c8119007a16d40068078869f150475e42659d963b1475f80bb1c8e152421885ed10fe1fec43c888b0f7621f446b8c5d18b22d1420e806f0dca020c11d84551ce2431430b875b0c962aac0c0921b03ae05742878a87247509060bc841d012e131c9fa80bb07e25654120824d0c3a4f0c96c8b7304ca2aac0c081af03521dac13092a70a6e04741a7843110f221fc3dd87fb11b607440a88e1c869f38b4764860b04950986263826084cb38d47228e4b04720dba130c4830a4616f43a084fe8483391c372855b086221fc3fd8aab030206a40e881511c5d089ea5c88da82f3565420e8097074616343068aff175a4fd42ed8641012e56541d1860d017604640918bad089a391a06fc38900ea0fcc06f410b898e0fc42418523048213fca60817881bf189c20e806f012e037c5a2834f00a202ec11385ef085621fc3fd867f073e171c01b8aab0b8e3b0402881810216567c90d94df029e05749fa8e850b060cb439b8624844f189c05d83f1083a01bc21280d90c22390c60a8c191c6e3914a16854110ee21f443a887911ae1ebc3dd888b0cfe0e7c2e4961d218a0994130875924960464905800b00b20df425d85130c0e089a33fc05123aa565420e806f012e46c4b27924527ea190631286930d6110fe71a8e372762391206fc6272b2a107403780970176131c9fa860f069e014421f85ef1d8e156c08e843110ee21e48d3888b0c8211cc06f4641895a129c36f84531d9e158c45c443f869e014420e8097098e4fd4313806f087e037e1cf85c72216160c01b8aab056a18940d480de887f02ec21280d91c8a0d3c71b841d012e565403784731832305426393f50c1e0fc49f6887710ea21e48d387d10f76222c92581192416002c1be8607264a59cc12d8711087e14dc45c857ba00a114c0a790b0887f1bd425384ad08aa117c21f86df0af61cba303c58b0be60c4c22984aa869f02ec1a78e5f0bde3b1c2ad85e9823a1416a5a88da869f02ec21280d927da38d41a78e4487e702ec1d1853f02460fcc72f8e730bde047412c8a6687e7189c21280d9163a0464533438980ea141475c8eb707e63acc1c484310bda19c475d43f387e6565420e806f012e02ec1268e410ab604743368eb5086221fc3e088db1cae014496c85b90fce07dc2e38b0e8a0b109475c80d9090f02ec7204207840e121a1cec27f2129081e1ce8013040d) (ReplayFast.packedGroup 6 0x2a2205cc057009e4c5406283f5017205b451f812301fa034c6679039207a401c08c82491fd6042e11c85b481a7013c062816d029e101c98a83f501a64754085811f06824b642dc84fb2456132208fc119206200ec08f92b28217031420c84c70362092408c803b28fa3fda069ca3f00ae041c069810b12c23f92085ca3f00ae101c01e81192496035c95987b91efa1f44b7940d380ae0fd404a8419098e0fac0d883e501a614dc218887510f245043dd871d22be3f6a083caeb02321de42da8fe881fb013c98a80c50cda0e8c8ef846715d604647f48299051229f205cd503262240f40b38aea8113013c04480b901fa156c7b28f67023a10c4a81887710f2053c3e887bb11b63c2c31992d881fb465c05cc0fd0172031477a40fd818a40b205cc0c501f902261d18f3123be44847b3906f007a0314815811d28fa428a03cc04f01721a5403c8089020e042c9b491971dce451c7b8410b809e4c541fa810b26224da40a783550c224fb443e88d70d9621fc3fd887911161eec43b87d1234e21d40fd855b023a000c04181d103b205f490e8ee31dae48ec13a837d0a2a181a0becf6d1dc236c4119818303fe0c1c2cc86308217295419f93ed10ee1f4498a811d000651040eb873126d23b4a083c0c50216041c77e410b809e03143089369147e4fb443a88790f763ff477b9649001a1302044c04f262a03141d191df08ce0a640918089018a10942ad811d072902260279315018a022452a8107807608c481940899dd2296c776407981721a5403c80c52382109c43a887922821eec085808902fa3da4a9391168113022408340798746477c55e845300f240d4083947910ee21e43e887bb255a053c08e90b0826b097494f40b9809e025403a850b083202e409a9315098e4fd40e581f326d208ec654855b232e3cdc6568ee708620014792423b8832131c1fa9311029e07ec0e5809527ea183c20293ed10fa235c365887f0ff621e43dd88770fa2469c2ad811d0006074404181d9066e0b0c26094dd03fe016c02c8aed0b32207c96f912d0c5907ce027931503e600eca3b8f131e6e3dd414482390b2e0974905914d041107ce307804f262a4fb443c87bb293e07ca11ac25d227107ce20293ed10fa235c365887f0ff621e444587bb10ee1f4443a855b023a000c041923b00aa016c02c837d03ae08e411d845517fe31e4324864b2b5a0d0c1a88c2a83af2fdcb7a8f328397025420c84c727ea183c0279315018a072c0eb8a5d1df9075e1fa9311029e4fb443b8879234e1f443dd8a55023242c422991270b160ab20e5c1cb14aa0cec7f541cb9dd23bb477c828904ba44e42cb82390c3d04d6062810b026a05f48cb8f6882fb0fd4988814f03f6101430893ed10ee21f443f91a70fa2235c3fd86cb02fa30a41aa855b1e5e000cad681ff033b0c2c18392de82fb4fb443f87fb10f21eec43b87d1080a053c0be82f1293e325c76f8f65023a000c01d84c1241654bca9181ff00b6016411d8187229504d608393ed10f21eec044d49f1e1602247b2410b8c023bd207ec27f1fe502e605c81bb0216048c1d1912f083233b455e846324ba025426393f50e021c2c02793150b62477c14c80fd023a04d453e8a89154e0bfc5ff4135807a0474a3b8a7d05123cda07ec3a3037644bc20c8ced157a118c92e8095098e4fd4380870b01fa1c1c307804f262a16c48ef82990b164fb443b91a7264a18b495684f323ce467433a82cf1b721bac2af81ca82170e8c89785b108322af423584830bfa0e5a083cf6920f241c205cc0790746031404a8419098e4fd48978ced157a118c92e87010e1602e407ecabd07ea05b4ad3900526e64f3c2278025086502e604a8419098e4fd41d1912f19da2af4231925d0e0e1c2c380804f262a16c48ef8299018a02e429b91e7233a19d437584eb2082295477f40b981724fb4a2c8efc817321d48a08abd255a13cc8f38b7d07c20604a77900704063fb203cc3a323be031477a902d1fc6015c13e8ff280634754263841b0aca475c1f881752a8646ac2318c170e6e5304901927f005a4a0a010c0790026008401880bb1c7600bc7448425239e04743318e91077a2eb4218847310f2222c25686df0cce3a5a018c01300f2008452e8e08804300c40838425004201d405d821d005e30e41578e53007a047432f802f1d4230dc619809f0c8602e474e840328d64f6c43b887900b6016440887bb010608d41498e66817300f42ad802f017206040d48e2502a204d415e83c1150502e6017913110a20154752835f2465008655581810176565447c806f07e2108c04b865f00ea008405c8c5918ba1b941ec8ebf1c8e3b1409184d1099a4fd4307862101fa01448ea9353169a10f406e90c1062600dc239858b03da10c4201887710ea21e443f88950f76222c3fd851f0a36020c9258455095a075c37c8339046601640f940fd8cbe02ec03a802111f23b141328e468173109403a802111f22aac0c080bb2b2a0fc421180970246067415991d5060a156c2188877234e03f426693f526a6183c05c40fd8176156c218887f0ff621e43dd887b1556060404f8643084a047404181d7046608ec1908403000603f48a38c11181a042a190c24b1c550c168ea83f1084a390c71b8403285a184c43b8879234e1eec925800d26b212c49a980b988c602e445c42b38176))) (q (ReplayFast.packedGroup 6 0x1401780f101623cea002c65f0c86013c002865b018a4c5410e8aeb005e044c0ae80871f764dc4058874e810f013c98a8aeb018a0fd4266816d010e4c4414c905f0512048c51d4005809e0fd4321842501e202e40629315043a00bc07e93910b16041c05893111922323c7958f1926d2053c309825b1db618bc00282d9119e10ac1e08138820f03f401780b10ec23d3a07ec0c5043a00bc0279315024602c4795811d1e32156c12d80fd0b66124489340fd8112048c10e802f1e563c1c08e8f190512096453140b981621a9203cc0030042004c05c80790cbe02c47a28057080e00ec062824080f3004c0108003017202c432180fd020e031403c8eef1e8632346448f1727623c1402694c526d23ca476c800523c6199c7a44079818a0fe404a8079009a53149b4817d007651dc2128ffb1fde3dfc12d83bd165901e6062803b28ee01e2083c663000503f6062900d0162465c79f40b98836197c04a807507ea198c05c810b018a048c07e811f099a48140b686212622021c66c8106823f013c062865f02324c5457583f50162190c04a811f262205f40a781711ee61d743a58f2305b2156ca208a8f1ede158c67f8f7b0dbe2a420b8c65f0232101c02b8171033a4ce401d949f1fa24acc3dd818110f221448f18fd8833b101c2ad80d282e3015c04781191fee2ae451f803b01ae492c532891b048a2ad208fcf111fd24dc47c740fd809e4c5406286630162197c321936901f9041e2df8b4d224d021e23280870a0d03f601e811915d603f47b9875d0e963c8c46d82d904ae0a2418d87b881fb00f40fd811915d6101c02b92b3020e06147e98f9d03de03f2083c107147d042e058865f1ece0314815949f0f7621e40b840fd84ae0a2414340b980ea013c05880b9018a03f4091936900ea106c0279315018a0fd40588643012a297408591d52622047c08e817d02ce3b5476b8c730c26096c2ad84ed0862061e1e8912682cf013c98a80b108360254a2081671b62321c5e89297182e120c267802503d5059e0b3818384b60b64532417d86d658445904167883602546418f1f0ab613b45e892970862449c307848310ee162c15591a71e4e18b208fc04f262a0314058841b012a31dc77694ef1dd60464276825b224e29943338ad922f624345998efe82172ffc7748c7d18f23b4c780855b000a10c207ec04f262a031433180b1012a07ec0448123023e03f408e936902164ec446d8f150d723b52085cee31e663c8408582d905122f44b088a78823f4c549b4803d28ee544402b8407147e400c7fa81210512046448b410b9e663c842a98f6c81fb3be49d88eea817303141fa8425017203f4988814f0216047c614812314ba3cbc78e8ef50ab6096c089830314d5047e76f9197147d042e1fa809514ba326c77a803b0226510406b8f630456156c21888770fa207fca91828308a612842678ada81fb3c2c8cb8fe281db054c0c293b5196e1f1205cc0c50cc600f405c93b106da3d9205ccf1d2a224282001c0210162000a044c29908ca1b0a03ccfdf1fde4ec480740038042004c03c8003011200bc79d40898d8200bc86880b9219e031410e8113007600bc203937128fa502c9598fab030205b438f4003809e109404480c5262a0874017800301da43fc85c8f530e6a19b4664811d00ae418487e810b1f7903b6062821d005e10940768f510e6a19b42ad811d1e0e14147a740ed805e03b4664839c81db031410e802f084a4dc40898fbb0e6a19b42ad8f890a0a3ee2001c0c5043a00bc027931501e23d4c79584050ab604740018a8310ee21fc01d815d234e1f443fd80ec81e303148cb821c81131a9401790f9018a087408e803b28fa424a03cc021012a004c2128079017207c404480f11e8a031408c81231dde156c07e804d298a4da47948ed9228e3d0420c824d1e2e0bb416c8a890cda0ef207ecf050a0a19b47a140f1818a00ec20380f1023a502c95991ad0302061407e82671f6643c40b6802b0ea103f60c08f9502da1c7c84840f1a0260464a3e8fee81a7061499a936e817302241fc80b91e8e101401d8119018a3bbc9f680030ab621dc43c887f234e1f443dd87fb0106034c7829311298a053c79480ed81d606740ec40d380760fe4b7a87571e5207fc078815108a63b64a9c87111e2e096496f40b980ae03148cb84c12025022679f90e500ae4fc4133908a80f3025403a83f5009e01e404480c5262a02e409180d301da47549889369029e03f408f824925b20a9c3448c8705da13ec27982950ab60be208fc11d15d63de46508ca51ee63b94202855b228e035c2188f6f10ee21f443c887f0832131c3e8881111ae1eec44587fb07d607fc91d920b03a20764307828505e60c1c005805500b6016422a818704a628c432540fd98ee092477d40ed809e031498a80fd2a0633240a7811f023a059c2ad80ec82cf3dd479b8f131dce1ae446d40ed82ce2ffc76980d7086221dc43c887f0fa220443dd87fb1e0207fc91d81d905b20c1c07641678a0a3ccc77181e50fae2054b898f20823f3be47768ee9147e00ec08c828901ae523c46d40fd9df6046478882271ee502e68cb80b881a7013c98a80c507ea025433683a323be119c5758119225e2af414c8463074629f40698653153e13c42798aa7062e2902069c3a30832131c67683eb24ba16a43858aa705fe) (q (ReplayFast.packedGroup 6 0x4e0ba95428007014c05880030026005c6de80531a7e02e4078865f1b8603146b88dc1080e0fe46cc80871ab205b498887091b0d021e06280871ae103c600b80031a7e014c6e280c51ae202e421283bd0246366408b937e8173198c05c40e784b6299205cc017000634fc0098dbd00a6371405c866d1b8502e60628d710ab60fe4a3c887f0ff602e46c3804d26224da40a790bf1ab102e60628d710ab651e443b881125023662029c0170006348a010cb0d077a171c0298bac802f000c0098017004202e40738663005e10949c8858b01e202c46a040f18cbe373c02793151b56031410e840726d2366c6ad861304b603b416c862f00163e0a073c0b1018a013c98a802f043a37446a08dab0ab651e4091887f02ba045c3fd952f03b2063c0c283511b9a356c6e9816d0ac6070205cc003002e05ca010c02f1b95005e001801300ea005c0278021018a4c5405c865f0162048c0738d7d18022bac6a5815d1b4a03c42378d65030a035c16c952f241204ca078caeb0112047c6c940e7818a013c98a841b01620fd4073931101e202549b4817d23aa048c07e8d35022e059a07ec095010e35545ec8d572aae184c12d84ed030d03c604a8be11ade34dc6b684ed080e184c12d912707a210aa073c663016203c402793150112031409180e70986047c69c40e78ab6013c203808726d2039a078c663009e4c540628d6b1ade35ec2cb80f11ad9039e6a980e71ac502e600b804f0026000c0109315018a0fd405c91d501624c449b4814f01fa042c12492d9054e1b443698be10ce213ec27982950ab61142085cd7d1a9635942ad81850e0610c207ec3f501724c440a7804f26d202c4062812f02160314091804f262a156c08b947910fe1feca978135030a130c07e8d3a826b045c2ad804f26d235546ab80fd84b603f42488cbc825f35fc69b8a3f020f01e46b640fd8c22156ca3c929f10ee21fc8d387fb037d02e608380fd0172013c98a8089018a048c09a811f1b2602c4664855b1a7204bc6a94135809e4c542618aeb1992156c6ab812f8862061421d411f851205742ad811714762a0427c8a8514c60c3c53d40fd8172013c98a80fd1bea36dc6ca8da70b2e03c207ec6110ab651e443b91a701fa130c0588d49046a34e207ec55b28f221fc3fd88771022469c3088405067a047c6c18bff01fa099c12895ac823f165ca3080e8821735346b38087880e061404341078172013c98a8089018a048c33683a3157a042c6c9865915d60574144855b020d042e1d1912f0b162af405c804f262a0224062812301d203f43ca8db71b2a0574144855b022e041e54084f3147503f612c825b17fd03a66d38d831b2e156c09a40b9809e4c5404480c507ea02546bf8d6b1ade0a2405c8d7d01623324a818d37147e053c1548d79083209346b682ed04ae2a6205cc25d01720e8c0748d7a8173097430880b1225e34dc2c5862f118a45ac24b8d6c80430fd401080b11a8a02e4988814f018a35dc203842b0ab6045c43f87fb03a207640c28d5f185236bc1a886671bd102e601086631bc602c46a28d8d018a35dc203865f01723792078c323100a0cca05cc55b28c2367a010cde700420fd40628d772622053c0588d450ab6045c218887710ea21fc40891410ff607440ec8185031e357c6f08c29194636bc3078d9f04ce5114005825505ea093a010c0b11bce36340628d771a8a00846f2804f2a06053c2ad8117086221dc43f88110ff607440c28d5f185236bc24b8d9e804336346f38d771a8a156c01094791b5e21fc61487fb1abe00c60c2824a8043097494f858b0b2e44bc1d18de2802f000c00980750042005c55581810176198c68d80310bc6156c218887f0ff6048c125952f1a32057426f8d212ada0b4c3338ad8806302ec68e8d1b1a5a197c697855b006210c200bc0170d35018606e9352806321dc8d383231a3d005e68b8d290cbe34bc3318d2d179a0fc403091d51a3e184c0188d2b285a21dc8d380b91a3202640b484cd26a62c842319491002e0c4a05ccd2d0cbe34bca168875112a21dc3ef85411a3e184c0288bc71796101c0c880d7097e561409d851b06ce00341b282db05ba11ec36d825f048e199c10c8cff132d00c668f80510cc634b420d83f10aca068c3338031075234cc67f8d2106fe156436f96e51a31018632f8d2f080e347468f94610ab2065a010c0030042345c0308d2f1a6202ec68d855b086221fc3fd80b91a5617b432240b9955606040d4824b1a31018669884250c4e02ec030402180ea000c0098d29004202e404f869a8173101c5e68d2f1a6219b46968d1f0c2e099c05c8d2b0a8219c469986df0eaa49642ea88d111a63474408889703de125412a87891a420b543888b2e8173099c20c84e52ace3474690804103de095c24b8289292e204c3ff848e8043027c2128003002634a401080d0810f10ec215402187e201d46988611004234ac68f82670a8251e443b887d10ea469c46b92591a6615b40438d192ab20834388961f1a41021e8a08407097e06441be80a6804334c420c85651a3e099c0108d2d0a2234740438d19033e0dfc1db8c4a810f34c403cc2670c22101c9f693f110ee21d4005881122820df412a812f01490086133840707e20e8c29f8d1d04b24a24a4b916b0b9223141cd8b03264900162a08de08007004c010800300f2) (ReplayFast.packedGroup 6 0x348468d865f02c2345c69784070e56037202dc65f005e346c2aa8d2500de126c695840300b5017e05c802100be348400180211a3605842aa8d1f1a62345c13380f880bf027c00a80210006017c68f82f7168a34ac04984b30205017e01781a91556349200ac0b90042005403f8d5f1b5e367c16c8d7700be02c46a28407030a021c6f3865f1bca096c076800b00120e4a043c61704ce080c3e287df10225264099407f802a008405c805f00060d84058807f0cbe03c407b80fd0e56021c69a840701b9021e2aa808701cd03f605c8021076903c669b8d6f147e35b46be84072c5d01fe001802101720054058805f06c201fc0788d351aaa359c133855501f3516443a9141288a00042c240f18006008405c801501620ed41b0807f01e20f346a640f1880a039c420817a81cf0f3469d407f9a6e35fc6b78a3f1ada023c20384b904ce185c94680f0802b00846948003004202e403f8d1b0cbe34642aa8d21002a347c14b8d2e80ff34a468d8d190aaa34c41b08405085221dc03f83e280bf017c6d78d7702a6357a02fc05f093a35ba06ec457275d02e60108003017203142cf40b98172131c2b280f901ce05a40cf837f18ea066c06e890d07a614c429783dd0f4503e606280211a41039e062800301ce008468f825b1a320b6407c86131a5a4654588916681f303e43318d3081f3347c12d959311d1039e0628021000634bc32f8d312d02191205cc0c500b3008400180591a51016e2598d2f06c258dc214405981762f7468b40358b0a379a010c0e70162039c01a800300ea0164010805b0cbe2d14aef406d8f223af202dc0fd0043016c017865f0042552c751405b84220086212865f06e25654336802080b3039c001807501f203f401780b91d4200bc01f842501b23a7461c8c3718663a8c20186a128d6108cb0c858b0b4216742c788771d3e394c408812f00da12ec25f84bd1cce19f471293db0016015402d80590156069c15d956d106239e416b82b88173000c07380f901fa58b40dd803f084a01d406c81090172100c350946b0a92586409a858b1a0221fc2ec85e30ff6044c55584df030255b40e8815d1d0102e621280d903763af476080b90cce1312084c42501b201bcae68ec12bfe1982081c36127da185c9dd40fd8176573472140f981f204ec00140f981ce00d4001807501f202ec10e802f013e2c2c1b88425020603f403784210bc6198cada8aab06222c340d4956d051e461c2be94510d025a9a081ce471c7238dc12d93f30a1a391207ed61b1c9103e607380030176391c10e8371084a03e471a8663161a230c72240f9817638d4aa88e4881cf000c07c80e701fa040c084865f0d2a577a081c003006a03e407380fd02120fe40a581090226573464e8c9f1ede3c7c78695d10205042606283e681cf00d407c8003018a03f40738109027700fc2ad95c88213189c1fc803f0e964d9422e81192d02216477f87d50ac61cf40849373265628fa073c003006a03e407e961b018a0fe409180e70276052e988814f2c1504ee26383f9005e056c08e813b02da4da400e80191792052c0d583a902ce05c478c874f1922323c0818f0682e305c4788855b26ca57ec42e84730f82198446d8f7282e305c42ad95fb017211cc3308bf682e345848b1885910ba22343e0855b1102236c3308f2082cf3de46568ca91e26040c792415b883e10647a9413b823a0ffc3ae8ed318e231b40818ed481cf131c1fc8095043a3bf477d8b21023211743108eeb02760134a6293691dda5844a7780e682773bec1b88ee90b42096453692ab14d104e639194d0826b3b2ca138ec681f303e400180fd1c2a197c3239234823f099c71b41038b42458412c880f0206216c616822500b2205417540f981f2000c07e8e170b22384c8b4885710f2199c13040fdaa12000a07cd61b000503ce22e81190331021e309827a806b00d4058800301fa021a05cc03f0d4d021e04380350006197ca848f67007e031477a80b91eca16548f9855f0cce3daa05cc02f1e9a106c2ee855b1e5a57ec02a94b0810f021c01a8003017203cc062821f1df902e60018c35010f000c91a8407080a3da201ac003017203e432f803f006a021c05d96d9023e04d4abc8ebe826b00fc35383611d7a100c259942b2c7221da08fc1350176047a09ac02f0cbe3a7420184b3285621dc750812f86c218f208fd6d9084600fc03785dd073e11cc08f803f2bed047eabc8e42810f197c01f8eb71d66100ca138272806b00bc32f80bb023e021c7508e47155606040d48034810f047c33180bb005e04bc10e80871d3d04be3318aab06e2109458680970cbe0ff41de8bad0a4e193c590411f8176197c01f8eb71c82198c75a859523e6157c085c6671d7503f601f960e81f303e405c80030cbe00fc07e92251c2903f601f854d08ae48947ff8767180d03e605c865f0c86000c01f8c471886383c75b8407284e39ac3338ebb23ba03e413c40f18c2e12e40ad82d929324e4a05cc0f1000603f408580f30171042e05d80f081fb3ae407e954b1c8103f60dd848681e303c4001803f0c8e0732078c00301e203ce202951a81e3383c2028ae700ae028c9f08057007e46b4051849f28ba1f1205cc21f1c91021e8b491a9236d014e0178ea32aa2394a011c58b0be603ca00bc3f111221a0c1d1801900461b5c1c28c170c35))))) (q (q (q (ReplayFast.packedGroup 6 0x54006805f0896000a02fc003016e3afc70a81a1026100de00180c100be3ae402f8015006d017e02f80938006030400a800d08963ada02fc00301820054006805f0896391a042c2a301fd017e00a80030182008420c80b7001a02142028003239217241d280690a7a10b443b887d23da235c04982712576031c22995bb1c3e017caf640939ce2385430b82670c9500560658002801b000c060800d1d72003400180c1002a00d47598e411c1e063c57d946a801b00d400a80930006030434a80772db23b0417b8e49096610b49358875001a17fa049c003002a0e9401a80c10d2a5b64a3c88750126390c700809b8dfa38da049d6d928f221d430884250ade026c0d08e0501261bfa04dce111cda099c5a9405b81822c7202cc069074a44f200ac003002a016475c8059006f000c00a80350042026c0018e491c2e191c03484192392012c72f81f9085a0f3443b8e310fa20264399803680b301642028611000610648e485c9002a00d40108e0f28f221f446b8ae70c95016600180150c4e016404d8b1d00b6026e00183a500d210641cc84852392021499680790afa16ccaf385e680f30e9403484190732120c29e804b28f617040fb405b80b210143088003083247242e48015004251e443e88d70c921d4c325834310fe1fec43b91a7074a01a41cc8483006a189c025842503f201e404c84d300b600dca7185752dee14c42c58181027a050ca3d81bd20ce0234197926e80f31844202947910fa235c36588770fbe47b443a86270b8a017c04892c7053649ec123872680bf37fc1338e1e80b7000c20c91c903f2016400a83a500d20e6424184850096026401b805b28f615f439d80ff0cea2b7a02dc6270006114c833808d00be016c9374059800610648e48085002a0084a3c8877234e4b7c1d2929f0b1651ec93183d70e561c4440880690732121401a804b00b2180c0fc8037011a016e1948141066101661d2926307ae51ec03484190732120c8e4804b022200dc14f85c6806b02dc00140218a9a156c7204015874a01a420c8399090644bc8f28abc800b106c26392972422120c15589ac8007000c04d8021002a001401a802f00b500d60028059002a026c01a8407004201e498a94c502ee00e4a138da322c62fda002c059002a026c01a8407004200146f9802f1b9e01e498a94c500720c046c9405b9a4a53140bb805a80b3198c02c801501360084b0d8d7f005e374403c9315007200d4b5091f88137008404d803500b246f46bb409b97ba00d600a80350042001404d94c502ee02c469c8d4b22c634ea04dc021006a01640588d37043e351201ac02f004201e469240058cbe008400281e1000a00840178015006a026c6924035804200bc00280351a822f746e54035816200140108172800b001403c83fb0042197c00a803517d2365405c878f0a6e19b41a98df481730014010865f008603746a692251bcd00d600280210cbe359c01a80b9000a197c01080152ace57346f74035800a008432f80431bce056401a40dd816201e205cc3ff1afd001603c8005002a026e08d93ec800b008404d8005080a577204dc0590172156c202842910ee2154021802100b201e405c855b02461064212865f06e20dd41bb858b0ce215d433683bd29362ce454f8b87162607241008af52cce026c10d40b98042197c02180b880f3008400180790b3d02e66bb96431afd01e602c80210006039c68d82c101b9016e6c491631b3500162a6800480b30314010800300b2016c05d8d17080e167c2b4842f1a65016e05d86d480b3000c010801500b201e432f80bb0172010c02d40b98006008400a80590cc601e605d80b91a32345c69880791a5d02e60ba87472ace19c434a8d19017221dc43a88552282515468b86651a5502e69f684291bde151c6fe405b9a5a345cb498d2e802b005407683f900b605b498880b90042000c05880e90cbe03dc6b784c31b0a03f457540f781ee05b41fc931101f2040c8de8d3882070fe40b6931101f2082c69d80fdaba6555a07ccd6d041635aa07bc65f07f205b498880f91af903a600a80ed07f2016c0b6931101720084001837101d2130c6db8d851b2e03f4133880f15d503a605883f902da4c441b880fd01ee03e4074961b1b2903a62d0820b01d103de6bf8d371ada35ac6be84972a5603da07ec3f902da4c44266802b028e22c49e7834705d20ea43408691259e55aa07ccd930cb20a240ae833481ef168419940ed805e008469280030042167c02d80b90042000c16080e79a3646f468b405b81720084001836100b6039c32f80ed01ee35bc6ab84c31b622bac2038d970c264b3207bc0f72b9a358207bc0b107fe197c1b08d371af235f420384bf02ae20b46b640ed81ce000c01080b9002a016c0768a3d1add03b604a83f90b46183c32f80b101da28fc69a8d651aaa199c203825b1ad204e4b6d40ed87fe03b2078c2d9030a04dc3e293b500160024b74825281db02c4b308d3681cf000c01080b900b602c40738a3f237a34d2073c0b101ce0ffc69b8d7f020e35f2073c3ff0ce235fcb408d8080f301e468f405b8042000c02d80dd87fe346202dc0210172346a00ac0b90042000c00a805b1aee02c48de8d44810f3374409407f8302080a02fc5550359016e001802101720d5c0218584802b0084694801501720084001805f00b6) (ReplayFast.packedGroup 6 0x360068663001a197c01b80030182024c75b80b71c2a0054723955710f2222c11b865f29e2199c7664093801a198c00180c1006e005401080df01c6000c05b809301821b1c91b810f00d20e94006919908e6384c2038e45006e0bc4216887710f221fc8f687d111161fec40b845b2a5e0764254934901de063467d40e3800600340608037002a008405b80e3005e382c1d28069233248dc239810f086221e444584ad0dbe08f2071c407001a00dc00180c1002a0084073842d00d20e948cc9237021e11cc07180de81cf037c00180c1002a003410e950b005e21dc8f6815f08b64d243c040df800600340608037002a008405b8eb51c1e39043709557074a01a48cc923710f211cc087888b095a1b7c08540c785a248da056c45b05c1024e00180c1001a005401b80b70cbe00840498eb71c2a037c1d28069233248dc239810f01c654c2049c0150006030401b8021001a02dc0568093074a01a48cc923708e6043c0638e071c72555c071c879111652b2063c003016e00dc00a80c1015a0084063872b02c2038c07d826e81c7000c05b8015018200dc05680c701260e94010840702c21cac001950b275e21dc22991ed234e51ec2c585288127024c0178e78812700bc0498e0a815b008400680031c1e39f47358e410dc2555c309825b074a01a48cc923710ee21e4239810f234e222c31780ad094d031e70084431c6d02fe22d8289022e0d72049c4070f0500de0018075001a012c1f8803723aa024c1d2806907b6544c20d9237233233b4065846329fe4d4c166802d042d024e00180370182475428e800d084a01d405b865f005e30e47508e0b1cce3a7c30980cb043a156caab811710ee21e443f91a711161fec0188e250cce3a9436f96cb095a114c23988b9025615ca01bc00d0cbe000c01b808d91f603da01bc3f10006109403a80b7001a012c01b9315005e30e47298e0b002a087404683b128b6169c1c285b108a6118c901811700824974a6080f91c4a15c40b796590d5a28da046c003009600dc98a802f1ca6005410e855b016e382c203800d0cbe3a840468e9e806f00343318003016e00dc10e802f0182003432f8ea11ca63a7c705855b080e0236a308e66806f000c00680e3005e000c05f865f1d42394c73c8e9f04ba165c01b8e9d285a199c43b808d1d4900de00180bf1ca639e432f80370cce039a046d1a72ce100de2b28289164a095c12e8e70801b00dc001800d018e024a006c037001a000c00a802f02060444006800300960fc401b8107262a0054017810301da0ec41c2846308a6516c2d3807500ee0bdc7248ea318ce397c03486b524ba045c020808d01f203a471841038006012c0068107262a00dc00a802f0205041e00180c1005e005401b800d0006041c08481118a3a016c87e4109820e005401b802f000600341f8804b01da0ec4a2d83850b16114c00180b7195201dc17b8e491d96319472f86471d0a156c12e811702ba0a2402080ef0fae1f3c3e9880322821fd41078209294e56b400582432889041e00a8037005e000c00681038bd6040c751805b87e2544ca9e92370b5a016a081c5eb006e000c00680f71d4503b607b90fc806f00bc01b40e3a5fe0a642329468806f000c01b80c1018e00340718c390695039e2ac8ea481c700dc00680c701c6000c114855b0006030405b843110f221fc44587fb1c16039c01881151c49039e229800301824c2474f81170ce25b2c75240e38006030405b8aa51022039c70540c780060034042c3f12a7a16aca899309019648dc02dc3a50096040c02d94ff020a0a8c2f3863a80b701a4b3a839925aa0f7c042403780b6031c02d800301c6016c0018037018200349f6887710ea21fc40891410ff6000c05b8e0b006238947338c39000602dc705861100ea099c10194450302002c0a49707049d00de00180b70182382caab803710ed016e001800d07e2012c1d280692a2654f406080cb01da041c7238611000614741f8953d0b1602dc7008e3500b618bc462916b251238da02dc0030a3a016a076c003001a0fc4a89953d01960e94034804b01da041e07b932d020603fcb3b82168207526c9b382de81ff040c1ef841922f20b7ca6380fe820701a41cc949b298e53fa07bc3f12a7a32143378bee8137026c24b40ed8006003406080f70ab603b207bc003246e043c1f8951300960e94034851d011a54f4231853d00ea49742d38453016e101470a8e5d008203e47178e7101ee095c57586b501d103e6a918cf3006103de133933b292e063c2e486b71d7d03b60019237021e0fc4a89804b074a01a428e808d2a7a118c29e807524ba162c22980b70c224a7ca3c887710fe469c3e887fb0c5a1c4407680e924de097412d8e4c81db03b412c8e0300623872076ce4d1c3e0104a9140e982de0b94197400d800602dc00640dd8b66490204dd52b06650036006809b005e000c0608e9a8137037404d40e781ce39e206ec01501b9039e72984971ccd0376006821d01ba000c060866a81bb000c06093c510ee21d43e89141005e399c13382b6818f005410e40b984ce144201bc811005e00da04dc00d0006024e01780c11d45017e0608002806f394c733826725523a82006c0930006030400a800d006e112c7654037806e000c06080152db202dc34a805f1c863804216809b10e9017e01b80030182)) (q (ReplayFast.packedGroup 6 0x3bcc0018413018235d402b924b0f6e450405182671fe1020606280031c1a104c0658d2700ae492c3db91410102028a07dc0031d56383474c8063248e219c3e692671cd103e620c84c707d503ce18a831901e503ae2cb809a81cf000c86b910d04162fda06fc00321364224b45909c8173000c040c2671cd100d636f803480bf52bc9838e10806b08e42cb80811f4e17ea010c6110b9e1b7c00a80211a2e560423f811910ca218c3a987af111a14ac2fa85f908e6181a010c5cf0c2252bc9a8886510c6347c3d7888d08fe04642fa85f90ea6532c3034015802a4d4468b85f71c05005668f85f71c9900360018eab1d5a38349a88e688007000c05b8021006a0034aa58015000603041714021802a008432f805f1c2d003600a800d0006030470440158006030400680210cbe02e400a91bd01d5005600180c1001a03ac06f80150bae06ec20380e710ee21d43e888112282028c052800b000200240c08185031e388c74780f9047e3a3207cc4d3001a000c01080c118620fdc6518e650c1e095416a81d5029a16dc97440eda282047c05140eb801a000c06080eb01962d1c71d40b9acc23a5200ad661002a0034010865f0006030474a40158042005400180c1001a39443368003018206ec0068e9101d63a5c07380b90dbe21e4746888b046d02e600180c1001a06ec0738875228203b4747818f017103b643a914110ee20440068e650c2e099c0f784970406095473b8181030a0b54711816f27f103ae338802081cf00341034015802a59840068003018238ea010c003016e008407380c11c29039e07591bd01cd03ae00180c1000600840658e4681cf008400694a281b705843144053839e33cc075402180be000c0108053016e1abcaec405380a600840068e8f001a005471d8549000602dc70480df031e23ec74a947910ea450405cc2031cc9014e02f8052816b0974230816309cd014e0298003016e008435780b50a82109c43b885510d2572c02940b58d5e570c75e405380be00840068e8f1d2250b443a9141000602dc7048541084a014c00a8e3b031e045c73282031d2a199c2b98e9709aa1b7c05a86a880a700840068e8f1d22150420180528063045c0ed402180be0082017c45b2e1d008605c80ed002a00c4073802f0042000c02480b701b6106447d8b07167a191c239810f284903a622b84a6805f00bc00180b71c1e3a6c20c88fb07563ae4a4a85c915ce5a12073c0e701d902e60768015006203a401080f9000602dc05c88fb0c8e1a3205cc02f017103e601780031d36395c47d95511d7103a60768015006233bc01080f901d21404a2c40e9800602dca5b845701d103e675a83531cad03b60178003016e00c40068e8d1c123a2420384190a9a03b447d83ab1d2a525430894790b9221f446b85d70c9503b60068003005e3a2400a80311d1a153405b8e09080e38ec21283fd0a1654c41e6887710ea21e471191a70fa245044458ca3294e183c07681fb01f20bc40068e8d0a9a38ec6869525022e08dc05680ef1612538422081dd090103e6006830921f618c2076c00d1d22014e0298e50817302e4af78e5281cf00c407380432c1d03a62ca837310ae21e42158431080e472a073c003016e383ca828eb481c71c84b0940b988021aaa045ce0f1d723a6c9a88e6a808f162c3864031800603040018047002a00c404588fb0172038ca1f94b681c7005402380310006022c47d91bd0173000c05b8e01080e03a2045c015043a00c400180b7005e46f47054031800602e402380b7083e0054263800d1c76037c704806911f6101c8e78e91085621f443c87af1116199c74b86df01c600c426a8b3f022e022c53740318b1600347488e970dbe000c05b8e09080e10ac43f87fb10f2222c8e78e3b21f618ac26a956d022e00c425696cb1c4611cc229816f2d2259a48d18ab081c73a442fd85f5022e115205cc003016e011c00a80b901c623ec67780e7000602dc0768e03296e156c1a940ed880e2eba073ce351c020114ab040e381721acc10e8003016e458442b8879005e555c70540b9800602dc0068e5101be382447d8407239e3a44029d4611cc9011e00180e300a6011c98a4053802a0034001807700a603b203fc5fd2ad9014e0718053000602dc32380b92bb2106400a80f9001a000c00a80b7239e51e443f87fb10f2222c43a914110fa1ebc43b88110fa2469c7048e3b00d2012408b80311c46039c2c5969100fe3992073ce9108321844316871101ce3a5c36f85fb08aa17d2073c16f0ac6140c1968453061a0b5473286512a9102e606f8003016e1a8a029c015001a000c03b80e7000602dc00a80b900a6106436a80f980060eaca4a85c9016e00348e78e0928f221f446b85d72c3902e600180b70c8e57640068e511c123a4405c8e6481c7000c0608003002a003403b80e301db392474a91bd05ed038e00a8003016e191caec80e281d3570c72240e3800602dc00691cf1c1251e443a800d21f6399413380e281cf392474a82f701fa397a071d14122d6592ca22405380a6037e006865c8127108c0d48325069901e612f80a280b301e402c402d80d20e948cc8105083647242f0853d07e24754a898125169a00b4a63403780d20e948cc8105083647242f0853d07e20f6c47391d52a2604940f38b4d22f20a848cf86230eca0ea429884f10e1d) (q (ReplayFast.packedGroup 6 0x19e401081150c2e099c5a981070aba3a9208acd1f1cce39bc73892c31cc9008633c8561082e131c06683ef0376048c0108109023a29ca02fc0cd022a070c084805e814f029c2e78e7b04ee39c202fd43b0826028c3e387bb10c2017c0a941c383863a7a010cd2f1a4a34b40108d32822b03341dc85610212105ca1d841301461f1c3dd8861022a11cca318153a476349208ac4c7037614ac2968753022a4fd4a7a89a3134a126448a41158c1e5272084c2671a3e399c0848e6e820f018c139914281f70dcc388969c814f104c7508e671d3a3a943088267031e49649bb80a681e3063c97c8267045d0056005808101f619cc00a408582a603c2036cd25070634b200ac0151c06385468b811d037601b433b8e1280db345c2fb82391c1601b49c48e0880db0e840918a58802b19dc03680150376021408e81070742048c08a803d28163af411c8a58822b04741638e58810b34b46978d1d0b2e021469180452b7a5a2a042c1bb0c8601cc09181170cf234ac69686431a6611c436f8755159a45b4563406d802a19dc036407d953a1234527406da8760454042811d007a01f4a0587b710be01b2042d43b1a4a19e404241158a2e394a00ac0150cee04541298255020f094c01e931b0f72215413c91611d2219e408342799d2633bc1bb42559a5e348c02295bd1681094e5fb8d1d1ca239740e3cc4522d104562b083a10cf206ec09181150376048c129811d007a2a7c54a81c72d8d094e0dd81231a5a34bc69985970d52045c8b68aa0822b3474730811d264d005633b8679002a50ec08a8d251d3e3a84752811d006b00f401a4115810a00f4b3187b7263502166968d2f1a66491c2cb86df010900565fb8e53002a397207dc0cd0015021643287af24a9003622e80f680170204006811b001609040428057007601fc29f817b046a499c3e18220810b046c006824102ae08d402b841304ce028c3e28811250219b4122407f9e5a0522005c081010a003428e866d048a18440a480490236104c0dd80fb02f60eac59e8069046a099c00580e1010e08ec0b796d3024a01fc1cd86cf0cea1ce2043c18503c6543c052400b88ba010c08b815d022a096c1bc858b04a61f14051800b0012021c96242538fa22044328824e81f71174021811726ca0ffc4298859047645043ea823504ce0454a1780e1030205bc97d8750810b0204006811b0cda021207bc15d05120d6c24b408582ae0914042814922c2026e42d8815250208d2018c25d00610216122815704a6050c1f883b10096516c1c2858b0b62169c23192450d3a08d412c809b267603840c08185047605bc1b4400d801a0524042811b01f603dc1fb841304a6050c0dd811708ba0ffc11d82350c2e099c12a80e10e8e05bcb2c85370ce2000c2b984af1946221c30e914126f21c1212ac04308ba045c0ae811506f2162c338801f0466000c141855d01de223c257411582ba117442d8859102a1f5499780ef0022093c17d825481ef051c0a483610826023c12286110b2a045c22e804307fe4d9410992510476214c42c84b122821f5497d823504ce096c05280e10302177a006c11b001a090402b8413046a02e6133805b814634243e3400d810a050c0dd86430696016c006408582ae02140a48045028e166c05c82450c22494412c82348173055c0428149008a051c2cd811b0172038411a861704ce07bc3a3814908ba0de442d8859102a1f5412a81e305aa08ec08a816f0892235419740b9828e166c11a8267139902160ab81470236190c05c80f7046a0214277817a81ef055c07b80b884eb49549f394ae8173046c209824100ae00f498d87b7228202e405140f781ee0036006817a82cb03840b28a3e84e752743e3875310c25194295400380060caa138c00313f909be001922884cb000c65a426180062fca070c00301c1094e0018c3c84a3000c61d424b80063aba123c003187d09160018eac8487000c81142418006349a11ec0031c7d08ee0018e26846b000c734423380063ac2118c003198908a60018c94844f000c6ed42258006427210fc003204108760018ea68423000c882420f8006440a106c0032211082e00191008413000c754420780064072101c0031bad08060018dba83f3000c86a41f78006402a0f9c0031e7907c600190da83d7000c6ee41e78006441a0f0c0031f850776001901a83b7000c7d641d780063e620eac0031db907360018fc48397000c7e341c980063e2a0e0c0031f8106fe0018fbe837b000c7e441ad800635720d5c0031f6d069e0018dd88343000c80f419f800636720cec003212d066e0019088832f000c84c418d80063fc20c3c0031e3505f60018dc882f7000c74c4175800637520b9c0031ae905c6001905482d3000c6c5416780063f820adc00320890566001906282af000c72a414b800641a20a4c0031d15051e0018eaa8287000c620414180063d7a09ec0031de504ee0018f588273000c7ad413780063c2209ac0031ead04c60018c92825f000c7a5411f8006350a08dc0031c1904460018f5c821f000c7b040fd8c22104c133825b05b25aac05140ed8f6e450457380a28103020407e80c91c02033468d80570826492c07687b682171d4c8f3410980ba3332081c1032495041e6918e511d2e454cb618057023200d2081c7b704ce23ba07ec0cf0103000c0408e3f0006) (ReplayFast.packedGroup 6 0x1c849a488a1113a46d43e9967f0c5a08140774255813e002c01c80c9001603040ba4253aa1205d2117c45b03ea4d5c274421982c607920ddc1bb0427027c04041e980a218620f2c03b277d02b62a880ac839310249c541c38d9208620d5c4651699069e1b0821282fb18fc2d2412d882618442c9412988ae0d84109882b0b2a214c7ff8d2c822b16a43a4410daa4245b4189410b82fa14fc0ba4073875a01ca010c413004104266958d331a4612cc39083612739041e133819c81f3051c052c5cf04ee08d2042c16d01c2042431c40398102002c00680c1010a003406080c9020e045c0b6841301f24c5400e80390ea24f3c0c082d502160294959819e814b104c30b826703de3264052410ba56605a207cc1bb024605b407081c701f204261fc82990d7e1b14ad74107814e041c3368152820f03d402b8f2d01cd03d610080f503590216064804f26d2021207cc1170c710216027931501c219b420980a701be03cc12e861104ce4aa440a87cb010a028c02b81ac81eb45848bf81e2801b003407a83f901920304988811f029e03e4b0581f281f3032407a813907f2030408f931111e604bc0dd812302da075408e94c501c208a404a82490222061c12d82d914ca584417380f91496062409d40f5819200ae060802b01d70fe4988814f02da022c073c1db26e20802045c3ff2c1606b2015c0c1005603241fc81a7262205b4083402b8192030401583f9262205b40a794c501c2104c04a81bb00a6106407c84c7036203cc133805b0c1e0924042825b01bd016e0d6805700b5014e029935f26e20702029c1ad0406045c2a282be805706ec1fc9311024605b4026864307764e4495f8abd0b16114c279802b02fa0f140d5402b8b9e09d45cf84a31545003600680c10056014c06481bb024604e408f813703e60ef42cd96c1025a039a029c0c1009e032466493150272047c09b81d501c208e408e80f503c900ae06480530826030404580e5007a03ac0b6802b10121d42075c03d00ae04248af93810f72061442a92c103b503961de81bb0246069c100811708ba166c54d812d1541022e0298413018205c40b480f104ce056a029c0c10376048c02780c919924c54053808901c24ab40a78053020e015c070915f0f72204424b80f280a706b40c2811700820a2406b80ed00a65bd417a8358801b0034060808b01ca04a4a2480c901cf04e408f83bd04722c52072c0c90116030408f811d0222013c98a80e104ba04e411c8597010603943dc408b819204da006c0c10192104c0858129021a05b40e3800d01c24c5400e80390ea206040e19381044e067c12c8114801b071c04590d9044e046400682248117097404580eb01cd071e0b8950902d10436085810c83874e040d3410d8376048c09483bd021a04240a98597022e2a820a9d0d907fe073208ac3bd167504360b883ff0391042e027931501c24da405380df01e603ac084c1a7020f4dc40f040f3833e4dc40eb40ed822e1e6206fc22726e20732053c1c926e205a2045c0df0086066a005c08100160874707841300be2b9c04583ad1d1a03c4053408b8016383c02f808b01022b9c20980ed1d1a005469480f180ae0eccaa040ed9d6a08749738e6b074213bc74d407380a201cc1d090c90906479485a408b8016017c707821d0102022c1d68e8d014e104c076408b80163adc045800b1d6a3adc70780811d1a03c40e38d2881e3002c00a408b80163ad4308805f1c1e104c10e80810c86014400a8d2900ae04740458073219211cc2298e6b04ce028c3e587c711ae1eec445864b010617c4255408b80163ad4321808a80bf03c402f40ed80ae03b4aa040f1801619cc10e405f8016395c02f8e0e814f0334694405f9d6e104c00a8d2900ae39ac010c26722ae4a0200ac0cd0439002e040800b002a19cc33b802100be384470a8611019a345c08e83ef0c86384c0538e0b00e238241b091730b2a45a442d885310b246d4b24888d2ce637fc388845d01e603ec703856b1c31029e68b861108fe1d5433c8e1880bf19dc2b080211c2a033468b811d07de06ec3218e1300be029c70480f10b2a45a43dc885b10b246d43ea96730e2215ec9a740fb8aba55ca053ce130ac2105c1d08051293619e49fd86a91c31017e70a8e130ac2105c26386111a2e190c70585cf258611fc7048753297e14ac086848b0d261a5c31285e527ea53d449640218cee029c01080cd0c8601c407d805700be4504a93810881f7190c01080a700e203346968d2b1a460d842a28d2f0b2a18445e58bc70826023c22c811708ba57c442d885310b2084c289847508f6235c0f4888d0c92193425785cb0ba209ac10c4071882a0e8485a805100e643242d6844709120ad42f38070814f19dc0668021014e03ec02b841300be450405182671e5a399207dc0cd0042029c2b08415082634bc6968d230c22347c13380f10f8a2344052864d0302042a078c595234e215407d9672814f15840dd83a1075a0144091867919fe029c08e965b14e615745c940a79a5a1aa4699402180420eb406680a701e234940838e9c81e350ec07892951d1e39b4aa087c324cd03c62098d1f01e234aa084cf2d1d1d029e01080cd075a50ec02f96631a4a3cb4744405f90a61edc91d84588043017c0668021038650ec0848679014d041e3458e888043033426384170ac2)))) (q (q (ReplayFast.packedGroup 6 0x8e42cb915f0f721ff445480f28083096c53840398472165c12c86f6806f00dc01c800102e900e69af814f013e4ab406840378412082c1018551023a00bc97a81c0805b00440f881eb0496079c2a8811d002200bc97a81ca80570e44431888d0959009e03c8598804348dc01680368003116c0af811719be000408b8ce88023010401080390192009c0088213023a01dc0dd809f024619b401583bd008611a43894043837601dc091809f00560ef423496c103f100e602080c90082009c0088213023a01dc0dd8413007213642a8936b008605c40ed812308d2116c0af8a69148605ac0708257033500e6209809f007207e408380f0804f008433680210082032403692e7002201dc1dd82130102154496c84530b724ab40a7935f009e015c2098643009230a495b80e1043607b4013809b0c2e099c05187c50f9247b440891ef09d2093c187914e8137065c92584190f7a0e7c44684730159020602082130042027c04080878cda0032040c0410192004402b841302060672036c01104260104064806d00ae01dc040803d2636104c3dc87b70fa24504051826701e630a406d80e08103015c209810302b501b602b8413013e00e40ac819d007a099c05196970f8d008602080c90042010400880770376027c036821f21b24dac043821080db0044036811d0042010403b81bb0826048c04084d90aa24dac234804303b6116c0af8a4302d629a4070872b06ba0c1c44d4081802201b4010804100ae01dc04f8081010f03ac01c40819e5a07e2036c0210022015c0dd805b9e5a07da010c0410192004401081bb043e015c209949f0f6e450498f822480430044036804101020084024802f985203842a89293005d0126209811d0aa20fd4988814f0092062c0fd804300ee099422d805b293e09a43dc87bd23da1f448f784e901de16648a74021804230a4070811d01490086209811d0aa2010c03b8057014e00840eb408180220fd402b841301024c44043816d01720672043c087298a4dc40df408780ae01dc20980e101e6099c07e805a8103004402b809f00720564010819c80db00440dd80570826492c3db91410146099c0c6405f82c60a24aa280ee8067048c0194049a66a46e2021c15501a501060dd801100ee048c04f800b0102154408e8145006710e4b2d40118086004406480330ce634ba019c041013e0044064800b08ae00cc2a881bb0086048c1b884d908d2045c556815f06c2104c0478611278e34ac022c56701c634ca021c0cd002100ce00880c90376033468d4011808200cc008809b0182154422b84d906e206ec2348123022e2ab453485750ce2057c22b8a430aa2089c09681ad02d603841ae8307152d004601980110082027c04080c1009a104c0ba9369035a021c133819e806700440198241008219b40dd823d013e002c0af81170092154422b8643028e4d9491095fb0332214c10484730506217c00f9481042e52bc96a8027297a05ea019c0330bd609140088041013e002c0dd823d03f6057c08b80430aa2115c943961303322164390872b111a06dc11b40338826027c00581bb047a010422b82450c22023c0a385950c2a136c0d3885b0f8a46d4b3984dd046a10dc85d4011808a0324020809f00be115c26c80810aa2004402285eb06e20d840dd8469019a34740918117155a00cc0af81170826023c3088205278e34cc2b38d2a808b011400885eb00820dc40dd806d09b2115c234809b018205a4091811702be290c019837101ea02d406ec16b01c1026e0dd8073818205ca036c045018201b2022c0110082055c04f805f010217ac039803382be045c02284570aa20dd495e96130332216425b828923de223411b803303b101ce22b809b270d004600880c9013e020402f85510082115c26c801106e206ec23480cd1a5a048c08b936524422ab442c8d2b111a159cb648d32802301041b881bb002205a4072817280db027c01c81748023030404f808100be055c0a38457008a0dd4429885f295e05ec034817b008a115c1ba88590faa214c2cd855104a2091c910811702be0a34afd823f01de08241e584b7096a11cc00880d505161064240839f1106172443888b480b305540c297012b750106321804101ee136402c80c9019a348c1d6806d00e30eb4039807080b3010407b81bb00b209041008173022e154413580e1037605cc2a88117024613640528227033e099c0e98a74814b057c22d85510c221cac017835d1136228418388cc80b303e402484d90376030411e814308b6045c0af805926120ec42d98533046a516c2e08267079e029482880dd088e0a0c58380ef02f62c5c3e740a589b21704122823d02be03840bf8abb0e562b7202cc0c1028e016412292db014a05ea02cc0c1028e06ec11e8551009201d426c8643046a13bc0bd83a500d248dcaf4810b01c203fc02c951325aa521a085c02f238a295a07bc09f0102002c064804d018205d41008261262a4da4006810b049203840d680f300c603f4113404184aa010406680c90ce606ec68d811708b6347469782050cf234ca020c255037601040b48241040205cc08b855108b609ac07080f7033d09ae0b98c29050206b2020c04101f303040a4404189b201040609309089603e40bd40418182027c040824502ae08d402082672552204c3e9823f00120082102c15f0c22) (q (ReplayFast.packedGroup 6 0x7420881430002046401d8cd1256605ec0c8841b047600ce1f88099115a00ac31081aa803b00bc00e40318e4247f2017c0cf0001007600e8029848200560658001800200540088031005d009e21c8bb0802b19a40008cc3006600a40c680410e86142432f821f002a0774060817300c6009c0b3803901c2116c08c805e807330a45708a3e804f0004014818d0082030401340338002063400081a10052197c10f8033018205cc013803902cd009e000817300ae00a41fa80152622053c0b983f5012a077432f821f0246116c92581190f7247b43e892a303ea081c51f841f1852009c070825b0e5629c2019c0010052005406083bd02e607dc23481232d8100560008011005e0054018c0c904850056017809507f200c42d18621083e170c0008043009e03246618231031a01cc60b811900ee015c09180150e863304284816706c64d8498a8164802b449c0c6821f098e4d8400a8a3f01c258440c14031806600c4000802f00864d84027931501c20d2410340438066010601880570002016a018c031006703240174031805e0004039402f805e00040088e48805f0004334823c8057026426683ea805308f4000c02f000200a401880c90022072c9b881ea80030004017802b009e06d401480330062045c064801103ce03840f5803b263600de2a8845b02be1ee43de91ed0fa247bc27480ef0616453a019c001005e3324015c029006200bc0648011005607c2018c0c1005f00043399333006200a632f8000802b0fe40bb94c526ba141a000c001002a00a406480c1002200bc0f8804f262a00440f5811d07f2048c9b881cb02da4c44042814a805f0044015d50903d500a600a8001002200a40158e950022092c0668d31024600ec008824b019a34c408e856126361edcb318ea307422a7c33c855d1d9d00ae0088ecb049600c469884f50f7221548b486771d8d00a600880291d2a0044760818f013e045c01582c71a6100ae760824b05220ebc0ef95071d4611e403e8637160900a60088ec100221a2c698854504965adcafd81c51d4500560008015005203240608371024600bc0a9802b01c20574045402b81820dc40bb94c50056071a017c0c107f20dc40b69311038e00bca848226805f0fe40b69311022e0214015d16122c621740cf87c109e900a600a8669022e11749b28859111a199c331823301f6051a010c25b0e4658aa00ec05700fd005600a80c10042000400a81230052080486c80e70336015c08b83f902da4c440e3808504b207bc98a801d279e0b54a019319102500a6000804f262a0384014936102ba014a014c001009e4c540708117024601d41fc8095013e131c20f822b26c2037c0d882ed01e6305c89386630cce33fc92484ff0052061416c8a91149a2a2c2498523151900a60de81e10e4600a2010c0c9002b005403a8001019a05240158021011900ae0bd802b252a0822015c17b0002012c1228075046a00bc11d80330cce051c11d8151030a107c1f884c7046a018c206811704a2091c0a1809f046633fc001855d005611cc23b8037233614d44b78520806f142c0088abf14a224bc5248525182e2f4427c8ab3155e193c56586f308be2b2453b85cd04c6211c050403380c610341b1851d0242055a017c17b00c610341f8804b0286026460b9469070a0ec4333858b0286026460b83f10456045c11980030aba00ac23982c902562b6c35d81572a7207f4070402d88f200aa00ac09f29f50006000802f005a030400a802c805f000401680c1000200b4017803180220334125402f800200bc12285512c261c843338232805f0004066802d805a00bc0648252805f5424694402d80224dac016802f019207aa017c4570aa20dc409184690192045c1818aac805b115c9b5855106e2023c697802d1a561044259802f2c6a04a2017cd1f0cea184c084402da6d634bc12084570aa20dc40918469022e011455640298dbe2b2a013c5a903d100060138001019a030410e4001804e000406680c10489000601380c1004e03340a480110496154408b845b0002082420f80290cc6051c016817b074a01a48e4923723321784082812509060a0406382cd0476199c32780030aea007c65181b9177500b6008824b046a184c20f845b02be045c2a8840d00b200b411d823309a61d8c01884730a6a06040174031a8c6338c056402fa66a4e0a016c45b02be045c01840298022092c0ab82350c260964333845b02be08cc3909349119a2282013c027005208440648eb68053009c016824521b2089c08e855125ea073461480e102c2116ca4f87b90f7a47b43e891ef09d2036c077914f0e361c94014402d8192009c2a8802d1a5d009e017802680635b249489348805f19a400880c91d7215440088d31005b04740194027805a009c0a4820103f20474091846902be116c1e28a4303b605ac53480e104b6066a013c0370cc6009c0ba82410aa202541fa822b0246045c13580e10e5602fc0b481e90082067a013c11d004e083c10e809507ea08ac0919371293e06fc3dc8c290fa21ff4070819d04b600bc0ac81e914e21c8c333820c805f165c0184027a6660fd40278027029e0272013c551023a00bc02180f30fee154408e805704ca116c01d931b0f721edc3de91ed0fa245048f784e309d208fc07781d103b20f0406a802680874dc401e805703c2) (ReplayFast.packedGroup 6 0x57c01b865f00c6012a005c0e106a200dc32f877309b21d340258721166a197c005804a80cf03240034037800e00dc00380c900ed015e29d82ee805f00bc05e8057000d01960d482c50429015e02b80c900b3010402c405581760152031c7210a9e08ba02dc3c906520382023c04701a1015e059802e80ab0314003402185b20082029c41d2b2a320201ec0b1006e032432f8076806f03240044027812a025c00340098c8602b4004400d851201ec05a40098012012c03080c5010e01ca005c25b0089002606486430002032400580690012016401d804d07f24da43f780c50136053c03980050122035c006829d249a16cc02d84530436079402e81ed0f9e0d8c3d24023818a01ca005c0c900160314002c00500e5002e064800b00c2004e062804f262a03840fd80890c4e02e2005c0c9006d00260618040800f014c33c8063011e002404c840b00ae01f4032809f00a602142a7800b00f2001c25984790eaa01fc343851907da022c44a83af0045002e029867700a6105c009400980a600f4031800900fe019403840098012014c02b807d011a1654031808f0c22019404f861510b646d4b37867901090026004808b00a60e9c20a8065013e002c01f855100a9004e0468065013e015c03e8085004e01fc2ca861508ae216c42c91b522ca004cb374027811a021436f8065013e153c02b807d0e4200f402983ed021a019c2dd8027022a27dc21a8a1680cf0fb418990b5086a285c5df86bd0229002e06780a2800f001c00540559ffe115c08e885d22e21f04239954100aa0e62032c4d90016023c031c66900a500f60298677007a015e3398052807b0024045806300fa02342cb823900a600f406780a3023a020c3dc87fd11520202004c0cd00a5001e02b80a5251e11e420484570a7212cc429885910be2254446916525f20e3c0e48519094a03a427080070012019403383450de61a7c165951f088a20c42bc867c8173010403980690096048c12e80ec816b095ca6a402b83560fc4310802a805f011c0174029812e1822002c053014e00a40308005016a053c0ae80e10172012c32f808700ed02e68b18044816b029c020960b00b10016020805900d2014ca6280b501c20014b05406d8136035c070800500820164089806d036642140c487e1227e1f4c3f881ff2c4e0c2c1798307160245ec57e40b5809a4da2056c4d9000100a601484d90002029c05680b72c4200ba056c65f014e11840af84d90082012c017811308d2048c2a88a4300a62b0406e4029814e00a404d80b10475029e0a480b1013901ee089880110061f543df96f5001201ea010c61314ae12e498240018002008201cc001007102960008c088147000470040a1800208a204fc0011c1d027600081f2813700040ea40998002382a047c0011c2d02360008e128117000468b408580023862040c0011c0901fe0008e0880fb000470a40798002384203bc001028101ce000813c80db000409d4069800204da031c0011c050186000813480bf0004098405b800204ba02cc001023d015e0008c0480a7000408d404b80020442024c001021d011e05b8040808b00040c340438eaa103c2a5831e80830004060811a806f000426c8643004100be000811f01620902011c899118a5bdc5a88c52804300c409a80390042008c0608c29018a047c0ea813d08b6046401d802e804700e4018813503e6008c060811e80470314b10813c804300e401881350282008406080e10222047c08c80c5014a04f2010c031026a03840b1845b0072008406280c1027a047c0918551022e00ec01b8221025e3cc409c920b216208e43e88137111216e43f382370046171c2f88ac48043038409a81f30182008408f4039823600c601880b1043900c605880bb006200d611e824501b2092a018c0bb001e00c405d806f047a045c2a8845b0936092c05b81230ade082455685c115561dc45618755006719c4119400f8496003c0bd4031817602dc11e8241022e08ec2a8845b00761d7a017c5510ebd00a60af81e326ae08b2010c45b1ffe3cb442c80090faa086200ec24522d2051a008c613004100160ae86048003000401780110496197c0024017ac220dac1f540158e461cac1064005800a00060628000800b000406780050489004e1e58030800b198c0148057000200540028147043a199c11987210a9e004c11d821d04e208ba009c54f0232116c01a96c9046a055c44486130216469c07080472cdd00160148001003a005402b841f098e15948eb83f100ea01dc0a3823500760464016815700a200141dd8385182e088c0018100800b4754028841f098e15948eb8017047608d40d180750cce08cc0018cff002603848bb91890009004e0288cff083e131c2b291d707e201d40098c1708c60fa408088270dda0dec1364015805e0054122401795a200ca00ac001019e198c00b8209028e005412082350232116c01d80570a7212cc2088251011e184c92592b30f721edc3de8193032a47b44179141111a13841b38365014612bc38b825f038500b62cb823904b23f9a00bc001019e01d400e8209043a0054120802d002e33440bd402d802a090401c801d028e000c02b82090466150c1f884110286000403a8119007600d40ab91d5005a05ec9598181032208ec04c84cd00c2502201cc209002a0904000856d00ea))) (q (ReplayFast.packedGroup 5 0x1c32f800e801b009c0028015099a005c0038009004a01d40098053047a4b64017803b01c2051c0ab823504720032009c005004e01bc018849b000e01d4aca841d0026005401584cd0012009400c80b70ae6048c90889ad29ca22ea018c0250032001c33d4015800a001c00a865f0061005600280070012005c00c80150a6e01941e34015802e001c00c8233000e006400480e1002e00e411e80150e9a0d442ba8b8e8073001c00b8244801300140588007007200241044039800e015411e803902f62fec0174039800a00e40038025005e02c40a38041046a197c022c2452762055a020c005004e010401c8007016208d432f82450c26006402a806f09362aac0c080752b2a00bc02885e309be0a3cab684a1027e162c35d85810e22135c02287f3234e18b2022c005004e08f411982090a96565421194bb228a08740a783f100563a1a020c0050072001c05882350cbe09143098025028e2aac03a802f014e00742ca93b110b6055c8da85e30c5a137c38895a2807300140588005008206a40038055003200d42b9878f007101060028aab000a015400380b1001f003c0024037855e029a012c0050176198c3368023800a001c05880228033199c002800700aa005c3388034802f02c40024013800a0a9415881a51f01002e0d0816727620632004c005016e002c004806f000e00c400986630775004e002800b001201ac0378055000e134c018809309161a1405880130cce15d4373823d04661aa40a34013800a002c00386630061002e00280bd000a009c0588017016e108426981a923b202bc02a80ab1556009400c800b07765c540a68029002614ec1c383850afe305c17e8624802f001400b849a804700d40024017800a001c26981a900aa009400c806f00d602a4b8a814d0016004c3318027000a108429d802902de134c0d4890d042a14d4279848b07161a5c2d786248027029c0a78013005d002e00280252e2a05bc0d484d300160532009d60b0479002e48684f707a5002624d8004800f02f4002c06700aa001402a8047000e015403980590226010401b841f001601841f880450cbe012c04a804d009e002411580e115ca096c9b0809b002e0b64009919d29e62992009c0e1000e015403980590226010401b865f0096002c030885102460124924872315250026003803700aa002c030805f0142009c60b8004800f004c03b8009000d004e003802300d2031432f800b00c2012c0098004809b002c0308005009e4c52011c00b00c20134a6280c526d201b4039400b806e002c33380488017001c01180070016155c01b865f00961c84031809b1852584c04e406380b2) (q (ReplayFast.packedGroup 4 0xc9c19484fd0e8a4d4a008c1510fae1f4c8da87f503a259ac0e7400f800a035c0a8814305060a3c0ff93550f9e56dc104400d800a000400b8245006a08d43098667046608f4003823b005e08740aa970b114222748da87d32cde162c00f82832401000e00280b70002005c01a817b028601d401b80050002005c01a802f00ba000a005c25b0041002613780e106a21c8c12d831d02f220fa001c055047a0004017923b0f722154331801c8003001405d803d0066197c01e823d000e08ec125800100860822000c0050cbe00f4007841d047a001c11d814300ea0004263800300360ffc0a44003804e001400481af0cbe1dcc01e800f083a00041fb824d0ed600a40038057047a157405b802f023a131c0378143028e000c0be805b11ba11f4b008bad073e0ef42e3910b0fce049c52f823902ad0026002865f007a2aac0074007800a001c00b80550016197c0078aab000a001c02a80170016197c125800901c20064119823d06a206a4104854b28961d542b98b90801700bc00380170016052401f8025028e0064119800901c209142ca80110469002e00280bb000a005c0038075016e005400680130016008c0a182af0009002e0128007005e00ac005821e8057005c0128007005e00ec0898147048a05ec0ab823500ba00b2009c00d002e) (ReplayFast.packedGroup 3 0x1405e800501620014000800d000600bc33181470002011411a4003800a0004003801704760914001800f0cce08cc11a800b02f62aac05d8181001208f2005c0050002005c0078663028e091411a8613016e00bc00180e104b645cc0a480070476050c03a838d00aa09bc00582af0439003e0028001002e003605d80348007001405d80050002005c01a800d00062aac0c085e3048a08d43098667046608f4003823b00ea00bc01d81510226003c00f84a10b160044a918453002644fc3f8855d03a1004e01380d702a2050c84292af0266082425882d5099e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38418 : (runProg 6 (evenMask 217) (s38418,get4 s38418 0) p38418).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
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
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2133 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4075 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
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
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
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
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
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
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [24, 58] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [58] 0 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [58] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 12] [24] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [58] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 20] [24] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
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
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6107 := (m.poolC false [6, 12] [58] 0 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [58] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6151 := (m.poolC false [6, 46] [58] 0 0 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6163 := (m.poolC false [6, 54] [58] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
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
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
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
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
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
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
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
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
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
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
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
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  intro h6 h8 h10 h24 h36 h38 h44 h72 h74 h85 h88 h108 h120
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u87 := (R u120 (R u88 (R u72 Z1237 72) 88) 120)
  have u86 := (R u120 (R u88 (R u72 Z1243 72) 88) 120)
  have u84 := (R u120 (R u88 (R u72 Z1246 72) 88) 120)
  have u96 := (R u120 (R u88 (R u72 Z1247 72) 88) 120)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s38418 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3493,Z7439,(R u1 Z3 1)⟩,⟨Z896,Z4592,Z896,Z896⟩,⟨(R u37 Z1959 37),Z6020,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2676,(R Z6886 u6 6),Z2676,Z2676⟩⟩,⟨⟨(R Z165 u36 36),Z3697,(R Z7578 u85 85),(R Z165 u36 36)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4984,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2196,(R Z6118 u85 85),Z2196,Z2196⟩,⟨(R u121 Z2931 121),(R Z6988 u6 6),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u91 Z544 91),Z3882,Z7803,(R u91 Z544 91)⟩,⟨Z1508,(R Z5220 u86 86),Z1508,Z1508⟩,⟨Z2377,Z6622,Z2377,Z2377⟩,⟨(R u121 Z3136 121),(R Z7082 u85 85),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z724,(R Z4302 u84 84),Z724,Z724⟩,⟨Z1755,(R Z5671 u36 36),Z1755,Z1755⟩,⟨(R u121 Z2523 121),Z6792,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3276,Z7299,Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3564,Z7465,(R u65 Z23 65)⟩,⟨(R (R Z935 u84 84) u86 86),Z4676,(R (R Z935 u84 84) u86 86),(R (R Z935 u84 84) u86 86)⟩,⟨(R u101 Z1999 101),(R Z6048 u6 6),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u101 Z2738 101),(R Z6921 u6 6),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R Z322 u8 8),Z3747,(R Z7619 u85 85),(R Z322 u8 8)⟩,⟨(R u91 Z1379 91),(R Z5015 u36 36),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u44 Z2239 44),Z6157,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u57 Z2948 57),(R Z7006 u6 6),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z612 u74 74),Z4088,Z7840,(R Z612 u74 74)⟩,⟨Z1532,(R (R Z5433 u36 36) u86 86),Z1532,Z1532⟩,⟨Z2414,(R Z6720 u6 6),Z2414,Z2414⟩,⟨Z3172,(R Z7103 u85 85),Z3172,Z3172⟩⟩,⟨⟨Z759,(R (R Z4384 u36 36) u87 87),Z759,Z759⟩,⟨Z1845,(R Z5771 u36 36),Z1845,Z1845⟩,⟨Z2560,(R Z6813 u85 85),Z2560,Z2560⟩,⟨(R u120 Z3307 120),Z7343,(R u120 Z3307 120),(R u120 Z3307 120)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3599,Z7488,(R u10 (R u1 Z43 1) 10)⟩,⟨Z1013,(R Z4911 u36 36),Z1013,Z1013⟩,⟨(R u57 Z2076 57),(R Z6072 u6 6),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R Z2804 u86 86),(R Z6940 u6 6),(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨(R u88 (R u72 Z391 72) 88),Z3792,Z7709,(R u88 (R u72 Z391 72) 88)⟩,⟨(R u27 Z1398 27),Z5040,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u37 Z2294 37),Z6316,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u121 Z2980 121),(R Z7029 u6 6),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z650,Z4144,Z650,Z650⟩,⟨(R u27 Z1570 27),(R (R Z5472 u36 36) u86 86),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u44 Z2440 44),Z6739,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3201,Z7132,Z3201,Z3201⟩⟩,⟨⟨Z781,(R Z4472 u96 96),Z781,Z781⟩,⟨(R u37 Z1879 37),Z5851,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2590,Z6844,Z2590,Z2590⟩,⟨Z3359,Z7372,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3645,Z7537,(R u1 Z100 1)⟩,⟨Z1161,(R Z4951 u84 84),Z1161,Z1161⟩,⟨(R u10 Z2135 10),(R Z6093 u6 6),(R u10 Z2135 10),(R u10 Z2135 10)⟩,⟨(R u120 Z2890 120),(R Z6958 u6 6),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R u10 Z469 10),Z3837,Z7755,(R u10 Z469 10)⟩,⟨Z1470,(R Z5116 u96 96),Z1470,Z1470⟩,⟨(R Z2350 u38 38),Z6501,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u44 Z3071 44),Z7063,(R u44 Z3071 44),(R u44 Z3071 44)⟩⟩,⟨⟨Z687,Z4207,Z687,Z687⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5601 u96 96),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2463,Z6774,Z2463,Z2463⟩,⟨Z3239,Z7151,Z3239,Z3239⟩⟩,⟨⟨(R u72 Z812 72),(R Z4542 u96 96),(R u72 Z812 72),(R u72 Z812 72)⟩,⟨(R u101 Z1898 101),Z5972,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2632,Z6869,Z2632,Z2632⟩,⟨Z3445,Z7403,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3509,Z7443,(R u1 Z9 1)⟩,⟨Z905,Z4616,Z905,Z905⟩,⟨(R u37 Z1969 37),(R Z6031 u6 6),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u120 Z2685 120),(R Z6891 u6 6),(R u120 Z2685 120),(R u120 Z2685 120)⟩⟩,⟨⟨(R u72 Z180 72),Z3726,(R Z7589 u85 85),(R u72 Z180 72)⟩,⟨(R u10 Z1324 10),(R Z4992 u36 36),(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R Z2219 u108 108),Z6129,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2935 121),(R Z6992 u6 6),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u91 Z554 91),Z3888,Z7807,(R u91 Z554 91)⟩,⟨Z1512,(R (R (R Z5313 u84 84) u86 86) u87 87),Z1512,Z1512⟩,⟨Z2381,Z6672,Z2381,Z2381⟩,⟨(R u121 Z3144 121),Z7087,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z728,(R (R Z4316 u86 86) u87 87),Z728,Z728⟩,⟨Z1762,(R (R Z5714 u36 36) u96 96),Z1762,Z1762⟩,⟨Z2537,Z6797,Z2537,Z2537⟩,⟨(R Z3285 u56 56),Z7311,(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3572,Z7475,(R u65 Z27 65)⟩,⟨(R u27 Z947 27),Z4700,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R Z6058 u6 6),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨Z2760,(R Z6926 u6 6),Z2760,Z2760⟩⟩,⟨⟨(R u72 Z331 72),Z3753,Z7688,(R u72 Z331 72)⟩,⟨(R u91 Z1383 91),(R Z5020 u36 36),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u44 Z2246 44),Z6161,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u57 Z2952 57),(R Z7011 u6 6),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z4096,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z5441 u86 86),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨Z2427,(R Z6725 u6 6),Z2427,Z2427⟩,⟨Z3176,Z7118,Z3176,Z3176⟩⟩,⟨⟨Z765,(R Z4400 u87 87),Z765,Z765⟩,⟨Z1851,(R Z5776 u36 36),Z1851,Z1851⟩,⟨Z2571,Z6829,Z2571,Z2571⟩,⟨Z3321,Z7351,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3614,(R Z7500 u85 85),(R u65 Z64 65)⟩,⟨Z1046,Z4918,Z1046,Z1046⟩,⟨(R u121 Z2096 121),(R Z6081 u6 6),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R Z2827 u56 56),(R Z6944 u6 6),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R u88 (R u72 Z395 72) 88),Z3813,Z7731,(R u88 (R u72 Z395 72) 88)⟩,⟨(R u27 Z1403 27),Z5048,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u101 Z2307 101),Z6330,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7033 u6 6),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z668,Z4156,Z668,Z668⟩,⟨(R u91 Z1592 91),(R Z5506 u86 86),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2444,Z6744,Z2444,Z2444⟩,⟨Z3205,Z7136,Z3205,Z3205⟩⟩,⟨⟨Z789,Z4502,Z789,Z789⟩,⟨(R u37 Z1883 37),(R Z5954 u6 6),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2594,Z6848,Z2594,Z2594⟩,⟨Z3386,Z7376,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3661,Z7544,(R u65 Z118 65)⟩,⟨Z1167,(R Z4957 u86 86),Z1167,Z1167⟩,⟨(R (R Z2165 u74 74) u108 108),(R Z6098 u6 6),(R (R Z2165 u74 74) u108 108),(R (R Z2165 u74 74) u108 108)⟩,⟨(R u120 (R u88 Z2895 88) 120),(R (R Z6963 u6 6) u85 85),(R u120 (R u88 Z2895 88) 120),(R u120 (R u88 Z2895 88) 120)⟩⟩,⟨⟨(R u10 Z478 10),Z3858,Z7759,(R u10 Z478 10)⟩,⟨(R Z1495 u85 85),(R Z5127 u96 96),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R Z2355 u38 38),Z6514,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3100,Z7068,Z3100,Z3100⟩⟩,⟨⟨Z701,Z4218,Z701,Z701⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5610 u36 36),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2471,Z6778,Z2471,Z2471⟩,⟨Z3258,Z7161,Z3258,Z3258⟩⟩,⟨⟨(R u72 Z821 72),(R Z4552 u96 96),(R u72 Z821 72),(R u72 Z821 72)⟩,⟨(R u101 Z1903 101),Z5986,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2646,Z6873,Z2646,Z2646⟩,⟨Z3456,Z7408,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3519,Z7450,(R u1 Z15 1)⟩,⟨Z909,Z4644,Z909,Z909⟩,⟨(R u37 Z1973 37),(R Z6039 u6 6),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u37 Z2703 37),(R Z6896 u6 6),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3737,(R Z7594 u85 85),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1351,Z4999,Z1351,Z1351⟩,⟨(R u44 Z2224 44),Z6135,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z2939 121),(R Z6997 u6 6),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z570,Z4052,Z7816,Z570⟩,⟨Z1516,(R Z5343 u84 84),Z1516,Z1516⟩,⟨Z2392,Z6690,Z2392,Z2392⟩,⟨Z3158,Z7092,Z3158,Z3158⟩⟩,⟨⟨Z739,(R (R Z4332 u36 36) u86 86),Z739,Z739⟩,⟨(R Z1787 u36 36),(R Z5737 u96 96),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2548,Z6802,Z2548,Z2548⟩,⟨Z3291,Z7318,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3579,Z7480,(R u65 Z31 65)⟩,⟨Z992,Z4726,Z992,Z992⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R Z6064 u6 6),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R (R Z2777 u38 38) u56 56),(R Z6930 u6 6),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),Z3763,Z7694,(R u88 (R u72 Z382 72) 88)⟩,⟨(R u91 Z1388 91),Z5027,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2276,(R Z6242 u85 85),Z2276,Z2276⟩,⟨(R u57 Z2956 57),(R Z7015 u6 6),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z637,Z4112,Z637,Z637⟩,⟨(R (R Z1552 u86 86) u96 96),(R (R Z5457 u86 86) u96 96),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨Z2432,(R Z6729 u6 6),Z2432,Z2432⟩,⟨Z3188,Z7123,Z3188,Z3188⟩⟩,⟨⟨Z771,(R Z4428 u96 96),Z771,Z771⟩,⟨Z1860,(R Z5786 u36 36),Z1860,Z1860⟩,⟨Z2581,Z6834,Z2581,Z2581⟩,⟨Z3327,Z7359,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3620,Z7519,(R u65 Z71 65)⟩,⟨Z1066,Z4934,Z1066,Z1066⟩,⟨Z2112,(R Z6085 u6 6),Z2112,Z2112⟩,⟨(R u120 Z2834 120),(R Z6949 u6 6),(R u120 Z2834 120),(R u120 Z2834 120)⟩⟩,⟨⟨(R u72 Z401 72),Z3820,Z7739,(R u72 Z401 72)⟩,⟨(R u91 Z1430 91),(R Z5063 u36 36),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u101 Z2316 101),Z6346,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7053,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u10 Z672 10),Z4180,(R u10 Z672 10),(R u10 Z672 10)⟩,⟨Z1622,(R (R (R Z5532 u36 36) u87 87) u96 96),Z1622,Z1622⟩,⟨(R u44 Z2448 44),Z6764,(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3210,Z7142,Z3210,Z3210⟩⟩,⟨⟨(R Z799 u8 8),Z4512,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u101 Z1890 101),Z5958,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2601,Z6854,Z2601,Z2601⟩,⟨Z3413,Z7389,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3668,Z7555,(R u65 Z129 65)⟩,⟨(R Z1173 u24 24),(R Z4964 u86 86),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R (R Z2169 u74 74) u108 108),Z6107,(R (R Z2169 u74 74) u108 108),(R (R Z2169 u74 74) u108 108)⟩,⟨(R u120 (R u88 Z2900 88) 120),(R (R Z6968 u6 6) u85 85),(R u120 (R u88 Z2900 88) 120),(R u120 (R u88 Z2900 88) 120)⟩⟩,⟨⟨(R u10 Z483 10),Z3864,Z7766,(R u10 Z483 10)⟩,⟨Z1500,(R Z5142 u96 96),Z1500,Z1500⟩,⟨Z2367,Z6556,Z2367,Z2367⟩,⟨Z3105,Z7073,Z3105,Z3105⟩⟩,⟨⟨Z711,Z4244,Z711,Z711⟩,⟨Z1712,Z5619,Z1712,Z1712⟩,⟨Z2485,Z6783,Z2485,Z2485⟩,⟨Z3263,Z7165,Z3263,Z3263⟩⟩,⟨⟨(R u1 Z842 1),(R Z4564 u36 36),(R u1 Z842 1),(R u1 Z842 1)⟩,⟨(R u101 Z1936 101),Z5998,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2656,Z6877,Z2656,Z2656⟩,⟨Z3469,(R Z7415 u85 85),Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3538,Z7460,(R u65 Z19 65)⟩,⟨(R (R Z931 u84 84) u86 86),Z4664,(R (R Z931 u84 84) u86 86),(R (R Z931 u84 84) u86 86)⟩,⟨(R u101 Z1995 101),(R Z6043 u6 6),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u37 Z2720 37),(R Z6900 u6 6),(R u37 Z2720 37),(R u37 Z2720 37)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3742,(R Z7607 u85 85),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1358 u74 74),(R Z5005 u96 96),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u44 Z2230 44),Z6146,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2943 121),(R Z7001 u6 6),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u44 (R u10 Z580 10) 44),Z4072,Z7836,(R u44 (R u10 Z580 10) 44)⟩,⟨Z1520,(R (R Z5379 u36 36) u84 84),Z1520,Z1520⟩,⟨Z2403,(R Z6715 u6 6),Z2403,Z2403⟩,⟨Z3167,(R Z7098 u85 85),Z3167,Z3167⟩⟩,⟨⟨Z750,(R Z4360 u86 86),Z750,Z750⟩,⟨Z1813,(R Z5766 u36 36),Z1813,Z1813⟩,⟨Z2556,(R Z6808 u85 85),Z2556,Z2556⟩,⟨(R u120 Z3298 120),(R Z7324 u85 85),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩⟩,⟨⟨⟨Z35,Z3594,Z7484,Z35⟩,⟨Z1005,(R Z4906 u86 86),Z1005,Z1005⟩,⟨(R u120 (R u72 Z2056 72) 120),(R Z6068 u6 6),(R u120 (R u72 Z2056 72) 120),(R u120 (R u72 Z2056 72) 120)⟩,⟨(R u120 Z2781 120),(R Z6935 u6 6),(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨(R u72 Z386 72),Z3775,Z7703,(R u72 Z386 72)⟩,⟨(R u91 Z1393 91),Z5034,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u37 Z2285 37),Z6274,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2976 121),(R Z7025 u6 6),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z643,Z4122,Z643,Z643⟩,⟨(R u27 Z1560 27),(R (R Z5466 u36 36) u86 86),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u44 Z2436 44),Z6734,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3196,Z7127,Z3196,Z3196⟩⟩,⟨⟨Z775,Z4448,Z775,Z775⟩,⟨(R Z1868 u108 108),Z5793,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2586,Z6838,Z2586,Z2586⟩,⟨Z3352,Z7366,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3637,Z7526,(R u1 Z90 1)⟩,⟨Z1102,(R (R Z4942 u36 36) u84 84),Z1102,Z1102⟩,⟨(R u44 Z2129 44),(R Z6089 u6 6),(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨(R Z2858 u87 87),(R Z6954 u6 6),(R Z2858 u87 87),(R Z2858 u87 87)⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z3825,Z7745,(R u10 (R u1 Z415 1) 10)⟩,⟨Z1455,(R Z5090 u86 86),Z1455,Z1455⟩,⟨Z2329,Z6392,Z2329,Z2329⟩,⟨Z3052,Z7058,Z3052,Z3052⟩⟩,⟨⟨(R u10 Z678 10),(R Z4196 u86 86),(R u10 Z678 10),(R u10 Z678 10)⟩,⟨Z1629,(R Z5569 u87 87),Z1629,Z1629⟩,⟨(R u44 Z2452 44),Z6769,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3225,Z7147,Z3225,Z3225⟩⟩,⟨⟨(R Z803 u8 8),(R Z4526 u96 96),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u101 Z1894 101),Z5968,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2621,Z6859,Z2621,Z2621⟩,⟨Z3420,Z7396,Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z149,Z3691,Z7562,Z149⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4979,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u44 Z2175 44),Z6113,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u120 (R u88 Z2905 88) 120),(R Z6983 u6 6),(R u120 (R u88 Z2905 88) 120),(R u120 (R u88 Z2905 88) 120)⟩⟩,⟨⟨(R u27 Z518 27),Z3874,Z7785,(R u27 Z518 27)⟩,⟨Z1504,(R Z5154 u36 36),Z1504,Z1504⟩,⟨Z2371,Z6590,Z2371,Z2371⟩,⟨(R u57 Z3117 57),Z7078,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R Z718 u74 74),(R (R Z4272 u84 84) u96 96),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R Z1737 u38 38),(R Z5656 u96 96),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u57 Z2499 57),Z6788,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3268,Z7170,Z3268,Z3268⟩⟩,⟨⟨(R Z878 u85 85),(R Z4580 u36 36),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u101 Z1940 101),Z6007,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R (R Z2672 u36 36) u56 56),Z6881,(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩,⟨Z3473,(R Z7422 u85 85),Z3473,Z3473⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3495,Z7440,(R u1 Z5 1)⟩,⟨Z898,Z4596,Z898,Z898⟩,⟨(R u37 Z1960 37),Z6021,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u120 Z2678 120),(R Z6887 u6 6),(R u120 Z2678 120),(R u120 Z2678 120)⟩⟩,⟨⟨(R (R Z167 u8 8) u36 36),Z3718,(R Z7579 u85 85),(R (R Z167 u8 8) u36 36)⟩,⟨Z1307,Z4988,Z1307,Z1307⟩,⟨Z2207,(R Z6120 u85 85),Z2207,Z2207⟩,⟨(R u121 Z2932 121),(R Z6989 u6 6),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u91 Z546 91),Z3883,Z7804,(R u91 Z546 91)⟩,⟨Z1509,(R Z5248 u36 36),Z1509,Z1509⟩,⟨Z2378,Z6626,Z2378,Z2378⟩,⟨(R u121 Z3137 121),Z7084,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z725,(R Z4304 u84 84),Z725,Z725⟩,⟨Z1759,Z5690,Z1759,Z1759⟩,⟨(R u121 Z2525 121),(R Z6793 u85 85),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3277,Z7304,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3566,Z7466,(R u65 Z24 65)⟩,⟨Z936,Z4684,Z936,Z936⟩,⟨(R u101 Z2000 101),(R (R Z6049 u6 6) u85 85),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u101 Z2740 101),(R Z6922 u6 6),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R Z323 u8 8),Z3749,(R Z7620 u85 85),(R Z323 u8 8)⟩,⟨(R u91 Z1380 91),(R Z5016 u36 36),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u44 Z2242 44),Z6158,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u57 Z2949 57),(R Z7007 u6 6),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z4092,Z7841,(R (R Z613 u74 74) u108 108)⟩,⟨Z1533,(R Z5434 u86 86),Z1533,Z1533⟩,⟨Z2415,(R Z6721 u6 6),Z2415,Z2415⟩,⟨Z3173,(R Z7104 u85 85),Z3173,Z3173⟩⟩,⟨⟨Z760,(R Z4390 u87 87),Z760,Z760⟩,⟨Z1847,(R Z5772 u36 36),Z1847,Z1847⟩,⟨Z2563,(R Z6814 u85 85),Z2563,Z2563⟩,⟨(R Z3313 u96 96),Z7345,(R Z3313 u96 96),(R Z3313 u96 96)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3601,(R Z7491 u85 85),(R u10 (R u1 Z44 1) 10)⟩,⟨(R Z1014 u24 24),Z4912,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u57 Z2083 57),(R Z6077 u6 6),(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨Z2806,(R Z6941 u6 6),Z2806,Z2806⟩⟩,⟨⟨(R u72 Z392 72),Z3799,Z7710,(R u72 Z392 72)⟩,⟨(R u27 Z1399 27),Z5041,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u37 Z2296 37),Z6318,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 Z2981 121),(R Z7030 u6 6),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z656,(R Z4148 u96 96),Z656,Z656⟩,⟨(R u27 Z1571 27),(R Z5492 u86 86),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u44 Z2441 44),Z6740,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3202,Z7133,Z3202,Z3202⟩⟩,⟨⟨Z783,(R Z4475 u36 36),Z783,Z783⟩,⟨(R u37 Z1880 37),Z5852,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2591,Z6845,Z2591,Z2591⟩,⟨Z3382,Z7373,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3647,Z7540,(R u1 Z101 1)⟩,⟨Z1162,(R Z4953 u86 86),Z1162,Z1162⟩,⟨Z2148,(R Z6094 u6 6),Z2148,Z2148⟩,⟨(R u120 (R u88 Z2892 88) 120),(R (R Z6960 u6 6) u85 85),(R u120 (R u88 Z2892 88) 120),(R u120 (R u88 Z2892 88) 120)⟩⟩,⟨⟨(R u10 Z471 10),Z3840,Z7756,(R u10 Z471 10)⟩,⟨Z1476,(R Z5117 u36 36),Z1476,Z1476⟩,⟨(R Z2351 u38 38),Z6502,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u44 Z3072 44),Z7064,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨(R u10 Z690 10),Z4208,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5603 u96 96),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2464,Z6775,Z2464,Z2464⟩,⟨Z3245,Z7158,Z3245,Z3245⟩⟩,⟨⟨(R u72 Z814 72),(R Z4544 u96 96),(R u72 Z814 72),(R u72 Z814 72)⟩,⟨(R u101 Z1899 101),Z5974,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2639,Z6870,Z2639,Z2639⟩,⟨Z3446,Z7405,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3512,Z7445,(R u1 Z10 1)⟩,⟨Z906,Z4620,Z906,Z906⟩,⟨(R u37 Z1970 37),(R Z6032 u6 6),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u120 Z2690 120),(R Z6892 u6 6),(R u120 Z2690 120),(R u120 Z2690 120)⟩⟩,⟨⟨(R u72 Z185 72),Z3727,(R Z7591 u85 85),(R u72 Z185 72)⟩,⟨(R u10 Z1327 10),Z4993,(R u10 Z1327 10),(R u10 Z1327 10)⟩,⟨(R Z2220 u108 108),Z6130,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2936 121),(R Z6993 u6 6),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u91 Z555 91),Z3890,Z7811,(R u91 Z555 91)⟩,⟨Z1513,(R (R Z5321 u84 84) u86 86),Z1513,Z1513⟩,⟨Z2382,Z6676,Z2382,Z2382⟩,⟨(R u121 Z3149 121),Z7089,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z729,(R Z4320 u86 86),Z729,Z729⟩,⟨Z1763,(R (R Z5716 u36 36) u96 96),Z1763,Z1763⟩,⟨Z2541,Z6798,Z2541,Z2541⟩,⟨(R Z3288 u56 56),Z7312,(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3574,Z7476,(R u65 Z28 65)⟩,⟨(R u27 Z954 27),Z4704,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R Z6061 u6 6),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2771,(R Z6927 u6 6),Z2771,Z2771⟩⟩,⟨⟨(R Z352 u87 87),Z3754,Z7689,(R Z352 u87 87)⟩,⟨(R u91 Z1384 91),Z5021,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u44 (R Z2247 u36 36) 44),Z6162,(R u44 (R Z2247 u36 36) 44),(R u44 (R Z2247 u36 36) 44)⟩,⟨(R u57 Z2953 57),(R Z7012 u6 6),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z618,Z4100,Z618,Z618⟩,⟨(R Z1549 u96 96),(R (R Z5443 u86 86) u96 96),(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨Z2429,(R Z6726 u6 6),Z2429,Z2429⟩,⟨Z3178,Z7119,Z3178,Z3178⟩⟩,⟨⟨Z766,(R Z4412 u87 87),Z766,Z766⟩,⟨Z1854,(R Z5778 u36 36),Z1854,Z1854⟩,⟨Z2573,Z6830,Z2573,Z2573⟩,⟨Z3323,Z7353,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3615,Z7512,(R u65 Z65 65)⟩,⟨Z1051,(R Z4922 u86 86),Z1051,Z1051⟩,⟨(R u121 Z2100 121),(R Z6082 u6 6),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R Z2829 u56 56),(R Z6945 u6 6),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u88 (R u72 Z396 72) 88),Z3814,Z7735,(R u88 (R u72 Z396 72) 88)⟩,⟨(R u27 Z1404 27),Z5054,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u101 Z2310 101),Z6341,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7034 u6 6),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z669,Z4160,Z669,Z669⟩,⟨(R u91 Z1598 91),(R Z5507 u86 86),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2445,Z6745,Z2445,Z2445⟩,⟨Z3206,Z7137,Z3206,Z3206⟩⟩,⟨⟨Z793,Z4504,Z793,Z793⟩,⟨(R u37 Z1885 37),(R Z5955 u6 6),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2595,Z6850,Z2595,Z2595⟩,⟨Z3388,Z7384,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3663,Z7552,(R u65 Z125 65)⟩,⟨Z1168,(R Z4959 u86 86),Z1168,Z1168⟩,⟨(R (R Z2166 u74 74) u108 108),(R Z6100 u6 6),(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,⟨(R u120 Z2896 120),(R (R Z6965 u6 6) u85 85),(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨(R u10 Z480 10),Z3859,Z7760,(R u10 Z480 10)⟩,⟨Z1496,Z5129,Z1496,Z1496⟩,⟨Z2356,Z6536,Z2356,Z2356⟩,⟨(R Z3101 u108 108),(R Z7069 u85 85),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z705,Z4220,Z705,Z705⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5612 u36 36),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2475,Z6779,Z2475,Z2475⟩,⟨Z3259,Z7162,Z3259,Z3259⟩⟩,⟨⟨(R Z826 u96 96),(R Z4556 u36 36),(R Z826 u96 96),(R Z826 u96 96)⟩,⟨(R u101 Z1904 101),Z5987,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2647,Z6874,Z2647,Z2647⟩,⟨Z3460,Z7409,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3521,Z7451,(R u1 Z16 1)⟩,⟨Z918,Z4652,Z918,Z918⟩,⟨(R u37 Z1974 37),(R Z6040 u6 6),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u37 Z2710 37),(R Z6897 u6 6),(R u37 Z2710 37),(R u37 Z2710 37)⟩⟩,⟨⟨(R u37 (R u1 Z213 1) 37),Z3738,(R Z7599 u85 85),(R u37 (R u1 Z213 1) 37)⟩,⟨Z1355,Z5000,Z1355,Z1355⟩,⟨(R u44 Z2226 44),Z6138,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2940 121),(R Z6998 u6 6),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u10 Z576 10),Z4054,Z7817,(R u10 Z576 10)⟩,⟨Z1517,(R (R Z5375 u36 36) u84 84),Z1517,Z1517⟩,⟨Z2394,Z6692,Z2394,Z2394⟩,⟨Z3160,Z7093,Z3160,Z3160⟩⟩,⟨⟨Z742,(R Z4348 u86 86),Z742,Z742⟩,⟨(R Z1788 u36 36),(R Z5760 u36 36),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2552,Z6803,Z2552,Z2552⟩,⟨(R u120 Z3292 120),Z7319,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3589,Z7481,(R u65 Z32 65)⟩,⟨Z999,Z4728,Z999,Z999⟩,⟨(R u72 Z2046 72),(R Z6065 u6 6),(R u72 Z2046 72),(R u72 Z2046 72)⟩,⟨(R Z2778 u38 38),(R Z6931 u6 6),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u72 Z383 72),Z3765,Z7695,(R u72 Z383 72)⟩,⟨(R u91 Z1389 91),Z5028,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u37 Z2278 37),Z6254,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2973 121),(R Z7022 u6 6),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z639,Z4115,Z639,Z639⟩,⟨(R u27 Z1554 27),(R (R Z5461 u86 86) u96 96),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2433,(R Z6730 u6 6),Z2433,Z2433⟩,⟨Z3192,Z7124,Z3192,Z3192⟩⟩,⟨⟨Z772,(R Z4432 u36 36),Z772,Z772⟩,⟨(R Z1865 u108 108),(R Z5787 u36 36),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2583,Z6835,Z2583,Z2583⟩,⟨Z3339,Z7360,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3632,Z7522,(R Z87 u74 74)⟩,⟨Z1067,(R (R Z4937 u84 84) u86 86),Z1067,Z1067⟩,⟨Z2117,(R Z6086 u6 6),Z2117,Z2117⟩,⟨(R u120 Z2837 120),(R Z6950 u6 6),(R u120 Z2837 120),(R u120 Z2837 120)⟩⟩,⟨⟨Z406,Z3822,Z7740,Z406⟩,⟨(R (R Z1446 u84 84) u96 96),Z5066,(R (R Z1446 u84 84) u96 96),(R (R Z1446 u84 84) u96 96)⟩,⟨(R u101 Z2317 101),Z6362,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7054,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z674,Z4184,Z674,Z674⟩,⟨Z1625,(R (R Z5544 u36 36) u87 87),Z1625,Z1625⟩,⟨Z2449,Z6765,Z2449,Z2449⟩,⟨Z3211,Z7143,Z3211,Z3211⟩⟩,⟨⟨Z800,(R (R Z4516 u36 36) u96 96),Z800,Z800⟩,⟨(R u101 Z1891 101),Z5959,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2604,Z6855,Z2604,Z2604⟩,⟨Z3415,Z7392,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3670,Z7556,(R u65 Z130 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z4969 u36 36) u87 87),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2170,Z6108,Z2170,Z2170⟩,⟨(R u120 (R u88 Z2901 88) 120),(R (R Z6969 u6 6) u85 85),(R u120 (R u88 Z2901 88) 120),(R u120 (R u88 Z2901 88) 120)⟩⟩,⟨⟨(R u10 Z484 10),Z3866,Z7767,(R u10 Z484 10)⟩,⟨Z1501,(R Z5149 u36 36),Z1501,Z1501⟩,⟨Z2368,Z6561,Z2368,Z2368⟩,⟨(R u57 Z3106 57),Z7074,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z712,Z4248,Z712,Z712⟩,⟨(R (R Z1733 u36 36) u38 38),Z5625,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R Z2486 u108 108),Z6784,(R Z2486 u108 108),(R Z2486 u108 108)⟩,⟨Z3264,Z7167,Z3264,Z3264⟩⟩,⟨⟨(R u1 Z849 1),(R Z4568 u36 36),(R u1 Z849 1),(R u1 Z849 1)⟩,⟨(R u101 Z1937 101),Z6000,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2662,Z6878,Z2662,Z2662⟩,⟨Z3470,(R Z7417 u85 85),Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3539,Z7462,(R u65 Z20 65)⟩,⟨(R (R Z932 u84 84) u86 86),Z4668,(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨(R u101 Z1996 101),(R Z6045 u6 6),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u101 Z2729 101),(R Z6917 u6 6),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u72 Z284 72),Z3743,(R Z7608 u85 85),(R u72 Z284 72)⟩,⟨(R u27 Z1363 27),(R Z5012 u36 36),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u44 Z2233 44),Z6148,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2944 121),(R Z7003 u6 6),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z582,Z4075,Z7837,Z582⟩,⟨Z1521,(R (R Z5381 u36 36) u84 84),Z1521,Z1521⟩,⟨Z2404,(R Z6716 u6 6),Z2404,Z2404⟩,⟨Z3168,(R Z7099 u85 85),Z3168,Z3168⟩⟩,⟨⟨Z751,(R Z4364 u86 86),Z751,Z751⟩,⟨Z1814,(R Z5767 u36 36),Z1814,Z1814⟩,⟨Z2557,(R Z6809 u85 85),Z2557,Z2557⟩,⟨(R u120 Z3301 120),(R Z7328 u85 85),(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3595,Z7485,(R u10 (R u1 Z37 1) 10)⟩,⟨Z1009,Z4908,Z1009,Z1009⟩,⟨(R u120 (R u72 Z2057 72) 120),(R Z6069 u6 6),(R u120 (R u72 Z2057 72) 120),(R u120 (R u72 Z2057 72) 120)⟩,⟨Z2784,(R Z6936 u6 6),Z2784,Z2784⟩⟩,⟨⟨(R u88 (R u72 Z387 72) 88),Z3776,Z7706,(R u88 (R u72 Z387 72) 88)⟩,⟨Z1394,Z5035,Z1394,Z1394⟩,⟨(R u37 Z2287 37),Z6284,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u121 Z2977 121),(R Z7026 u6 6),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z644,Z4124,Z644,Z644⟩,⟨(R u27 Z1564 27),(R (R Z5467 u36 36) u86 86),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2437,(R Z6735 u85 85),Z2437,Z2437⟩,⟨Z3197,Z7128,Z3197,Z3197⟩⟩,⟨⟨Z777,Z4460,Z777,Z777⟩,⟨(R Z1869 u108 108),Z5799,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2587,Z6840,Z2587,Z2587⟩,⟨Z3353,Z7367,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3639,Z7528,(R u1 Z91 1)⟩,⟨Z1104,(R Z4946 u84 84),Z1104,Z1104⟩,⟨(R u44 (R u10 Z2130 10) 44),(R Z6090 u6 6),(R u44 (R u10 Z2130 10) 44),(R u44 (R u10 Z2130 10) 44)⟩,⟨(R u120 Z2886 120),(R Z6955 u6 6),(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨(R u65 Z443 65),Z3830,Z7746,(R u65 Z443 65)⟩,⟨Z1461,(R (R Z5091 u86 86) u96 96),Z1461,Z1461⟩,⟨Z2335,(R Z6418 u85 85),Z2335,Z2335⟩,⟨(R u44 Z3064 44),Z7059,(R u44 Z3064 44),(R u44 Z3064 44)⟩⟩,⟨⟨Z681,Z4202,Z681,Z681⟩,⟨(R Z1630 u24 24),(R Z5587 u96 96),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u44 Z2453 44),Z6770,(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3231,Z7148,Z3231,Z3231⟩⟩,⟨⟨Z807,(R Z4528 u96 96),Z807,Z807⟩,⟨(R u101 Z1895 101),Z5969,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2623,Z6860,Z2623,Z2623⟩,⟨Z3427,(R Z7398 u85 85),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3692,Z7563,(R Z162 u8 8)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4980 u96 96),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u44 Z2177 44),Z6114,(R u44 Z2177 44),(R u44 Z2177 44)⟩,⟨(R u120 Z2906 120),(R Z6984 u6 6),(R u120 Z2906 120),(R u120 Z2906 120)⟩⟩,⟨⟨(R u27 Z531 27),Z3875,Z7786,(R u27 Z531 27)⟩,⟨Z1505,(R Z5156 u36 36),Z1505,Z1505⟩,⟨Z2374,Z6600,Z2374,Z2374⟩,⟨(R u57 Z3118 57),Z7079,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z719 u74 74),(R (R Z4276 u36 36) u84 84),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1752,(R Z5661 u96 96),Z1752,Z1752⟩,⟨Z2511,Z6789,Z2511,Z2511⟩,⟨Z3270,Z7171,Z3270,Z3270⟩⟩,⟨⟨Z883,(R Z4584 u36 36),Z883,Z883⟩,⟨(R u101 Z1941 101),Z6010,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R (R Z2673 u36 36) u56 56),Z6882,(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩,⟨Z3475,Z7434,Z3475,Z3475⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3496,Z7441,(R u1 Z6 1)⟩,⟨Z901,Z4600,Z901,Z901⟩,⟨(R u37 Z1961 37),(R Z6029 u6 6),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u120 Z2679 120),(R (R Z6888 u6 6) u85 85),(R u120 Z2679 120),(R u120 Z2679 120)⟩⟩,⟨⟨(R u72 Z174 72),Z3724,(R Z7580 u85 85),(R u72 Z174 72)⟩,⟨(R u10 Z1319 10),Z4989,(R u10 Z1319 10),(R u10 Z1319 10)⟩,⟨Z2214,Z6126,Z2214,Z2214⟩,⟨(R u121 Z2933 121),(R Z6990 u6 6),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u91 Z548 91),Z3884,Z7805,(R u91 Z548 91)⟩,⟨Z1510,(R Z5269 u36 36),Z1510,Z1510⟩,⟨Z2379,Z6654,Z2379,Z2379⟩,⟨(R u121 Z3138 121),Z7085,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z726,(R Z4308 u84 84),Z726,Z726⟩,⟨Z1760,Z5691,Z1760,Z1760⟩,⟨(R u121 Z2529 121),Z6795,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3280,Z7309,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3568,Z7467,(R u65 Z25 65)⟩,⟨(R u27 Z941 27),Z4688,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z2011,(R (R Z6050 u6 6) u85 85),Z2011,Z2011⟩,⟨(R Z2748 u85 85),(R Z6923 u6 6),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R Z324 u8 8),Z3750,(R Z7622 u85 85),(R Z324 u8 8)⟩,⟨(R u91 Z1381 91),(R Z5018 u36 36),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u44 (R Z2244 u36 36) 44),Z6159,(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨(R u57 Z2950 57),(R Z7008 u6 6),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z4093,Z7843,(R (R Z614 u74 74) u108 108)⟩,⟨Z1545,(R Z5436 u86 86),Z1545,Z1545⟩,⟨Z2418,(R Z6722 u6 6),Z2418,Z2418⟩,⟨Z3174,(R Z7105 u85 85),Z3174,Z3174⟩⟩,⟨⟨Z761,(R Z4394 u87 87),Z761,Z761⟩,⟨Z1848,(R Z5773 u36 36),Z1848,Z1848⟩,⟨Z2565,(R Z6815 u85 85),Z2565,Z2565⟩,⟨Z3317,Z7349,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3604,(R Z7493 u85 85),(R u1 Z45 1)⟩,⟨Z1043,Z4914,Z1043,Z1043⟩,⟨Z2086,(R Z6078 u6 6),Z2086,Z2086⟩,⟨Z2821,(R Z6942 u6 6),Z2821,Z2821⟩⟩,⟨⟨(R u88 (R u72 Z393 72) 88),Z3810,Z7720,(R u88 (R u72 Z393 72) 88)⟩,⟨(R u27 Z1401 27),Z5042,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2299,Z6320,Z2299,Z2299⟩,⟨(R u121 Z2982 121),(R Z7031 u6 6),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z665,(R Z4150 u36 36),Z665,Z665⟩,⟨(R u27 Z1572 27),(R Z5494 u86 86),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u44 Z2442 44),Z6742,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3203,Z7134,Z3203,Z3203⟩⟩,⟨⟨Z784,Z4480,Z784,Z784⟩,⟨(R u37 Z1881 37),(R Z5878 u6 6),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2592,Z6846,Z2592,Z2592⟩,⟨Z3384,Z7374,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3649,Z7542,(R u1 Z103 1)⟩,⟨Z1163,(R Z4954 u86 86),Z1163,Z1163⟩,⟨Z2160,(R Z6095 u6 6),Z2160,Z2160⟩,⟨(R u120 Z2893 120),(R (R Z6961 u6 6) u85 85),(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨(R u10 Z472 10),Z3841,Z7757,(R u10 Z472 10)⟩,⟨Z1483,Z5118,Z1483,Z1483⟩,⟨(R Z2353 u38 38),Z6503,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3074,Z7065,Z3074,Z3074⟩⟩,⟨⟨(R Z695 u6 6),(R Z4212 u96 96),(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z5606 u96 96),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2465,Z6776,Z2465,Z2465⟩,⟨Z3251,Z7159,Z3251,Z3251⟩⟩,⟨⟨Z816,(R Z4548 u96 96),Z816,Z816⟩,⟨(R u101 Z1901 101),(R Z5978 u85 85),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2641,Z6871,Z2641,Z2641⟩,⟨Z3447,Z7406,Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3515,Z7447,(R u1 Z11 1)⟩,⟨Z907,Z4624,Z907,Z907⟩,⟨(R u37 Z1971 37),(R Z6037 u6 6),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R Z2697 u84 84),(R Z6893 u6 6),(R Z2697 u84 84),(R Z2697 u84 84)⟩⟩,⟨⟨(R Z191 u84 84),Z3729,(R Z7592 u85 85),(R Z191 u84 84)⟩,⟨Z1329,Z4994,Z1329,Z1329⟩,⟨(R Z2221 u108 108),Z6131,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2937 121),(R Z6995 u6 6),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u91 Z557 91),Z3891,Z7812,(R u91 Z557 91)⟩,⟨Z1514,(R (R Z5322 u84 84) u86 86),Z1514,Z1514⟩,⟨Z2388,Z6678,Z2388,Z2388⟩,⟨(R u121 Z3150 121),Z7090,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z732,(R Z4324 u86 86),Z732,Z732⟩,⟨Z1765,(R Z5735 u96 96),Z1765,Z1765⟩,⟨Z2542,Z6800,Z2542,Z2542⟩,⟨(R Z3289 u56 56),Z7315,(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3575,Z7477,(R u65 Z29 65)⟩,⟨(R u91 Z977 91),Z4708,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R Z6062 u6 6),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R (R Z2774 u38 38) u56 56),(R Z6928 u6 6),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R u72 Z380 72),Z3756,Z7691,(R u72 Z380 72)⟩,⟨(R u91 Z1385 91),Z5022,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u44 (R Z2248 u36 36) 44),Z6163,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨(R u57 Z2954 57),(R Z7013 u6 6),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z621,Z4102,Z621,Z621⟩,⟨(R (R Z1550 u86 86) u96 96),(R (R Z5444 u36 36) u86 86),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨Z2430,(R Z6727 u6 6),Z2430,Z2430⟩,⟨Z3180,Z7120,Z3180,Z3180⟩⟩,⟨⟨Z768,(R Z4416 u87 87),Z768,Z768⟩,⟨Z1856,(R Z5780 u36 36),Z1856,Z1856⟩,⟨Z2577,Z6831,Z2577,Z2577⟩,⟨Z3325,Z7354,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3616,Z7514,(R u65 Z67 65)⟩,⟨Z1063,Z4925,Z1063,Z1063⟩,⟨(R u121 Z2102 121),(R Z6083 u6 6),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R Z2830 u56 56),(R (R Z6946 u6 6) u85 85),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u88 (R u72 Z398 72) 88),Z3816,Z7737,(R u88 (R u72 Z398 72) 88)⟩,⟨(R u91 Z1423 91),Z5055,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u101 Z2311 101),Z6342,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7035 u6 6),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z670,Z4164,Z670,Z670⟩,⟨Z1616,(R Z5508 u86 86),Z1616,Z1616⟩,⟨(R u44 Z2446 44),Z6746,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3208,Z7139,Z3208,Z3208⟩⟩,⟨⟨Z796,Z4506,Z796,Z796⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z5956 u6 6),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2597,Z6851,Z2597,Z2597⟩,⟨Z3390,Z7387,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3665,Z7553,(R u65 Z126 65)⟩,⟨(R Z1169 u24 24),(R Z4960 u86 86),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R (R Z2167 u74 74) u108 108),Z6105,(R (R Z2167 u74 74) u108 108),(R (R Z2167 u74 74) u108 108)⟩,⟨(R u120 (R u88 Z2898 88) 120),(R (R Z6966 u6 6) u85 85),(R u120 (R u88 Z2898 88) 120),(R u120 (R u88 Z2898 88) 120)⟩⟩,⟨⟨(R u10 Z481 10),Z3860,Z7763,(R u10 Z481 10)⟩,⟨(R Z1498 u85 85),(R Z5139 u96 96),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2362,Z6538,Z2362,Z2362⟩,⟨(R Z3102 u108 108),Z7071,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z706,Z4226,Z706,Z706⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5616 u36 36),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2477,(R Z6780 u85 85),Z2477,Z2477⟩,⟨Z3260,Z7163,Z3260,Z3260⟩⟩,⟨⟨Z830,(R Z4560 u36 36),Z830,Z830⟩,⟨(R u101 Z1932 101),Z5990,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨Z2649,Z6875,Z2649,Z2649⟩,⟨Z3463,(R Z7412 u85 85),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3524,Z7452,(R u1 Z17 1)⟩,⟨Z929,Z4656,Z929,Z929⟩,⟨(R u101 Z1985 101),(R Z6041 u6 6),(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u37 Z2714 37),(R Z6898 u6 6),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3739,(R Z7602 u85 85),(R u101 (R u65 Z227 65) 101)⟩,⟨(R Z1356 u74 74),(R (R Z5002 u36 36) u96 96),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u44 Z2227 44),Z6140,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2941 121),(R Z6999 u6 6),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u10 Z577 10),(R Z4066 u87 87),Z7833,(R u10 Z577 10)⟩,⟨Z1518,(R (R Z5376 u36 36) u84 84),Z1518,Z1518⟩,⟨Z2395,Z6708,Z2395,Z2395⟩,⟨Z3161,(R Z7096 u85 85),Z3161,Z3161⟩⟩,⟨⟨Z744,(R Z4352 u86 86),Z744,Z744⟩,⟨Z1799,(R Z5761 u36 36),Z1799,Z1799⟩,⟨Z2553,Z6804,Z2553,Z2553⟩,⟨Z3293,(R Z7322 u85 85),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3591,Z7482,(R u65 Z33 65)⟩,⟨Z1003,Z4732,Z1003,Z1003⟩,⟨(R u120 Z2054 120),(R Z6066 u6 6),(R u120 Z2054 120),(R u120 Z2054 120)⟩,⟨(R (R Z2779 u38 38) u56 56),(R Z6932 u6 6),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨(R u72 Z384 72),Z3767,Z7696,(R u72 Z384 72)⟩,⟨(R u91 Z1390 91),Z5029,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u37 Z2281 37),Z6263,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z2974 121),(R Z7023 u6 6),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z640,Z4116,Z640,Z640⟩,⟨(R u27 Z1558 27),(R (R Z5462 u86 86) u96 96),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2434,Z6732,Z2434,Z2434⟩,⟨Z3193,Z7125,Z3193,Z3193⟩⟩,⟨⟨Z773,Z4436,Z773,Z773⟩,⟨(R Z1866 u108 108),(R Z5788 u36 36),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2584,Z6836,Z2584,Z2584⟩,⟨Z3341,Z7361,Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z88,Z3633,Z7523,Z88⟩,⟨Z1068,(R (R Z4938 u84 84) u87 87),Z1068,Z1068⟩,⟨(R u44 (R u10 Z2121 10) 44),(R Z6087 u6 6),(R u44 (R u10 Z2121 10) 44),(R u44 (R u10 Z2121 10) 44)⟩,⟨(R u120 Z2840 120),(R Z6951 u6 6),(R u120 Z2840 120),(R u120 Z2840 120)⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z3823,Z7742,(R u10 (R u1 Z408 1) 10)⟩,⟨Z1447,(R (R Z5078 u36 36) u84 84),Z1447,Z1447⟩,⟨(R u101 Z2320 101),Z6364,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7055 u85 85),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z675,Z4188,Z675,Z675⟩,⟨(R Z1627 u24 24),(R (R Z5548 u36 36) u87 87),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2450,(R Z6766 u85 85),Z2450,Z2450⟩,⟨Z3219,Z7144,Z3219,Z3219⟩⟩,⟨⟨(R Z801 u8 8),(R Z4520 u96 96),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u101 Z1892 101),Z5965,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2606,Z6857,Z2606,Z2606⟩,⟨Z3417,Z7393,Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z139,Z3689,Z7557,Z139⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z4972 u87 87),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u44 Z2171 44),Z6110,(R u44 Z2171 44),(R u44 Z2171 44)⟩,⟨(R u120 (R u88 Z2903 88) 120),(R (R Z6970 u6 6) u85 85),(R u120 (R u88 Z2903 88) 120),(R u120 (R u88 Z2903 88) 120)⟩⟩,⟨⟨(R u10 Z485 10),Z3868,Z7775,(R u10 Z485 10)⟩,⟨Z1502,(R Z5150 u36 36),Z1502,Z1502⟩,⟨Z2369,Z6564,Z2369,Z2369⟩,⟨(R u57 Z3111 57),Z7076,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z713,(R (R Z4256 u84 84) u86 86),Z713,Z713⟩,⟨(R (R Z1734 u36 36) u38 38),Z5635,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R Z2487 u108 108),Z6785,(R Z2487 u108 108),(R Z2487 u108 108)⟩,⟨Z3265,Z7168,Z3265,Z3265⟩⟩,⟨⟨(R u65 Z859 65),(R Z4572 u36 36),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u101 Z1938 101),Z6005,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R (R Z2668 u36 36) u56 56),Z6879,(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩,⟨Z3471,(R Z7419 u85 85),Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3540,Z7463,(R u65 Z21 65)⟩,⟨(R Z933 u84 84),Z4670,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u101 Z1997 101),(R Z6046 u6 6),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u101 Z2732 101),(R Z6918 u6 6),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R Z298 u86 86),Z3745,(R Z7609 u85 85),(R Z298 u86 86)⟩,⟨(R u27 Z1377 27),(R Z5013 u36 36),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u44 Z2235 44),Z6149,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2945 121),(R Z7004 u6 6),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u44 Z583 44),(R Z4080 u96 96),Z7838,(R u44 Z583 44)⟩,⟨Z1524,(R Z5431 u86 86),Z1524,Z1524⟩,⟨Z2406,(R Z6717 u6 6),Z2406,Z2406⟩,⟨Z3169,(R Z7101 u85 85),Z3169,Z3169⟩⟩,⟨⟨Z753,(R Z4368 u86 86),Z753,Z753⟩,⟨Z1815,(R Z5768 u36 36),Z1815,Z1815⟩,⟨Z2558,(R Z6810 u85 85),Z2558,Z2558⟩,⟨Z3302,(R Z7329 u85 85),Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3596,Z7486,(R u1 Z38 1)⟩,⟨(R Z1010 u24 24),Z4909,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z2064,(R Z6070 u6 6),Z2064,Z2064⟩,⟨(R u120 Z2790 120),(R Z6937 u6 6),(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨(R u88 (R u72 Z389 72) 88),Z3786,Z7707,(R u88 (R u72 Z389 72) 88)⟩,⟨(R u27 Z1395 27),Z5036,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u37 Z2290 37),Z6286,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z2978 121),(R Z7027 u6 6),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z645,(R Z4128 u84 84),Z645,Z645⟩,⟨(R u27 Z1565 27),(R (R Z5468 u36 36) u86 86),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2438,Z6737,Z2438,Z2438⟩,⟨Z3198,Z7129,Z3198,Z3198⟩⟩,⟨⟨Z778,Z4464,Z778,Z778⟩,⟨(R Z1870 u108 108),Z5820,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2588,Z6842,Z2588,Z2588⟩,⟨Z3355,Z7368,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3641,Z7529,(R u1 Z92 1)⟩,⟨Z1113,(R Z4947 u84 84),Z1113,Z1113⟩,⟨(R u44 (R u10 Z2132 10) 44),(R Z6091 u6 6),(R u44 (R u10 Z2132 10) 44),(R u44 (R u10 Z2132 10) 44)⟩,⟨(R u120 Z2887 120),(R Z6956 u6 6),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R u65 Z450 65),Z3833,Z7747,(R u65 Z450 65)⟩,⟨Z1467,(R Z5113 u87 87),Z1467,Z1467⟩,⟨Z2339,(R Z6426 u85 85),Z2339,Z2339⟩,⟨(R u44 Z3066 44),Z7060,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R u10 Z683 10),Z4204,(R u10 Z683 10),(R u10 Z683 10)⟩,⟨(R Z1631 u24 24),Z5591,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u44 Z2454 44),Z6771,(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3234,Z7149,Z3234,Z3234⟩⟩,⟨⟨(R u72 Z808 72),(R Z4532 u96 96),(R u72 Z808 72),(R u72 Z808 72)⟩,⟨(R u101 Z1896 101),Z5970,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2626,Z6861,Z2626,Z2626⟩,⟨Z3441,Z7400,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3694,Z7564,(R (R Z163 u8 8) u36 36)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z4981 u36 36),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u44 Z2179 44),Z6115,(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨(R u57 Z2929 57),(R Z6986 u6 6),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z534,Z3879,Z7792,Z534⟩,⟨Z1506,(R Z5210 u86 86),Z1506,Z1506⟩,⟨Z2375,Z6614,Z2375,Z2375⟩,⟨(R u57 Z3124 57),Z7080,(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨(R Z720 u74 74),(R Z4288 u84 84),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1753,(R Z5665 u36 36),Z1753,Z1753⟩,⟨(R u121 Z2516 121),Z6790,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3271,Z7296,Z3271,Z3271⟩⟩,⟨⟨Z892,(R Z4586 u36 36),Z892,Z892⟩,⟨Z1957,Z6016,Z1957,Z1957⟩,⟨(R u120 Z2674 120),Z6883,(R u120 Z2674 120),(R u120 Z2674 120)⟩,⟨Z3489,Z7435,Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3508,Z7442,(R u1 Z8 1)⟩,⟨Z904,Z4612,Z904,Z904⟩,⟨(R u37 Z1962 37),(R Z6030 u6 6),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u120 Z2684 120),(R Z6890 u6 6),(R u120 Z2684 120),(R u120 Z2684 120)⟩⟩,⟨⟨(R u72 Z178 72),Z3725,(R Z7584 u85 85),(R u72 Z178 72)⟩,⟨(R u10 Z1321 10),(R Z4991 u96 96),(R u10 Z1321 10),(R u10 Z1321 10)⟩,⟨(R Z2217 u108 108),Z6128,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2934 121),(R Z6991 u6 6),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u91 Z550 91),Z3886,Z7806,(R u91 Z550 91)⟩,⟨Z1511,(R Z5276 u36 36),Z1511,Z1511⟩,⟨Z2380,Z6658,Z2380,Z2380⟩,⟨(R u121 Z3142 121),Z7086,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z727,(R Z4312 u84 84),Z727,Z727⟩,⟨Z1761,(R (R Z5710 u36 36) u96 96),Z1761,Z1761⟩,⟨(R u121 Z2532 121),Z6796,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3283,Z7310,Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3570,Z7474,(R u65 Z26 65)⟩,⟨(R u27 Z945 27),Z4692,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R Z6052 u6 6) u85 85),(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨Z2753,(R Z6924 u6 6),Z2753,Z2753⟩⟩,⟨⟨Z326,Z3752,(R Z7631 u85 85),Z326⟩,⟨(R u91 Z1382 91),(R Z5019 u36 36),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u44 (R Z2245 u36 36) 44),Z6160,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u57 Z2951 57),(R Z7010 u6 6),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z616 u108 108),Z4095,Z7847,(R Z616 u108 108)⟩,⟨(R (R Z1547 u86 86) u96 96),(R Z5437 u86 86),(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨Z2421,(R Z6723 u6 6),Z2421,Z2421⟩,⟨Z3175,(R Z7106 u85 85),Z3175,Z3175⟩⟩,⟨⟨Z764,(R Z4395 u87 87),Z764,Z764⟩,⟨Z1850,(R Z5774 u36 36),Z1850,Z1850⟩,⟨Z2570,(R Z6816 u85 85),Z2570,Z2570⟩,⟨Z3319,Z7350,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3613,(R Z7495 u85 85),(R u65 Z62 65)⟩,⟨Z1044,Z4915,Z1044,Z1044⟩,⟨(R u121 Z2093 121),(R Z6079 u6 6),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2824,(R Z6943 u6 6),Z2824,Z2824⟩⟩,⟨⟨(R u72 Z394 72),Z3811,Z7721,(R u72 Z394 72)⟩,⟨(R u27 Z1402 27),Z5046,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u101 Z2304 101),Z6326,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z2998,(R Z7032 u6 6),Z2998,Z2998⟩⟩,⟨⟨Z666,(R Z4152 u36 36),Z666,Z666⟩,⟨(R u91 Z1591 91),(R Z5496 u86 86),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2443,Z6743,Z2443,Z2443⟩,⟨Z3204,Z7135,Z3204,Z3204⟩⟩,⟨⟨Z787,Z4488,Z787,Z787⟩,⟨(R u37 Z1882 37),(R Z5953 u6 6),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2593,Z6847,Z2593,Z2593⟩,⟨Z3385,Z7375,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3651,Z7543,(R u1 Z104 1)⟩,⟨Z1164,(R (R Z4956 u36 36) u86 86),Z1164,Z1164⟩,⟨(R Z2164 u108 108),(R Z6096 u6 6),(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u120 (R u88 Z2894 88) 120),(R (R Z6962 u6 6) u85 85),(R u120 (R u88 Z2894 88) 120),(R u120 (R u88 Z2894 88) 120)⟩⟩,⟨⟨(R u10 Z475 10),Z3854,Z7758,(R u10 Z475 10)⟩,⟨(R Z1494 u85 85),Z5124,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R Z2354 u38 38),Z6504,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R Z3099 u108 108),Z7066,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z700,(R Z4216 u36 36),Z700,Z700⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z5609 u36 36),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2469,Z6777,Z2469,Z2469⟩,⟨Z3257,Z7160,Z3257,Z3257⟩⟩,⟨⟨(R u72 Z818 72),(R Z4550 u96 96),(R u72 Z818 72),(R u72 Z818 72)⟩,⟨(R u101 Z1902 101),Z5985,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2642,Z6872,Z2642,Z2642⟩,⟨Z3449,Z7407,Z3449,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3517,Z7449,(R u1 Z12 1)⟩,⟨Z908,Z4640,Z908,Z908⟩,⟨(R u37 Z1972 37),(R Z6038 u6 6),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2700,(R Z6895 u6 6),Z2700,Z2700⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3732,(R Z7593 u85 85),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1344,Z4995,Z1344,Z1344⟩,⟨Z2222,Z6133,Z2222,Z2222⟩,⟨(R u121 Z2938 121),(R Z6996 u6 6),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z565,Z3892,Z7814,Z565⟩,⟨Z1515,(R (R Z5326 u84 84) u86 86),Z1515,Z1515⟩,⟨Z2389,Z6680,Z2389,Z2389⟩,⟨Z3155,Z7091,Z3155,Z3155⟩⟩,⟨⟨Z733,(R (R Z4328 u86 86) u96 96),Z733,Z733⟩,⟨(R Z1786 u36 36),(R Z5736 u96 96),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2547,Z6801,Z2547,Z2547⟩,⟨(R Z3290 u56 56),Z7317,(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3577,Z7478,(R u65 Z30 65)⟩,⟨(R (R Z985 u84 84) u87 87),Z4724,(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),(R Z6063 u6 6),(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,⟨(R (R Z2776 u38 38) u56 56),(R Z6929 u6 6),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨(R u72 Z381 72),Z3757,Z7693,(R u72 Z381 72)⟩,⟨(R u91 Z1387 91),Z5026,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u44 (R Z2249 u36 36) 44),Z6234,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R u57 Z2955 57),(R Z7014 u6 6),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z634,Z4110,Z634,Z634⟩,⟨(R Z1551 u86 86),(R Z5452 u86 86),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨Z2431,(R Z6728 u6 6),Z2431,Z2431⟩,⟨Z3181,Z7122,Z3181,Z3181⟩⟩,⟨⟨Z770,Z4424,Z770,Z770⟩,⟨Z1857,(R Z5782 u36 36),Z1857,Z1857⟩,⟨Z2579,Z6833,Z2579,Z2579⟩,⟨Z3326,Z7356,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3619,Z7516,(R u65 Z68 65)⟩,⟨Z1065,(R Z4927 u36 36),Z1065,Z1065⟩,⟨(R u121 Z2106 121),(R Z6084 u6 6),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u120 Z2833 120),(R Z6948 u6 6),(R u120 Z2833 120),(R u120 Z2833 120)⟩⟩,⟨⟨(R u88 (R u72 Z399 72) 88),Z3817,Z7738,(R u88 (R u72 Z399 72) 88)⟩,⟨(R u91 Z1424 91),Z5061,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u101 Z2313 101),Z6344,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7036 u6 6),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z671,Z4168,Z671,Z671⟩,⟨Z1618,(R Z5529 u87 87),Z1618,Z1618⟩,⟨(R u44 Z2447 44),Z6747,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3209,Z7141,Z3209,Z3209⟩⟩,⟨⟨(R Z798 u8 8),Z4508,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u101 Z1889 101),Z5957,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2600,Z6853,Z2600,Z2600⟩,⟨Z3412,Z7388,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3666,Z7554,(R u65 Z127 65)⟩,⟨(R Z1170 u24 24),(R Z4963 u86 86),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R Z2168 u74 74),Z6106,(R Z2168 u74 74),(R Z2168 u74 74)⟩,⟨(R u120 Z2899 120),(R (R Z6967 u6 6) u85 85),(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨(R u10 Z482 10),Z3861,Z7764,(R u10 Z482 10)⟩,⟨(R Z1499 u85 85),(R Z5141 u96 96),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2366,Z6550,Z2366,Z2366⟩,⟨(R Z3103 u108 108),Z7072,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z707,Z4242,Z707,Z707⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5618,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2483 u108 108),Z6782,(R Z2483 u108 108),(R Z2483 u108 108)⟩,⟨Z3262,Z7164,Z3262,Z3262⟩⟩,⟨⟨(R u1 Z836 1),(R Z4563 u36 36),(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u101 Z1933 101),Z5994,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨Z2651,Z6876,Z2651,Z2651⟩,⟨Z3465,(R Z7413 u85 85),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3525,Z7453,(R u1 Z18 1)⟩,⟨(R (R Z930 u84 84) u86 86),Z4662,(R (R Z930 u84 84) u86 86),(R (R Z930 u84 84) u86 86)⟩,⟨(R u101 Z1986 101),(R Z6042 u6 6),(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R u37 Z2716 37),(R Z6899 u6 6),(R u37 Z2716 37),(R u37 Z2716 37)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3741,(R Z7606 u85 85),(R u101 (R u65 Z233 65) 101)⟩,⟨(R Z1357 u74 74),(R Z5003 u96 96),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u44 Z2229 44),Z6145,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2942 121),(R Z7000 u6 6),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u44 (R u10 Z578 10) 44),Z4071,Z7835,(R u44 (R u10 Z578 10) 44)⟩,⟨Z1519,(R (R Z5377 u36 36) u84 84),Z1519,Z1519⟩,⟨Z2398,(R Z6713 u6 6),Z2398,Z2398⟩,⟨Z3166,(R Z7097 u85 85),Z3166,Z3166⟩⟩,⟨⟨Z747,(R Z4359 u86 86),Z747,Z747⟩,⟨Z1812,(R Z5765 u36 36),Z1812,Z1812⟩,⟨Z2554,(R Z6807 u85 85),Z2554,Z2554⟩,⟨(R u120 Z3295 120),(R Z7323 u85 85),(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3593,Z7483,(R u65 Z34 65)⟩,⟨Z1004,(R Z4905 u84 84),Z1004,Z1004⟩,⟨(R u72 Z2055 72),(R Z6067 u6 6),(R u72 Z2055 72),(R u72 Z2055 72)⟩,⟨(R u120 Z2780 120),(R (R Z6933 u6 6) u85 85),(R u120 Z2780 120),(R u120 Z2780 120)⟩⟩,⟨⟨(R u88 (R u72 Z385 72) 88),Z3769,Z7697,(R u88 (R u72 Z385 72) 88)⟩,⟨(R u91 Z1392 91),Z5033,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u37 Z2284 37),Z6270,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2975 121),(R Z7024 u6 6),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z642,Z4120,Z642,Z642⟩,⟨(R u27 Z1559 27),(R (R Z5463 u86 86) u96 96),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2435,Z6733,Z2435,Z2435⟩,⟨Z3194,Z7126,Z3194,Z3194⟩⟩,⟨⟨Z774,Z4444,Z774,Z774⟩,⟨Z1867,Z5789,Z1867,Z1867⟩,⟨Z2585,Z6837,Z2585,Z2585⟩,⟨Z3351,Z7362,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3635,Z7525,(R u1 Z89 1)⟩,⟨Z1100,(R Z4939 u84 84),Z1100,Z1100⟩,⟨(R u44 Z2128 44),(R Z6088 u6 6),(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨Z2843,(R Z6953 u6 6),Z2843,Z2843⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z3824,Z7744,(R u10 (R u1 Z411 1) 10)⟩,⟨Z1449,(R Z5089 u86 86),Z1449,Z1449⟩,⟨(R u101 Z2322 101),Z6370,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7057,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u10 Z677 10),(R Z4194 u86 86),(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R Z1628 u24 24),(R (R Z5550 u36 36) u87 87),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2451,Z6768,Z2451,Z2451⟩,⟨Z3220,Z7146,Z3220,Z3220⟩⟩,⟨⟨(R Z802 u8 8),(R Z4524 u96 96),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u101 Z1893 101),Z5966,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2616,Z6858,Z2616,Z2616⟩,⟨Z3418,Z7395,Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z141,Z3690,Z7558,Z141⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z4976 u87 87),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u44 Z2172 44),Z6112,(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨(R u120 (R u88 Z2904 88) 120),(R Z6982 u6 6),(R u120 (R u88 Z2904 88) 120),(R u120 (R u88 Z2904 88) 120)⟩⟩,⟨⟨Z512,Z3873,Z7784,Z512⟩,⟨Z1503,(R Z5152 u36 36),Z1503,Z1503⟩,⟨Z2370,Z6570,Z2370,Z2370⟩,⟨(R u57 Z3112 57),Z7077,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z717,(R Z4264 u84 84),Z717,Z717⟩,⟨(R (R Z1735 u36 36) u38 38),Z5636,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u57 Z2490 57),Z6787,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3267,Z7169,Z3267,Z3267⟩⟩,⟨⟨(R u65 Z866 65),(R Z4578 u36 36),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u101 Z1939 101),Z6006,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R (R Z2670 u36 36) u56 56),Z6880,(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,⟨Z3472,(R Z7420 u85 85),Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3563,Z7464,(R u65 Z22 65)⟩,⟨(R Z934 u86 86),Z4672,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R u101 Z1998 101),(R Z6047 u6 6),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u101 Z2734 101),(R (R Z6919 u6 6) u85 85),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z300,Z3746,(R Z7611 u85 85),Z300⟩,⟨(R u91 Z1378 91),(R Z5014 u36 36),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u44 Z2236 44),Z6151,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u57 Z2947 57),(R Z7005 u6 6),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u44 Z584 44),(R Z4084 u36 36),Z7839,(R u44 Z584 44)⟩,⟨Z1526,(R (R Z5432 u86 86) u96 96),Z1526,Z1526⟩,⟨Z2407,(R (R Z6718 u6 6) u85 85),Z2407,Z2407⟩,⟨Z3170,(R Z7102 u85 85),Z3170,Z3170⟩⟩,⟨⟨Z754,(R (R Z4380 u87 87) u96 96),Z754,Z754⟩,⟨Z1817,(R Z5769 u36 36),Z1817,Z1817⟩,⟨Z2559,(R Z6812 u85 85),Z2559,Z2559⟩,⟨(R u120 Z3304 120),(R Z7331 u85 85),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3598,Z7487,(R u1 Z39 1)⟩,⟨(R Z1011 u24 24),(R Z4910 u96 96),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u57 Z2070 57),(R Z6071 u6 6),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u120 Z2793 120),(R Z6938 u6 6),(R u120 Z2793 120),(R u120 Z2793 120)⟩⟩,⟨⟨(R u72 Z390 72),Z3789,Z7708,(R u72 Z390 72)⟩,⟨(R u27 Z1396 27),Z5039,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u37 Z2291 37),Z6310,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2979 121),(R Z7028 u6 6),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z647,Z4140,Z647,Z647⟩,⟨(R u27 Z1566 27),(R (R Z5470 u36 36) u86 86),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2439,Z6738,Z2439,Z2439⟩,⟨Z3200,Z7131,Z3200,Z3200⟩⟩,⟨⟨Z780,Z4468,Z780,Z780⟩,⟨(R u37 Z1878 37),Z5850,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2589,Z6843,Z2589,Z2589⟩,⟨Z3357,Z7371,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3642,Z7536,(R u1 Z99 1)⟩,⟨Z1160,(R Z4949 u84 84),Z1160,Z1160⟩,⟨(R u44 (R u10 Z2133 10) 44),(R Z6092 u6 6),(R u44 (R u10 Z2133 10) 44),(R u44 (R u10 Z2133 10) 44)⟩,⟨(R u120 (R u88 Z2889 88) 120),(R Z6957 u6 6),(R u120 (R u88 Z2889 88) 120),(R u120 (R u88 Z2889 88) 120)⟩⟩,⟨⟨(R Z455 u74 74),Z3835,Z7754,(R Z455 u74 74)⟩,⟨Z1469,Z5115,Z1469,Z1469⟩,⟨Z2348,(R Z6430 u85 85),Z2348,Z2348⟩,⟨(R u44 Z3069 44),Z7062,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨(R u10 Z684 10),Z4206,(R u10 Z684 10),(R u10 Z684 10)⟩,⟨(R Z1632 u24 24),Z5596,(R Z1632 u24 24),(R Z1632 u24 24)⟩,⟨Z2455,Z6773,Z2455,Z2455⟩,⟨Z3237,Z7150,Z3237,Z3237⟩⟩,⟨⟨Z810,(R Z4536 u96 96),Z810,Z810⟩,⟨(R u101 Z1897 101),Z5971,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2627,Z6862,Z2627,Z2627⟩,⟨Z3443,Z7401,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3696,Z7565,(R (R Z164 u8 8) u36 36)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4982,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2181,Z6116,Z2181,Z2181⟩,⟨(R u121 Z2930 121),(R Z6987 u6 6),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u91 Z541 91),Z3881,Z7794,(R u91 Z541 91)⟩,⟨Z1507,(R (R Z5212 u36 36) u86 86),Z1507,Z1507⟩,⟨Z2376,Z6618,Z2376,Z2376⟩,⟨(R u121 Z3132 121),Z7081,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R Z723 u74 74),(R Z4292 u84 84),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1754,(R Z5667 u36 36),Z1754,Z1754⟩,⟨(R u121 Z2519 121),Z6791,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3274,Z7297,Z3274,Z3274⟩⟩,⟨⟨Z894,(R Z4588 u36 36),Z894,Z894⟩,⟨Z1958,Z6018,Z1958,Z1958⟩,⟨Z2675,(R Z6885 u6 6),Z2675,Z2675⟩,⟨Z3491,Z7436,Z3491,Z3491⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38418 ok38418)
