import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s25834 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 14228488276) (lf 155655) (lf 155655)) (node (lf 129754184654988) (lf 9529876494) (lf 129754184654988) (lf 129754184654988)) (node (lf 53332690034719) (lf 8560280119092047478796) (lf 53332690034719) (lf 53332690034719)) (node (lf 141304224653533) (lf 140752387571806) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 29138736029715) (lf 139654889193596) (lf 29138736029715) (lf 29138736029715)) (node (lf 1564857) (lf 1044943977214443590) (lf 1564857) (lf 1564857)) (node (lf 131407277777063) (lf 8560280120191559106574) (lf 131407277777063) (lf 131407277777063)) (lf 3227907)) (node (node (lf 51129237069845) (lf 9150449844055423057960) (lf 51129237069845) (lf 51129237069845)) (node (lf 9298023808194401697964) (lf 5903624711100845686792) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 62129856897071) (lf 114359544709146) (lf 62129856897071) (lf 62129856897071)) (lf 3473719)) (node (node (lf 53328528793625) (lf 9298239982621621616704) (lf 53328528793625) (lf 53328528793625)) (node (lf 860241) (lf 8707863076682223829000) (lf 860241) (lf 860241)) (node (lf 2056439) (lf 140749300564016) (lf 2056439) (lf 2056439)) (lf 3424627))) (node (node (node (lf 2617368583) (lf 102266661453876) (lf 2617368583) (lf 2617368583)) (node (lf 105015240155279) (lf 9933086740) (lf 105015240155279) (lf 105015240155279)) (node (lf 70925010329681) (lf 8559955861018387841038) (lf 70925010329681) (lf 70925010329681)) (node (lf 9445881521099734106334) (lf 8781713156148537688168) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1237015) (lf 6641611578635998052380) (lf 1237015) (lf 1237015)) (node (lf 8120705081) (lf 1071971072536854608) (lf 8120705081) (lf 8120705081)) (node (lf 7584161893) (lf 96766955749396) (lf 7584161893) (lf 7584161893)) (lf 3162383)) (node (node (lf 103914654638235) (lf 1035923583350390830) (lf 103914654638235) (lf 103914654638235)) (node (lf 12953575583) (lf 8191047997842755108872) (lf 12953575583) (lf 12953575583)) (node (lf 70926084202577) (lf 8781713113267584204826) (lf 70926084202577) (lf 70926084202577)) (lf 3178821)) (node (node (lf 864779649745649816) (lf 9150666050922397696102) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 7584096337) (lf 8781289767206029213708) (lf 7584096337) (lf 7584096337)) (node (lf 16980582645) (lf 140750105870396) (lf 16980582645) (lf 16980582645)) (lf 3539325))) (node (node (node (lf 92369178402950) (lf 139650460008506) (lf 92369178402950) (lf 92369178402950)) (node (lf 1369155863667154990) (lf 12013797408) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 141302345474209) (lf 8560009904213916385294) (lf 141302345474209) (lf 141302345474209)) (lf 70926889590897)) (node (node (lf 31338296188949) (lf 9372062967922403770396) (lf 31338296188949) (lf 31338296188949)) (node (lf 94905178124558541550665754) (lf 17180917879) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1117024664621465768) (lf 8707800032884510294036) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3244315)) (node (node (lf 121508719730829) (lf 8855301942174068244526) (lf 121508719730829) (lf 121508719730829)) (node (lf 96718788228421268288241712) (lf 8191147077034557440008) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 141303419363565) (lf 114359947362336) (lf 141303419363565) (lf 141303419363565)) (lf 3342673)) (node (node (lf 15503581351) (lf 936847137911209992) (lf 15503581351) (lf 15503581351)) (node (lf 12618104419007622332438) (lf 8117288045344570212364) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2023639) (lf 9445723866517553774662) (lf 2023639) (lf 2023639)) (lf 95667980976156))) (node (node (node (lf 148437156880390) (lf 131956428636256) (lf 148437156880390) (lf 148437156880390)) (node (lf 434227) (lf 12617932860) (lf 434227) (lf 434227)) (node (lf 860261) (lf 8781541969884674048014) (lf 860261) (lf 860261)) (lf 141304358904001)) (node (node (lf 10404368998033204142098) (lf 6641611585233067819048) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 68723570810909) (lf 8117197971152999383048) (lf 68723570810909) (lf 68723570810909)) (node (lf 1639371844329750628) (lf 87971265249306) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3522857)) (node (node (lf 88521357615255) (lf 9298113875234985246772) (lf 88521357615255) (lf 88521357615255)) (node (lf 9445602264933595545760) (lf 8191291192222633558024) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 141303419314353) (lf 9445732852826087604256) (lf 141303419314353) (lf 141303419314353)) (lf 3178861)) (node (node (lf 128105521160329) (lf 9395658764) (lf 128105521160329) (lf 128105521160329)) (node (lf 68725718605853) (lf 8781541968785162420236) (lf 68725718605853) (lf 68725718605853)) (node (lf 8255266875) (lf 8781641085360360095824) (lf 8255266875) (lf 8255266875)) (lf 138549069316126)))) (node (node (node (node (lf 1335429) (lf 98967723868206) (lf 1335429) (lf 1335429)) (node (lf 1433647) (lf 990890333842407438) (lf 1433647) (lf 1433647)) (node (lf 69825364451415) (lf 9445732841830971326476) (lf 69825364451415) (lf 69825364451415)) (node (lf 139104127525053) (lf 130857722298476) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 10182981046451145187346) (lf 810742501127651352) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 1466535) (lf 1153030368271532102) (lf 1466535) (lf 1466535)) (node (lf 9076870068535266164902) (lf 8707863079980758712334) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3416479)) (node (node (lf 18143888187405) (lf 9298167911833444024360) (lf 18143888187405) (lf 18143888187405)) (node (lf 9298023808193998979228) (lf 81372987424776) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 13503584177088541573222) (lf 8707800036183045177370) (lf 13503584177088541573222) (lf 13503584177088541573222)) (lf 3440955)) (node (node (lf 10625612834976808796184) (lf 9298185950421209350228) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 22146793562) (lf 8781713103371979554824) (lf 22146793562) (lf 22146793562)) (node (lf 2056419) (lf 8781650074967428808752) (lf 2056419) (lf 2056419)) (lf 3375481))) (node (node (node (lf 11208302727) (lf 125356405981236) (lf 11208302727) (lf 11208302727)) (node (lf 1071953480082833550) (lf 806241100657721370) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 53332555735073) (lf 7305604285601620901902) (lf 53332555735073) (lf 53332555735073)) (lf 9408965512754617893054)) (node (node (lf 10268893331) (lf 9371756723147742019612) (lf 10268893331) (lf 10268893331)) (node (lf 12953526453) (lf 14765416540) (lf 12953526453) (lf 12953526453)) (node (lf 66528037642281) (lf 8560136008302017871892) (lf 66528037642281) (lf 66528037642281)) (lf 3293455)) (node (node (lf 121506572230805) (lf 1026919682630516788) (lf 121506572230805) (lf 121506572230805)) (node (lf 17114325179) (lf 9445426594857286320136) (lf 17114325179) (lf 17114325179)) (node (lf 62129722695761) (lf 8781442900588476366880) (lf 62129722695761) (lf 62129722695761)) (lf 3293509)) (node (node (lf 124256760676515) (lf 2023475) (lf 124256760676515) (lf 124256760676515)) (node (lf 14430134419) (lf 8191020978444014092300) (lf 14430134419) (lf 14430134419)) (node (lf 16980549861) (lf 8117504250012521594950) (lf 16980549861) (lf 16980549861)) (lf 3473791))) (node (node (node (lf 2195469) (lf 125357211287616) (lf 2195469) (lf 2195469)) (node (lf 132503030849709) (lf 11811577904) (lf 132503030849709) (lf 132503030849709)) (node (lf 1153045214564941984) (lf 8117360104038119899150) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 70926889525313)) (node (node (lf 101715094446217) (lf 8265006123018195828766) (lf 101715094446217) (lf 101715094446217)) (node (lf 855787295844221082) (lf 1071978769118249054) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 8255283307) (lf 122055723565076) (lf 8255283307) (lf 8255283307)) (lf 3178785)) (node (node (lf 8117414157133615890572) (lf 8486529190285791756334) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 141300197744817) (lf 8117414143935113560072) (lf 141300197744817) (lf 141300197744817)) (node (lf 132507192074449) (lf 8781587015776552484896) (lf 132507192074449) (lf 132507192074449)) (lf 3244381)) (node (node (lf 3825606697) (lf 1044933528968298504) (lf 3825606697) (lf 3825606697)) (node (lf 1108007568553853078) (lf 96766418878476) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 13872528070710259417144) (lf 8781695123058330501190) (lf 13872528070710259417144) (lf 13872528070710259417144)) (lf 125354795368476))) (node (node (node (lf 11745353871) (lf 126459138850916) (lf 11745353871) (lf 11745353871)) (node (lf 1532083) (lf 1071960077420576828) (lf 1532083) (lf 1532083)) (node (lf 134706081112293) (lf 8191291195521168441358) (lf 134706081112293) (lf 134706081112293)) (lf 141304224686273)) (node (node (lf 837756402579759250) (lf 9371729708147047514152) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11658900736126696718364) (lf 5682236760618164142088) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 132507057823917) (lf 96767358402586) (lf 132507057823917) (lf 132507057823917)) (lf 3309867)) (node (node (lf 105014166282383) (lf 8265006138411358617658) (lf 105014166282383) (lf 105014166282383)) (node (lf 827477) (lf 120955406614536) (lf 827477) (lf 827477)) (node (lf 8892402629997261095088) (lf 8117459201921619902512) (lf 8892402629997261095088) (lf 8892402629997261095088)) (lf 3309933)) (node (node (lf 8560118009301034123400) (lf 999876089398845452) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 12839366271999406669852) (lf 8191291194421656813580) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 139654890217658) (lf 9445732879214366670928) (lf 139654890217658) (lf 139654890217658)) (lf 98967321215016)))) (node (node (node (node (lf 89070240841860) (lf 117659421818926) (lf 89070240841860) (lf 89070240841860)) (node (lf 3154436111) (lf 1071955127135223822) (lf 3154436111) (lf 3154436111)) (node (lf 12913153249393756520478) (lf 5682263785514463297550) (lf 12913153249393756520478) (lf 12913153249393756520478)) (node (lf 9445872513899808129212) (lf 8707863122861712195676) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 117108525703317) (lf 9371657643955939688476) (lf 117108525703317) (lf 117108525703317)) (node (lf 1368215) (lf 16577593424) (lf 1368215) (lf 1368215)) (node (lf 7047274597) (lf 7674539170375017906196) (lf 7047274597) (lf 7047274597)) (lf 3178761)) (node (node (lf 51129505521677) (lf 9150620980841263448104) (lf 51129505521677) (lf 51129505521677)) (node (lf 8523358271) (lf 8707529810309797806088) (lf 8523358271) (lf 8523358271)) (node (lf 1974385) (lf 122056126218266) (lf 1974385) (lf 1974385)) (lf 3309885)) (node (node (lf 10625756967207516209176) (lf 9372026976508780085344) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 1712271) (lf 6936615359831718608908) (lf 1712271) (lf 1712271)) (node (lf 1728691) (lf 8560181066288524214332) (lf 1728691) (lf 1728691)) (lf 3473785))) (node (node (node (lf 22541666164743) (lf 138550545711156) (lf 22541666164743) (lf 22541666164743)) (node (lf 1450033) (lf 936833390257528858) (lf 1450033) (lf 1450033)) (node (lf 123710025212113) (lf 8707556835206096961550) (lf 123710025212113) (lf 123710025212113)) (lf 70927023841377)) (node (node (lf 10671546515) (lf 8855392004271011168284) (lf 10671546515) (lf 10671546515)) (node (lf 12953526441) (lf 15570722920) (lf 12953526441) (lf 12953526441)) (node (lf 136904835916005) (lf 8560181044298291658772) (lf 136904835916005) (lf 136904835916005)) (lf 3227925)) (node (node (lf 88521223348365) (lf 1026937274816561236) (lf 88521223348365) (lf 88521223348365)) (node (lf 1581121) (lf 8117288043145546956808) (lf 1581121) (lf 1581121)) (node (lf 70926084153425) (lf 8781496943784004911136) (lf 70926084153425) (lf 70926084153425)) (lf 3244363)) (node (node (lf 19596607540) (lf 806229004821676040) (lf 19596607540) (lf 19596607540)) (node (lf 5704933397) (lf 84671790792716) (lf 5704933397) (lf 5704933397)) (node (lf 16443416757) (lf 120959567364166) (lf 16443416757) (lf 16443416757)) (lf 11543969816))) (node (node (node (lf 94568470126724) (lf 138551351017536) (lf 94568470126724) (lf 94568470126724)) (node (lf 132504104607917) (lf 1044931877552939056) (lf 132504104607917) (lf 132504104607917)) (node (lf 6913040483) (lf 103363622961166) (lf 6913040483) (lf 6913040483)) (lf 70926620958785)) (node (node (lf 828750302635278484) (lf 9372026940224896368670) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 35738222026805) (lf 1071986465699643500) (lf 35738222026805) (lf 35738222026805)) (node (lf 909419) (lf 8560280123490093989908) (lf 909419) (lf 909419)) (lf 3178789)) (node (node (lf 18144022421519) (lf 9371981913024715604014) (lf 18144022421519) (lf 18144022421519)) (node (lf 141300197728433) (lf 7674737322161552801800) (lf 141300197728433) (lf 141300197728433)) (node (lf 132507191877809) (lf 127554087092256) (lf 132507191877809) (lf 132507191877809)) (lf 3211615)) (node (node (lf 57727649128457) (lf 1071955126732570632) (lf 57727649128457) (lf 57727649128457)) (node (lf 6376087635) (lf 8560136003903971360780) (lf 6376087635) (lf 6376087635)) (node (lf 1153058410315284664) (lf 120960238452816) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 95668115193886))) (node (node (node (lf 5570207763) (lf 139653278580836) (lf 5570207763) (lf 5570207763)) (node (lf 4094074901) (lf 13289021510) (lf 4094074901) (lf 4094074901)) (node (lf 134155989721314) (lf 9445669792535699652622) (lf 134155989721314) (lf 134155989721314)) (lf 141303956119745)) (node (node (lf 102265185853586) (lf 9150395800859894513704) (lf 102265185853586) (lf 102265185853586)) (node (lf 103916399599773) (lf 7674485120582419595272) (lf 103916399599773) (lf 103916399599773)) (node (lf 1135039063399366828) (lf 8117414153830718210074) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3211569)) (node (node (lf 7010483411371519295630) (lf 8412670166292385923136) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 127008023044231) (lf 130851011411976) (lf 127008023044231) (lf 127008023044231)) (node (lf 1007733) (lf 8117504237917893689392) (lf 1007733) (lf 1007733)) (lf 3285391)) (node (node (lf 19999309882) (lf 1071955127001006092) (lf 19999309882) (lf 19999309882)) (node (lf 139103322218653) (lf 9445669791436188024844) (lf 139103322218653) (lf 139103322218653)) (node (lf 70926889492573) (lf 122060555403356) (lf 70926889492573) (lf 70926889492573)) (lf 125355600674856)))) (node (node (node (node (lf 1105927) (lf 131953073193006) (lf 1105927) (lf 1105927)) (node (lf 7449468943) (lf 891811142442729492) (lf 7449468943) (lf 7449468943)) (node (lf 1843297) (lf 7305577264003856629774) (lf 1843297) (lf 1843297)) (node (lf 115457138711704186634747966) (lf 9445804943405474496604) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 7822230220957885309074) (lf 7084306414808068325404) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 3825639465) (lf 999913472794427443) (lf 3825639465) (lf 3825639465)) (node (lf 8121032807) (lf 7674566191972782178324) (lf 8121032807) (lf 8121032807)) (lf 3244301)) (node (node (lf 51131384569877) (lf 9372062974519473537064) (lf 51131384569877) (lf 51131384569877)) (node (lf 8523341871) (lf 7305604282303086018568) (lf 8523341871) (lf 8523341871)) (node (lf 62129856946225) (lf 140747824168986) (lf 62129856946225) (lf 62129856946225)) (lf 3408193)) (node (node (lf 123708011454623) (lf 8855473108646722584676) (lf 123708011454623) (lf 123708011454623)) (node (lf 1958111) (lf 8117206980551277395980) (lf 1958111) (lf 1958111)) (node (lf 8121131061) (lf 122058407919676) (lf 8121131061) (lf 8121131061)) (lf 3375485))) (node (node (node (lf 756688309476966532) (lf 126456320278586) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 62126769446953) (lf 990890334647713818) (lf 62126769446953) (lf 62126769446953)) (node (lf 123710025113761) (lf 7305631307199385174030) (lf 123710025113761) (lf 123710025113761)) (lf 70927023808577)) (node (node (lf 1253401) (lf 8855446047466539712540) (lf 1253401) (lf 1253401)) (node (lf 16711622809) (lf 15972810803) (lf 16711622809) (lf 16711622809)) (node (lf 136904835899561) (lf 114359142055956) (lf 136904835899561) (lf 136904835899561)) (lf 3473689)) (node (node (lf 121506840682637) (lf 1117018063457157220) (lf 121506840682637) (lf 121506840682637)) (node (lf 35738221944865) (lf 8781370829800298774536) (lf 35738221944865) (lf 35738221944865)) (node (lf 111225898279995991999184976) (lf 8191246169420499304480) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3178833)) (node (node (lf 6912548903) (lf 846775145363636232) (lf 6912548903) (lf 6912548903)) (node (lf 120960574963860) (lf 8781343810401557757964) (lf 120960574963860) (lf 120960574963860)) (node (lf 974935) (lf 130855172161606) (lf 974935) (lf 974935)) (lf 131951596797976))) (node (node (node (lf 94568470126724) (lf 131955623329876) (lf 94568470126724) (lf 94568470126724)) (node (lf 1080969475564880044) (lf 891816085010481203) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1876069) (lf 8117459183229922230286) (lf 1876069) (lf 1876069)) (lf 141304359002353)) (node (node (lf 1269787) (lf 864785697729937448) (lf 1269787) (lf 1269787)) (node (lf 68723570860085) (lf 6936606350433440595976) (lf 68723570860085) (lf 68723570860085)) (node (lf 68727060930667) (lf 8781713109969049321492) (lf 68727060930667) (lf 68727060930667)) (lf 3326245)) (node (node (lf 34636696870927) (lf 8265006135112823734324) (lf 34636696870927) (lf 34636696870927)) (node (lf 141300197695649) (lf 8707754990291166740488) (lf 141300197695649) (lf 141300197695649)) (node (lf 141303419347153) (lf 8560280130087163756576) (lf 141303419347153) (lf 141303419347153)) (lf 3408225)) (node (node (lf 128104447402121) (lf 720652909616037900) (lf 128104447402121) (lf 128104447402121)) (node (lf 1810525) (lf 8117459182130410602508) (lf 1810525) (lf 1810525)) (node (lf 8523849851) (lf 130855843250256) (lf 8523849851) (lf 8523849851)) (lf 123155906297886))) (node (node (node (lf 10403094675) (lf 138554572243056) (lf 10403094675) (lf 10403094675)) (node (lf 1098979476296319124) (lf 990900781685899334) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 61029942616135) (lf 129751902421006) (lf 61029942616135) (lf 61029942616135)) (lf 9482770504547611443392)) (node (node (lf 33537319477275) (lf 8264979106917989695528) (lf 33537319477275) (lf 33537319477275)) (node (lf 139101174472877) (lf 8559928836122088685576) (lf 139101174472877) (lf 139101174472877)) (node (lf 1957999) (lf 8117459189826991996954) (lf 1957999) (lf 1957999)) (lf 3424565)) (node (node (lf 8191210140627843072142) (lf 9298167925027583557696) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 581641) (lf 8707854069482969071624) (lf 581641) (lf 581641)) (node (lf 2056437) (lf 122057602613296) (lf 2056437) (lf 2056437)) (lf 3441009)) (node (node (lf 130304007577741) (lf 891811142040076302) (lf 130304007577741) (lf 130304007577741)) (node (lf 138553499295900) (lf 129751768203276) (lf 138553499295900) (lf 138553499295900)) (node (lf 68726792364093) (lf 140752253354076) (lf 68726792364093) (lf 68726792364093)) (lf 139649252048936))))) (node (node (node (node (node (lf 17314234374) (lf 15033794656) (lf 17314234374) (lf 17314234374)) (node (lf 1062952877965025420) (lf 12013649934) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 69825498701911) (lf 8781641047976964751372) (lf 69825498701911) (lf 69825498701911)) (node (lf 141304224653501) (lf 129757942218856) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 46732801155093) (lf 6641530511643681980440) (lf 46732801155093) (lf 46732801155093)) (node (lf 1515687) (lf 1062958375723958342) (lf 1515687) (lf 1515687)) (node (lf 128108608413863) (lf 8781641049076476379150) (lf 128108608413863) (lf 128108608413863)) (lf 3252619)) (node (node (lf 33537051025421) (lf 9298023796645367906344) (lf 33537051025421) (lf 33537051025421)) (node (lf 9298023808194401697948) (lf 6936642379230459625480) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 69826572574767) (lf 8117504225823265783834) (lf 69826572574767) (lf 69826572574767)) (lf 3506487)) (node (node (lf 53330676293663) (lf 9372026958916594040896) (lf 53330676293663) (lf 53330676293663)) (node (lf 663561) (lf 8781650052977196253192) (lf 663561) (lf 663561)) (node (lf 2023651) (lf 8191345257408394657840) (lf 2023651) (lf 2023651)) (lf 3473779))) (node (node (node (lf 4764852231) (lf 105565196386356) (lf 4764852231) (lf 4764852231)) (node (lf 131404458762415) (lf 990890334245060628) (lf 131404458762415) (lf 131404458762415)) (node (lf 53332689952801) (lf 9445399576558056931342) (lf 53332689952801) (lf 53332689952801)) (lf 9445881521099734106302)) (node (node (lf 1677910035) (lf 7822203199355556839452) (lf 1677910035) (lf 1677910035)) (node (lf 3825541145) (lf 1071971068510322768) (lf 3825541145) (lf 3825541145)) (node (lf 8121032805) (lf 8117360107336654782484) (lf 8121032805) (lf 8121032805)) (lf 3211535)) (node (node (lf 121506840682651) (lf 1080959579624177710) (lf 121506840682651) (lf 121506840682651)) (node (lf 17114341567) (lf 8559982879317617229832) (lf 17114341567) (lf 17114341567)) (node (lf 70926084202545) (lf 7674638256163890004000) (lf 70926084202545) (lf 70926084202545)) (lf 3195205)) (node (node (lf 8265006124671624773784) (lf 9298276037806919712880) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 184725470445649) (lf 9445372553860781031436) (lf 184725470445649) (lf 184725470445649)) (node (lf 16712114405) (lf 8560280145480326545468) (lf 16712114405) (lf 16712114405)) (lf 3359103))) (node (node (node (lf 92369178402948) (lf 116561118134336) (lf 92369178402948) (lf 92369178402948)) (node (lf 1369155863667154984) (lf 891809487940640816) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 141302345375905) (lf 8781370833098833657870) (lf 141302345375905) (lf 141302345375905)) (lf 70926889590881)) (node (node (lf 10330428900450345598984) (lf 6641584558137745408030) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 105016045559963) (lf 1044956066809086003) (lf 105016045559963) (lf 105016045559963)) (node (lf 1117024664621449384) (lf 8781587009179482718228) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3277083)) (node (node (lf 6936696433977169445004) (lf 9298023799943902789678) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 96718788228421268288241696) (lf 8781442887394336833544) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 132507192107217) (lf 8117504229121800667168) (lf 132507192107217) (lf 132507192107217)) (lf 3424599)) (node (node (lf 8486285992611741450374) (lf 9127223304) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 118211661586583) (lf 8191075021639542636556) (lf 118211661586583) (lf 118211661586583)) (node (lf 113643749955258445950943288) (lf 8560289158177139441734) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 98966515908636))) (node (node (node (lf 148437157003279) (lf 136354475212896) (lf 148437157003279) (lf 148437157003279)) (node (lf 483379) (lf 990895284127760444) (lf 483379) (lf 483379)) (node (lf 893029) (lf 9445624756539425865742) (lf 893029) (lf 893029)) (lf 141304224751857)) (node (node (lf 10404369013426501156891) (lf 8412499016312405999656) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 11658900736126696767540) (lf 8190984947447971807240) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 1639378441600868458) (lf 8117288053041151606810) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3162411)) (node (node (lf 88521357615247) (lf 9298167918430513791028) (lf 88521357615247) (lf 88521357615247)) (node (lf 9445602264933595480224) (lf 8707800026287440527368) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 132506789224625) (lf 9445804910420125663264) (lf 132506789224625) (lf 132506789224625)) (lf 3195245)) (node (node (lf 828759099802173576) (lf 12013633548) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 68725987057749) (lf 9445624755439914237964) (lf 68725987057749) (lf 68725987057749)) (node (lf 17114833147) (lf 9445723872015111913552) (lf 17114833147) (lf 17114833147)) (lf 139648580960286)))) (node (node (node (node (lf 1204359) (lf 102266258800686) (lf 1204359) (lf 1204359)) (node (lf 3288719375) (lf 999897533097164814) (lf 3288719375) (lf 3288719375)) (node (lf 52232909938719) (lf 8781695091172493295628) (lf 52232909938719) (lf 52232909938719)) (node (lf 9445872513900345131228) (lf 140753327095916) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10182981059645553156114) (lf 954857689203769368) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 1466519) (lf 13959299123) (lf 1466519) (lf 1466519)) (node (lf 9076870067985174806694) (lf 8781650056275731136526) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3514795)) (node (node (lf 33537319477269) (lf 8486529186987256873000) (lf 33537319477269) (lf 33537319477269)) (node (lf 4362592315) (lf 8117233999950018412552) (lf 4362592315) (lf 4362592315)) (node (lf 13503521126143666995246) (lf 8781587012478017601562) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 3522875)) (node (node (lf 10625756950164884652056) (lf 8855446079352376918102) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1712327) (lf 9445804897225986129928) (lf 1712327) (lf 1712327)) (node (lf 2056403) (lf 8781695110963702595632) (lf 2056403) (lf 2056403)) (lf 3408249))) (node (node (node (lf 13355786375) (lf 126455917625396) (lf 13355786375) (lf 13355786375)) (node (lf 1071961176731410574) (lf 846775146571595802) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 70925010313249) (lf 7674539167076483022862) (lf 70925010313249) (lf 70925010313249)) (lf 2105473)) (node (node (lf 10671562903) (lf 8265006121918684200988) (lf 10671562903) (lf 10671562903)) (node (lf 12416622761) (lf 14898937907) (lf 12416622761) (lf 12416622761)) (node (lf 7584161833) (lf 7674737328758622568468) (lf 7584161833) (lf 7584161833)) (lf 3326223)) (node (node (lf 103914386186381) (lf 1008911881190768704) (lf 103914386186381) (lf 103914386186381)) (node (lf 12819226783) (lf 6936696422425988169736) (lf 12819226783) (lf 12819226783)) (node (lf 70926084186193) (lf 103364830920736) (lf 70926084186193) (lf 70926084186193)) (lf 3342661)) (node (node (lf 6778429481) (lf 806221308240166920) (lf 6778429481) (lf 6778429481)) (node (lf 117661972979858) (lf 5903651734897633214476) (lf 117661972979858) (lf 117661972979858)) (node (lf 16980549845) (lf 8191291226307494019142) (lf 16980549845) (lf 16980549845)) (lf 3277185))) (node (node (node (lf 17985404941) (lf 126456722931776) (lf 17985404941) (lf 17985404941)) (node (lf 132504104607919) (lf 12013928496) (lf 132504104607919) (lf 132504104607919)) (node (lf 9445746397716005126304) (lf 8191147080333092323342) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 70926889394241)) (node (node (lf 101715631349897) (lf 8855301933377975222302) (lf 101715631349897) (lf 101715631349897)) (node (lf 1126004373065261234) (lf 1062977067421630568) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 893035) (lf 127553281785876) (lf 893035) (lf 893035)) (lf 3211553)) (node (node (lf 1302559) (lf 9150611976940543574062) (lf 1302559) (lf 1302559)) (node (lf 141300197744801) (lf 8191201120230085984264) (lf 141300197744801) (lf 141300197744801)) (node (lf 132507192074417) (lf 9445669802431304302624) (lf 132507192074417) (lf 132507192074417)) (lf 3277149)) (node (node (lf 3288670217) (lf 1112516660436992008) (lf 3288670217) (lf 3288670217)) (node (lf 9076798001593970114710) (lf 8191147079233580695564) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303956283625) (lf 8781713137456840015942) (lf 141303956283625) (lf 141303956283625)) (lf 131951865233436))) (node (node (node (lf 95668115988614) (lf 131956697071716) (lf 95668115988614) (lf 95668115988614)) (node (lf 1466531) (lf 936857579513495603) (lf 1466531) (lf 1466531)) (node (lf 1099008067021611234) (lf 8560226076996030562318) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 141304224555201)) (node (node (lf 86871888846994) (lf 6862999535715749363752) (lf 86871888846994) (lf 86871888846994)) (node (lf 106115557187757) (lf 6493893499862860808200) (lf 106115557187757) (lf 106115557187757)) (node (lf 139104396091565) (lf 8117360110635189665818) (lf 139104396091565) (lf 139104396091565)) (lf 3326251)) (node (node (lf 122608365609119) (lf 8855301948771138011194) (lf 122608365609119) (lf 122608365609119)) (node (lf 21744091220) (lf 122054918258696) (lf 21744091220) (lf 21744091220)) (node (lf 9445818464107209818288) (lf 8191246178216592326704) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 3342701)) (node (node (lf 19998916654) (lf 1044912086343639052) (lf 19998916654) (lf 19998916654)) (node (lf 12839492374438441861148) (lf 8560226075896518934540) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2072701) (lf 8781695128555888640080) (lf 2072701) (lf 2072701)) (lf 102265856147496)))) (node (node (node (node (lf 9463472261) (lf 123156980039726) (lf 9463472261) (lf 9463472261)) (node (lf 7449468967) (lf 1153019920428040206) (lf 7449468967) (lf 7449468967)) (node (lf 12913288357932669026334) (lf 5903624714399380570126) (lf 12913288357932669026334) (lf 12913288357932669026334)) (node (lf 9335178535360133824700) (lf 9445732885811436437596) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 117110136348821) (lf 774711505353768988) (lf 117110136348821) (lf 117110136348821)) (node (lf 9076653869361316282518) (lf 990906273405468723) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 57731273498665) (lf 84672327663636) (lf 57731273498665) (lf 57731273498665)) (lf 3227913)) (node (node (lf 51131384602653) (lf 9298194933431208296488) (lf 51131384602653) (lf 51131384602653)) (node (lf 4228341807) (lf 8781316786604770230280) (lf 4228341807) (lf 4228341807)) (node (lf 62129856946281) (lf 127553684439066) (lf 62129856946281) (lf 62129856946281)) (lf 3326269)) (node (node (lf 106113677910173) (lf 9298276029010826690656) (lf 106113677910173) (lf 106113677910173)) (node (lf 1827015) (lf 7305550241306580729868) (lf 1827015) (lf 1827015)) (node (lf 9224480056518695862450) (lf 8781541995173441486908) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 3539321))) (node (node (node (lf 2751668233) (lf 139650057355316) (lf 2751668233) (lf 2751668233)) (node (lf 35737416622121) (lf 936847139119169562) (lf 35737416622121) (lf 35737416622121)) (node (lf 141302345490653) (lf 8781343811501069385742) (lf 141302345490653) (lf 141302345490653)) (lf 70927023841345)) (node (node (lf 14429642899) (lf 9298113862040845713436) (lf 14429642899) (lf 14429642899)) (node (lf 12953526425) (lf 15838576691) (lf 12953526425) (lf 12953526425)) (node (lf 132506789404841) (lf 8707754996888236507156) (lf 132506789404841) (lf 132506789404841)) (lf 3277077)) (node (node (lf 103914654638229) (lf 1080987067414872160) (lf 103914654638229) (lf 103914654638229)) (node (lf 35738356260913) (lf 8191075019440519381000) (lf 35738356260913) (lf 35738356260913)) (node (lf 70926084153393) (lf 7674737335355692335136) (lf 70926084153393) (lf 70926084153393)) (lf 3260747)) (node (node (lf 160535408967720) (lf 720650710592782344) (lf 160535408967720) (lf 160535408967720)) (node (lf 6241820693) (lf 8117261023746805940236) (lf 6241820693) (lf 6241820693)) (node (lf 991351) (lf 122059079008326) (lf 991351) (lf 991351)) (lf 98966247473176))) (node (node (node (lf 10470137988) (lf 139650862661696) (lf 10470137988) (lf 10470137988)) (node (lf 864788446912544936) (lf 1044933531652653104) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 7181492323) (lf 8117414147233648443406) (lf 7181492323) (lf 7181492323)) (lf 70926084087873)) (node (node (lf 828746454143238280) (lf 783720904437121064) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 35738222026781) (lf 1112519965682810988) (lf 35738222026781) (lf 35738222026781)) (node (lf 876643) (lf 8707854076080038838292) (lf 876643) (lf 876643)) (lf 3195173)) (node (node (lf 34636831121423) (lf 9298239972726016966702) (lf 34636831121423) (lf 34636831121423)) (node (lf 141300197728417) (lf 108860778528776) (lf 141300197728417) (lf 141300197728417)) (node (lf 141303419347177) (lf 129753110380576) (lf 141303419347177) (lf 141303419347177)) (lf 3318163)) (node (node (lf 89464347826477860678582280) (lf 1071931486091722760) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 8255168603) (lf 8781496932788888633356) (lf 8255168603) (lf 8255168603)) (node (lf 1121531563521933496) (lf 122059750096976) (lf 1121531563521933496) (lf 1121531563521933496)) (lf 98966650126366))) (node (node (node (lf 1812127763) (lf 138553901154406) (lf 1812127763) (lf 1812127763)) (node (lf 93091568025198314593337364) (lf 13288529990) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134156258156770) (lf 120955809267726) (lf 134156258156770) (lf 134156258156770)) (lf 141303419248833)) (node (node (lf 1286173) (lf 9297969753449839362088) (lf 1286173) (lf 1286173)) (node (lf 139100906021037) (lf 78074452492296) (lf 139100906021037) (lf 139100906021037)) (node (lf 131957302001836) (lf 8560136011600552755226) (lf 131957302001836) (lf 131957302001836)) (lf 3309873)) (node (node (lf 8191075032088930599054) (lf 9298113881832055013440) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 126458200121478) (lf 140746616209416) (lf 126458200121478) (lf 126458200121478)) (node (lf 958563) (lf 8191291214212866113584) (lf 958563) (lf 958563)) (lf 3309935)) (node (node (lf 163834346553390) (lf 806232303759261710) (lf 163834346553390) (lf 163834346553390)) (node (lf 138553499295956) (lf 120955675049996) (lf 138553499295956) (lf 138553499295956)) (node (lf 70926889492541) (lf 127558113624156) (lf 70926889492541) (lf 70926889492541)) (lf 131952670539816)))) (node (node (node (node (lf 1006706695) (lf 136351119769646) (lf 1006706695) (lf 1006706695)) (node (lf 91277957943850287122137102) (lf 936847138716516372) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 53332690051153) (lf 7674512145478718750734) (lf 53332690051153) (lf 53332690051153)) (node (lf 115457138711704186634616894) (lf 8781695136252470034526) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 7822230218758660702340) (lf 9150341751067296202780) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3825639449) (lf 999913474472263760) (lf 3825639449) (lf 3825639449)) (node (lf 66527500754985) (lf 87970862596116) (lf 66527500754985) (lf 66527500754985)) (lf 3260685)) (node (node (lf 51131384569869) (lf 9372080988917983051816) (lf 51131384569869) (lf 51131384569869)) (node (lf 8523341855) (lf 7674539163777948139528) (lf 8523341855) (lf 8523341855)) (node (lf 70926084202601) (lf 8191345245313766752282) (lf 70926084202601) (lf 70926084202601)) (lf 3440961)) (node (node (lf 106113677893785) (lf 9150621013826612281444) (lf 106113677893785) (lf 106113677893785)) (node (lf 1826959) (lf 8190993956846249820172) (lf 1826959) (lf 1826959)) (node (lf 8389566549) (lf 127555966140476) (lf 8389566549) (lf 8389566549)) (lf 3391869))) (node (node (node (lf 83572078723204) (lf 131953878499386) (lf 83572078723204) (lf 83572078723204)) (node (lf 1369129474381430824) (lf 1044919782925033498) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 141302345490593) (lf 7674566188674247294990) (lf 141302345490593) (lf 141302345490593)) (lf 70927023743073)) (node (node (lf 18143619768341) (lf 9150593952646429409308) (lf 18143619768341) (lf 18143619768341)) (node (lf 1531963) (lf 15973376110) (lf 1531963) (lf 1531963)) (node (lf 136905372803241) (lf 8117504222524730900500) (lf 136905372803241) (lf 136905372803241)) (lf 3490073)) (node (node (lf 121508719763613) (lf 1144039661221429348) (lf 121508719763613) (lf 121508719763613)) (node (lf 70922862567473) (lf 9445453616455050592264) (lf 70922862567473) (lf 70922862567473)) (node (lf 111225898279995991999184944) (lf 8707755003485306273824) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (lf 3211601)) (node (node (lf 6912598055) (lf 891787497708085256) (lf 6912598055) (lf 6912598055)) (node (lf 134154714497172) (lf 6493974566855176880140) (lf 134154714497172) (lf 134154714497172)) (node (lf 2040055) (lf 140750776959046) (lf 2040055) (lf 2040055)) (lf 138548666662936))) (node (node (node (lf 1171471) (lf 138552693194836) (lf 1171471) (lf 1171471)) (node (lf 1080969475564880040) (lf 891816092325429308) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 827491) (lf 8191246159524894654478) (lf 827491) (lf 827491)) (lf 141304359002337)) (node (node (lf 50029859676187) (lf 1035922483570327592) (lf 50029859676187) (lf 50029859676187)) (node (lf 68723570860061) (lf 7305541231908302716936) (lf 68723570860061) (lf 68723570860061)) (node (lf 68726792478821) (lf 9445804903823055896596) (lf 68726792478821) (lf 68726792478821)) (lf 3375401)) (node (node (lf 52228882915343) (lf 8855301945472603127860) (lf 52228882915343) (lf 52228882915343)) (node (lf 141300197630113) (lf 8781541966586139164680) (lf 141300197630113) (lf 141300197630113)) (node (lf 141303419347121) (lf 8781641058972081029152) (lf 141303419347121) (lf 141303419347121)) (lf 3424615)) (node (node (lf 101716705222793) (lf 806241099718197260) (lf 101716705222793) (lf 101716705222793)) (node (lf 68725987057755) (lf 8191246158425383026700) (lf 68725987057755) (lf 68725987057755)) (node (lf 8389615675) (lf 140751448047696) (lf 8389615675) (lf 8389615675)) (lf 125354929586206))) (node (node (node (lf 10403111059) (lf 139654083887216) (lf 10403111059) (lf 10403111059)) (node (lf 1098981675319574676) (lf 990900777659367494) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 108203214782563847118798886) (lf 130851414065166) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 9482761497348356702400)) (node (node (lf 51129505521691) (lf 9150422822457658785832) (lf 51129505521691) (lf 51129505521691)) (node (lf 139101174472861) (lf 8707502788712033533960) (lf 139101174472861) (lf 139101174472861)) (node (lf 69826572574827) (lf 8191246166121964421146) (lf 69826572574827) (lf 69826572574827)) (lf 3359031)) (node (node (lf 8191210140077751713934) (lf 9371954901322555981888) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 7047094343) (lf 8781641045777941495816) (lf 7047094343) (lf 7047094343)) (node (lf 2007267) (lf 127555160834096) (lf 2007267) (lf 2007267)) (lf 3457393)) (node (node (lf 130304812884109) (lf 1112497969141694478) (lf 130304812884109) (lf 130304812884109)) (node (lf 138553297895580) (lf 130851279847436) (lf 138553297895580) (lf 138553297895580)) (node (lf 114852675792889672658419772) (lf 127558247841886) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (lf 11678351406))))) (node (node (node (node (node (lf 1106053) (lf 15302230116) (lf 1106053) (lf 1106053)) (node (lf 129754989961356) (lf 9530433550) (lf 129754989961356) (lf 129754989961356)) (node (lf 53332690001951) (lf 8560289126291302236172) (lf 53332690001951) (lf 53332690001951)) (node (lf 141304224522429) (lf 130857453863016) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 46732801187861) (lf 7822122132363240767512) (lf 46732801187861) (lf 46732801187861)) (node (lf 1515671) (lf 1071965574978715718) (lf 1515671) (lf 1515671)) (node (lf 9076870068535266394278) (lf 9445723835731228196878) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3293443)) (node (node (lf 51129237069837) (lf 9371810772940340330536) (lf 51129237069837) (lf 51129237069837)) (node (lf 9298023808194401632412) (lf 7305577260705321746440) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 69826438324271) (lf 8191291202118238208026) (lf 69826438324271) (lf 69826438324271)) (lf 3522871)) (node (node (lf 35736342732825) (lf 9298276011418640646208) (lf 35736342732825) (lf 35736342732825)) (node (lf 860169) (lf 9445732839631948070920) (lf 860169) (lf 860169)) (node (lf 2023635) (lf 8781641067768174051376) (lf 2023635) (lf 2023635)) (lf 3539315))) (node (node (node (lf 9597689991) (lf 116560312827956) (lf 9597689991) (lf 9597689991)) (node (lf 855780697969049742) (lf 1044916484390150164) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 70925010329633) (lf 6493947546356924235790) (lf 70925010329633) (lf 70925010329633)) (lf 9445881521099733975230)) (node (node (lf 2080579607) (lf 8264925057125391384604) (lf 2080579607) (lf 2080579607)) (node (lf 8120639529) (lf 1153035865829670992) (lf 8120639529) (lf 8120639529)) (node (lf 7047258153) (lf 8781442893991406600212) (lf 7047258153) (lf 7047258153)) (lf 3244303)) (node (node (lf 86322065875085) (lf 1116988376643207214) (lf 86322065875085) (lf 86322065875085)) (node (lf 12819325103) (lf 8707556831907562078216) (lf 12819325103) (lf 12819325103)) (node (lf 62129856716849) (lf 96767761055776) (lf 62129856716849) (lf 62129856716849)) (lf 3227973)) (node (node (lf 1008911880453079196) (lf 9372063014101892137072) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 16107962577) (lf 7305577262904345001996) (lf 16107962577) (lf 16107962577)) (node (lf 16712114389) (lf 8781641074365243818044) (lf 16712114389) (lf 16712114389)) (lf 3383707))) (node (node (node (lf 1155085) (lf 117660629778496) (lf 1155085) (lf 1155085)) (node (lf 97318524526761) (lf 891811144321777712) (lf 97318524526761) (lf 97318524526761)) (node (lf 1153045214564942032) (lf 7674638246268285353998) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 70926889590849)) (node (node (lf 88520954929289) (lf 9297915704756752678942) (lf 88520954929289) (lf 88520954929289)) (node (lf 138001394393243) (lf 1153042462899437660) (lf 138001394393243) (lf 138001394393243)) (node (lf 7449976939) (lf 9445669795834234535956) (lf 7449976939) (lf 7449976939)) (lf 3293467)) (node (node (lf 8117414157133615939732) (lf 9371810776238875213870) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 96718788228421268019740704) (lf 7305757404690416893960) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 132507192107185) (lf 8191291205416773091360) (lf 132507192107185) (lf 132507192107185)) (lf 3178845)) (node (node (lf 1384489) (lf 12013600776) (lf 1384489) (lf 1384489)) (node (lf 1108007568553951382) (lf 8781370831999322030092) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 13872528070710259515448) (lf 8781650087062056714310) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 116558702215196))) (node (node (node (lf 1215997190170861574) (lf 138553498501216) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 417811) (lf 1112510066856788028) (lf 417811) (lf 417811)) (node (lf 958565) (lf 114358739402766) (lf 958565) (lf 958565)) (lf 141304224751841)) (node (node (lf 10404369013426366930962) (lf 8486285992607378423848) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 11658900736126696767516) (lf 8781280757807751200776) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 1639378441399517284) (lf 8191075029336124031002) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3195179)) (node (node (lf 105014166282395) (lf 9298185932829023305780) (lf 105014166282395) (lf 105014166282395)) (node (lf 9445602264933327044768) (lf 8781587002582412951560) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 141303419117745) (lf 103365904662576) (lf 141303419117745) (lf 141303419117745)) (lf 3244397)) (node (node (lf 1044936280432255142) (lf 16577036300) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 68725987057693) (lf 114358605185036) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980598971) (lf 8560289163674697580624) (lf 16980598971) (lf 16980598971)) (lf 11544100904)))) (node (node (node (node (lf 1335431) (lf 105564793733166) (lf 1335431) (lf 1335431)) (node (lf 7449485359) (lf 1044933529370951694) (lf 7449485359) (lf 7449485359)) (node (lf 69825364451359) (lf 9445777877827245113356) (lf 69825364451359) (lf 69825364451359)) (node (lf 9445872513900345131196) (lf 140753461313646) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10182981059645553180693) (lf 7895918118056491204636) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 1564839) (lf 13960110160) (lf 1564839) (lf 1564839)) (node (lf 1908841) (lf 9445732842930482954254) (lf 1908841) (lf 1908841)) (lf 3547567)) (node (node (lf 51129505521685) (lf 8855464068462118993960) (lf 51129505521685) (lf 51129505521685)) (node (lf 4362592303) (lf 8191020976244990836744) (lf 4362592303) (lf 4362592303)) (node (lf 13503584177088541573166) (lf 9445669799132769419290) (lf 13503584177088541573166) (lf 13503584177088541573166)) (lf 3178813)) (node (node (lf 10625756967207516225564) (lf 9150666047623862812768) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1827025) (lf 5903597691702104670220) (lf 1827025) (lf 1827025)) (node (lf 2056371) (lf 108864268189756) (lf 2056371) (lf 2056371)) (lf 3424633))) (node (node (node (lf 13356032135) (lf 131953475846196) (lf 13356032135) (lf 13356032135)) (node (lf 8781505959783715618958) (lf 891797393312735258) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 70925010214945) (lf 84671925010446) (lf 70925010214945) (lf 70925010214945)) (lf 70927023841401)) (node (node (lf 10268893319) (lf 8855301932278463594524) (lf 10268893319) (lf 10268893319)) (node (lf 12416622745) (lf 14899142750) (lf 12416622745) (lf 12416622745)) (node (lf 8121032745) (lf 108861583835156) (lf 8121032745) (lf 8121032745)) (lf 3178773)) (node (node (lf 121506572230797) (lf 1026926279700283456) (lf 121506572230797) (lf 121506572230797)) (node (lf 17114325167) (lf 7674566185375712411656) (lf 17114325167) (lf 17114325167)) (node (lf 70926084186161) (lf 8117414157129253093408) (lf 70926084186161) (lf 70926084186161)) (lf 3162443)) (node (node (lf 19596214312) (lf 806222407751811080) (lf 19596214312) (lf 19596214312)) (node (lf 1744981) (lf 7305604284502109274124) (lf 1744981) (lf 1744981)) (node (lf 16980549813) (lf 8707800060372300988486) (lf 16980549813) (lf 16980549813)) (lf 85772107743256))) (node (node (node (lf 17985404941) (lf 131954281152576) (lf 17985404941) (lf 17985404941)) (node (lf 106114751766697) (lf 990890336124108848) (lf 106114751766697) (lf 106114751766697)) (node (lf 1153045214564843680) (lf 8781442890692871716878) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 70926621089889)) (node (node (lf 6789122479188201341064) (lf 8855446048566051340318) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1126003273486450842) (lf 1071984266676387944) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 7449960547) (lf 129752305074196) (lf 7449960547) (lf 7449960547)) (lf 3277089)) (node (node (lf 18144022454287) (lf 9371972905825460846638) (lf 18144022454287) (lf 18144022454287)) (node (lf 106115557171377) (lf 8560136001704948105224) (lf 106115557171377) (lf 106115557171377)) (node (lf 141303419363537) (lf 120957017227296) (lf 141303419363537) (lf 141303419363537)) (lf 3342685)) (node (node (lf 7046832169) (lf 1062947927477813256) (lf 7046832169) (lf 7046832169)) (node (lf 6376104027) (lf 8781442889593360089100) (lf 6376104027) (lf 6376104027)) (node (lf 1153058410315284712) (lf 9445795924111591833670) (lf 1153058410315284712) (lf 1153058410315284712)) (lf 138548935098396))) (node (node (node (lf 1204243) (lf 136354743648356) (lf 1204243) (lf 1204243)) (node (lf 1466515) (lf 936857586157355078) (lf 1466515) (lf 1466515)) (node (lf 1099008067021611234) (lf 8707800029585975410702) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 141303956250849)) (node (node (lf 102265185861787) (lf 7084360464600666636328) (lf 102265185861787) (lf 102265185861787)) (node (lf 106115557187741) (lf 6936615357632695353352) (lf 106115557187741) (lf 106115557187741)) (node (lf 139104127590573) (lf 8781442897289941483546) (lf 139104127590573) (lf 139104127590573)) (lf 3522863)) (node (node (lf 105014032031887) (lf 9298167921729048674362) (lf 105014032031887) (lf 105014032031887)) (node (lf 1630279) (lf 127552476479496) (lf 1630279) (lf 1630279)) (node (lf 9445818464106941382832) (lf 8781541988576371720240) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 3162479)) (node (node (lf 19999309870) (lf 1044933529236733964) (lf 19999309870) (lf 19999309870)) (node (lf 12839492372788973043740) (lf 8707800028486463782924) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 68727732019293) (lf 9445795929609149972560) (lf 68727732019293) (lf 68727732019293)) (lf 105564391079976)))) (node (node (node (node (lf 10000343173) (lf 125356003328046) (lf 10000343173) (lf 10000343173)) (node (lf 4228243471) (lf 806229005626982420) (lf 4228243471) (lf 4228243471)) (node (lf 140202833862815) (lf 6493920524759159963662) (lf 140202833862815) (lf 140202833862815)) (node (lf 9445872510601273245884) (lf 8781695135152958406748) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 6641530511650192507012) (lf 6641584557038233780252) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1515577) (lf 990906279244038224) (lf 1515577) (lf 1515577)) (node (lf 7584161895) (lf 8191048004439824875540) (lf 7584161895) (lf 7584161895)) (lf 3178765)) (node (node (lf 33537050976269) (lf 9150666016837537234984) (lf 33537050976269) (lf 33537050976269)) (node (lf 8523341883) (lf 6493947543058389352456) (lf 8523341883) (lf 8523341883)) (node (lf 70926084202605) (lf 129752707727386) (lf 70926084202605) (lf 70926084202605)) (lf 3350935)) (node (node (lf 106113677910169) (lf 9372063005305799114848) (lf 106113677910169) (lf 106113677910169)) (node (lf 1958087) (lf 7674485122781442850828) (lf 1958087) (lf 1958087)) (node (lf 2007157) (lf 114361826410556) (lf 2007157) (lf 2007157)) (lf 3187075))) (node (node (node (lf 1188972293469052934) (lf 105565599039546) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 62125695688745) (lf 10335182874) (lf 62125695688745) (lf 62125695688745)) (node (lf 123710025212065) (lf 6493974567954688507918) (lf 123710025212065) (lf 123710025212065)) (lf 70927023808625)) (node (node (lf 14429708439) (lf 8265105201110486532124) (lf 14429708439) (lf 14429708439)) (node (lf 16711688377) (lf 15839158380) (lf 16711688377) (lf 16711688377)) (node (lf 136904835915945) (lf 8781541973183208931348) (lf 136904835915945) (lf 136904835915945)) (lf 3293461)) (node (node (lf 121506840682645) (lf 1144037462198173792) (lf 121506840682645) (lf 121506840682645)) (node (lf 70922862583857) (lf 8560009900915381501960) (lf 70922862583857) (lf 70922862583857)) (node (lf 62129454063665) (lf 108862389141536) (lf 62129454063665) (lf 62129454063665)) (lf 3293515)) (node (node (lf 1368103) (lf 806232303356608520) (lf 1368103) (lf 1368103)) (node (lf 7852433429) (lf 8191048000041778364428) (lf 7852433429) (lf 7852433429)) (node (lf 1040503) (lf 127556637229126) (lf 1040503) (lf 1040503)) (lf 116558433779736))) (node (node (node (lf 11543879812) (lf 123159530176596) (lf 11543879812) (lf 11543879812)) (node (lf 8855301943827497320616) (lf 1062947930162167856) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 15504023779) (lf 8560136005003482988558) (lf 15504023779) (lf 15504023779)) (lf 116061638510497148122693696)) (node (node (lf 828750302635278472) (lf 810742502201393192) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 68723839311931) (lf 1153051258992459884) (lf 68723839311931) (lf 68723839311931)) (node (lf 1007723) (lf 8560289130689348747284) (lf 1007723) (lf 1007723)) (lf 3227941)) (node (node (lf 52229017165839) (lf 9372026949020989390894) (lf 52229017165839) (lf 52229017165839)) (node (lf 106115288670369) (lf 8117459179931387346952) (lf 106115288670369) (lf 106115288670369)) (node (lf 132507057856721) (lf 130852622024736) (lf 132507057856721) (lf 132507057856721)) (lf 3342687)) (node (node (lf 97318121824393) (lf 1153019920025387016) (lf 97318121824393) (lf 97318121824393)) (node (lf 6376087579) (lf 7674737324360576057356) (lf 6376087579) (lf 6376087579)) (node (lf 1153058410315186360) (lf 127557308317776) (lf 1153058410315186360) (lf 1153058410315186360)) (lf 102265185058846))) (node (node (node (lf 5570256915) (lf 139653412798566) (lf 5570256915) (lf 5570256915)) (node (lf 846777897163571348) (lf 16577511494) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 134156258181349) (lf 122055320911886) (lf 134156258181349) (lf 134156258181349)) (lf 9482770506747171700928)) (node (node (lf 18143888236565) (lf 9371756729744811786280) (lf 18143888236565) (lf 18143888236565)) (node (lf 139101174472885) (lf 8117206978352254140424) (lf 139101174472885) (lf 139101174472885)) (node (lf 138554573168812) (lf 7674737332057157451802) (lf 138554573168812) (lf 138554573168812)) (lf 3326257)) (node (node (lf 8191210140627843104918) (lf 8855446067257749012544) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 663623) (lf 8191345235418162102280) (lf 663623) (lf 663623)) (node (lf 111830139851395718072385586) (lf 8781587024572645507120) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3342703)) (node (node (lf 103915728511117) (lf 806241099852414990) (lf 103915728511117) (lf 103915728511117)) (node (lf 123160135106716) (lf 122055186694156) (lf 123160135106716) (lf 123160135106716)) (node (lf 70926889361469) (lf 129757136912476) (lf 70926889361469) (lf 70926889361469)) (lf 136350717116456)))) (node (node (node (node (lf 4764803079) (lf 138550143057966) (lf 4764803079) (lf 4764803079)) (node (lf 97318524477583) (lf 9932529684) (lf 97318524477583) (lf 97318524477583)) (node (lf 70925010329693) (lf 81373390077966) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304358887647) (lf 8781713150650979549278) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 7822230220957683957892) (lf 9297915703657241051164) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8120639541) (lf 1044949474772582480) (lf 8120639541) (lf 8120639541)) (node (lf 7047274537) (lf 8560009907512451268628) (lf 7047274537) (lf 7047274537)) (lf 3293453)) (node (node (lf 88521223397525) (lf 810743601981456430) (lf 88521223397525) (lf 88521223397525)) (node (lf 12953575611) (lf 84671522357256) (lf 12953575611) (lf 12953575611)) (node (lf 62129856913489) (lf 8707863086577828479002) (lf 62129856913489) (lf 62129856913489)) (lf 3522881)) (node (node (lf 123705863938201) (lf 9150666049822886068324) (lf 123705863938201) (lf 123705863938201)) (node (lf 1958031) (lf 8559928838321111941132) (lf 1958031) (lf 1958031)) (node (lf 8389566517) (lf 129754989428796) (lf 8389566517) (lf 8389566517)) (lf 3416479))) (node (node (node (lf 92368171745412) (lf 136351925076026) (lf 92368171745412) (lf 92368171745412)) (node (lf 11216124835161333678120) (lf 891800691847618592) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 141302345474257) (lf 87970459942926) (lf 141302345474257) (lf 141302345474257)) (lf 70927023743041)) (node (node (lf 18143619768329) (lf 9298167905236374257692) (lf 18143619768329) (lf 18143619768329)) (node (lf 4094124059) (lf 15972884590) (lf 4094124059) (lf 4094124059)) (node (lf 1080992019110461608) (lf 8191291198819703324692) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3162395)) (node (node (lf 103914386137229) (lf 8412580084404233699374) (lf 103914386137229) (lf 103914386137229)) (node (lf 70922862567457) (lf 7674638242969750470664) (lf 70922862567457) (lf 70922862567457)) (node (lf 111225898279995991730552880) (lf 8781541979780278698016) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3260753)) (node (node (lf 15503532199) (lf 891811141637423112) (lf 15503532199) (lf 15503532199)) (node (lf 1098999269653364884) (lf 7674566187574735667212) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2089207) (lf 8707854103567829532742) (lf 2089207) (lf 2089207)) (lf 139648178307096))) (node (node (node (lf 25840603750407) (lf 138552827412566) (lf 25840603750407) (lf 25840603750407)) (node (lf 1080969475564863656) (lf 891816088298897468) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 7315726437) (lf 8560181040999756775438) (lf 7315726437) (lf 7315726437)) (lf 141304359002305)) (node (node (lf 50031738724379) (lf 1116987276863143976) (lf 50031738724379) (lf 50031738724379)) (node (lf 35738221977629) (lf 7674476113383164837896) (lf 35738221977629) (lf 35738221977629)) (node (lf 68727060930661) (lf 6936696432321592819738) (lf 68727060930661) (lf 68727060930661)) (lf 3424553)) (node (node (lf 52228882882575) (lf 8412670159695316156468) (lf 52228882882575) (lf 52228882882575)) (node (lf 7121298999747529801888) (lf 114358336749576) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 132507057660081) (lf 9445723845626832846880) (lf 132507057660081) (lf 132507057660081)) (lf 3457383)) (node (node (lf 128105521225897) (lf 846775145632071692) (lf 128105521225897) (lf 128105521225897)) (node (lf 53332555816989) (lf 8560181039900245147660) (lf 53332555816989) (lf 53332555816989)) (node (lf 8523833435) (lf 8191345275000580702288) (lf 8523833435) (lf 8523833435)) (lf 131951999451166))) (node (node (node (lf 14161240211) (lf 138555109113976) (lf 14161240211) (lf 14161240211)) (node (lf 93696104730989123072213014) (lf 999907975236206643) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 108203214755541699262988326) (lf 140747018862606) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3162371)) (node (node (lf 15944730714125) (lf 9297996775047603634216) (lf 15944730714125) (lf 15944730714125)) (node (lf 139100905906333) (lf 8781289765007005958152) (lf 139100905906333) (lf 139100905906333)) (node (lf 62129856929839) (lf 8707755000186771390490) (lf 62129856929839) (lf 62129856929839)) (lf 3408183)) (node (node (lf 1318945) (lf 9298185939426093072448) (lf 1318945) (lf 1318945)) (node (lf 5436399625) (lf 9445723832432693313544) (lf 5436399625) (lf 5436399625)) (node (lf 2007251) (lf 129754184122416) (lf 2007251) (lf 2007251)) (lf 3482023)) (node (node (lf 103365905588364) (lf 936847138313863182) (lf 103365905588364) (lf 103365905588364)) (node (lf 1826911) (lf 140746884644876) (lf 1826911) (lf 1826911)) (node (lf 114852675792889672658288700) (lf 129757271130206) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 12081004596))))) (node (node (node (node (node (lf 1204357) (lf 16107536496) (lf 1204357) (lf 1204357)) (node (lf 1062952877965025420) (lf 16577052686) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 69825498701855) (lf 8781650055176219508748) (lf 69825498701855) (lf 69825498701855)) (node (lf 139104664527069) (lf 140753058660456) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10182836931263069331474) (lf 8264843990133075312664) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 1564851) (lf 1153030364848504883) (lf 1564851) (lf 1564851)) (node (lf 9076843046387410583718) (lf 8560289127390813863950) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3318163)) (node (node (lf 51131384569883) (lf 9150593959243499175976) (lf 51131384569883) (lf 51131384569883)) (node (lf 9298010295745849426076) (lf 7674512142180183867400) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 69826438291503) (lf 8560226083593100328986) (lf 69826438291503) (lf 69826438291503)) (lf 3359035)) (node (node (lf 53330676293657) (lf 9372062987713613070400) (lf 53330676293657) (lf 53330676293657)) (node (lf 876635) (lf 8781695088973470040072) (lf 876635) (lf 876635)) (node (lf 2023603) (lf 8560289146082511536176) (lf 2023603) (lf 2023603)) (lf 3252619))) (node (node (node (lf 10134560903) (lf 123157382692916) (lf 10134560903) (lf 10134560903)) (node (lf 1071961176731410598) (lf 1044916485397217300) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 70925010313297) (lf 6936669404126758780942) (lf 70925010313297) (lf 70925010313297)) (lf 9445881518900173848766)) (node (node (lf 5838725143) (lf 7084360458003596869660) (lf 5838725143) (lf 5838725143)) (node (lf 8120639513) (lf 14764703795) (lf 8120639513) (lf 8120639513)) (node (lf 8121098345) (lf 103364025614356) (lf 8121098345) (lf 8121098345)) (lf 3260687)) (node (node (lf 103914386186389) (lf 954862088592457780) (lf 103914386186389) (lf 103914386186389)) (node (lf 12819325087) (lf 8781343808202534502408) (lf 12819325087) (lf 12819325087)) (node (lf 70926084186217) (lf 8560081971703559094304) (lf 70926084186217) (lf 70926084186217)) (lf 3260741)) (node (node (lf 1008911880453062808) (lf 9372081028500401651824) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 14430150867) (lf 81373255860236) (lf 14430150867) (lf 14430150867)) (node (lf 16712114357) (lf 114362497499206) (lf 16712114357) (lf 16712114357)) (lf 3441023))) (node (node (node (lf 17985404941) (lf 123158187999296) (lf 17985404941) (lf 17985404941)) (node (lf 106114751783085) (lf 936847140595564592) (lf 106114751783085) (lf 106114751783085)) (node (lf 1013431976714698912) (lf 96766553096206) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 70926889525345)) (node (node (lf 88520954912905) (lf 1144008873956327454) (lf 88520954912905) (lf 88520954912905)) (node (lf 138001528610971) (lf 1153042459476811868) (lf 138001528610971) (lf 138001528610971)) (node (lf 7315742819) (lf 120956211920916) (lf 7315742819) (lf 7315742819)) (lf 3326235)) (node (node (lf 8117414157133615939724) (lf 8855392014166615818286) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 106115691323553) (lf 103363220307976) (lf 106115691323553) (lf 106115691323553)) (node (lf 141303419363561) (lf 8707800039481580060704) (lf 141303419363561) (lf 141303419363561)) (lf 3195229)) (node (node (lf 3288670247) (lf 990890333439754248) (lf 3288670247) (lf 3288670247)) (node (lf 1108003719927611542) (lf 7674638245168773726220) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 13872496543863466164280) (lf 9445732873716808532038) (lf 13872496543863466164280) (lf 13872496543863466164280)) (lf 123155772080156))) (node (node (node (lf 96217938911367) (lf 139653010145376) (lf 96217938911367) (lf 96217938911367)) (node (lf 1482931) (lf 1044938479656304700) (lf 1482931) (lf 1482931)) (node (lf 130307766132963) (lf 8117504219226196017166) (lf 130307766132963) (lf 130307766132963)) (lf 141304224751809)) (node (node (lf 102815008792731) (lf 9297942731852075089960) (lf 102815008792731) (lf 102815008792731)) (node (lf 11658900734477227950108) (lf 5460875831733246869512) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1639378441600868452) (lf 7674638252865355120666) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3244331)) (node (node (lf 122606352326811) (lf 9372026952319524274228) (lf 122606352326811) (lf 122606352326811)) (node (lf 9445602263833815416992) (lf 9445669789237164769288) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 9445818464107210014928) (lf 108863462883376) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 3260781)) (node (node (lf 1044936279962468488) (lf 990868890009886732) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 12839492374438441861204) (lf 8117504218126684389388) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 17114816699) (lf 8781650092559614853200) (lf 17114816699) (lf 17114816699)) (lf 95668786282536)))) (node (node (node (node (lf 1335443) (lf 116559910174766) (lf 1335443) (lf 1335443)) (node (lf 61026184060943) (lf 1062947927880466446) (lf 61026184060943) (lf 61026184060943)) (node (lf 69825364418591) (lf 9445804899425009385484) (lf 69825364418591) (lf 69825364418591)) (node (lf 9445872513900345000124) (lf 8560289170271767347292) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 99516339658901) (lf 8264852999531353325596) (lf 99516339658901) (lf 99516339658901)) (node (lf 1564823) (lf 13959618640) (lf 1564823) (lf 1564823)) (node (lf 62129454243941) (lf 9445777878926756741134) (lf 62129454243941) (lf 62129454243941)) (lf 3383707)) (node (node (lf 33537319477261) (lf 9150611973642008690728) (lf 33537319477261) (lf 33537319477261)) (node (lf 4362592287) (lf 8559955857719852957704) (lf 4362592287) (lf 4362592287)) (node (lf 13503584177088541540398) (lf 120956614574106) (lf 13503584177088541540398) (lf 13503584177088541540398)) (lf 3244349)) (node (node (lf 10625756967207516225560) (lf 9298240000213807661152) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 1958097) (lf 6493893502061884063756) (lf 1958097) (lf 1958097)) (node (lf 1859763) (lf 8117459208518689669180) (lf 1859763) (lf 1859763)) (lf 3449251))) (node (node (node (lf 1122313) (lf 136351522422836) (lf 1122313) (lf 1122313)) (node (lf 1071961176664227982) (lf 891811142845382682) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12987084341976450695200) (lf 8191048001141289992206) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 70927023841393)) (node (node (lf 14429659287) (lf 8265096193911231774748) (lf 14429659287) (lf 14429659287)) (node (lf 16711622837) (lf 15570108467) (lf 16711622837) (lf 16711622837)) (node (lf 132506789404901) (lf 8117459186528457113620) (lf 132506789404901) (lf 132506789404901)) (lf 3195157)) (node (node (lf 121508719730843) (lf 1144019870012129344) (lf 121508719730843) (lf 121508719730843)) (node (lf 17114325151) (lf 87970057289736) (lf 17114325151) (lf 17114325151)) (node (lf 62129722499121) (lf 8560136014899087638560) (lf 62129722499121) (lf 62129722499121)) (lf 3195211)) (node (node (lf 19596607528) (lf 806225706286743560) (lf 19596607528) (lf 19596607528)) (node (lf 6241820755) (lf 7674539165976971395084) (lf 6241820755) (lf 6241820755)) (node (lf 16443547829) (lf 8781587036667273412678) (lf 16443547829) (lf 16443547829)) (lf 86871619387416))) (node (node (node (lf 95118293049477) (lf 136352327729216) (lf 95118293049477) (lf 95118293049477)) (node (lf 132503030833321) (lf 999897535378866224) (lf 132503030833321) (lf 132503030833321)) (node (lf 1153045214430625952) (lf 7305757407988951777294) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 70926621089857)) (node (node (lf 720660063086346376) (lf 9371954882630858309662) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1548349) (lf 1153049059969204328) (lf 1548349) (lf 1548349)) (node (lf 8255299691) (lf 130851816718356) (lf 8255299691) (lf 8255299691)) (lf 3326241)) (node (node (lf 52229017165851) (lf 9150620984139798331438) (lf 52229017165851) (lf 52229017165851)) (node (lf 106115557105825) (lf 8781496930589865377800) (lf 106115557105825) (lf 106115557105825)) (node (lf 141303419363505) (lf 122056528871456) (lf 141303419363505) (lf 141303419363505)) (lf 3162463)) (node (node (lf 7046766601) (lf 1071931485487259656) (lf 7046766601) (lf 7046766601)) (node (lf 6241869851) (lf 103363488743436) (lf 6241869851) (lf 6241869851)) (node (lf 9445854497302812360888) (lf 9445804931310846591046) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 11544018974))) (node (node (node (lf 1812111379) (lf 138553766936676) (lf 1812111379) (lf 1812111379)) (node (lf 1482805) (lf 13288128563) (lf 1482805) (lf 1482805)) (node (lf 129757943210210) (lf 8781587005880947834894) (lf 129757943210210) (lf 129757943210210)) (lf 141303956250817)) (node (node (lf 102265051635858) (lf 8264952085320225423400) (lf 102265051635858) (lf 102265051635858)) (node (lf 103916399665325) (lf 7305550239107557474312) (lf 103916399665325) (lf 103916399665325)) (node (lf 138554573168868) (lf 103364428267546) (lf 138554573168868) (lf 138554573168868)) (lf 3178801)) (node (node (lf 122608365592731) (lf 9298185936127558189114) (lf 122608365592731) (lf 122608365592731)) (node (lf 6912925767) (lf 129751499767816) (lf 6912925767) (lf 6912925767)) (node (lf 9445818463007429755056) (lf 114361021104176) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 3211631)) (node (node (lf 163834346553390) (lf 1044912087350706188) (lf 163834346553390) (lf 163834346553390)) (node (lf 12839492374438441811996) (lf 8781587004781436207116) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 68727731888189) (lf 9445804936808404729936) (lf 68727731888189) (lf 68727731888189)) (lf 116559507521576)))) (node (node (node (node (lf 10000375941) (lf 126455514972206) (lf 10000375941) (lf 10000375941)) (node (lf 7449600047) (lf 806241100255068180) (lf 7449600047) (lf 7449600047)) (node (lf 1144037465621446814) (lf 6936642382528994508814) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 70927023726687) (lf 9445777921807710224476) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 7822122132367603810436) (lf 6862945485923151052828) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4362543157) (lf 1112510068198965328) (lf 4362543157) (lf 4362543157)) (node (lf 62129454243881) (lf 8559982885914686996500) (lf 62129454243881) (lf 62129454243881)) (lf 3195149)) (node (node (lf 51129237020685) (lf 9298275998224501112872) (lf 51129237020685) (lf 51129237020685)) (node (lf 4228243487) (lf 6936669400828223897608) (lf 4228243487) (lf 4228243487)) (node (lf 62129856946257) (lf 130852219371546) (lf 62129856946257) (lf 62129856946257)) (lf 3375425)) (node (node (lf 123705863954585) (lf 9372081019704308629600) (lf 123705863954585) (lf 123705863954585)) (node (lf 1630351) (lf 78074720927756) (lf 1630351) (lf 1630351)) (node (lf 8121131093) (lf 120958896275516) (lf 8121131093) (lf 8121131093)) (lf 3219847))) (node (node (node (lf 92919001325701) (lf 125356808634426) (lf 92919001325701) (lf 92919001325701)) (node (lf 62126769446959) (lf 12013748250) (lf 62126769446959) (lf 62126769446959)) (node (lf 141302345490641) (lf 6936696425724523053070) (lf 141302345490641) (lf 141302345490641)) (lf 70927023808609)) (node (node (lf 14429642887) (lf 9371909845535072895004) (lf 14429642887) (lf 14429642887)) (node (lf 16711622825) (lf 15838666860) (lf 16711622825) (lf 16711622825)) (node (lf 132506789388457) (lf 9445624759837960749076) (lf 132506789388457) (lf 132506789388457)) (lf 3326229)) (node (node (lf 103914654638221) (lf 1035953270164340836) (lf 103914654638221) (lf 103914654638221)) (node (lf 35738222010401) (lf 8707583853505326350344) (lf 35738222010401) (lf 35738222010401)) (node (lf 70926083956785) (lf 8117459193125526880288) (lf 70926083956785) (lf 70926083956785)) (lf 3342667)) (node (node (lf 3154452519) (lf 806241099449761800) (lf 3154452519) (lf 3154452519)) (node (lf 134155184283858) (lf 8559982881516640485388) (lf 134155184283858) (lf 134155184283858)) (node (lf 974951) (lf 129755660517446) (lf 974951) (lf 974951)) (lf 125354526933016))) (node (node (node (lf 11544002701) (lf 125358553464916) (lf 11544002701) (lf 11544002701)) (node (lf 1080961229026328744) (lf 1071955129416925232) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 15504007331) (lf 108861181181966) (lf 15504007331) (lf 15504007331)) (lf 141304359002361)) (node (node (lf 828750302635262088) (lf 837764099965665320) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 33539064504349) (lf 5239505895649074839560) (lf 33539064504349) (lf 33539064504349)) (node (lf 1941613) (lf 9445732846229017837588) (lf 1941613) (lf 1941613)) (lf 3309861)) (node (node (lf 17044242358287) (lf 8264979113515059462196) (lf 17044242358287) (lf 17044242358287)) (node (lf 141300197695665) (lf 8191246156226359771144) (lf 141300197695665) (lf 141300197695665)) (node (lf 132507057856689) (lf 8191345248612301635616) (lf 132507057856689) (lf 132507057856689)) (lf 3375457)) (node (node (lf 128104984289447) (lf 806222408020246540) (lf 128104984289447) (lf 128104984289447)) (node (lf 8255135771) (lf 108861046964236) (lf 8255135771) (lf 8255135771)) (node (lf 2056315) (lf 129756331606096) (lf 2056315) (lf 2056315)) (lf 105563719991326))) (node (node (node (lf 10134659219) (lf 136355548954736) (lf 10134659219) (lf 10134659219)) (node (lf 1098981675520925874) (lf 990900775847247923) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1892455) (lf 127552879132686) (lf 1892455) (lf 1892455)) (lf 9482770506746634698944)) (node (node (lf 18143888236557) (lf 7084387486198430908456) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115557073053) (lf 8190993954647226564616) (lf 106115557073053) (lf 106115557073053)) (node (lf 138554371768492) (lf 108861986488346) (lf 138554371768492) (lf 138554371768492)) (lf 3391797)) (node (node (lf 8191210140627843104910) (lf 9150593972437638709312) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 860231) (lf 8560280116893024223240) (lf 860231) (lf 860231)) (node (lf 2023669) (lf 120958090969136) (lf 2023669) (lf 2023669)) (lf 3375473)) (node (node (lf 130304812916909) (lf 846775145766289422) (lf 130304812916909) (lf 130304812916909)) (node (lf 1135030266232471708) (lf 127552744914956) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 68727329235005) (lf 130856648556636) (lf 68727329235005) (lf 68727329235005)) (lf 138549740404776)))) (node (node (node (node (lf 1543626759) (lf 139649654702126) (lf 1543626759) (lf 1543626759)) (node (lf 131403519221927) (lf 12013699092) (lf 131403519221927) (lf 131403519221927)) (node (lf 53332690051105) (lf 8191020979543525720078) (lf 53332690051105) (lf 53332690051105)) (node (lf 141304358887615) (lf 9445804944504986124382) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 7822230220957885309060) (lf 1008900885000749084) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 4362543145) (lf 1062963873282097232) (lf 4362543145) (lf 4362543145)) (node (lf 66528037642341) (lf 7674638249566820237332) (lf 66528037642341) (lf 66528037642341)) (lf 3326221)) (node (node (lf 88521223397517) (lf 1026916384095633454) (lf 88521223397517) (lf 88521223397517)) (node (lf 12953575599) (lf 8117261021547782684680) (lf 12953575599) (lf 12953575599)) (node (lf 62129856913457) (lf 8781650062872800903194) (lf 62129856913457) (lf 62129856913457)) (lf 3547567)) (node (node (lf 123708011454617) (lf 9372026978707803340900) (lf 123708011454617) (lf 123708011454617)) (node (lf 1712209) (lf 8707502790911056789516) (lf 1712209) (lf 1712209)) (node (lf 7852564533) (lf 130854501072956) (lf 7852564533) (lf 7852564533)) (lf 3441021))) (node (node (node (lf 756688309476966532) (lf 138550948364346) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1369155862660497448) (lf 10737836064) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 123709890896033) (lf 8191075022739054264334) (lf 123709890896033) (lf 123709890896033)) (lf 70927023611969)) (node (node (lf 18143619751945) (lf 9371954881531346681884) (lf 18143619751945) (lf 18143619751945)) (node (lf 4228341787) (lf 16577839214) (lf 4228341787) (lf 4228341787)) (node (lf 1117020816129425576) (lf 8560226080294565445652) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3195163)) (node (node (lf 121506572181645) (lf 8486367060699206123566) (lf 121506572181645) (lf 121506572181645)) (node (lf 70922862469153) (lf 96766150443016) (lf 70922862469153) (lf 70922862469153)) (node (lf 132507192107241) (lf 9445624766435030515744) (lf 132507192107241) (lf 132507192107241)) (lf 3293521)) (node (node (lf 15503515811) (lf 891787500996575240) (lf 15503515811) (lf 15503515811)) (node (lf 134155184283796) (lf 87970325725196) (lf 134155184283796) (lf 134155184283796)) (node (lf 2023655) (lf 8781641079862801956934) (lf 2023655) (lf 2023655)) (lf 11544002588))) (node (node (node (lf 148436083138566) (lf 125359358771296) (lf 148436083138566) (lf 148436083138566)) (node (lf 1466419) (lf 12616958003) (lf 1466419) (lf 1466419)) (node (lf 7315726437) (lf 8707754993589701623822) (lf 7315726437) (lf 7315726437)) (lf 141304358969569)) (node (node (lf 10404224882845128286226) (lf 1144008874627416104) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 68723839311925) (lf 76974940848136) (lf 68723839311925) (lf 68723839311925)) (node (lf 13429788193594314408036) (lf 7674566195271317061658) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3457321)) (node (node (lf 52231030431759) (lf 8855392017465150701620) (lf 52231030431759) (lf 52231030431759)) (node (lf 9445602264933595545776) (lf 8117504215927661133832) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 141303419314385) (lf 8781650066171335786528) (lf 141303419314385) (lf 141303419314385)) (lf 3539303)) (node (node (lf 128104984289417) (lf 936847138179645452) (lf 128104984289417) (lf 128104984289417)) (node (lf 68725718605909) (lf 8707754992490189996044) (lf 68725718605909) (lf 68725718605909)) (node (lf 8523833403) (lf 8707854109065387671632) (lf 8523833403) (lf 8523833403)) (lf 136350046027806))) (node (node (node (lf 1220629) (lf 139654620758136) (lf 1220629) (lf 1220629)) (node (lf 1515699) (lf 1044943972181000243) (lf 1515699) (lf 1515699)) (node (lf 108203214782563847118569510) (lf 8191345238716696985614) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3195139)) (node (node (lf 33537051025429) (lf 9371783751342576058408) (lf 33537051025429) (lf 33537051025429)) (node (lf 7084401006900703232156) (lf 9445372551661757775880) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 69826572574823) (lf 8781541976481743814682) (lf 69826572574823) (lf 69826572574823)) (lf 3424567)) (node (node (lf 35736342749209) (lf 9150666030031676768320) (lf 35736342749209) (lf 35736342749209)) (node (lf 7047012361) (lf 8560289124092278980616) (lf 7047012361) (lf 7047012361)) (node (lf 2007219) (lf 130853695766576) (lf 2007219) (lf 2007219)) (lf 3391859)) (node (node (lf 129754989985965) (lf 936826795805245454) (lf 129754989985965) (lf 129754989985965)) (node (lf 69825498701915) (lf 8191345237617185357836) (lf 69825498701915) (lf 69825498701915)) (node (lf 141304224719069) (lf 130856782774366) (lf 141304224719069) (lf 141304224719069)) (lf 12886310976))))))
set_option maxRecDepth 524288 in
private def p25834 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c0e39a83888e031cb41c4427d8e0609f237fc70104f91bf637f827c8cff1bf413e40038cfe000a342c68500051a0634080028cfb19f40014eb7823e014a756c5bb1d593ad618c8eb4837b16fc0de4e9d87523ada15bc2b71d3939c62dd8e708b9b16ec2e645d58b761752739c5bb1ce539d62df8e748c4316f431046298b7a18a2311c5bd0c45174e2dd85d28b9f16ec2e746278b7a189a243c5bf090d07062df81c0891716fc24544898b7e12220d4c26b03510f2e2e083ca878b17041e243c98b820f22242c587090911d625c84749d4703f40378ea300991dce3a987729e5f132c75e4f2d8c2e14321aac3551e53009c7944f2b868e088c12d4f2980520a4a793c1391ddd3c9639d80438d2e011a020c1df000b010400280429e4717e41f54e4d84fa15d472686fc9e430aac04a4f1583c20a4a66fccdf021e3c5266fcbbd0206337a778c6870d891c1613e871f0e0934b633b8ef10cf11afe3cb86be8e8f1d1c083811319bd1d1e6a180f91a051c7638e874688ab130c2608455091533c62e5867a99bb337407b811119e13376696810519b91a5e3cb869694cb298c53282929e3f0cfc6d0474b8e961dc43934f1d9e3a2ffc0838bb49e3b040c08d8d1a9e37058c76b4f018bf2138a371cf010dc5338e73582409783009400a803897670c8478d8178819b0acc78480cc97572eac08780f902262eca5d5cbc10236041c5d54bc19782040c6714f1b850a0d7278cc6cd03113c5e19c82408eb71e3c3ad46f58e2a1bd23bfc77f0ae93c5607c8bae9e2738dc3864f1187d23c3e76f873a8ec71d8c3cb873a9e1b0eb41fd4f0b8ec21e5437181ec8d5f1e5c3574f09851e0d72783c5f31b753c1604586b18f0e1ac2781c06f01c91af635e8f018f2a1c823a1c78f0e850b2e13482ca9dff1af43ca86c89dfb009477dc01300791b3e38a86ce9df30ce40c64ef780961da634e87530ed23bd623184e09de701bc0434ef18b42184a2f2c5e505953bbe00980528dcb1bc43cb86e503d93bb647e82d111e53bae159835c9dd310741f54ee784de06ca772ce690ec13b8e063803a8d3f1c5434f46cd8ee21b32770c6e30f2a1bba76fc7970e8d0f1e2e083c69dbb398c1f54edb8b56183276cc11307d53b5e03c80ea9dab04e40294ed38de61cfa242c2890b1e1212361c7710d853b462148df69d9f07347364ec99d920122766c5f902360d662718e2f00950d2e1a5835905253b2e136826b00213b2671784e29d8f37c42148d4e8de71d4c3794ec586ea36ea761c00700b13b060f080c9007d3afe08480469d7b013475dce2f09c13ae63a987689d6f02cc1e246258b7a0ca431242ef85e61794306427784d20bbc13b4eb58bb216d431785030c311a8635087950d2105ee142828102f53ace21a83f88e6f1cdc1c447a38d3e1c543a045d18b761742349c7870d251df63be87a29d631e5c3b14e518b763942757ce9104e53ab615c8e508583098c1604eab850a0a040b84ea98e2e1e963d287a29d4f16ec15b85ce9d4b0f540ad80e08e471e5c3914ea381c23a8671b86949d3f1a7c38a872a8e0f1d3c3ca87388df31e3c37c46f78f4a1c1a0dec1bd090d1a2634486f704e5119e233859282ef05dc1394e8f8b760adc7474e9d8b7612e42e74e9b8b763a3a139c26104e53a662de85e30c411df63d287888b8f0a942d985c68dbf1df436f4e9789d618423c6c71b0df71e3c3c6427b84ce09ea2e3c1d30b8e1b7c3be879082ef1bec3c5417382e60a3c0bb4e9583163a4e34b871d8f2e1b2a346c68d0e391d763be875c9d231c6437dc79d0ded18962f386248d1f1a3c37d827c8dbb1e3c36e4e8f8b42173a3bdc77d0ef51ae615181d301861b7c3be86b89d1b16bc13c46bb843e0a4a345c68b0d753a2e133827684f3099c13c4e898996138a115cadd06ea2b6a114c229051a08aa737c135034d1ace04487270c2b1dc4359427584ce09d2308c6150af2184244cc89911da0b5c47b42cd84d2179416644758b76168c739446f8b52184c2c4846c859309a416443678b7639ba06bc46f0af611d2067c0d7050a033a1b1c36705020d8a721c3cd02360e240268e430e593a1e4bd89910c9e26524d1c97f134618cc4d240d381aa034c742c1311d0502460488e83802e014a0b5c0d502d60a4a740c35706920a4a73fc7650e4b1e1c3924e7d851a0d7a73dc017027e014a2eac2b50ba939de2dd82b70ba90efe73b828f0c4d0ee61dc857d077d39e62bc858b076d39de2de83c50b16188273ac1bd091139ce15b85d29ce30ae42ea4e6f8572174a2e6c5a30b9939b6024823f1cd71a5c3cb86f09cd31e543714e6780960fac732c69b1cc71dc43a54e61829a1ba6011805e8d0f1a1c37446838d061c9272fc7290daf1d4c36b4e5d871e0e441174e5b9c6607b272cc7970dc9395e10780609cab0184719ce330dc9394e268820d03d939462d085d0801b073423081ae801300340048e4f83be00f2726c79d0efd1b560d786d50d071a0c34c80489c9714642704e4989961382723c3791b7539163718e438f2a1a52720c45d1c0d38fe01180609c7b1a5471dc7950d4138e606282929c6f1e5435e4e358d7e38ce3cb86a29c6308640f64e2f8ed21d4c34e4e2d8d3238ae3c386d49c53117c2704e278566066c06841c18382122a712c1dd03ae0a4a1a0c29705a20d02711c45108f5) (q (ReplayFast.packedGroup 6 0x165c2e24415882a425e1978626a12b050402c5093878e0e4c1e242a78b660a9c05286fca11309a41339088a12336dc1ba8dd699e317fc678508f82760c12056c3790706369a054c0ad01520042846c38107062722845c13b0c0a0fda844c13b06a6181418150878e720e8a3c0ce371c761e02842c1cd04e206ca841c54109e942060598010a0ff1b0c34d804c8eaf1e943ab507d84fe174a032c02300c90a762cc829ca0f71bec3bc507980de03fc83a50778482402471f50759f52245671a8ea4921b243448a84ab0942243a48ac90d122a12944ce490d894e12b4251890ca0e71a540245071898a1c02837c52f074541b600d8f5f9ebe1a52835c51909c53f2e05c8fcaa0d31dfc0705067802600ea832c1171e36418e73283e8a0c30f34396505f81ee012a76ecedd071141760098fdea0b7185c20950598282415e0fa8056a0ab001c0294259869e0962829c12301d53d861e78f60a0a31d2c1f6504f8e261d32826c6c70e99412e3d183a29eb73d6c07550498d3a0122823c4cb03e141160828046a087136c1b54089817e03d40378089037f1ab471d81bea0830f547fd503f8c4e188414085790ba140f61ba903b86f22d722e3c033095a171a061c0a50302030a81cc3190c3107be10681eea06f04e41fa4e738cf219dc2d08e72a06b117c80850338bbe0b02818c31106853ba61e68ee88f3f056c1ea900300bd1b7636e879ea05f17ac27a502d825a015a815c7010ec2138a7f1cfe31dad40a609183f4a04f01b40755025802e04fc02c5023824a3b5a810c2cb01e1407e0888046a03b04e47d9501b857603ba80cc3891cc60f9a80bc6ab0e8140560d786d98db21daa809ceb109c14046270900f9c5e0122806c3cf0e593dae0378f6aa01708fc03190099c761bba803c15500c54016005803ea0071aac39b45af8b5e3a2a800c6e71c5606ba7ffcf7101c93ff62628ff71fb13fee2658f3c9ff3071412b4ff79d721c0a7fac46306d53fce26587009fe3132c39648a38452228a7f7c20f00c53fb626581ec9fd703bc7dc80ea9fd304b4029429d853a16e27f3c2191c7d1b7636e81d29fcb13440f945e780de3f42194c5e70652188a7f1c32701dd3f8672a8e309fbf07e402a4fdd84323d527edcf671f7a1aac3a64457843238c47198e3e837f05343ca41a9837e115c0d44fd988c6392e2628e4a9e2b076478a4fd787aa1c0235bc6b70e993d9e20f8f669fab04a47e9c07901dd3f460a783d501c13f3e26881ec9f9b0f3c0a68f5d01c103260648f289f9701b404446db8d1e1b6c0e94fc99c66018a7e3c14b00bd3f167de818b1f871b343534fc1829a017a7dfc06f01113ef60aa805e9f77008c0a680f70087010c02f4fb9864e17927dbc20b00c13ed60d680810d013ece0fc80569d3f3a7c7514fb18c2a1a6a7d7c48306e53eb63008e509f573e8c71f4fa982b6018a7d3c0950b62025a7d2c44107f13e8e351869700913e8604a80970b623a2a7cfc5af04f53e760b380ea9f3701bc07e8ea49f33156c7cbc60109e938c62688e3081330eb41b48ee701313e5626880491f271a7c39b46a18e5a1d4204fcf3b0d4200d204cc09f000e02627c8c15b00bd3e3e1d980889f1b38f471f4f8b8a161dbc7c4ce591ca53e1e30084ee9f0b3914729404380861a8a7c1c67d1e693e062f584ee9eff19ec33c8f7d8bc618a2234c3290bce18a2233c46908cd3dee1058e3e8f1f08643c74f798eba1bfa7bbce4503d93dd61d383c49ee7155c2384f718d860e227b7c45909e53db629f84f29ed70f5439b86c701c13da61e780e49ecf0f341f44e39819638e27b2c72b1ec71a7c02346bd8d7a3d82785c4631e1613927b0c06f02020382042c46300de132c1c487370e5e1b0c36c872501c206c4042836a9ebf38ec02f4f5d8d861a9c02f4f5b82ca03bc7acc2cb0bca162c7abc57907760fea7aace5b00c9136e26d83ec8d7b1af47514f53801600ea7a8c02b00213d3e2f8852d09c53d361058f4b0d4601827a5ce590996082c0f64f3d9e7a07b27a4c74507d13d1e79480389e8b138473f8ea29e8708a43e04f4184323cfe23181ed1dca138279ec6eb0e6d3cee00d8e569e73047476b4f3783be096a79ac69500953cce1e687369e630f3c0714f1b822e0132760c38707d5120608e84809d470ecc1b54e238c3a19da3d5c0c503a91e7637e87a68f370f343804355868e0d523cbc3d51d451e5600d805e8f1f006c030440b88161c02240c079012d070e24081c28f0f132c10581ee8f0b179c19482ca8f07083c71f478182b63a943bfc00100bd076e262820f0a1907560ea81db05251cce00d86951c7601820b5c0ab02d516f600a8ec0877f16f41df45c98b6e388a23ec5b708f911fe2db847e88f716dc23d45c58b6617122e1c5b30b9116e62d985c2878316e41e0461b8b6a186a30cc5b50c310d0618583408e3f047478d45e584d21792385c71f0e151bb638f86ec8dc31c7c37047158f1e1cca37ec78f0df91c4e38a87128dd71c5437546d98e2a1b62363c7150d8d1ade38a86b68d571c54355472d8f2e1cb2001c79700051b4e3cb86d28ee31e743bf47538f3a1e6a388c7530e211db63b887aa8d031e1c34047018f2a1c0233ec7950cf91d3e3ca876c8e6b1e543a745758f0a15d2399c7810ae91cc63c1857487131ccc1c4472f8e620e22396c72f0711) (ReplayFast.packedGroup 6 0x1cec85e4fc9a096011a74ec07901e139162bc858908e12b0e41584ff10652a4e22683f881cf0c040738308950f182409d8eb294ff185c43d43c388b217ac27840b381660f0a53ec0fb1f9917f674c85fc94a308647e441db8a32076a072c3cf01c928f6190913a8b93123c2e44493862a4462228c49308a128c6220908a8f570c5481942f585ea44c21aac6651d590ade2e08e9c84cb168c15b405d84ca01748b18a3d14a10176132805d06a9036e37386870e4a1a741b5804701e63c3202ec05d0c1207dc13184f709ea11642ae85451572086426881f30dce1a1c392869d0d521c0c1b5804700c6036c1d6915b14610d56543805d03ee0d543d58a930aba13ca3d5c26506aa0e04561426584ca29fc024869d0d2a1a1c33e80230f560e5453e4aaf89a207c2543c459155d29fe1308a7f08b2448253fc05d03ee155c2794a498c2e290e43f88530c8a220251dc34f04b9017602e8a488f57458c521405d80ba1eac82486d70d0e28ec53ecab909a245ba51dd16d072a29fa518ca31070228ea52fc69d09a2432a51ec461155d01763d5855722c2017452f83a5071e0e2c1c6843f157229f451e8a6b843205547e44a5f94d60e5455c82e39c8a38c202ec26500921a5433e8a5f155e116434b873b0e6a1a74388868700ba0e548ba405d84c609840f581f11c6201741c38ab909de0e642f5860114fa0b8c5438421082618f41d151759c622ae28b9cab90d3a1344343916e8f57099401187aaa2df098c0f8516b82460fe2524d163149145960cb9052a2c7458c722ce45009145861aa8aa6a1ab0c7c1164ea18c12456a557c0490d3a1b5c8b249a98ec213921aad0d51d422ae41aa9161155e26a251fc02b1dc526a612f89a9146a28fc77181a1003245bc5244aaf822245ac0118a6f07162aba8b7c26522dd2abe5579161a2c228727f2c6950e6a104a383c503082514161e6841b09fa141485e870708252abe545837506aa435400a825f146a26a4537802b1fca28fc0638f3902ca05841c0803f1e2a2aba7f2c3751d422ae4537802b002a098c80f811108521a7434d869722d61a1c366873b21c60e042928aaf1492077c01f80b9031601747f251718d021a928b7c6810d4a395a86ac9c31d422ae4132801b0d021a943c743c3815e0f0c86a4ea1871e3a828b6c26108c206c27b4c01500753a865458375072a29ba3d5c67d20e50d5608290451d423da20d0c0151dc6031c08e87ab06aa0682240c015018e12027b4c26504c63da28b5c2651f0544a6020856303be44a41d2434782ca0d1c0d2516984ca098408b808aa2c309941308f1b0766458274fce9f1e35459e21383a2a2cb09840d8516384c6082c0f55161822e3c1434c515f87663fd28aec1291dad456e09783fa85870484161816501d11eae8ad803b0f5600f28adc029004e38e40ea8004a2b3059c09080eaa2af07ec02a5155879a4192771c0151dc5454e1078e6ca2a317442bd85a3091612f28a7c2b90ba1453687187a3203d452e7a5873aa29300348a3ce2b0dcd451600d8fbca2870f341f545e781ea179a7dfc0f51f7d450600b80588d231a4471d8fb6a27f158c1d24fc582aa3f12752c20f1d4944f60378ea4a27706548514fff857a13447ff513980f203a22fec6270c4a0c8c182459f8bb617f2139c59f04e517260dd85010b91444e18a9112a26f39147f640338066074a75ac7a51d6944d61928224a26716741395131855244be2d68e8aa25b199c15a8e50a257140c31e85df207144a60cf825ca24f0cb431351258bb2186a891d06d008d1e2e2fe87530f153f267e48e30a2430124716ce2d0361447e1d6836aa23b18141fc511b852208ba88cc5df0c35445e0aa8d109d1b0aac7465115870235ea889c5df080e186a2e9c5a70ba5444600f80210df9443e1908360a21b07c42688e088ba70abc2e9510b855e169c74551098412096a883d10719c204146a6510781ee0444687510587062c72881c4d104323c2a880c325059143fe87f8c3d029e31d287fc15b029a353a87ec60909e943ee1d98d0ea1f3118c797472f8e4a1cba87bc5a506cd39c67388e77000943d635587549d4b056c7528e3500c943ce1e782bd01ca3bc40f750f185ee0d8a877c23f053e0902876c1cb047d43ae0928e82a1cf3cec10790e6a1cb03fc0a68339017e4392874cfb721cf402411f50e583123f0c3ca50e388520e8a867c33b219d07be26881ee8d130ab413a467f8cfe167c34450e1838a39b286fc4d10a161dd40f650d3a1a6018286ec02b0079436e78783eaa1b3162c2bc83baa1af007c0a8805ea1ab3e9c1db8096a1a71aa43b9850c8eeb1bac3ba50d180260152867c5f505c906860b281a0a19b1b14865c68703e1432609b81f500a1039615e810701c9431e0968eeea18b01ec0b080eaa1870aac13a50c182263be285fd04b1e3542f620d83a288a306e4228847ca177145c1d150b98f4e186a85bc4cb057a1c0c3439046a16b07ec02b50b3879e03ec0704f238226107c1e68f22878b14bc26583a30ec6138205ac3a7016a0f12858c1111ccd42be7b1874ca0c7180c2784fafa0c6012a016c02d1f5d42b609683f4a1571e0434a44c38ac6130a854c1030f01429e8528dd6910709c444150a587062dba851c2b306c1428673481eaa13f01bc752509d82b61e5284dc115008d426609c80568b8b))) (q (ReplayFast.packedGroup 6 0x3cc1b59253242507560d9854f24a2118c6ea80491c5e495a0d9c1b3070211741ad925124aa2a34548802b1dc60f843db80c501960d9c73981d50c3e0cbc6ec81a5098a144c8c74367a4a211741f08a91151a135c06b835b04b6243410486bb06ce37648c285a1098a144c8c783f687c332e42208dd124923c6c08b83b307c11ede928835b034e03cc1ca804d1bb21a7426285131d7238a20d9c4d701ae06cc06384630f6e11040ce87c91996045c6f947b7a4a2118c26b80d71baa21ac1d0885e836749440d985b5a32e49520d9c463000a071426b80d700563b8c92c8441077206ca1f0c5b507c106ce024869d0f6e215c66586d703654966928846306b6069c0798395009a1a7475c8dd524af491c70252559baa0ddc6d3518f81e63af28b9c72b231e45ca398c77b0e61494e2f5860509ca36543b581151ec5493e92981a687ef493c1fb5173a4a245ca35dcf2b0d75494e05581a4a4a31594221524fa1ee19ea926c2bd1e61463e395918e916322c41d088aea4970e0463b518588c6376426292490e520f843439184a4933fd491ccdd124370ecc65c472b86b61cac2b0923d1e6d1cae91c921b0ac2110c5ae43e18e521c843958eb90e021a7c27283e10099486e91c83752436012434e8eb916e2118c923c4c50a2e1382922c2191eef3ddc0245243a1423402920cc65247f0dd462b523d841248ee89b80489cdf031c7375239a4720e0c632923b072a02b291dc0490d2a0e0c71d878f1bb1428615e810321423cd2884c1c5221148e62b0844388860e928d9c11707663d142da8f1aa08703dc0a791b28b6b0e1c34d8e630d321c9482145098b6a16dc2845237825e0fe291ac3771c09489658983b316f53c1e7838d8c825304a41fd4efda44a35f49128efd1ade48ce23183751ace0e546bf92318a2e48be2629010a45b03f47eb8f34a457118c6a352259dfa48949108dd6a3cf1bcc8f35229883e450a913c2bd2141489677e921f00921a7475c852f2447118c72452218092477434e521988c2380a8f4c3811c05460e09180ec83470d4c09081a280ef01dc8f441b3810606ca83fc12323051e5e65f8de50f2e341a3abc0f720fe1d5a7e8c425067e063a267c26701350f4e26783d30e011d5e07b8fd08c37186c3ab842ea36f34dc2168dc09dfb46dc6b791b71dfa486475b8d01073a375c1cd92208d7b0f3c35e5217875a3fd275bd2171d6d488691083d51ba548867fe8dd8a43346dc5f241ef857a07ba8dbcefd23520dd48db83971acd46de1c1839d073648640099217214e2c745b891b716d548661c1837507360e7475b8ed5243e48640128ee3072e36cc6d88db919ee32b420d91db0e8a485290fc3972121413690a904d1ec14876262850aa4370e545a95219872e2d4a90bc00702c6047c0755215879e0ecc08083e8a4030f3c9005213875a0fda908c20d241f134479e520d9e2a38e4002520b8e5a1dba904c16320a53bce07c80bf04e23bca903ce7f09c947be262879aa39717ac1fb4eff81f247bc77f91caa3c3394c77091e0a40b02fc65c52038de64782900c5f9202947fe426887b23fb0c8c31351fba09e0ba28fccff10e7546ee26591baa3ef10a46bb51f5857a2aba8f9c14f07aa104a8f8c0f923df0af48b151ed876635328f5cd4d0bf234aa8f4c07902e9479e19c91e0a3cb106c59951e3898a138a8f0c20d04813f4e0928fd2a16f0f5485b51dfa3261ca28eec4632325476e1e79070a3b31ca475c84e6a3af083440c51d587aa3ffa785c4cb1e15474e2928e08a3a305040ff51cf827a01428e6c12701dd472e0a791bea393042c77c51c7879e42da8e2ceb91c91470e7728feca383108c76351bf81f23be28c9ceb90996464c7244f8f81f602fc0378f8ea37b0da41f651bb8be6138a8dcca6d06ee2a728c9c6870dae06bc11a81ec9dfb0e5c8c98efd015a40f45a851b58db21392815c1910e3a0fba387c6b10e1d4056262851920551c4e389876a80f702ac03d80ea9dfb464c8da8efd038a0e746eb8dd9202a35ba8dbc3d51ff946d68c98be49e7f132c79f51b3867e10940c651b18f363d261e6841f021a0ecc7a451af879e438c8388738a35b0dd45eb51938736464a8d5c12d07f5464e1ba8397073a42446b38db91b6634d429791931fb1405623190151fb146a61ba839717ad469e106919ca34b3ae42724411829e0f5420851a387aa3dc42f351a186720af412090a10ddd467e08683b31ecd46767e78ee51fb13e2e268820d1f15466e7588fd8a3330e048cbc3751b694656190835ca3271d8c88c5191a2e6463e1c1838116d946361c08bf6a317043c0c651898856461e19e818c99bb043c08a8c98975701145d58cdc9d3b052474e8146a30b3f3c6f0518382c603b28c0cd310236356a7abc1630e3e048c07580ed001601f48bf82cb0bca3d5a52fc103057a297c026517f844205a4035517d8836109c5c2517b95520ecc50f4bc1818e2f0259dc1f70c1213c259ccb390a422cea6b0c41b084e35828bcc1f721f945de5b8852116e545d60888f66a2e737541c28b5ca2df0f342688700a2db0f3c1e68d04a2c70f540a780e2a2c3009400a8e4ea2b70da41f7430784ce09a4183513b84da09a40774a01884610b4709405d80ba2804024839d22e544c60f58235035944860128ee2a233108c1d1508ba17a40ce3d180489f9b) (q (ReplayFast.packedGroup 6 0x22ac45e8633117d22c66f48cc5233e378a3dfd22b1e5e351a034c39700d1172e8258048840b0fd476d83f88293013434b873b0d3a3ae41ba8149028634ea0a4d0e3236e1f1a0a1c46306ea34ec9238d3c80d322c40ef800522c203a4022802500d201ac1598561147a08141294069916242448b080e9008a0e74104821d0442081403481430ac20524111832fa26e01320a4c375065e40420a1c02503be00f4003800522c20e74260845504ba0ae489690a301a219c42e580ab07e60fe41dd81430b164082034c8b1004a077c01e800722c203a40348045029208140758bab0f7d22c61cb81df0aae00148b080e911620ace01282b2916322c40ef8557098200148b080e9073a082410e845505723eb427784591932088c026869d0d0e3f3c6ec4c99a022036c7e74a3399323a7c6a148b18aae077c002916101d2009445882b380d6096c05582b301a122c68b0804501d205240ef85570982009401e8007000a0e74104821d08aa0ae406880ab0736111c0758bab1162490c6ca48b187720dd4458826f9b620ecc65640e98722484c1c88195004a487c8d980410aae09bc012839124da065490f91b303be00f4003855709820104065839722fe0e6c1ce8209043a115471c82690afe16342c785d10c5207041ad84bd04ba13b433b8197033a03a4519926f86ea29c2756c4551d5a13d2936c391032a49b4909c48d0702484a936d21f24ae46ca071c0e3070e07c2935c3b31be91dfe0a6877f21653a3617680f0967704ec1a781f70c120c2459d8e8d147549a6148828301a10d562ab84ef06aa130a62dcc8b072a316a933c07d077500c60d680010062021a92dc2550506496a932c14d00c5498e0828780a49b05349265261885a36ea92fce31164d49760818b1ca4b70a0411752598f1e37fa8bed17d16ea10845be525783be155c0fb8a3aa15f046c85792538bea3ba22f2cfd522ba0c9c2f249fb829e30aa2f2cb3b0bca13ba2c9c9f913f6164a831c1f720c548f618e825aa2a30e94260843d071e454422a52358bea0fba918c43107e948be03c922d823a02528e2c14d216516162c283b6a0b70f540ad905a8193005401e80c90009337615c80d0844733746ca421f843e088a267c26d099d3b5e0938ed6898316fc2dd84c0a30b0d4412e422384460a4a728ce510ba216941fd4e819d02096a7dcd15d1faa3ee4094432f995a36341978dbaa21310641d24bc18ac22f02723c2bd208d2f061a88254836717cc19e82e8832b06cc1cb8391238a06cc91e8e47004a01ac1c8839d00822f048c281951e6e442428884c50f36403e3b08ef49c8f06cc1cb900f245a4944723522d9dee06ca8dcd1b907020dd454051c5a38a4952800c46320023fb28f1c35b0ac23cda79ad16f02363cd2519cd95214228ca807c1b30722403a180c5eb0601403e80781b323c6484e1cb9254a3c7403c0d991c5870246ce1cb85b483ab17cc0ea500f83660e44807519786f236e28c7cb6b06f236ca807d00f03664614395910983660e5c1ce9108a30b0e5c1cd8f92a01f06cc1c8900ea2e72da41bc8db0a01f06cc1ce900ea2870e54720500f83663bdc5e0c1b3004a0e6c1cb81df178200f40038f93201e44266ec901186ea36e2807c4c5201e374465c922d24123402807c3751b6232b4904922d19ed3e4e6e98f0786ea36ca77bc3971c813af66ec8ebb87062dc2720d03d015b02b45a944399ba60f861c18b6a84df3cdc0ca806a836709bc1c7843907c206cc7068e410a26381a720c1b307c210e47068e41245d10e6137838f0871391e7238b72887306cc1f0826f0ac60e9421c8ebb1c02383402483cd098a3e4a75dc26f0ac60e9421f83e1036637e21f0c26f071e0f82739cdf313970ddc6d8485f90be272c1bb8b5293972db442fc38506f236d21f0c85f07c214542938e0487c309bc1f083a5087e272c738c5f10ed12d2e80784e6939737dc23184c50a2a40421f0c3e110be14444e58b4b1ce2131491a8db900563b8c23191b3199d39c62f88ec8969717c45b8900f03a9272e288885f04de272c231922f1bed272e1c589cb01e63bdc2628a91a46a36e24e5c6bb0bd61da68078e8887c3217c1c283e11c0a144402484c50ed1217e1378563071e0f8613783a5087210fc20c80490d3a1a6c75c8e6307c2217c2f981d51bee37fc08d914287c30d3c024869d0d0e1b5c23183e093930e546dd4643a38a1a72137c6430366376c23180490d3a132c75c86d70d0e13940d881f10bd617cc2f8826f057636546e8834f02760c0a321c383070206cc26b89c901ae118c5b68e07009214ac34e86971ce23ae439d886d09ce190c1d149c987060dd44e481b30a96012434e8eb9072a2d4c6dd8463247a077c29584e704b60d3c78349c9939237644e48463098a06cc63289cb09c214546ed49cb8ec239a471849c9836621ac2318e0d099601242958eba921b1c9c30a808c90d7118c91844bf88e612fa42fcd9f1b2e1cac6cc47c980560dca395c5f1098a10741e6879b20321d841b4872a8f6f272c4e482928e57131428a84de8d7710fc1fc43e7879a0f9a30fc3cd16950cbe28a84c5065d0fde21c83a487c33fb488481ae86cf031c020432f8be604541ac41d58a2a478a0d9d1730e5607541c0845d0366153c288925124aa376401584c51dc638a465c876523663af41f087251ba2) (ReplayFast.packedGroup 6 0x78c2c7857f0b22099c13587e50ffa06ac402847322ae0c1c00b89c7135e0ef41d9880084d709fc14480370462078c0e587e4809f00dc1c18231050e09fc1ae828903c6163c2bf8267136a26e419c87ff009e09ac42484ed08e50b7616e88ea871338cc7f6426b84d2099c411883505b221420c5c1cb13a105c68048f1681bf0894041c20b0fcd013e3f681ab104500de52587571482037c501804f031603dc025826b029a1a5471d805f00321a6439290490dae0a1c14580d902e23b2c00a8389006e020c3d743899d96005413f828b1a8d020e50f8ab508c63fd404181b084d7062c0a6804f01ee448c4e2418b946e062c027913b01e62714134826d0bc2448a0c5c18b009e09ac143828b04d205c489d8fd5025e2ad450f8f5914c1062e9378ab5009e118c8c2818b227603cc02386990e4a45ec1b5418b94723a7c50a404f8316278c1c4804f0026104400c8eca882338ec909805e84d747b451b404f8316278c208838904d609b4267812502561cb400c801b135e27344dc8011009e24a2396ce3b04d209b402f85e1829603c2267c18b146d104689d89b087130e244f1818b0e8a10448e785e1146e049409584cf0e5a0e0c4d7472d88520e0c1d98dc91371133e1c189cc88230e244f1818b00263d4451b913b024a04ac396841107821d1421483750766372452d438993c6062c8d88a368317458c4f18287051603640b8814d156a062c07a806f0fa610a41e790b30d8638dc39e83890e8a133c87147d580263d423e9c383138e004c7a8872d86ea29e20c5cab5029a16342bf826b04d2099c136818b00261f543e980110032017c3518e3b0e721cb45118bf70c2646dc53144cf89b20faa0c5c18b144648dc4d7418b829a005c55489c7085203ec1e7921f0d921d140c583e901720eb42674aa9955248de0a68795245738ec39c86a30e5b3b7c21480fb079e438c1f584d90e5946de16c87e0a2c70a1c14580d902e2278c82c9237029a09a43ea40df94821d5c5259163236e278c50180f7050e0a2c06c8171029a48ac0fb804b0d2a38ec71b805f0002037c91bc2bd14c148ae0a687cea43f38ec71b877ea42728dc0a591ed84d209b407851cfa27628da8dbc7571482458c8db826904da28dc078814b239a278c75f86951c76280c0318219157547361ca926ea36f287c3a1918524dd458e525905d0e8524a626b858f0afe099c138846308e624a26a3c0d1000926f676f83e88eaf292c0348743870627122f0c383138d10461ba8a1887830dd4541437d84e20af4410407587060dd44de407387aa053c2118d470eae03dc03a8073008e1a5434d86971c6e1cd47eb86cd0e76458c20884130bc2063488c830b0c7a18641be87a70e860f024d8c383136146ce00b8fde9ea309ac1368f50a36304b489d518584d609b400a8f509d5f0b4475783408b3f16742cf517f83f6016253ec06f14f90c1e0a0860903f60c1a156c097055a027230fc61f169145861c08b7ea26f1a5480f42c580f20b148e64dc982263722896c36909c943e687c8dd29eeb3dd41fd4de99bc6107c6f450f9883e374286cc0691ded3dc60d592469eb3118c657476d802e2fda3b3c3d51ee2458a32ac12d1fd2001c07580ef064e3d620eac33d0be6075432a876d0ecd433630084f08b6b053c2f383d50b691c4e08582710be61c4a851c4231a8d412e15d80f0a08310b429083a2a04301bc15e86810dce2aba7d6c68723e93cbe0a784129dcb0db40348e40882b21ec20a87dc9db707d4756c12b00ad1c4e0d9871309cd39367b88f609c5b082479e4dc98bf20fba3ced16f0e8a48a219bc3370f39351e1ea814f01ee011c34a86970e6a3f5c39d841309f6446269fc0fd1a010fc61f884f49a7b10b41d140af815e0f22569c3d501fe2b4a69dc4d1219a3c0a69cce39008134de13881b0995f04541388e2d009932663b1924697ef07d48e74bdd9de2037a5d5c3cd15a701bc7ff4a3386ea0e046e44069872201a40098025007a077c500c397065d01a61c88068917b00140e2900091632f5c3dfc37717ed1cae772924680d301a45f28069235116ee8b787208b6b1afc3a884128b0713448d8434d86ea0e045ee432fa4aa0e042da42ed8a62303a159c6890009094e5688ad30525081610290d907e9087630b886681d307dc0744149a3da326a0a1c45b1c9903a62ad918481cf182491b40698722484c03491b280f7181491b406981d20e748b081df000a01a403d81f70aae1304159825d043a0d441cb8eac80f70e5c0a1821d0412077c25f8069004a00f4003800522c203a41ce909100f6115415c80d101560e6c12981492022145c073425381e203ac17682f104b905267c990411a0101ee84882090a22092412580e71a8201ec458804d0d321c9492440e786ea32b469a810921f101ee8488d4100f6340407b832e80f704bc03d80eb01a20ab407385eb1e15050e034802503be00f4003800522c203a41ce839700d60acc1cd9091015614442b0844d01a20a041a6817504a60524079812f009a1a7434c8eb90e4a492482591c1028512fe2dd85bf0aee160c25f42f3885228020b6c42b1bb905260b680ef0c4e0bcc91b87bf06ea05243958109022232ba395cd3b1a7e34e469e872b1a6d1efe3df88b1245628ca458c109022232ea3dfc04d0f7e1a6c73188b1117a10ac2128ddc917b)))) (q (q (ReplayFast.packedGroup 6 0x74c4188345017a4922047c231073e055c246856310f2005c029815110fa09843c8877b0a7a1e4c346838b21d601543b681d7103a09140da883f06820c2c4188345011e1eec0bf821a83af0cc427c887904620824281825b1102075c0ee8785091620fc2bd83411d1509862dc829d0b2e20c4049885a837706ec280826085930e3422442618a7a1de43ad86fb08f615cc2dc421ba46e1f820dac2c9064a48f20abc15110fa005c87580551d0a0e3c9218879071a0e441c581730fc2055c3fb821b036a06e424488728437005c02a805302a221f41c7924310f20e341c8838b21d63a140b987e102ae171c3fb4157894e08c41cf8245049a39d440e885110e60c5c150864f0376140455c821a82a3005c02a876d1fbe442c418838f02a248ec3fb824f048a11d443c881d10de0e2c2508e7510e614042318e2082a31db4885883104c2005c87580551cf608c4742839f091a158c1c58879074a0e341c881730fc2054443784b909621fdc43982990372055c40e824710a20c3c224862b0cbe220427f821b8b6e14f423f877906de1bf442e80a10791055e104858504b505461c8838d02e61f842b1887904c208c40d587f7048a093425a881d10a221cc18682970b6e06ec28085c90ebe1bb4382821b02ae05440ae8ce4a4ab06ac4375249811e1eea921c01700aa092440e8053049e1fdc0db85630b8f3f7c11885c7106248ee0d580d710dd171e049808f10b61eec2cb85c6a46f43ac7428391071a05ca0bac38d02e93a2e7458830a28304f48a0428d851a0a040f146d9835e1b64724522d945e1d3290fc0f70f021a5482f521d9f3638d484e4c99993242ea8a0c1fb228141168228105215511fe29e847f0eb61de283dd07b0a79484e2c4858b07960a4424551ed855644ba149c26705560a4a8e7c321033205e27bec32d1ef905de2cc817705391e363c6829ca3830a0c14880d4a36f3ef480b9118a01318e4804459f85b2167a8d8c17d238135862148d60a30b10d481b42ff826e0bfa7f1c0791fc5418e2ad9062953f0df454f507580de040483a517b841e203a749ce93008d45d67a98fa09d071cec7418738a2c713147fb8e4a8bc3147c2f0506b898a41aa7c6c20f1f193c6678c86a6a2ab157c2214f53800e3d4a832c3b320c942ce28984792439425e1d98858a107315c1bb8c76a09336dc1bb8e029487001c005803c934f118c90c49a38766332a4c2ca43130a268c4d39048930b18d431e862f1309269e3278639134d412631a862d1301269e32289a6a01318b431b89789f9f35dc1d98ca09ecb3d941b54fa584161cb47db4867884a185c3ec909710cd3d668ba874d0d3e407a74ac1091d2a3afa39ec6011f4908de0aa841b079a0fa43a2874d1cc638ec367873d00c6063411b90bc9ea3082c91d41f39c6607ca765c1fb21293b0672284ee9d071afc71d877e9c471bcc1204e01879e1c0434a90449bf304f47414d4782ce414a5fbc43b1c452b2629283a28097012c34e869b1d72398c4c3cec109c9168e254829c8b0b0ad42d186710ba115de2bb85848ca72b2432989770c7a2652329c63b0ca6261a564c64f0c9a18d44bd4ac5958a37e420d8dda958b10742108dd0955338046e984271be1298e1bb8d8c94b7414c8ae9266948318048414a3982623bba51bc7f30fda08dc3f34a2f8dd607c250fc6bf01c1285600a8a149417005c73d81311415286603786810d82039250ac26704da031c9164a0b8afe1644133826d076e02724e3cf890e7526ae1c189aa8c3b09a4136861c936f0ecc1388824936b073c0e689b686fb0df43a149b1826e42d2494c27110590df655a804f06fa473450182e315750df61be89e2809f0dd4027437d806e004c3ea91571d0a014c08f837514b628641be8a2e90031a8c7bd47b780d23bf217fc26904ce07d417f4757823e3bba17fc34f05fd09660fb82588c3b059c07845fb839a1eda2f0ce53041a1676770823e86fb09a4133837c84d7106c8aa404f872e29c201bc39f006e08c41358efd009d0d961008806809f280c01b820b009e00dc118826b05120a1c11282010ff509ae01b82670eae24a413588010d3a1bcc1b284cf047e20643fd880909d206ac40a44cf841a17821b2c92910021a5c39d8a4122321a74343826b006e0e6c5648fcf041a2b22135c39d006e135c26782cf0eae24a41b2862b0c0615044d684f904d629041348267107620b440c88790bb616742fd80490f321a5c3d2873b2072446443d861d141526b610588188fa7082c9324365935a00dc118828704fe0d941348267099e182418180f30fa609ac02586970e7624a469e8a40935b290449488010d2e1cec1d190e3085a2b123e9c3950fa524a601b8525239a2aea400c04904d51ff60e68a808fa70dd45444757806e08c41448287239a089a396d0090475133e01b8231009e07f426745e1841628422c9c01b1f6d133e5308037148208c4143827f06ba0ce43ff426b93c6013e027801304d610460128eca84d7290401b823105120a1c112826b04fe10441ae84cf0416203419c8a60899f013c3ea858f0b1a15fc2c883750b25104602783c18026455a135c04f0faa09aa1dec0231ea909ae01b8231073e3bf41e0852f1e7e0dd410589f8809f00dc118839f009e09ac0fd8383139a3bf429789ad060f082c79f426b809e09fc14480370462) (q (ReplayFast.packedGroup 6 0x4640838c90854b3c746cc4295958a2aa2139c02b065d098e262924484c3337c6ca4247848e124425284a31221091e1238499093a243a123c90b095a266a122c245048e2664253899a848f126424a899c848b124425084a31341086e18e82ca83bb077410d88b5081e22fa10dc407080a22da0eec88f111a100c44841d78bf204641d988b283a7177c3d2820d207107061e6841b20c906f60028f531e4245d20ddc155079a10a4351873b0ea2018c38390e2835338f47de417f9f463ef20bbd14b20dd05d60a6922b00bd055e0aa8fee82a30e0c5a340a586ea3632048d0ff19c2445c61640679cb2391a008c0170122004403385f91cf605447428fdf0eda02941c68df1057a47c4778904682a3024400880670bf239ec8758d0e80cf005c7ef8e7b21d6014c079801101223a143b680670149035603280bd9c6607aa053c4d11fb9019e1c8838d00ce02f4053814d191102f668e81551861019e1c58391071e02f467e8d211862134403340bd87220e341c782bd014e384470e8c891e623bc471840a7857a0e3c8f886c50d0e4432052d1eb1aa5028610c815b1ea9024600880171cf61db47ef8e851b3a47ac73d876d1b2e1db400b90eb00223f7c6ce80a119de024402980f3046217c42f6838d1b32107c0a783cf073e132c3cd87611fe21d9c7fd84e10ea20afc05e841281431db41c58a628123005c7ef876d08c63672047c96305a225e203bcedf1d62261a033c21907790046875801700aa39ec3b68fdf04623a1403f808f0c220b343158565002201dc04886130bc6019c43b887b0cca0e341c88861107605cc3ee840722163664168882c80cf08c4308862b0122184c2b280a5048a019a048c5a90b42055c41e886d052e0542033c6110b12178c04880670716029a033c5e30bae1624050838b00cd0286185830d1015019e315839f01aa0284033887e81ab05d405e881b01aa205a0bac87f10ea035625a81bc814f1844315848d08de06f406a848f1072205c053887481ab20dc40a8871014f0d04754912a8123178c2eb91ed0c2218ac1cf8809012220cc1869039014e1e9c1c7838b091a1d6c73a846f1056172441440a5866218442b2823104b6035403380a5105d055e2d085ad105d05461a082d11d2209ca06ac2970412184431580d506820b4438d8d9d0df209cc7f684cb1cd226a206ac0671079028627f80a680ef00441988e7b0eda005c7ef86110aca18ac87582cd046201fc03b825b01aa02843f581ab106e16a4309858908e5035603f82cd01aa0a840a8830b0622208442085ad0bc6184a0a8c6110c560e7c05287e90952054430985950af616e43c8877b0a7a13e41c6838b1efa07045614151873e16242eb85e310660e3c1c580a7038213fc41540d58c2218ac41d80a1105a0296897828305023972050c2a1014101de00882a11cf61db400b8fdf0c22159431590eb059a08c403f91ed00ee20ec050882c80ef1db48f68011054239ec00b8fdf0c2218ac87582cd046201fc03b848d093e11bc41b88290143166475740778eda47b400b8055048a004473d8fdf0c22159431590eb059a08c41cf807f01420a8403b809102ee0b444208503101502464048503106501de29e87790eee1bec3d285b9053a15c440490391065004673d876d002e3f7c30885650c560154118839f0022091412691ed101a21344118077109e024414e87910ef614f428188530143196c1d24091891a127c237884880ef1844033c6650749004673d876d002e3f7c308856521d60b3402a839f00ce004414a82a5053244bc41786671045019e308862b04621fb43f987eb0cba091c33387f90fce1fd418a85df0a06029c246849f08de1fc2008ce7b0eda005c7ef86110aca18ac87582cd00a608c4742839f0122213441a825b0142213c25480a50f121e443d2877b002214f432d832d09f20e347bf4011909a18ac1cf88530cf20c542ef8437014e13fc42581a909260354422840f0fae05cc195806700ee004206ac2b700220dc405b83c8814b12a42d185b91046165c049884281432134308862b073e195c3328853071a211c696838f07220e2c2c4817303821f5c4259113092e13fc05240919cf61db400b8fdf0c22159431590eb059a0154742865d048e19ac17a866706ae0e341c7839102e6024443b87df10fe206c4318503080e322c68f814d1abd02461c690eb1d0a0e440b98091101620643e888131012207c889877d0b450246118839f0122210441d88210a0612a483d85a2812306dc1c690eb1d0a0e440b98231073e098c18980a110c21f7443d91130f4e1bec15385c50f72024442c40a18626098c0db84a90142177c05ec503014f1864052c53d0ef61ea2050c4a90b661f8c41985a30f121e4434786df014202940e987bd005e0352047c01700aa39ec742815110fa055c2b18879014e023c315864d05922192053c2a1054a214412687f6811f055c2b18879071612340a8887d0b66005c02990eb00aa1db41188e85073e09843c487910ef614f427c808f10a2091c126881d0fee06d40dd8503036e20fc439888104c60c4c191868f014205d43f0838d014e18a4909885c811f08c41cf8157091a158c43c801700a6054443e82610f221dec29e87930d1a1b7c3c485b300aa1db404788730a0213fc40e8881048a1e143fb883f0372098c1a0830b0d1e) (ReplayFast.packedGroup 6 0x42e2101c22704060a867c28048853b1a1c7294297898a142471d820f03b6395c031824121de17641889071081a444485c42278faa49ba101c37d09ae099c4eb820f1ee2080448e41e9949603740e589c483a71d847348e528327132c76640dd81061444134826703d2037452b8a47006e0df426281931aca42241a98a4d03a60c0c2f5840483a735941be8037026e048409989db1452285c78d91db0d29064e04180dd148e0df426b8569091a07a42c6857f059e074c14b8193149a184c2fc829c8327291c1be84d7006e04e410140dd83d218ac04185110b1a15fc1338a8d006e0df40be84d70ad2123406e8227059e0a5c10381390262184c112829d05ee17e433086730326288c13888f511de0c54461429d844a0dec16b8902852f09a413388d711aa0b4416c88d906f60b5a11ecefd13ad089e01b8227052e0d4c09b823d06fa135c1348267041a27c410083011d910a5e1068a68844f0df426b803705120a1c14b8137044e080446942979cda0df401b8289050e09fc1458a6913ba04e408f8a6514560f3c7fe423d89960df206ec48d06fa074c26580dc83a709a413382d3113219bc16b81d305b20b6c44a41d384d2099c47582e1112d0376246862b04d2099c06e81d311ee23ac44b86610cde19a433988ff11f623f447c85d90b320a741f2878a83a70374246837d006e020c288829705ba0a840e983130dca08f2150c62b0a2217ac33486590cc6138c48289010ec21eac14e8fd70599074e06e8083006e0a5c16e848d06fa135c315826904ce0c2c150829d0f12074c46c830303fd074e31580830a220d4c3308a6903a607fc46f41d383a6394c770823c854318ac28889010542245c33087990bb624643d281d30582449411e8fd70ddd0c2e13482670cde104216ec48d0c5609a413387090e161bec3d0829d054219bc331841085432404334862b1202226c48b86730b3e0f94483429784ce23b41a982a114d10376246803702fa09a4133833101ba23ac14b841085430a241438267041a089c4704297861618ac33188f105420d0c38d86fb0b850376198848d006e05f41be862b0a220a5c16e830b06861c6c38b87190df21bec37b87a50ea60a7406e85eb0cb2198c27189190ec21eac7eb849281bb0df4315808304d2099c1818a6907ba167c89d889d1456037480a43dd89ae0f742ed913303fe0b04080889287bb227448b90150cda0f7448442dd866209a4133803702fa123416e84118606298216ec2970c56196433188ff11f61e3481842d384d2099c20882d305b910461348267112a0b4444b440380460ef610790e886f719bc331890285af0b3c315828704fe09a413386610cd219cc1ae891b11fa23cc48b890905ae0a7444e878903261e9488988c485ef09a413388ed05b223da112c26904ce3bb4134826705aa0b7c47541e98106163414386230ad6135c1be8aa1148e2a940e8c0830a220a24143820d1ca6089c46988e91cd213ac37788e70c6608f2041c3bd0106074426b854306fa11bc54e839508f5074604183bd051209fc1128a9f08de15440f4857f0b1e11b45658a5503a248643f8422581060ef4112855105ee00dc1afc9c1070a2a7217bc3bd04fe15fc112854f0b9e020c23f858f0b1a0a2417f860d03ce11b417b845f04d2099c4148837100a21bc436825105b20d7c42442f784ce2b3c53385f30fee4954418422581060ef4112827f051207a42c7857f08da26d417b435f8c8a368217bc45f0fe1089613f828901060ef40f4858f0afe294c201846d01bf118c3f840838106037c2a88a4a81bf11fc1de87d52371020e23f83bd05ee020c3ea80df0ffa07341ba8a9c81bf08c413f828903ca016c14380de81070bdc02d8231077a0a2423f828704fe150c0f2822501061f543fe81cd07122b2a17bc47f077a0dec20885430a9a3bbc868839d1426283c50682310b1e15fc235835f08ba04dc17b8849067e27ca208c013082227f21bdc39f06fa135c3db837a88ff0e74501847f0a220ef41c789e3090e3d441be4487891e2a7223fc38f08fe2a7c1de8511092e278c24e8487153912760ca8036892f291c1c08a52892b082c736448f84163b3a244c6430091121e265903488ff135c2a2837d148d11ee1bf8a6c86bf284c4fb845d06bd0dee3ea89f906f628321afc58d0afe0a1c13f826904ce0b3c2f9835f0c1a25f44b282d112dd11be1be89c10a862732201c1cb05120a1c13f828b0bf50ef61de87430a922a321dec5470a9214fc2a58511077a1edc201440f826e07fa202c4e30ec21e6c3808a4f079e18745144403953e100c6c08a47006e3c9c52685f1084e0e8c39d8eb11d11100e1ca8a9f05120a1c1128403006e3c9c2028a131412132c2138f4f0ec641ba202c58d0afe00dc793860b07122a241058a790be22072201c40314d90ef629f85490a9614441de440393fa0e2610583891ef50ef61ca83bc87931a741b58eb9075a472c27343bd8b1e15fc2398201077a2a7c14482871dfa0dd42318225148a27e4105891e877b2a7c5238efd1e7e082c4fe436b8d060daa1b8cf7308e50d5e75183b312190d16190831f00d50d0630b88c6864b004c02c432382b6413218ec3b319250c5e6ab8bff01ee346a18ac5d9080e0c6c30d406b804a01aa17ac48d090e091a166c77d09250b268d88d4c857f082c40942a79b2a))) (q (q (ReplayFast.packedGroup 6 0x1bd439f81db048218fc85d426d89963c02134c399088d099e2d2914e84bf169c1578278816f02dc8404257874e424a128ce9909e9093e29091668497077c86e4249828218241fc4245828242d211ec23d0052009c906423d807600f40ec8e3883a311641b540df89a21cda04ec1f909e501d601b809d071601d2068c4c50e6d027606f89c480eb2a343a1803781a201d411e8a4b00d2074404e8195006e0b8c4fe41d19496034411e806900ea0df44fe82e313bd034603a823d09f2292c2c7857f051241743ea8473091646e40278248813b01d44ef81d1149501d611e84f9049612142c7857f08e2292c034804f013a071403a8245141a034410c9001049d034603480d0849f4174565409d94960a1c11e84f9051201a4117804f04ae096c12584850b1e15fc238827f074a00140cf809d0b9e0d8412281f501a327b41718a0c813b292c02783a5033e01a42bf827f0b220a2c134826704da0d4421b843d076e03448e78011002a3a7404e424b949608f427c804f05120a1c2c381df074a0e2c72e845504b619c416e424983be12f2123c46310ad08f6525823d048e0924550837d032a27c43ea837515090926525824913c606541be8a8c8493163452582ff0afe41740098ed50c26163c2398a9f1416099c8e68d9514362a5413884630bf22592123c38f157508f601b8abb071e2a32116c02302fd089e1e6841b1ccd089623c90de83cf185c2da4083a156012203ac57f20f9013e116807506fa013c54f855b154a155c13f857f0b9e0a1c2c680830c462a7424282251b2a07dc1138069047a0b6c14481e7039e236c46f88dd0a0e18e4469824b11b108b603a825e844b0b3c027807506fa089c034823d05b6020c2c7828904fe091c245822d049e158c2ae82491596079c0e78479044a236c489825105ed093e0278ee5044d09262c6857f0aba1594306422d80ea0df40278a6d0aba2a0a03ac04f045a158c1138069048e3b9403a8a6c848f0e5c113422d89ae013c11380690106091c2b3908d009e089c034822c848f013c1138069073e091a113c2db009e020c2c7858d0afe0a1c13f82270ac615742b284850c46173c1c5824908da093c1888463126e24ec49c85070c72247c125892c849f2b2c1bb8a828493089c041804f0ac612141c5827f0afe15942e782870b1a188c2ae82db049209441278a0f15aa2b2c5418479043224fc4a88639129d093e02782270ac615742bf858f08da0b6c2b2838b0606093c13f85cf05120bd41854311959e0ddc544430b84322832181c04f049e094412482270106158c24282870b1a1594311855d0b1e15fc236846304fe15fc2e788e3127a252c4a689490c72126c5674227844e2a32180ce311c661e3a169c7330091097e027855d1569094e2628f40848f013c2c7857f06e20a2413f81e70afe08b42e78083090a091c558423d938215744e6422d809e15941af4227809e163c2bf8227045a0dc411e8561211908f601b8a0b05fe0df4231837d09ae15fc2c6860d04ce0e0c4dc89d5135e17cc1388964845b089c1be82db045a491c3b5869f009226aa116c46306f9089e16d822713c60b8c50141e58d3a1a1c71841d186fa00dc0ca89e281bb0f347ca404f809e0e4406e40df86f229c206ec08303ca020c06f8a5703a203741448287045a013c288823d14a6157c6c08a55098a403c262874f1e5a0e34527423d94ae2954262848d090a0e2c52282d32166239425290130edd074606f808305120a1c116804f0afe09fc2aa8559090a08f452940df85120a1c041822d009e15fc13f828b01be097c24684cf06060744180825283a3020c06f825f099e0a24143822d06160c0c02780df0716097c24680dd050e020c2c68a830ab2188c54487fd03a10c0e04180dd01be097c2678302861711e440b430385120a1c11684d7091a163c2bf846d039a117c471423d8b9e079411e43018ab2173c11e42d7809238bc72540df9406013c04182890b1e122c242855508ee144406f87d505ae2b4410590de85af020c288830113e2118c16b40df809e020c242855508ee144406f89d1139a0c0610784c50a16062e8cd876e81bf020c02780dd0a220b8424282870aaa0a2c144827f04a612bc0c580de85c3006c0e583bc85b7020c55d425f809e0e2c12f82da85bb15fc13f85d084bf013c2aa838b0106097c027855507160b748d38a8285bb020c0f28287009e0a24116838b0b220a2c40b83c706de204216dc083159a28345408e530d0e1aa43c142d78106144424482e315a10b4e52b8479148907962678a57043227d206ec27f051203740f2423d847a124424c892509d2252a11ec921129e13a4251894881bb020c06e804f0a2212dc2af85550479097e144828704fe0a2c12982d314ad08f6144827f07160a1c2c68623038a08b4145825f047a094c169ca1107122a1211ec23d08c6283c2018a8285a3008c874425f94ae2954231823d90d22054283887081bb12cc242404f951a013c28880dc84073ae492340dd838a03720f4c0490d3a3ae47ec40dd86fa118c36c404f8106144406e8a4b151a0df426b856b0c5607a40278efd06fa28441138f5113e1013e027837d09ae0a24143825f045a080c3b5869f059a0dd44fc87d5009208f2166c4c50ec21d3c284876b0dea38ec10781db1cae018c12090ef062241c420691110bba) (ReplayFast.packedGroup 6 0xe1c86546838046182c1c3866c8cf7138c576467988521712339c13722fd039603782bd01ca09c436286d70d0e44c20a2c01322ae05140294671990201a45bb466f9fe61c82336c0ff00de0af434086c11e05172601185c88cd7334c82e8b0a8cd345c47bd4667829a0af407c80e28ccb047c7ce466383fe4342330c623108d197e31188aa8cbb479c39f465b817e3072305c60b1ef5196635f8e5901c5195e3578ef28c87108c6ff46238bc6360419e8d648c3b0d1412641ef9cb207ba03bc5f9022601da30dc2a904e9186666e845484db09b48714177885205da306c12500f23fac3e6460b8416396a2fdc1f502560c922f6c5f91db105c63c1820f02e10bc617882548bd3001c8024479822611e22f1c3391e3d177e08991fb245117764e38ac88bb7271c1d142e984e217d417445d9822603ec58b45d781fe33820e1cf290385019e03386a284db1d8c13645d39d1a03aa2e8cd611ab90ace86182b28a5314a471445af899616ba112c2190449172648a8f908b8f082c05e43d788420dbc76983a2817b0af405e8fa882b3134410781ef0d0e39a472c86a90e061bbc3b78fef1cae3ea41eb824121de14340ac9111067642e22e2c3751a690fa61d983e88b87022c0008e568b73134410683cf1e7916de7ae8f308b672f7482345afa36a34da2d3c4d1079e0af42d2ca2f01bd168e0fa80a48b4307d484a459d8a4a34922ccc2191fc10a1e10681cb050d165e08e91388b2b1344106920b1e5909de6bb801117e502ae09f9025012b01e400b8fd301d63f8c0bc83a701563e9c13b80948b23340465c8c651ba63e6c5f2458f87fa0554433458da02e055a094cfb90c1204a22c3cf25208112a625490d4859b0b3483844e186a619ea13cc4c504f21382253c111094d06ee0aa81ba8b0b354c6fe815518f115fe8b787388af749ac6664285850a3c222b9cb6f1aa602fc6664571821603e464a45679dca2f52298c53106ea0e0c5ab45318a6236aa2b0c7471b291546095917e8a9f083c7d5454d879a4842155c2ab06f20dd45b142ab96b20e0c6d6428385060aac22a45499fea39fc77a454386ea359a29ec2bd19cd0bf617e8e968a630de45b0450788c635f227fc37909fd14062d784ee89ff0dd459e44fd841a0864622430982760c22271c069168d133e0528d64899b38ac7da44bd8a2e46ba22ac4c108a912d60899188834328540d044b182b63382257c38316a9119e2f48466895b480c39f44a9850639f2253c1550085129690a8fbf03023d8214fc429053d128e0118f5f009112868d890f8893f1ce471d849d8432018a24dc21900c9017e011815500be3f0c77c44998a62360224bd0511d45124e40387e5046a1fea248c51922a506a60d48ebe84730cc42888239146d122e6bd8c7700d22db2244cd7d18f201a45b7435d8d42104a0dec01503790ac60cd8eea849b0ac4126835c84cb0994278448799ee12161ba8d0088ff3aac8ca430d83ea43420ddc3cd085206ec83084fd09f6018c87a8412853f3a0c1d141b7861a06dc14f86da88f7109c2384479885648d223bc33b23c111ce2a990cc88d7082c83a4403883a0c8a1f2c06f1d490ef64c6898f0c8a25d21dbc4410ac219ea06dc3e501fa036c58e43098882447206dc4031a7e036c08480fd19c20edc08a80f308d633bc03f8609150e2cec1a7925703ee0ef4184908f0ab611a42e98d191a22292468b446b832a345206dc0fd01b611ac2018efd08e63454315804906ea1a7434a8eb90de61dcc2978a35185a33dc1ca8d17052e41aa239cd1500920dd434e8eb90ee634646168cf7072a11c468b906b0c62076a238c0490f4641ba237c35317ed036e08a80fd0212338406d83b688d703f467440db99d2036c23541d1875a0742235c3811a25036e677846b150e344468b852501b6154c68c846d8842172a06dc60909de116406d8e5288d70e541ba8cf6880703f408b84031a1d10463b78f2c880703f4201838b19ee0e44616838f00923e3468b44038806042407e8ce1080b06546744403821203f4670811501e6345435d860919dd0fae2aa83a487cb03f41f283eb072230b21f5c3831a7d0f961c180fd1a0203f41c783011a2d0f760ca8d9c87b7012471e8e56878f26544cb864512f50ef62a284f4876f03f408b8d0e874f0a14140817886f7109482d4321864205e21b7c33b04810d7e1d983e90e921c947b78ea286a33b7c81783ea868707e402c430b8e5638c2052c30b1b2a0294189c3811b3502961858d9507062d1c0ef8313179e004c86e80a4847b152c0ef8f2b04790c5672a8fec86270c2c6ca8383168e01a462883751b1a0e541718d9e86170c2c6ce8313179e0654695838d1b320e44628817f00460c42189c313071a3662189c315061636740088ca7062604b409c8cef1a560e3c6cf84c523450c4e18a830b1b3a118c26583130ec21c842728ff50bd63c32189c30b1b3a39a47f68313071e367a18ac30b1b3a118c0088ca71b2e3a8c39084cb071a1e6c6cc431384320e44628430b87220c2c188c38b1b190c2e6288379168e0c2c6cf905d05c62f3a185c3951b1a0dd41c78d948607082c7d542ff805600fa17bc1cb04fd0bd648a909c85bb287c35142db88f23e2a166c3db20d50a2e2a98f968513133423e42878b3a394a13fc51921cd09e6107852f0ec21dac75c82cd0e9e)) (q (ReplayFast.packedGroup 6 0x3b42b08c570462017c2e2848d005e36341d781b709a603cc07c810f02162eb45d2839900f23fac54944d3873249845eb80470d3636cc6dd86cd02aa0cf48c541b78f1211641cc81b7021e46b20dbd1ad00ba011c34e86950d3629cc6d986d71c761b340aa81af21ae018c0db842323150ebe02f85c51b1a08c42468db10e2a044c26b84f90c560e645378a731b662f5c113914d1eb2166c2f78e430a760ebc26987308e2b0e646d98bd7215e36ea386cfc300c506861d981a11d3d1be600985508d5f017c6b3465f86c6113432f4237821a08da333c6871c6e199a251c21f185103b61ca805f1b4e03b4009867314723c9c3ab905d00be359c251853f077236c467b8cad1b1a1a16072909688d736c462b8cf7195a11ac6d945f79d461d2c1f445e99b0235c48578d72812b17dc04a45b79bca341c0ad87968b230f348324545820a33a229ac11b1f9113fe1c08df2893314d424c41c3820e1512076c39508de03b402f81c317ae017c27f8a8702763e4c6b3873d0b6d13fe02f8d6709fe16442dbcdbb0a6e11b22a2c4210f02421a076c46f00be070c0768bd685d3025c04c81c50bd103b602f85451b62017c62b8d6700921c1c34e869513921a1c71d82e91b6603b49318cf681db048410581eb00c60aec0a580ec8a8b017c6d8805f18ae012434a805f1b1a046c2a28cf70f0216461cc8db28a8b046c1cc8f9308360f347d783ad0766120465644a380be128a0e1c561046201d42a281c28ac3017c2a0cda709470e046da448588360f3478890bc88df017c6d343c3857a041c86792270e190db62308cae85d31504301846e84473fac277421f857a19b403786848387077c00480411e56130406280cb1c72087c0e140bd82320cec2fa8ee9209e0ba202fc0bd00be417481e41a187860fba05ec37517ca017c1b680bd00921a5471d81a10732008c1ba836d0ac102f602f80bd0f4e0dd492b903a817b1e6405e805f06da06867729240817b088c05e81a1073212120d0c39906ea017c6ca87a70946046c08a8a9719760de40d08b5e89470dd402386951c7638fc104836d1f2640f46e891e3215e376a111c37504462f921f6c425230d088e1ce837518ca0fb405e83750b22088c8ae814b0945164601183ed07320dd41b680470d2a38ec2b0cd411f7a3e4a1f6c0bd073a1e9483980231c761ba40a5905300da19f2192c0230b6d02f61cc837506da0e749208d0106ea36543cc836d0206020c7c94095809a1a5471b859080e30f54336405fa07a0dd46b780bd00e20fb451c805f073a04941cc80950649017e1cc8375017a01c41f68a39228215846ca87bd00be374c1ba8d950d5e0e743d18c2a8d5f0dd46a0460786a21b2a1f6c3ed0f31035613d85b10c0e0fea05ec7cd06ea35bc1f680bd0f3204b406a460982960aec8c140bd87da0dd405e87990732374c1ba82451b2a171c30440bd87da0dd43cc80131d963654357820b017a3402357c37507da1e640098ecb1b2a0e647938d051a8a1abc3dd469186c61f5a334ce5f2109035601186690dd21a8c105800301aa01b480d46698046052c075806d0cd11a0e0fd90fc8c130dd41bc8b1a8963055425845f781b6040c648453989de07441f944ff83fa2902279c6091d42074427744cd889a211a24bc4591f010fb61ba83ed1add121601183751a8205fc6e9405f80be3502215c079023a3e821dac1cb1f6e1a4421586a487630ec41da877080e30dd46b7807107db0c0c3e640718f7a1f3403887990f4e0fb43ea442b899a00d21f6c4ff0a7e0dd41cc837916c20f3440083b31dbe1c8c751845909de13cc2f581fb07da04646ca40718f9a1e9c3cc87a906ea004c03886731b2a10ac01184851432339a242c0130ce60dd46ca8683090901c61ba80130856125c01180710f55125e079917f054d01c61d98375091a135c27c839922da125c0fd8d950d061f8c038841f19c1125e1d9853f09ea3db42f58459092d10ae1ba80130aa2365408c83990eae008c1d9842b1a463f6c6b9442b86ea1d5c1cc80130aa2365426b83b30232008c24684f906ea01c47ed8d4080e30464011837515322a6c6a283391f6e182c26984d50fc61be43518387085614e476f80030ef20fb403885f70e291f9619f842b03191f8e0118fb70c161a8c1c389bc8fbf0de45af47d586ea0de458347cd86ea0e7463247cb86f22b723dec3751ba11eee01183751f7a398468247b9826e3eca2dbc14d0b6d1eae6918a7d19cd017e6e984a100bd1ea61ba8cb88f4f0dd41bb8dd48df31be47db45978296165a3d2c37518c91e8e20f8efe8f432fcc1d98ba68f330dd45f247938222043c6d2479198e6046c628478d86c621323c5c62b08991e262a08f8687cf106c1f3477d95c245bc571477b95ca01a45d047538ea631ca3b5cb7100d231ea16ec2dd0dd11d9e22288608ec701b4829475b800e3faa3a9c06916d11d1e138811501191d0e2108dfe8b9301bc2e4472b9bee106c6ff471ba0c23f320e9c1d31c951c662958d3c8e2f14dc8b3470b8236494a383c5370dfb109c2e546fb9daa001c82c8f5a8df31aa41058e228deb499c7f546ed873e4242372c3cd0836436c85e46df99b2417458946db8e763ac472446d99e4e04e458a8fb3164914a626585288d5f1a8c35f8e590ccd1a8682c901d1b391a3e0a08eee8d1b03fc3e546858d0a) (ReplayFast.packedGroup 6 0xd9c52180cb012a18ac09190531ca228f40cb853283cb3ec43a3419998ca45e42e681e500be45e472081350b9a365452f8d0122ba01e47ea8fe303310f1e83680488333431411880751fd60b2c8b58f750b0206640168e25078d07960f28301160d07966ca81e5213509ce3108dd30c560204310805f22f2365432680dd0c2e09cc63584610a36267c7228a5f195e30ac60d81231faa3f8c16542738c560204310805f22f2193430b919101ba14d42db80c704e63da22dbcd950b6e32fc0918271022a035445445358c2e146c29a464d80be3762310c05f010245e431083830c9a36646ff85210cbe0d9c15989291991197e1718af68c9b45e4210864d0a42172a326c23100be17340ef83670566133c3268cce8ca709c44b3464d84e2045441386470f85188602f86210c9a0e041718c868c9b0e0470d462188420e042e585211c0903763108e991d81020602f80810c9a02046e9808101ba36548578dd08a6b134410c8e3105e71dd428640818102017c29a82f28bab47f48938f3685e70bcc5fa865117f514d6040805f01ba0bcc2ea8d991bfe148429a82e318fd14d621385348bab1754328c52114fd17566fb90af01490bce31591fd0c423a648938f370af21904753825a81bb0204315925705e502062ea805f0102365406e864d97ce2e545f78be90c970f3431cc4d104323cf206ec0490d36398c06e8b5f215e2d8206ec05f01ba18e41808c688c731c2c32640dd8cfe3782040c5d500be020456e8be7172a2fbc31c8be88103017c2ea808116ca0b8c57840818baa07dc02e80dd1536020463440dd80be07dc02e864b01ba19361808c6681bb017c0fb805d01ba192e551808118dd18e61e684d120061e3a316c38315bd175631585cd0a4217541c1917d07461df439c45d58a4218ac1c1917d0b95173e268871a8b9b017c75e44998c2e11144c843c7845e096a179c2f3078e0d3c02f8e990d910f1e1a781f705e6017c37d42f39362173402f82f30c8247f424c862c85e7175402f85cd0932173c17984450c710bce24c8229078e1bdc27e89530c960bca2e6c05f03ee0d3c2788e450c4217344c24637991a106c64245338ca6197c29986510c7e2692299c65f0ca6260c31b897e893312642998deb18d60b8c5f5463b97e237bc1718c708ba31744326863b11811bee747925b1d351bde6f0841d1bcd1b2614a84450cbd1abe2908d7e8cff42bc6f3423997c6318c1718dce846b19fc6d74233946e08cc11c82348467213411988188cff2fbc1818c6e8a67146c2998d74893314dc24c85211b1519f610788188b9f189c31082810af2173a192c0fb06490abe08f86fa85070abc141464f8f26460205bc007016d0a5e28c829685b7147c16d43b786b60eda151c52308ed00ce15180328c8f06740024235846a2032257c4af1b5118f62e28d328c630a5416a42d986760b621d4cdc117c63a7c65b40b7875202da1e5c1c1196102de05b83ca85e7250c318894482db0bcc31e864702da3512322c4b113f630ea320c6450c821924327887c8c83213c320885085e70bcc6f48d4a8c8f109420e8d428c7b10b46b084211aad18b643b887b0c5a21e231cc991131e18cc4ba46358c6a18e4327863d10fd18e643b863910f5191643c88770c8a213216cc96b12b60b644c043c7884e10841c08e0e877b0ef41e389930c9e25e21e3c6490c8e19044bb42d5878e40244c9863312ed023e16a808f12d90b5616a82df05b225a216ac95705aa256231ac84d109e18d442946758d361b348c5466987020e0c5a6465f8ca63a1c4c6863912e9174645d8635117d0bce17985d08bbf09c42ef447588c211d22f7c10d0bed166e0898119160115866c084271aed00c636b86b100610b26763841b0591016600b812500b10a6e21491e48147082c3994081859e006c024869d0d2a1a6439986d70cfa1a4c104821504223fe436a81ad006a020414d80a30cfd0b962fa84b5067a052c82582e48a7f055408783ec89a73e8c84e405f872a017c72044cd80d2359a02fc39d00bd0d5e138835688eb19a4751446f885231ca235c6cb0d921afc71d9068889f0e0464043af87023002145c0e908ea19d202fc39500bd09a61c08d5080bf017c23740ed874e443a02fc05f01da315a0a9c2710216229a076c1530026417402f80ed228207ec37c90951ace0e6423540ed81da054c82e805f04d20a2c6c683990b8a017c6d984230b8a017c0aa83af089e03e467b444f82aa3be436483fb9c76082c03143af8732171402f8e7b025a0ebc0858cac875f197c77c87890c021b2c22c83fb0e46447a145c15320ba1aba134c5c500be359c1cc8d8d1b6236cc105811302aa1c346d98d6702aa108c77c41b782aa3a520a9c05f01da158429f84f9036e054c62b805f0b8a09a45eb80490d2a38ec2798d670fa6121a134c5c51b6210a45eb8111008e1a7434a86871c7638dc3bf8d67090e082c0f68063070e052c8328ed71959054e0ef917918ae07dc2e284d71b6210a45eb8111008e1a5434d8e3b1c6e398c3bf8153089e227c0d08487024e32b20a9cbd70222011c34a8e3b1c6e1dfc34e86870852172c11882cf091a18ac5e082090a761ddc0f680630dee13540a982c103d506de0768561036e07f413485c500be0a2c1cc836324c2188c266426980be17140fe8db1085209a440141b780be))))) (q (q (q (ReplayFast.packedGroup 6 0x102c5e6862b00be1a0c1b18d29089a18ac330440b80be102c82e862b070645da205c05f0a422fea050c00f0c56112c050808084e70d8c31189748143003c315844b00e6017c29080a104e60e5c1ba8d6c84e71484210805b07061dec0fc88028143148421082731b0a2f346268d2902aa0e0c5a1840b01423592205d1410df232948268cec84e7148431582730a4210842058383083a41746018ba117a60554050c113014212d220ec421169e2b945bd8afd067a044c0fc83cd02aa181c0c6440b83ee0e0c205905d17f5102e5728b7b22822c4c16cc10d012909ce5e2905d05b101ce21085cb00e6017c2908d7f0a4209ca16cc383167101ce2368073001e18ac02f852105b23134694921f19da0ca41538d648653113407342d98a4201cc007805f1aaa45e463d84cf054f14fc0878e9280e7003c315844b00e61084140c52110c101ce039805f1afe09ce03485cc810310844304073801e18ac225842100be01cc040864f008e1a6c3668e6304e60a04641853f1b490a0638584ce84e7356c3858d3081431c74929408180be02046c280a11a52044409387c6810307dc6fb8d55022240bc113407380e633b4626921f1a5101ce210862b089605cc0399107005e011c34a876b0f02345a039c7d90962310c619807315f9003e040800f02070e5c7c940e3872e36ca035c103057a428402682090d3a1a5403586871c6e052c071416980d20e0c5714163820a3f2205bce990502140416c400f84e600c40074071879a148c2ca40318a46104200ed16d07aa340a007c169010200740388d95001e00c480e8be4801f02041398169003a0e5c0388d950c2e18ac02f82a709a21074091920902c61c7c83f800f016e327c1948115009a22dc448840b0d2910762688ce70a7a0f542d242a781023d5c0b482731b2a297c6804031978e3adc7428f2719ce327c0188b3c80e345e46b7401d82d209cc04084a9083a3654256801d178e35c475b8e8519ce327c1538498803b3654034853317ce36a45af8eb71d0a3ecc0fc801d197603cc03845339b2a14cc75b8e85054e494c8b787448a671f2c5ea44ad82d210746ca84a9010218ac2f48d9500d242bc256441d810212a40b482731ade01a420e84ad8fbe36a2254c3970101107612c83cd0412483a0b4c0810c56017c20e81691ded1046268820d1f12104220ec65104e505a6313912702d201aa139c64d04e6020402f8537095212b420e8eb71d0a04e47938383169e2c9c3468b12895b108429b862b0ecd12a6139805f1362107629b8421083909ce02f82731bb10a8e0188d0a84e7017c1398d7e806309c41ea866d057a03fc78186c500621b02139c08100b6017c1c1876a8197017c6bf40818102032c13984a91ae6366402f82a31bcd12a60658273095226c45f444a9819609cc02f8de705c631a2139c0cb010209cc25685330a46185c27e862b00be26c46ca833b0b6e449c25489828b6f25548fe89408a6712b413980cb010231142998f27167a006c62284fd09a238c47aa86e70296056c340876319cd14ce622864b1ae112b613980cb0102017c6ba8c6f095a3c9c4d88b651b2a006c0e5833b1f4912b602f8c6f1bc226c46ca833b017a330c51c8b650036072c7d24273819602041398617095a148c29943b184e201bc1d8808a8b2f0124735836e8a6713f417944f38c2e083c179c4d105e6394a256c08101962f1c62282e304e7032c040805f1aea31bc5f780490d2a38ec13984ad1b2a012434a8e3b0d3a1a1c10590a103d6018c3048d0a895b017c1058fa909e6342a139c05f00921a5471d869d0d0e378437b83cd20ca330c10581eb1f52018c15d85971a15032e040805f0a66032c1398f27136236640cc84ad0b6e0e0c57b45b78a42083c1b78f890de112b66258301168109ce065805f1bfe09cc256824f18fd12b6139805f0102032c6ff8521041e08a440c4273810235e4065c5330842032c29082731e4e26c42db867f0d920cec29084ad07451b261438aec8cff185c2908421041e0e8c39f877309a214322dbc53304e63c9c040867f07062baa139c0cb0b6e032c04082730cff032c29084210cbf0e8c39d86539cb238c2065c5330196017c7938ebc819714cc040805f0196164602f8c7a8197108406585371362367c10583d68197361462680cb0eae28e46768323194914ce2998bf5010214cc02f8dff05421642310cce30091164662582e3179514d61b48cae8a67020402f84210a66164429a45d5932247f44ba45b78842164629085da8a6b02045e4805f010214cc290846c8a6710846bf8537083b172c5fd424f938e093a139c5210b9e3122065c383168502866c285911949020602f8081203a1ee47d9905d1d0a07e4079811f019636540508de718d232f46828b6100364082050c05f04e614cc0508b5f083a2c1a299cc6718362eac615449980de4752050c01b00e2324426880a080e301c420ec3cd083a0d7a038c0711a0509ce6f086f718de342c1918cc28197020402f81f920ba032c0cc8521100d06661c18b82819718ac02f81f904a23ecc0798e85203a108406585210931032e21081f920ba135c1c18b7b0dbe02561e6835e810302545f28095010246345fa805f22f218ac5fd85210c2e18b42ea823106ce133c1598653174d025602f808122f218ac3108d9504e606640ef85d50082) (q (ReplayFast.packedGroup 6 0x17c6c48537067e1e34076c00f032102f602f803300e6028405e90410e761a5c72c80491ca62f2a05ec42d1b12301c68f853701ee3f22039c033001e18ac03980bd03f240940878d45197a03b46cc833d205a35146cc810b20ba2d8405f8d05028e06246a2814d18d23b941cb8daa828f195c365410f817a01cc0fc803300be028481681f9204a41748bc8d99067a15c4087842d06ea41043a086cf031a0e0c5908b57029a0e5c57b410fa0ba066205ec0331ba601cc019800f0c56017c05e80a1065236646ff814701e6043c0858ba900f245740a58d99067a10b482087410d9e063c05c838315c601a400a83a71f41051e01980a100be054c6ff40bd8066003c02f8d4f085a02f46cc833d028e054c08780f91769054e2c38bf4828f301c68f905f06ea1a6c6e286cd231605341cb8c8a817b45e4039c033001e18ac02f816d089601cc82e81f904a2028405e8ddd16c2051c02c8cbd021a0ecc05f81530256366419e85f52055054e31588b90ba222bc1338886828f41745b0916d1a0a03548d98cbc81ab03ec1f486b71f1d02f682e8281033101ce007862b089605b40198073014202dc6ee8be90222407c34e869b0e221b3473180bd1b3211e41d98cbd00f20b9205ec11103ee035405e8cbc81ab044480f8e65034102f60fb8127113d02de019800f0c5605b4225805f050237fa050c00f0066353a039c00f0c56112c0b6803300be01cc0508d99054a051c19e88b9115647f42e888bf056a0d8418f88a50a0637fa050c05f001e00cc039862b089605b40fb80a11bce37745f4916d022202f48fe80d5016e24d206ac1f7126502f6088805f1bce07dc05e825501aa192473340d583ee24aa05ec111016e25d43198e66816f18bc27d8edc814337fc29080a117fe2ed414f8169173502862c38111062d01ce315816d1786357c6a28d5719c214840b14033801e18ac02f8073081602f401980a101ba36541b18623043a04b473d80d50492185c05b8153193d09260a98cc2843b18ac3118d95084a017c10e8617016e339c29e80f9029e47cc32c8750843b35d477f8d0a81bb18ac07640a1806602f4205842500e6003c315805f0c9a185c06e81911b2a0d8c31180b701422f1a05bc62b0a46260c3138469016d0286315862306c61e2c02f80a083231e2c07340dd80e6102c019864d09a2185c212821d0062339a050c97b1d3214e2019c0bd08161094039800f0c56017c8bc8d95067a00cc82e81f9204a028430b80dd1dca015c0968397195616d467a40dd80be07e412880dd025a3b0c07583a7221e24ba06ec05f0c8a05cc13240a1a04a2d946618057025a0a8a019c40b00e6003c05e91791b2a0cf421280331dca028406e83970acd0376034810f009a1a6c366918b0322052c8ae8397195602fc5a840a180be45e46ca82491dca0cf42128261014203745d791f11de247d206ec675009902860a7839719e900ce02f8073081602f400791791b2a092430b833d0c5600cc246851b054e0374050814b02aa45745ca836d183500ce3c58032854f017c8bc8d9504920a9c5ca8baf057a0dec2688a2f0ea90a9e1538a5f1855099612888c68067017c8bc8d950492185c19e84250c5609940198a6b172900ce118805d021e0a9c02689ff0d3a1a5434c84d10dae1a1c1e986b103da2abc380821305760f447ea8c1b195e09c4232845b06d206b404685750dc200ca132c64502e609948fe88c884cb19140b988ce84930cf42128bef021e0a9c637806916ca011c34d86cd231606440a5814f017e342c8ae8cc2843b0f540a7835c817b102c2128073001e18ac02f844b04ca365419e821d04e60d8c1f681130bea092492989790e8a3a6471b897b0c2e35d48f880bd1a1643ac66143ed9bc2148c6b84249867a109431583cd0bea25e474c897b0c2e42c45f7421d881601cc132800f0c56112c212805f07da07e410e8de10c2e092210ec1f90c56017c1288d95084a08742fa833d00be3f7c00b85df19850fb6205807304ca36546e883ed022617d43ce43ed884a017c6f08bef079a044c2fa8e6686a305548a28fc307d90996007862b0896102c212807300be09941a88617083a45040fd82511322148c6b882d9193d1076039840b001e18ac225826500be0d4430b84250952175419f841c89530d44291841d9ae212b45e343bd809a45bc34a4351884a017c6f08d75079a0d445f7811120ca407c661869b0d9a410c3f28d0b02963b5a1a8c3cd00be45040fd8cc3021a0d7a132c00f0c56112c205842500e6017c0fb835104aa185c6f0826517de41742e64265879a185c21281111172407c8328e670d36330c31986cd024e06340a78d0a84ab18ac2ea899106623a6489383bd04ca09521a8c1f708161094039841d20ba45042e68617216a03cc095801d06a232ec2da8d0286a30d7c1a88c910ea23cba20ec40b00e6017c20e84a9096a3b945f284ad072e36a225ac42509a212d45f38b95079a05541ae44b585c6319c256d16f226d12a602f84251bc22fbc1e68111203e4194733869b19861924366818d0296053c76b8d0a88db05547f28046883b109430b862f1bc22fbc1e690b08817003c0398d408493094449a4081889a09241394073801e01cc29b808081db11341244073801e01cc040c62b089a0202050c8d101da260a039c0a100e61084007805f0a42) (ReplayFast.packedGroup 6 0x454c34e86950392071c37987731c7609047f7830f0802101c0ae828886531104190c6010a710c7e6678c7b1f36345a066c06b02ca0a4c050831f01e604ec09180470d2a0e040668c76863f1cf41c08e0682cb02840b2831980be0c5e6bf82e3188d05866bb8fc902c215120b2c0a100be059414642fb86ea36cc63a8dff05fe083c29290e085270e046fd428d98ea0a9c6ff42838a4a172a0b2c06b0142017c14682fb018e00541ba82930a4a422c6398db122a6071417f4161818e005479c8481245e05940b085771e2a0bfc1418f468527031c00a8375157e31ec6dc8df705fe01240ec869524c6345c79c922f02ca0584149428d80d6028402f828c85f7070429285cf05cf0a9c63941c1999e07046fb428d8206149484584fe82070e04702406b9ade0a3408180a11bb61104300916b1a021cf409d806b1b29040e14681030142017c6e8854d1bb10a3614680a0854f083c2688f76851b319413fc05f036f0b8c6ec415f80ba09fc0af8cd71c26323402481b7022e0ecc74f86950d3206ac71d86b10b85057e2928049036e172c34e86950392071c20d87731c762b1c6428e571fde083c00f815f0802101c144c7050e02143c3af828884ff386470f81c119b506de29285cb22a618da0a3c6ff08a61d7423e40658d560192050c147014235f20a3c147014206dc6b7828d04fe0e546bf850719310a963908ff4831b107c1e68f23031a41c43a2418d82aa0f3479181130e8a1d3471d87350e021b3c7de90d700c6104c264818d004240e418c8336836f02840db8b3f070635ba146c5431add06de0a380a1036e35bc1468291826e3bba146cf27037a3f3c6bb8d650bf20f9c3a487251fe906f609880c703790a0627e8fe084ff108c6924273872a35fa133c133034d09962df8372836f02840db8233a4662f2210ec383167d081e1ca886b1afd06de0508d6e82db0f2402440b78de61dcc71d80b6816304b485683f90bfe1bd2050c0a1016242940588efd02da31e20c4c423036d05b60a3816d014202c40c48207072a09cc18b4207814202c437641ff88460bea0c4ce0b23d2062429286ed072a38220c4c6ed072a11047938bf91c120124107869d0d2a1bcc71d82411fde3ea4198814b1a2a33c452d902882c73bf457940b19dfa0284058816302f30e0c5794163814202c472083950a5e0e0c23189c304c902c60b180a1016205b40a38efd02f2108c0c441e39fb231ea0c4c463078905e67938c3c82c7051c0b68efd014202c42978f27218e099a097c3751725033668990a91b3502c6050852f06c902860508dd68117022c38782e681430a9c0508efd043a05b40a380b11a962d9c8a286a30d2e1afc0248bf11cf633142f381631a1902c6050821d02da051c77e80b102c605cc32287dd025e39ec06686050fc213740c440cd9b2a0ce43eb80cd031e1eba0b1cfe9025a001c02b80ef01d60e9c0b1829103c607fc1759135046504be59682a5039609fc1ca8d4881633bf405881730c8a1f3c3ee82070c0a1f8426c812f02f2487c3cf801b15b905e65d783c7163504be59683c7177902c677e828102aa0c7c19483a702c60a4405881e30402124c097913501dd058e0bc8321051a058a194c2010f9d0c7e6ca820706721ffc5d987ce85033d445de421d828e05b4050821c8313082c8c98188843b0a9c77e821d218e1914140431b87aa03e423591be85cb118c8ef8ff4856313142a44163865608ca05ac3ad0bd647647fa40a19bb63bf4632816d02c6051c10e844116ba006c72083951d7a146426280a1041e434c204840d07fe40dc46680b51315058e0b68efd02c63c9c5f2416d82da37d477e816d18f20b940a382b1083605b43768395062f354c70482fb8b1a2b22172c16d214e0ac40b682d78dda00ac1ca8ee3077215ec8e988588563375c0b6c2b11dfa05b41ba8db1072a31cc55380f71bed0ac60b682b1028d0ad623184c51e890ac629783cd23f242f20b6c16d1ba10a9e77e8c64854b0de431e416d9dfa31940a383cd02d902860508f3a854702840ab42819e96082c35180628333118c0cc4279822e3a7c1d984da84e7108c6a94267896205cc3ee426584f22dc2130c423177d095620d8b688493110409d8353049228c487b81a68493110430284e0843b3d445f2419183222f9a0edc345056106e600d8f4c8343042c44141998996464c38141919ea2319a0c7d20516b905b6265816c83131aa4031416d84163cf20b4ca8b151e319405b8dd882c73d4463241539dfa2e6a0a3cd791bfa374c7c98efd072a31d46ff810f955603de297846304f1037622382c910c102de28c84c5041e0b5c2488e5703b61e0c7f790ef0a1606e4228801f06363de2050c6ab01a10206744820b238501ce1f1836a806718ac02f800f006601cc05e80811bce35146b98523067e028406e8d9906c602dc09688ad1cf6042c65e40b780be379c6828d99041a0af407b40a19a8a05b42258ddd04e625d48a081fb197a043445c812b05f645b427884590bed020605e8073001e18ac050842d016e043c2908080821f0284039862b001e02f405b8033085a017c6c48537010103de4b59101128102f60398033001e017c05e8de71a8a35cc29180ed867e478205ec073001e18ac050842d01ee148405e844d04e502f605e80ed016d03de05e803300e6028405b800f0c56))) (q (q (ReplayFast.packedGroup 6 0x14448f480e30bf20c4a071c46316964632039c07308e1020604080130322038c6ca86730f6d038e040819122423adc77e805f01c5064604080130322017c3ab91571472038c6ca41919ba2020414881911b2a17d419d862b0c2202040de9239077225cc0eb8cc104e2186c4b041d79b2a32e40eb819b0511064600e851103fa0644040801d0a22151c742923904fe091a14aceef081e015213fc081003a06442a382911b2a375c2fc87571a020f3c80a8dd8848f377c1588de083fb31c41838dec8323020406b8e8524720ee41238dd6810302040c891210c560e6c2228295077248e442a419197ca064402f80490d3a1a1c0fe827f032109be00a80c705fd07f67298c6e832306446eb801d0a2239c404041618ade017c2b640b78d3a02dc34a4081803a02040b081fd1df905865f2801d010205840b481fd8aa6376a0b4c0490d2a38ec34e87730de605a46eb41618a8e376a040ca0117ca02046ec82e318c9020602f832f147e48e44d3836a80e7118c0398b4a803b07f4040805f003a003c1cd81611e4e0c5c5e4416181020074007839b03fa017c0b0875714723f3c1dc826f0d5e2162137cd75188a35c467383cf0c7105860fe8bc904de020400e81fd00be1abc0fe801d0c56020413785611496017c6bb83811af642fc0b08ca084df35bc0fec08100be0074007839b03fa09bc7938229150e0ad463d853708ee314215aca870a6e19f429b82a797f608046cf426f803a07f4040800f0736017c1378757147214dc1dc82a718f631cc114828d076608344a342a7845226b2137c1fd0102017c00e800f04de0a9c1278bf2854f0e6c153870718e509be5fd87071bed07f6040801d001e0e6c02f826f0a460ad47938a87045213f40fe8922856b007413785230102003c1cd805f056a28e411484fd077248e44a342b581020074007839b04de2f941538c6484df193404041479e4e46b410783750a6e40cc1d180490d3a1a5437986d70ee638ec12090ef1cae0cec19a863f0042007c52c8a5d0a1e1434006814684030cec1058620826331cc7a88bf2810308046be87b70402311c100808102623c9c00e854304e635dc2f891028403080404081311e4e0b5a100c081003a04c429b8f270f6e080491f802b1dc60e546398c1d056a31ea100c537060d04c60988bc90f6e020462383751ace0b8c13941318102007429b836481cb300c4f380f6810335bc6eb801d0a5a020479380e5077248e442c40e58f6e007429680811e4e004c09880e50be20c1c63340e5818e14b423184e70eca3d4c3929217012d02066eb80810f6e3192040cbe5003a02042f885eb01ca374400e852d00921a74379868704161e1c12082bb06620804847419980921a64392869d0dae00547fa83ad05d10206040801c81cb00746ca85f3010314b4040401d803a0e4c0cc8a39003a3c9c13780e486570dd462c426f8772150c1ba839920221494137885886532ff402f839b18fa36041538e0c83330664072801d036f0e4c2a1419983320e4c00e419981ca0dd45eb80e50332007402f839b20220a9c920403f841e14940248e6d0d2a071471d803f0032395a0ccc1991afa06640db429786ea364c52c829720d5099e5cb91ad13c20e5407b8bfa8333039400e8199003a0394133830f872646b2133c01d01ca0e6c1c9823386ea3d4462b41a382ce068a0dbc23301c906661ba83931b6d04861ba8c29145a33f407b8cfe81cb35bc0db801d0242004c3398a390eae017c793839b1ba20ee46ca822924360664133806f056643cc0724267985645ec6854199992216e46614121836e00740908f271bc637b40cc8cc507660b920ccc39b18e237b4063820b1179048600e843b036e3c9c187813706a604841338dd11e4e0ee490d87c5033234240808cc0833306640808d00833332441e78198861f06dc7938dd11b2a1d5c68091c71bad0a266ca80051bae430c2fc827112c106de5f2801d0736319414481b68243059c09081a485130e6400e4267818e099a0c8cddf032235c2035cd811bda2fc47a88c70803b028402f806b0eae3bbc51c8f27026e00741448329072e0c3c1958c491b06361467583d50c710cae6fb852523ad0c3e1dc830f1afe35e43258c4686530e5c114430f851a0c3c2dc854d1a210c3e6cf86851a2d0a3666785b919250a26050806b1dde04dc0798f2714721d5c02f82891aca0a346c18d8519461264675428d9aca35fc2d38ce88513028402f801d00d63c9c3ab901102ca07061ba8db082cb0dd490883cf079a33ea09dc3751b7d0076050806b1dde04dc0798f2714721d5c02f8d95027635d46b98ce7193e14f400e8d3a8277028402f806b1dde04dc6ca8f2714721d5c07140e59bc2330c68580e51251038e6ec8dd119723404066c06f21e501ae0358bc900d6028402f80cd17ea05945fd8ba701c603cc09d8123179e12645d84165826a038e39e8bfc819b01ac5fa806b0142033402f8bf317f614942e740cd97ca01ae03580cd01c605761cb854281c701ac050805f019a038c1ba83971b7236ec292873d026a04ec6568d8d056624a2071c37501c6017c89081c10a4a0dd484583971b6103360508165019a360439e80f31af21104300916b008e1a54623878119d103360358165019a028402f828d01420174246837500be0ca463e8e0d1582083c29280490b96) (ReplayFast.packedGroup 6 0xe54061820b019a154c0718e5305e648444e38a511cd22b2420086ef04820e4c31f8c0881c73c9c5fd40cd803a1444793830717f1030e28881610ad21104300916b01860e045ce40c38702302c4f789eb176e05641848bd0816714445ca830717da017c5f78e310dce38ac0068beb0aa60e4c0594073819a012434e86871ca631ec03980490d3a1a1c729801d0242030c2a980cd007e3c9c28885cb01c62a1c153832881870334039806b007e0074288856b0612030a090c0cd00e6012434e86871ca6040a066c39500d501ce035839700d600fc793801d0a220e540b480730aa618ec00e8511054201746378aa3092a012410581c90d3a1a542cb86f30d0e38ec6ca824103da07ac7db8a87066a13548888de70e123ea4160407380e60b8c729914918d501ce637848f1bd501ae197803f1e4e0074288806b00e60e6c77e805f0aa646b4059cbe917de10445f8407380d60cbc01f8f27003a144403980b300be154c0668a8706ea2e4c5f18be109e62f6a072c61705e5033679380e481670dd45c9830717bd01ce035803f1e4e00742888b9517aa008c1838bed00be0a045f7406b865e01ac77e805f00e6012434e829d202101ce1cd8efd00be00742a985111ba6376410682f30c2e376a035c32f007e3c9c00e851100d6033403980b30aa62a1c1ba80490b9608e434e84210d0e394c6e240b380e6007401f8f27065e01ac05980cc80e7007401f8f27065e01ac066805f00e61bb2066c511019a017c2a98a87046a18ec27e82e305e6185c63440cda44231b41818dac80d70cbc00e806b02420334059412180921a7475c83750a22017c2a3812124463672090d22318be08046e6406b865e00fc793801d0a223654035823509fa05a42a985970c7501ae288805f0a8e01ac024869d1d721bcc1b791bb041631b2072c12f1e4e0dd45f0814717c5038e3a18e0c819b00742a9837518ae00fc80881471d89030e024869d1d72110431580c303c631e2061c0490d321ac434a8e371c761a743798eb9005e172c066886b041e454c7f78e571b3a2acc55b862121de07140e38001003e0ccc137827d01c61a2c13881150186021a066c3d902fa2ae47048d9f157a118c77a816d098e13240798123026a345c18f80e307621d6421740b386ea36e4435909081030014521916480e700fc7938233235900fe01f807301023bf402f839703823adc1cd8165202101ce00e8081007e01cc059805f002628e4777805509d20334275802b2496437401d8553096612ec0cd819d0f920e4c1df863118f9033611483b9041620541b4880e816700fc009829480e700fc0098081003a1444039805f0eae455c1148a39016604ec195837514ee29ec67c81591b1d02ce0598375189e318461480cd183102ce10583b9051a0ecc4074073a48200740408511060e1bb201fc03f072e02040e0803f072e02048d6803f072e020400e851106ea00fc77e839b00e644842a98cad06ea0ecc85f826b084e371a039c03f010244841cd838106ea0f2c6e1403f807e2fcc059803f00e502ce0408375007e017c1ca8c591ea236f2039c2e71bed00fe01f808100e6017c00e918d0aa62ff41278bfa80e700fc040826717f100fe059801d00e6154c246851101020dd437e805f007e0204194815e80e7020403980e5072a31e463d80490d3a1a542388eb905990396039923f0101038e6668a21143a333c05b804880e70204059801d0a2200fc039839501c642fc78d83b308361a643589169072637fc6fe8aad016d038e1ca8ccd10d6333a039c51106ea1c1c02485cb0d3a1a5434c869b0832106c75c86f30ee61ac473180e30a8e039408b83b31f2601cc09881330242068c7e5915882670f3c700827905c6372a039c3b3022e0dd402486990d621a5471d819300e6372a098c2971b3903961ba8cb510d632ca071c3a908c63732059c0810166017c925838105c63812059c081249602041c0813080e709c42e1403f80e6038c0998081003a0dd401f8bd901660eba01fc08106ea01cc0718133003a00fc6d880b3818e0054059403f80e6038c0998081018e039402f844f018e00541c0803f1c2903960cc8df480e7038c09980c7002a020400e8073235a0394059c26f096602ca072c08100e64632059c7c9072602cc15b8257012d01ce0408375003a01cc02f81910aa6039406380150a22070a072c7071b7501ce0718133010201cc00e8511018e005407281c38726075a072c1990dd901ce00e808101ca144403941319ea2380a072c375072a151c4e4847b0dd901ce03991e881c703945f980e518e6020407280e300be031c00a803f1bed0396071805f010200740e181fd0aa614440f091ad04de07141c981310e7e1bcc07241e1818e005421581e1040709bc8d641fd81c6070c040801d0a22154c02f80c7002a422c17d87070651070e040918d0102038c0c8c05f018e0054081803f2495039611f824301ca2e4419d8ba281cb083c0728bd282631c5c85e8c0881cb2ee460381c3181d038e040837501c636c41ca8df50726039402484710d3a1cac231820281cb03945cc40e381c6031c00a8081003a1444098802b072a09bc2de84b30f920e4c15b8fa101e6075c5e7819117f1075e84582fa832317e40c986e517e904c60408375003a14446c686ed032646b2071c0e3026237d2071c01d0102)) (q (ReplayFast.packedGroup 6 0x17c853407382b205441cf837500e60e5429889bb137e0332039c07315ed020e14d839f00be2cac59b8b3300e70f342fc84cb1fe640643b0912c80cf0e64025c04b00ce007c10e838301162cbc04a809700e62e245a789d3139e2e0c0668afc80e7020c871873900e619ec0908d9880e704c409080731701020e28b8082812f3aec04a80750706007c033804b165e025c267839f02660ecc07190a6826701cc5884097a0463f4c0b782cb2046049403c80170b0239e404b413180e62bea071c42901c502561c1821d003e019c0258b2f0852022c26b81f900b204cc0b080950dbe48945c183cd090a14441af4095826607e421481310aae0254581861f06bd04c61c08af902622c3c7a49160812b155c0b383b3012a38c42cc82710dce00047824095812a2bda0b3cae70c962c320b0c39f07263902045c37509c6021c045839716b601cc5ac408b810e0dd40fc805907360e5c5ad8b050b062d5a025c38316d2007c1c183750116012c1ca8b4480972cbc56f811308520e7c02f901f0d36398c5b785f922b6012a09dd15b09c9022e0458383026b072456f408b873e3bda041c08b15f5019e00f8383026a2c7c5a482bd1662020c1cf813b15ea05340ad8b7b00be2de403380010b65056e268821903e6127209dc375072e2d5209ac383003e0e7c09d805f026a42942678b1d0852015209ac135165504ee1c18b1d099e0e7c2d38ebc826b2cdc8e38ce08117145c0dd8b80810f0e5c2e2408381062d2459880f9163d020e0b085d9165501f61cf8ebd163a0e7c59790a7097a2da200fc21d0706007c03e8083010e39ec1574087810e048c39e839f2322078c5b9408380fa007c10e8383010639ec0458b171b321a8433d8b0301870f540ad408b803e020c03e838307c2022c85b8b1c817b13147fb92468117087480e90a4810701f400f821d07060e7c0418b171b32075c1ea805f169e134439b86ab01162bb410c8fa881170e7c02f8669026a155c061408380fa007c10e838315be065492e808b017a2c945c0808315f502f6045839f00be4974026869d0d2a1a1c05e925f15d102f652f81c281170e040ca839f01160e5c155408b873e017c0458b8714be2c8a045c05f0aae04d405e8b8b14be2ca203ec01f086a133c045812302ce06046a390c500fa1e1484984168117007c1c1808b027604e473d8eb30bd60dd41c981eb160904ee10e80210117007c10e83830276407409c91850db239ec75983ad162217ac07f806f04e20af4045413b87060e7c853839f00be0e7c75e862d14be2c7200fc4cf035a007c1c1813b16d242942fc8e8503da07f61e684630bf2132c7f989a883db2c340f5c4630b5d07867f98463135104ee0d6813b03b7047c0b3905501d504ee00f838302762da20ecc4c50a2e0f3c8ed87610e8a46f426f41d787ba2b620d6c21d003e021e1cf90a700430654316401f843a0e0c0eb8fb31d0a047c00f80210cf636645a48b171606106c19140219f66047c742839f00be135c0ec8b7b16ea2c7c569866a803f075c0a8821d07363ecc08f80f31d0a0e7c02f84d702fa0e0c0ec8b7b163e2bd4335806f04e2086410f92270042007c35686d1010e06b41c086b883b33ecc08f839f00be0e7c0f08ebc83af0e7c02f838303ae07645708ae504562b8c1cb83cd0c722b5a0ecc4cf073e0e0c1ba81d703d6017c0ec838303ae076a0f5c05f072e12bc2988b451e6a2d6a0ebc3830736075a0f1c5570179076e1cf805f03b63af20f0c5a71639076e79a8b6a83b32dec1718af483af18b41cf805f03932dc40e3c2e315e5070e57e87811705056e0ad808483470e7c065419d825a3fa43ad83f8826b155c300844106b61cf41db8cf10cee04d427783f309720eec12d858b044218a20cdc05f17f5015626580548127024c1dc419995b6098c5774193829a29420c8c25516e9000e813800280cf019c7e0418d9de63eb435a418182ce460a0b8c5c104c905b6288816d0a3a0bb20b6c39f006630320b5c3011bed05a623485fd0c060c120b2c26117e901561e7805482c3044c0838ce081430e7c288852b0141033608980cd0319048671d812082bf0dd45a94159873e017c5b74147873e017c5b8413b96de05448e38b1c8267166c595810d160504c671d8b3516fe04860aa81210f3504be20d8b6a824314140314097812e0ab48e0816a81c742ec7878dc8819b17c429586e481870e7c0198da080ab01542f640b38ca61a8a047ce59155d01ce28b826c80ab0af4916404f80de0f3c07d85f71d461af40c086b28073118c06b87da804b009430e81db007100fe2fc84631fea00fc3948387234900fe8288ff4807714640b8401d803a0e5c066401d816600fc00e80c300263c9c039804f0aa6455c6c085611dde28e402a8d6505fa150c01590dd00760acc25d819d03360b5404783930c49013e061829101863c9c00980b3007e00740278d65019a00ac1ca90dd20ce3b8c2b582b303b212cc25b80c51f9e0ee43e485c121260d2c2be858b1afa184c231895d13120b7c4b840cd807e150c03940c3807e2f24061803f0631030e039803f179248cc6be40b3807e4454039c03f1add01ae3e4825707e900fe035803f072e01cc00e8f27072e02cc2888395018603345d084d1041a469c7298b9f1cb2154c3b78ba31e5a0e4c5cd40cd803a0e5c79380b30a22) (ReplayFast.packedGroup 6 0x46b402880c3176101ae0a38bfa80a3010406281df024602040358347090634e201cc00b231a00e4050839f003e1edc23180510702021436d9118810b0e7c00f801d1a4e0c1c6204051807202841cf801f0f6e0e046c38307190d00e61c08097003e0e7c3db80d708c60a4c0428039019a0644028876d21d631540b981550fb5014600f81911842014465441919a5e1db464e40cd819a108c0c883cd0bdd064600f802f0ce2368c028c15500a1033600f8d591a5e310420d83230bf6338201cc01f073e1edc04b838101ae0a4c042802f032203348758173035a00e40cc86708073055401c41ad83323562066cc9d19a228946108a27019906460ba84fe810b007c00985a1218e39ec0428ca9216e325a042c19118aa33cc25883d501090646231801f04e20acc4144097812e0e0400f801321923c9c23181911b460f340cd81bd1951066e3378ea28323007c00990c9037a06440ba8cca8323007c79384fe82eb0ecc08c803e812f0e0400f8013219236647938e0f0bf2118c2d781bd19a901de0058bf480a31f6c2fd81728017002c1cf8efd00a201dc04b839302e905de2318c9882eb0dd40bb8c56812f025c083c393038101de00581b680a3002c1cf801f003a0e4c2e2400b803e0c3c00980510496077c0348097073e041c2e281910cf2118c1ba9241007a00640ba84870bf602940898077007e1a8c1d9800b024a32b20c8c01f0026092c0e04107803e0c3c009805121920644052801f0026092c3ab85f9003e077c1188037073e121c25f823d020e07648084191803e0c3c00980510496025c0e0404f8766013a028c0d708c6007c18780130462025c0c884ff0332168c028819b070206b409e84ce835b007c6cd8ccb0bf60ecc0278d128337007c0098051033604f4052419b877205244984199833217e4167826902260e048e3860d1a2506660cc8113007e0e044d1419982923fd401f872902323ae42948c9c8323007c1878013219206440528199003e004c86481bc8333118c00f91990056007c1c09067199602e408c83568323025c27f415b803e1a3c331801e812f0e6404b4147872a46b204bc097073e051c77e815b072614bc1ba830718c1056e1ba82731ad9051e1cf8efd234e311c28b8252812f007c04b830f0026168204bc393028e171400f806902b646b48638eef01e606441ba84cb18c233fc04b82bd1b25064600f80131cf6431c052801f03be01a41ba803d003216642518c1882b70d3473d8a3308c6007c03483750702056a0a3c393028d0606147911a82f31b5482381b105321b742cf416f80d248fa0a3c375028d059e300844107e5058e6508d7915a633a20b0cd6700e636d20afc4231b65056e62e8cb1011e36420a3c01f1e4e2f5a047c08f1c6102de8fa808fa28e34da045d05d17ad01f61ea8b1c80e707342f0406782b6333a00fc01f073e450a00fc383003e2dc2010c429084631fa00fc01f0042022c1c189c301ed0086039839f003e08c477e81788017002c00c8fc701d5007e00f8067043a07d4756802100ce087400f9059070613e4039807c811701cc85240678c5a01cc1cf806704623bf429283830116023c262804908e21a7434a86f30ee638ec2848af3041e02dc7f78241030626ca047c073073e019c1188efd07060b8c57d406786ea0e0c039839f043a019c5ac90d90331022e010838315be0b8c039839f0462058a039c0730706057a039c14700e6022c122808b00e6007c0b0812d033a3fa420c8007159203bc39d82bb011d058600f8525070608340b0910523422d1a0b0c16100e6022c09c801f0a4a0e0c1cb81670e7a05a4576820d0a4a0f5c57f8169841a4844179840d14a1059e1cb8073011604e41c9801f0a4a0e0c6cc8af7041e1cf45c2836f0ca61bc2045c39302ce0e0c04585dc82cf0e4c039801f228208740fa802107060e7c045919108722da45978b090aae0b620b0c383165d01ce1cf805f00e5051e1c1814682b702fc6aa415980be37da0a8c39f033504be02f8db880430e0c010815e812b07dc0b486030ab60a2c831408b825e0642010c01f043a0e0c01083952192001c82c87b9011645641cf90a71d7a10e45b484c50a2e1c6a045c76d20b21ee41cf90a71d7a2c745b480951611008610e8383073e0544010808a82a318b41cf8397038e3af204ac3b30097476c152401f809608741c18375003e02540a88b451cf604cc5828b5908c605620a8c3950096025410e801f07060e5c099815082b3020c2d786d70bd61ca490b91aa82a32dbc1cf84631d7a0c2c57941359c62451c0414133825a07e476180eb1fd603bc19382cb0af2162427b837109e904c62318712812b0e7c0338e408107118c69b4067872a0e0c10e8067026901ce1c183970269007e025801f043a0e0c1cf8073012a017c098808316562c5c6cc8d9d1cf62c0c26591a281072c74041813301f205440ac82bd0996025a0a8c39f00be2bec85b8af682670e7c02f8b33216e2cda098c3990129038e15e8097829a19643518fc100022f740f840958706087400f804b00e62c745a38083165e0af4579814d02b62dc2041c39d1cf6138c1ba839b072e2c645ad8b5715a62c12039c073003e0e0c2678adf24ba2c74023869d0d2a2cbc3338af280e70874033c39f21b1012e1c18b69003e0e0c025839d00ce0a6c03980828117)))) (q (q (ReplayFast.packedGroup 6 0xe7c004805f1c1902f601680390042016c00c839f0012017c6fb8dff086608a41d082be81530acc404406b805a0e7c004805f00d6003c02d817d003210a405483d9088e021411482be80d700b41cf800900be00e46fb802d01520e7c00480210a2200cc02f8e0d005a02a4004800f018a0064010851100b60e7c02f801f0c0201ac0098ecb017a37fc6cf81550636345c73d812d1f3e333c08582710452082c45040bd89de0022035c02d00d500e61cf8009003200b40654019807208c401680210a22003c1cf800900be135c00c84290222407c05083810d2a38ec1c980331bfe14ec0aa83cd044e1ddc0318eb508d9006601c8231073e002402f802d15720084288800f09ae02f40548033070237fc29d8abd243e05543bc8d17009205fc34a8e3b00c608548888019025207442f24019805a003c1cf800900be00640608cce817b00b41cf8159001102a601680a88073007c004905d02a200b617180210a4a00e401680bd001d00e6007802d003e002482e8a6b17e900b617180090042149400f830f20ba06da010c0c3019a0084016800f073e002402f801f010a01ac00980d707461cfc3798df7053e345c2a880391b3d035e1cf800900be3b42066c0cd0187030c010800f018a172a066c0c3004200b4007839f0012017c00f808500d6004c76580c507461d043678dff1b3e05548e48e7b199d03161cf800900be190a061c02101530e4c050c375073e04bc004408583460022010c02d001e0214050914d004235da050c085005a003c0be8009003e028416483a30e7e1ce43798e3b0152083c0ff8fef1e2e05346cc8bf50df23442054c17d05920e8c39c8d77024235e2050c085005a003c0508107138e438a050d1f70cbd021617180848043172c024869d0d2a1bcc71d8020810b003c004801f014202a40098ecb0186083c0ff80851b31030e007802d014202f65358d7881530284007802d179207fc5fa40a1805a003c18783930012007c0098ecb06ea150c1078d8d010b38c47708f16805b0214016800f00120e7c02f90110b96108c1c98dfe810b007c004905d00d600b6171800f06ea197c00f800920ba05f40b2839317ad003e007802d073e002402f82e31aa900b6007839f0012017c00f801d0462021492b84cf00820d9c05c80490d321ac40168077822a01da042c2e3073e002402f8102805b0b8c667400f801e00b4004839f00be3554007802d003e00245df905d0b3900b600f8009073e007482e805f005a02145fd839f003e002400e905d17ea192c5f94085873e0024288802d0066007c00e905d010a2ff4046c009073e007c00e805f06b6478c22086011cde33c433b832d0c52162c1dd8166810b0024016801f073e007482e851100be05b41ad844104921804737916b174e2fec28e8c0517a22b4c5db402d803e00241cf801d20ba0c3a007c08d001e00b41cf800900be353c6aa81691a4900b6046800f003e002482e8bbe801f003c00f8009073e007482e82310142495c2ab804106ce0ee43d0868912be133c1388ba6801f007c0428009073e007482e805b00be02842ab8041001e03145fe860106b6478c2208677065a18a4117858b212600b2042c01f00120e7c042408d87260232050c01f00120e7c00e905d2319025e230808e811b002400f839f0b8a021600e905d235900e61058f16801300e400f839f0f6e002463c4081876608da01cc0810012007c1cf87b7007208c400e83951c1229441c98584810300243764039803e02041ba8009005e00e46db4081801235f4004801f073e0e048488e0317f200ac0ef8efa80ef09c429a808c807312241ca82e31c1100de00990c88017354c5fc8f271be9002600f839f0012002c3db8037072a21ac63d4037803e0e7c3db9241001700247a8800a8043083c7f78183048100666ff8189199d002e0058009040e0024010801f005e0e0423180490d2e1cec00c4021801600241ca819510d6355200cc71900921a7434386d71d721a541b584cb1eee08447f984e507be05e2005c3751ace46642468009032a171402486970e761c6402486990e4a3fd4231869d0d0e1b5c75c869f003e00bc265873709ca3ddc1ef821102f10026005800901420e7c00f801d003200e404b800b073e007c004801d003200dc01c87b700420dd40bb8c5a807b271c88c40398b8a0e5c61e403780ee00240ad40198032002c00480a1012e007c005800901420e7c00e85c5072a00dc1838d28806f00642318a51017a100464c40198016002401b8395003100de005800901420dd41838d6a803337fc0878d78801300e403b8009003e004c125816e8013007c03b80390026092c0058081010a030c2e28231006e077c8088009097e00f4002854b0152006401491b7062a14ac1048e811d89030e00f8375046200dc009824b14ea08f46dc4085803e004c1258f068103007c00981df007a00642cc40778016007c1cf87b700ee0074050837501022e345c78153172644641ca873b23362e82040c00b00ee0204050806b010a025e88c873b1d62488a042c39f003e00745dd89d901ed02061ba89e917962f6c1ca80f7180d01de00f839f0f6e020403b8b9700d60554211849f217502065df800b17ea02045f983cd08c646b41ca80bd17f502060058bf5003e0e7c3db8b970072007c0ef8203003e27941188037174e) (q (ReplayFast.packedGroup 6 0x2c7204bcb3f19d2133c0df8ef280d705f4067838b014a0e3404881730f5e01ac5848379195901ae05f810b163a2d4c2e48b6a8043064c0818e7b025a02040be80cf02420314047802d00421684003809701d50086096810700d60682009c01902fa13e4009838b1dde431c013838d01e602440b9809f041e008204fce7b194235e46b385c919d1004e8638012812f052c52840138026025c2d08ecb005a043c8ce80f6812f03bc083400394a201840a580030d45014619c822900a1023e00d81cb013d01ae13d85ad0b6246aa028c2cf02fa05343e8847f1019008611487d08033006401e838b21050066010801900a22db406b8d7a80a301cc1c28b3e8033008400980511d9601ac863838b1cf6023c6da8d9b1a260064665408f8092083c28f81cd05a20582024c049194101ae04680131d96041c016820f0a3e3c5c37886d3001901460108eef23a24342015c20f03963cec19c872c80430084015905d23210086047802115e60e1463b4021846200bc00985a11fd239ec010838b09160ddc62b402180a20084050806b020e117c05b408f811e464400890590252029407c80a500220e1404b8b0882534164008865481f32db4665818d1a25023e00985a11fd239ec05280ef0716269c07c808f199503e61bb8097195903be08184d101c501ee21e807a81c703e407140e5871604a203bc077172d029e22a82b922a101de00f800b00ee0e2c5eb407780460e345fa8155014d003e28982248017002c6a6800b00ee00cc0078c7301ca3a14777838b0eae03cc1c68d77198e36c46f883e51a1d003e007800b00ee00cc06980e5871645ca069c5631dde077c32383a480ef2fcc005c00f001601dc1c58024819714641584077977e032c61e8077004a0e3473d8eef218e03cc6708d251a6a326c1f28d4e81972efc01284f9004e01de59783791a6900ae0fc802b00ad009e2b180110026077c72780050052009c30c400b801e002c793813900ee10fc742838d00a642641d2800707ea1aec2af85550b560bbc10280ef05f2034a03bc0cb007a3c9c720901d00ee00b406bcf3b010b3e2435140778272407479380770e7a0e4c107808501ca035a065cf27214e00f4065801b024e0bdc0164127a0b23a141578107018a087c08140cb9e4e032c03b8519041e131409c85491fb20eb43b0918507ea1d3c06b84411e5a0212065cf2720b23a1408381350195002e007801f087e2e5c1f5800f003e002c093412995be0de45eb4127803e10fc56f83a50a22158c1708bc8801710fc8aa838d074a14442b18bc9041e2fd40058bfd098a062c79640d3834a069c927817b01a5039629180e48013002491c41218012063a087c00909f9041e0048d948207002468040f78012375a06ec0091ba5035e0048b60819b002465e40cb80122c1a062c0091971030e0048dd8818300245b240bd8012376a05dc009192102860048c2a811b00246ea40878012369a042c00916cd02060048b5c80ef002459e406b8012306a028c00918d500f60048c6480430024636400f801e00f41c58e72801f00f40288bbf001e35441c28b2e801f39ec8638ce11dde05041c6800f1a4a30f41078c9b1a9e41e4695400f9cf60e2c118905d0042003a028c03d00a23c9c02ec38b10bd014601e838b116100f60048dd10012350401e801e8093025c6b2403d9e4e464201cc55d013a07e427a85a913624944307403380123742016c0091add00ae2ae83f1074900960048d40801f359c0078d3480430ddc6bd800f1aa1007e0048be48033008c810400f827210fc82c925104090026007839700120282007c39f00d600260048397001e006400f85250079007e1ba801f099a002200cc009072e0dd46d9839b0011003e1cf801f010a00260108009004a00ac211800f0506311a004c02b0042003c0048019095a31ca00cc01900410026015802107fa0e7c00480390aae00cc01690a300ba007c0ef800f140a31f461684d100923ddc34e86950d32082410b82130dae1a1c1e987010d622abc1e882bb1faa307402880a503ee2f02028c0771a6e02ec0608465028500b601c80090aae00e40078c3d011a31f2015c00f018a31d2012c0210102006600c8039003e077c061800f001200bc61e875324ae09bc0208c510f22307405c80470766079200cc0210072007c00480c3005605c400784d706fa30f492b805100323142010c039073e002400f802100d2007401680bd0026434477783970736455c01285c52362111c043852501ba211c2a985e2810f007c034815c805b007c01080690012021c05e8013072e3b2c73d90c7073600b4292837502be176a05ed1a90041021e1cf801f00420216034801d010d00860078021017a11bc0628085188e31cc63a857f159100860078009003e02f406280850042004c7658c4718a231d4292865d223103161c980c386ea003c62b40bd801e007c1cf8085003a30f2042c009001e007c82e8b9680d7003c2c8800880730dd41cf803900d502061cf801f003a003c61e406b801e492a01cc3970a8100b60b18d648043003c5cb401994be30b2007c06b001e0084088842907b200640be839f005a002402f80850142407c34a869b1c7638dc366877f1a2e0e4c6ff844702aa02043e390c1199e049c6cf402180d600b4010800f007214dc06180bd02aa01241fd86948187) (ReplayFast.packedGroup 6 0x7147734079806e333a036c2e3018200dc6ff806d09a6345a036c0c1006e01b40108ccf22ba052c1e3406d9bfe2aec55f8021199e030c00d805b1bee036c8228d551a2e01e408e80a31b3e0b0c162862900da35fc0ca834f1c1202542ae81f701ba383451d81810c6a389473b40a3a08a345c6aa8021199e046c891814b1e7101b610582d28043028c1c58020805310940f34021804201b4014807f806e3552014c301004201b459780bd014600dc036802100fe34d46aa854f1a4a0ddc6a8802903be35340a483b909861fbc74f825f0356209205ec06d0146008422c80bd0606349474f8d4d01f2051a06dcdf7094e37fa036c0db00da359c03680db1d7e1a5471d8037004606a407d8fe71b1103ee1c680a280db03ec07e802306f206a41bb802300d903f675f86951c7600dc0518db9071a03f46d9406d81460e34051802100da03e46fd40fb85c603ea07ec219200d03ee75f869b1cc61a5471d803701f605548cf814281f700dc05180e7871a37fa06dc20b1d7e1a5471d8e3f017b00dc1718db8814700dc03ac2e30185008607d80b900ea006c010803701b6028c6fb83db1aed028e05e82631e36036c01b8d7f014601d206dc195017903668ff887b06623a6481f8640817b008405e8075006e05aa05ec38d00ea3c6c34a8e3b017a00dc92c40bd80ea3c6c34a8e3b079a03641c780bd0aba0e9420c906481b303642c98d7c81b3004c3c78114817b1e3c704402180ea00dc010814b0f2a1a8c34b80db00ea00dc010814b0f2a1aa437986a30d2e10fc09180bd01ce1cf484d8d9f099e3684107852321d902f607e80371c12008421f807502961e543518697071636dc1bf8e03227e35f410781cb2136402c6ce852300f6382a010c0fd071a036421f8075003602f40938d1501b61a5471d8e57004233a206dc0db008d049e21f807f22d640a482985ab24cd02f668b8e091bfe039c091918320a6367c23482b7017903f621f80fd22d617ac03585110ed103f601b838d01b201d400d812707b6101206cc0fd008e1a5403a8e3b01b21e3c1c78075071a049e0938dfe827300dc6bf4127a43a345a08ac5931afd03ee180807481bb157412c40b9806e030a03ac2e3006e02e403a80c11afe037401b81951c12008406140dd806e065470480c3071a0e2c0208a90818300dc5b840b9806e08c405d80b8817b04540ee40bb806e0e2c1818db8817300740604063821a018a046c519050d01ce01e90d91dfa02ec05c801f005a030c07d802500e6020473d839b0782431c06e40739ca639a437786e71c5608340e5828700e606bc11d8523011a116419c80bd020e07ec23940fb873626c475b8e8501bb0374083810315a6031205dc0c3006600b41cd854d01b902e606182a1005902660b98138810f04ac777406381f602ea02acff50172026201bc395071e0e6402a805f01ee00dc00f8195003a390201bc0dd00aa021c011805f01ee00dc0318f4d0059018e00b805f01ee432409380a503fa00ca02ac399004a021c01180dd00aa05fc00f405580be03dc03180550059018e012806301b90156012805f01ee00dc73d876d21d600cc25080a500aa040a01bc013006d022e1c5808a82b30ecc39087451d46125c1f740f5875a0b92075c3cd015b118c0cd4083817e05548a28fc31fa100de1c78083006e00bc1ca80ac81070de401b406d96d606a45974037871e00da021c06f01ea053416e403781020e3c0628037072a010c0168303010d010e01b839501ee021c19781950046152c0ef80251d7e04247dd869d0d2a010c08186d71c76052c71f8209032a0094084806d0106041a036c0eb00da3e0a01bc38f006d051e1bb8d50806f0e5401b814682a70f3c0a68e4c828f03dc0168389010d00de0a3801f01ee03140198463006d051e0628395003e021c86390590046051c08140a18216175a01bcea302ea1c8439380a51c6e185473180370bf600940508102807f002401f41519db633820a3c21f020d050e3748dbe827308c43ec843d0bc61a42031c20b02aa018c7a586a2826f0bac10d40e381c6041a09acedb169104be15e8324821f15ec3da40f9871e00a2075c0eb01e2174c178402b8a320c1a014c0290055027680686a31f81009e1c580268073157404e8e45007103be09b905681af118c9038ff481ab04dc45140a78c56029a05bc3cf01a902be13b8032814f13e42c740a18766129204fc1ef0d4502262628088812f156422140418716158c1b3912922aa495c0ef804114860ee41d286470982067c0cb8355015e3cdc07584ed0756449c0da846681131cbc7fa40298ac6005472781df071600a40538004810b052c8ae84b080d710fc1d2402b83be158c1c58005074a029c21f9268804310fc2ae83a480270e3c02f4003801601dc009802b004204a400180d7004204a400184d10c160e2c5a94003825a2cfc00d82190005014619c823a8057004c010802b00d601448a0808505ee064c68a408583262c72028c06b041e004409f817d00a2072c79d808f0d521bcc1c6823b012205cc0c285e3030e10f4447406b8022064c674402b804200ac0a0905900d62c2406b8ca080d701ac0508b1d029a02147f7406b967e33a403780f501120bd41d692311af100ae03580971612329c0158ca0812f025c04f80a1817e023a04fc09700a3083c27c8b4700a2))) (q (q (ReplayFast.packedGroup 6 0x16601580010042016c001802b0082007401f8245006e35546cf901d087e35fc0ce838d1a2e171c6ff402b8056010400e803f0002008402d8b6920ba00dc6bb8df71ca6002c34386a902ae01461c68df0805700dc025800100a201640158cc7017e01740478d768057012c02c91450d521bcc0288041003a00040109141015e365c107802a80bb010400e803f1f661574079801e80b300046f8838d007d01460008df68097000402480371bed012602d80010042002a020c0010042016c6fa80370006382200ec0010042016c03b801c807f00040198039806e030c012c00100b6008400140239aaa2dc46cf8ccf1a2e43946bf40198032002a00fc01b017e44247e2400988be1c4a000c01f000200240118025006e0e2c8758df91b72345c0978d9e804b00dc011801f004a2dc466780bf02fa033c1ec83b907661ed2012c02300123bbc0128039007e029401b905d199e05d4704403f8012008c77780250072016c09c8037199e367c1388229041602a201cc12b006e345a012c0010716008c00f83cf00f2010c01b8db88047007c0c98025004600041c584571acd008e01180090002004482e803907b20ee400f817d019e324c58e80bf063a1ed201cc0230012000400883d9077241742ae81f9004a3b6c267802d007226dc584403980020024008801f007202fc1c58457195900e600f8001001200440fc817d20ba033c3d8402da18609d4154825c8047009400f817d001200041ec802d007235f40088edb199a008c2678271007e15cc06787ad0f66024c087403f89f2007c0be800900020e2c01390488073002401c803f099e021c020403f807200fc004404186022cfa01fd0eb02ea328201cc0091db6133c2fc9102805b0094004800119d23454008831d01120f341c68d108057072c028402589f21344107805b046208a4000800907b2009487583b90716203c1d9802c804b0004305838b19ed008e089810d194d007e00f800100460e346a74023803e00dc3258d54803f008c004801f004a00ac68a81db0c9637f2015c01f004600940048e8507b215ec66683b909f2016c1e7810100de08647ff8d9d01de0352012c00900023a141c589b1071a009401582190b4e36346538d99020244f2015c64b1a21009600489b109f2016c08f8fb304520024742821909a200940158ca1005b182c656402b82321f02012c4cf0c163632011c03700120004742801f1c12333c1c589b11b72367c011821f1a2e1d5c08f8b711f660ed46bf401f803e00dc012802b1c0a00247428079006e00b46bf80ef02ea367a016c037005a06e45b8402d801200047428079006e1d5c8aa8d171c1a0e342018dfe8057469c01284c500123a1401584cf0bf205d40f080d7079a0f3c18e81db199100ae0048e8507b203bc7e78074804b002400083d900fe00940158d25193605240ba80891a560f3c0a8402580fe00241ec8ffd01960f3c0a490eb19c1007e1bb801f006e00240168e85004a36e465684c50a2611747a2402d80720002012c38b0001007e1bb801f000200dc04d401f86ee007c0008025005a00e61c58d34805b002400089b1062200240008e8508ea0e2c656402580120004012802b9d0a00446924025891a000400480251a4a417402e4025891a002400083d9136200e4024401f80020e2c6db4009803e0084004803717f62fe4262821901763c2a00fc021001200dc5fd807517f1005e30b80d8801300dc010801700122fd200bc01f002e00841e692111791007e0108bfa802f005c010801d806e2fea00bc021002e03940004017804200245fa83cd13c613e400083d90116005c0208bbf02aa019200bc02100021efc0454009871a00060008021003d000605c801d000200244d88fb3020e047c2d38102801303dc004801d002e041c3b680b9004a0f3406683b300e9009605c80d10dd638c2004c001003a005c08390c9000e1db405c83d90cca00240258102802f17e488180b88003009401580170002018c016803f079e01bc0a680e10d861a9c3ca8080807f005c081402d802e00ac00e80b920ba03dc2628153020500ae00080c4802f005c08380250226000400e80b907b20864268802b0102417401f80f6802f005c012402b8036396c0304017800204ac00e85fb07b203140678121077204341d9888480030074000876d020d000600081130049000601280170bf20b3c30680b90002040a00bc0f7002e00748a081f920ba0d0c083805901e60204012801b0172086403086a30d7e4934081401d803a43ac051401d814602e4015801d01ee040c012914109a2038a00ec02d014602e400e80f7020602048a08f3b013e041a015c0b9005600b2000c3cf098a027406880010d8e471205dc3df1e79028e01680b9041e02ec0518107006e016c0128339018a09c4114880d0c36202205dc01d0176006c04040bb805a02e40598e568147028c012802d003a0314040801b0769028e05c802d041e00dc02d80c5021a028c081806f029a471471a8fee814704ac7a140759fea1b8c718406d8416008c19c8fa5095641da010c2e3004201b41c680b880430b8c05c803700420e2c6dc8d55071a08b46ff402180ea0b8c01b8021199e0d9c51f8a9080eb00dc051807480cb086403280de814700dc05182e31afd028e17180ba81370e2c6dc4095802a031c7a980050136) (ReplayFast.packedGroup 6 0xc402840058036006400480050066134472986eb1e660152021c03d05b6010a002c033000a43ac00d801900120e3402785b90105013e00d80190a9a0022002c033071a013c0fd82b30032051400d80091dde001402e808f0b06366202ec339104609c40334005850a2ecc7138f53000a03c412682c7026d016602e82db00bd00960128da100e23662012c271013a01c404d40198066013c02280190aaa0fac21e802480330f640228018809f006c01d8e531cd21bbc10681cb047601bc0fd833900c1009e23181d30036004402c808d004e118c039804102ea013c03a8edb010d01ce02c808d00e63b6c03e810d076605d48af87271cc60e347b38d9880fb00441bc838b00f901ce231801100b20234039804f00cd01ce0088059011a0264086801100b2023404c83b300e60e3404140739ece47bc3a2405980de01cc04681db00b203bc044817522be16ec6cc408980e6016407781db1d0a023404d81fd011d016603981db1d0a023402c80910136118c1e6916280b3076c04683b301d6032c02c407380e63a14033808d234e01cc0ba80a480e702348d38089098a01cc008809322be1c847eb8055871a0152052c4cf01de006a044c08919c202940778175011502966708e850131023605280270076023400d40a580060114005801102520292013c03309f2131405380090156118c05780671d463d1439485190a263ae427285f91aca01740698026815f0c3403384c51e8a146400d40ab814e00240198eef027a04940088061013e480400d40a780663bbc02283d9027e04b400580a5871a028e2628067003e468c04f40018002196a050c0010915027e0008c2c813b0004611409b8002307a04cc0011821024e0008c128123000460a408f8002305a045c001184d02260008c24810f00045744085800230a2041c001185d01fe0008c5280fb000460c407b8002315a03cc00118b101de0008af480eb00045764073800230d2037c001187901b60008b9680cf000460e4065800231ea031c001190501860008c5080bf0004627405d8002315202dc001186d01660008c4a80ab000461f40518002321a025c00115ed01260008c3880870004631404180022b9a01fc00118ed00f60008c8e8077000457940398002281a01bc001140500d600080728067000401e402b8002017c039402587b20074012807700d60e348688eef218e050487881730c460244465402587b2002a00fc00118e90076004801d0a22007c1d24023800231e2010c00118f9007e0008523087a31f200ec39100370004623400f841a1fea004c0030722000427c8072800731cc000c0090002000c028803280070004010805b000600dc06180e70013008c004800f0036007c00e8e85004a04fc04287950d461a9436987230d26072c02a8034804b003c00f8023006e000417b8df6803f0024000802100b602bc02e801d0012008400080af006e00440128d7e801f00240008021001e02bc00e813f007200447778b3e801f0004010805b001e02e40018032801f002400e8023006e0004742800f1dde0e2c09f813d1b6237dc6a6803b1b2d003e00e800907fa008c01b800100b62da45b8800f015601f41514009803a002401f801f087a00ac03d80b080570024000802100b6000c01f80371a2e026c1ea8009003a010401b804300fe3c9c1bc8b70803f007401f8009005604a400f90590082008c01b80010042016c05280030216345c7068271213e3c4c0d9401f8046132c00f84b1003a0024015905900820164695402b809200dc6bf806102aa007c004801d00820ff4011805b00c60d8c311804b0056020c2968eef02622d1a031c0610012007402081411dde00dc706808316e1018600f8023006e34a46b1852d060d012e0aa801f0012007402083fd006e016c6d0810b0056018c7778b8a80930094004401f8092007c025803e80af118c21f83f5016a1aea025c0370716465a024c17d0091007e004801d1e4e05f4007c0370002008402d800b16e10026025801d007e00040be80610012007c007838b1395007e01b8001004e2da2007c0011be50026030803f0012159400e8041001e007a004c03f003a018402080010012006c05f91450d4a1a4c01a800f003e3f142b18425039e385a007c23101e6042c02b81f5099d002601f801d00c205540be8041004600dc0008009001e158c0138b7d0c2e145420a80a6801f010400e803f00c20024118800e801305f40118037000238645bd830d004e369470a85270011003e032830d0716008c00080671c2e003c6e040678046109430b851503aa133a032c01d00c20104011800116fa2ddc014851508be2c7c389813480c7055405f8f192289018601b80011bee00fc1c580b302aa00040ab849b1ad1017600180b880b333840508f6a808300046638037004a333a015c12d02e61f5a011c05902fa00ac020801d007e0004010805b048a39ec01b8023083210f421880031b3e333c6ff8e0d021605541a88b7120ba431c04c813880470074015805d025a00dc020824500b200fc000802100b6000c6cf802320ba0e2c1f581391b7201b47024023806e010400e802b048a000402d80210006367c73d8ccf04e201640be803f019e2dc4011806703f2157401687b280bb00dc00e802b1cf60104122805902fa0004010805b1dde3ecc0ce80030045)) (q (ReplayFast.packedGroup 5 0x44fc0ef803101920f341a48e2d04b5005601f8005006600842f8837900320d9c89f806f083204440124013802a092a003c0070046003c002806f0036118c009809f020a011c7b2869d075a1b5c04a4013800a03d4240400780360444026869d23ba008a002c00700760014033801f079a02b40098022800b0014001801f0082019c01980650046009c03681170051010600f8067000201b408b83bd00c900ee0018005807601140258023008201bc032803300d6144426280050bd60d640798056800b00cc21f800522d61aec079804d0d2a41c400f83d5013d012e022804980da008c0198027071e0192022c03b0066010c2aa806b00dd010e01f800d80660e2c006403b80ce00ec007c01900660de4007403b807601061c7803280770f64019802f008200040368065003600ec00e80ed00410106002804100da431c03280a300450106017801b0212011c34e8eb900ca3f64011403d806610f42af83a4805f00cc07c802f071601ec1bb8231014100ee21e85590641002600480628063007c21b802080230044016c379003100a62628f631e650096265804d0d3a1a6c75c8e630275006604083910075004601a800f871601ea006c37700f5002e00f8007873600161c68032800300040098064800300cc0028fb30aba417400881f90462001c016800121320e3408f83b90716019c267800b15a6463a005c27121f6249a000c007006600142ae801103f213e40068133071a3e640b982510002024c04c809b013a053c1a04001800a00cc0fc800d1f320e3400381330002016c6d08d990052022a000c007000a00340998033071a41740078271000e001400680330aba0f6400881f9005a417402280cf00160004444400f810e01d4569804a801b0014019855d002207e4003802d20ba0034007807700ea0ecc13883b9124d003e037800d000a00cc2ae801103f2001c016905d017e003c03f8271019e2222007c00d0066001482e801103f20ecc05f83b9019e222a006c033000a00440334007806600140088067000a417401d8033000a3b6c82c87b90aba0de41d2838b083201e402480b701090016002801b09f208a40074005803600140be8045001600cc1c68033000a025c012800503f600cc72986e71c56001c2aa800d003200f2003ce530dce1c9471580331d0a0e9420c804300a6001c018822308b206bc75181cb008100c62688e531cd21bac79980310136020c07f8d988087106407984d11ca639a4375803182b23ccc04d40258066001474284f9045207ec018855522aa0fdc1068025015100c60fd8033071601640028757071a025c0218019041a0b6c1e180848033) (ReplayFast.packedGroup 3 0x80030055000600180011dfa000c01a8001000601a48a1400387220006019838f00ca002c1fe8003000201b40218033001e00142aa8007001200341d2836703be11240748f3500c1003600380090016000c000806d0066010c0069155095a01ba006c01b000e002400580710041001e00583fd008600cc00780030aaa0f6407c801d007a005c010400380660e3c0118065000e00340368003001e00bc0f4801a801b000c73d8004800f01240068023000e00fc008801500f5004600283950026004200ac03f002a00b431584cb0066158c01c8037000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25834 : (runProg 6 (evenMask 217) (s25834,get4 s25834 0) p25834).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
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
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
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
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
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
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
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
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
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
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5926 := (m.poolC false [43] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 43] [24] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 43] [58] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 43] [24] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [58] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6265 := (m.poolC false [12, 43] [24] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [24] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6465 := (m.poolC false [23, 43] [24] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [58] 0 0 (by decide))
  have Z6505 := (m.poolC false [29, 43] [24] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6573 := (m.poolC false [34, 43] [24] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [58] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6597 := (m.poolC false [34, 63] [24] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6601 := (m.poolC false [39, 43] [24] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [58] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6629 := (m.poolC false [43, 45] [24] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6633 := (m.poolC false [43, 46] [24] 0 0 (by decide))
  have Z6635 := (m.poolC false [43, 46] [58] 0 0 (by decide))
  have Z6637 := (m.poolC false [43, 51] [24] 0 0 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6641 := (m.poolC false [43, 53] [24] 0 0 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6643 := (m.poolC false [43, 53] [58] 0 0 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6647 := (m.poolC false [43, 54] [58] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [58] 0 0 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6671 := (m.poolC false [45, 63] [58] 0 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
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
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h18 h21 h22 h34 h36 h38 h44 h72 h82 h85 h98 h103 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u34 (R u18 (R u1 Z45 1) 18) 34)
  have u17 := (R u21 (R u18 (R u1 Z836 1) 18) 21)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u103 (R u101 Z1889 101) 103)
  have u97 := (R u103 (R u101 Z1894 101) 103)
  have u109 := (R u103 (R u101 Z1895 101) 103)
  have u117 := (R u103 (R u101 Z1896 101) 103)
  have u69 := (R u103 (R u101 Z1897 101) 103)
  have u39 := (R u103 Z1958 103)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s25834 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z4804 u8 8) u22 22) u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z1144 u82 82) u85 85),(R (R Z6141 u44 44) u108 108),(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨Z2386,Z7023,Z2386,Z2386⟩,⟨Z3198,(R (R Z7826 u44 44) u108 108),Z3198,Z3198⟩⟩,⟨⟨Z462,(R (R Z4903 u8 8) u72 72),Z462,Z462⟩,⟨(R u91 Z1379 91),Z6586,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2627,Z7159,Z2627,Z2627⟩,Z3321⟩,⟨⟨Z678,Z5370,Z678,Z678⟩,⟨Z1548,Z6749,Z1548,Z1548⟩,⟨Z2813,(R (R Z7370 u44 44) u108 108),Z2813,Z2813⟩,Z3577⟩,⟨⟨Z784,Z5748,Z784,Z784⟩,⟨(R u36 (R u34 Z1830 34) 36),Z6875,(R u36 (R u34 Z1830 34) 36),(R u36 (R u34 Z1830 34) 36)⟩,⟨(R u121 Z2935 121),(R (R Z7672 u44 44) u108 108),(R u121 Z2935 121),(R u121 Z2935 121)⟩,Z3837⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4826 u8 8) u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1182,(R (R Z6207 u44 44) u108 108),Z1182,Z1182⟩,⟨Z2443,Z7049,Z2443,Z2443⟩,⟨Z3258,Z7849,Z3258,Z3258⟩⟩,⟨⟨Z512,Z5102,Z512,Z512⟩,⟨(R u27 Z1401 27),Z6622,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u36 Z2659 36),(R (R Z7231 u44 44) u108 108),(R u36 Z2659 36),(R u36 Z2659 36)⟩,Z3382⟩,⟨⟨Z700,(R Z5426 u22 22),Z700,Z700⟩,⟨(R u91 Z1585 91),Z6774,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2867,Z7395,Z2867,Z2867⟩,Z3632⟩,⟨⟨(R Z824 u72 72),Z5863,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u36 Z2028 36),Z6899,(R u36 Z2028 36),(R u36 Z2028 36)⟩,⟨(R u121 Z2973 121),(R (R Z7717 u44 44) u108 108),(R u121 Z2973 121),(R u121 Z2973 121)⟩,Z3879⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u100 100),(R (R Z4848 u8 8) u72 72),(R (R Z192 u72 72) u100 100),(R (R Z192 u72 72) u100 100)⟩,⟨(R (R Z1225 u8 8) u22 22),(R (R Z6322 u44 44) u108 108),(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,⟨Z2477,Z7078,Z2477,Z2477⟩,Z3275⟩,⟨⟨Z577,Z5191,Z577,Z577⟩,⟨Z1470,(R (R Z6651 u44 44) u108 108),Z1470,Z1470⟩,⟨(R Z2698 u100 100),Z7269,(R Z2698 u100 100),(R Z2698 u100 100)⟩,Z3445⟩,⟨⟨Z717,Z5538,Z717,Z717⟩,⟨Z1628,Z6824,Z1628,Z1628⟩,⟨Z2887,(R (R Z7461 u44 44) u108 108),Z2887,Z2887⟩,Z3696⟩,⟨⟨(R u91 Z980 91),Z5998,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z2194 u44 44),Z6940,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7786,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩,(R (R Z4754 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),(R (R Z4885 u8 8) u72 72),(R (R (R Z323 u5 5) u8 8) u39 39),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z6506 u44 44) u108 108),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u34 (R u18 Z2557 18) 34),Z7143,(R u34 (R u18 Z2557 18) 34),(R u34 (R u18 Z2557 18) 34)⟩,Z3299⟩,⟨⟨(R Z640 u5 5),Z5327,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1519,Z6725,Z1519,Z1519⟩,⟨(R (R Z2776 u22 22) u38 38),(R (R Z7300 u44 44) u108 108),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3515⟩,⟨⟨Z751,Z5623,Z751,Z751⟩,⟨Z1655,Z6858,Z1655,Z1655⟩,⟨Z2903,Z7482,Z2903,Z2903⟩,Z3810⟩,⟨⟨Z1035,(R (R Z6073 u44 44) u108 108),Z1035,Z1035⟩,⟨Z2339,Z7007,Z2339,Z2339⟩,⟨(R u57 Z3123 57),Z7806,(R u57 Z3123 57),(R u57 Z3123 57)⟩,(R (R Z4782 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4813 u8 8) u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1148,Z6146,Z1148,Z1148⟩,⟨Z2394,Z7030,Z2394,Z2394⟩,⟨Z3204,(R (R Z7830 u44 44) u108 108),Z3204,Z3204⟩⟩,⟨⟨(R Z481 u2 2),(R Z4953 u22 22),(R Z481 u2 2),(R Z481 u2 2)⟩,⟨(R u91 Z1384 91),Z6598,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2645,Z7164,Z2645,Z2645⟩,Z3331⟩,⟨⟨Z682,Z5401,Z682,Z682⟩,⟨Z1552,(R (R Z6757 u44 44) u108 108),Z1552,Z1552⟩,⟨(R Z2827 u39 39),Z7374,(R Z2827 u39 39),(R Z2827 u39 39)⟩,Z3593⟩,⟨⟨(R Z798 u8 8),Z5805,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u39 39),Z6881,(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u39 39),(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u39 39)⟩,⟨(R u121 Z2939 121),Z7680,(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4832 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1197 u85 85),Z6246,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2450,Z7059,Z2450,Z2450⟩,Z3263⟩,⟨⟨(R u91 Z541 91),Z5126,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1421 91),(R (R Z6630 u44 44) u108 108),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2665,Z7244,Z2665,Z2665⟩,Z3388⟩,⟨⟨Z704,(R Z5437 u22 22),Z704,Z704⟩,⟨(R u91 Z1592 91),Z6778,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2871,Z7432,Z2871,Z2871⟩,Z3639⟩,⟨⟨(R (R Z878 u82 82) u85 85),(R (R Z5926 u44 44) u108 108),(R (R Z878 u82 82) u85 85),(R (R Z878 u82 82) u85 85)⟩,⟨(R u121 Z2106 121),Z6912,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2977 121),Z7770,(R u121 Z2977 121),(R u121 Z2977 121)⟩,Z3884⟩⟩,⟨⟨⟨(R (R (R (R (R Z270 u2 2) u5 5) u8 8) u22 22) u38 38),(R (R Z4853 u8 8) u72 72),(R (R (R (R (R Z270 u2 2) u5 5) u8 8) u22 22) u38 38),(R (R (R (R (R Z270 u2 2) u5 5) u8 8) u22 22) u38 38)⟩,⟨Z1231,(R (R Z6465 u44 44) u108 108),Z1231,Z1231⟩,⟨(R Z2484 u108 108),Z7112,(R Z2484 u108 108),(R Z2484 u108 108)⟩,Z3279⟩,⟨⟨Z605,Z5261,Z605,Z605⟩,⟨(R Z1494 u85 85),Z6682,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u37 Z2708 37),(R (R Z7273 u44 44) u108 108),(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3469⟩,⟨⟨Z723,Z5572,Z723,Z723⟩,⟨Z1641,Z6833,Z1641,Z1641⟩,⟨Z2891,Z7466,Z2891,Z2891⟩,Z3745⟩,⟨⟨(R u18 Z1000 18),Z6014,(R u18 Z1000 18),(R u18 Z1000 18)⟩,⟨(R Z2221 u108 108),(R (R Z6975 u44 44) u108 108),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R Z3077 u44 44),Z7792,(R Z3077 u44 44),(R Z3077 u44 44)⟩,(R (R Z4762 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u103 Z346 103),(R (R Z4889 u8 8) u72 72),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6526,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2578,Z7147,Z2578,Z2578⟩,Z3305⟩,⟨⟨(R Z665 u69 69),Z5339,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R Z1526 u22 22),Z6732,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨Z2792,(R (R Z7336 u44 44) u108 108),Z2792,Z2792⟩,Z3524⟩,⟨⟨Z758,Z5656,Z758,Z758⟩,⟨(R u36 (R u34 Z1726 34) 36),(R (R Z6863 u44 44) u108 108),(R u36 (R u34 Z1726 34) 36),(R u36 (R u34 Z1726 34) 36)⟩,⟨Z2908,Z7654,Z2908,Z2908⟩,Z3816⟩,⟨⟨Z1040,Z6081,Z1040,Z1040⟩,⟨(R Z2351 u38 38),Z7011,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R (R Z3155 u109 109) u117 117),Z7811,(R (R Z3155 u109 109) u117 117),(R (R Z3155 u109 109) u117 117)⟩,(R (R Z4786 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R (R Z4818 u8 8) u72 72),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R u21 Z1160 21),Z6162,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R Z2404 u39 39),Z7037,(R Z2404 u39 39),(R Z2404 u39 39)⟩,⟨Z3208,Z7834,Z3208,Z3208⟩⟩,⟨⟨Z498,Z5072,Z498,Z498⟩,⟨(R u91 Z1390 91),(R (R Z6604 u44 44) u108 108),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u36 Z2650 36),Z7180,(R u36 Z2650 36),(R u36 Z2650 36)⟩,Z3351⟩,⟨⟨Z686,Z5409,Z686,Z686⟩,⟨(R u27 Z1560 27),Z6761,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2859,(R (R Z7378 u44 44) u108 108),Z2859,Z2859⟩,Z3603⟩,⟨⟨(R Z803 u8 8),Z5849,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u103 (R u101 Z1988 101) 103),Z6890,(R u103 (R u101 Z1988 101) 103),(R u103 (R u101 Z1988 101) 103)⟩,⟨(R u121 Z2944 121),Z7701,(R u121 Z2944 121),(R u121 Z2944 121)⟩,Z3862⟩⟩,⟨⟨⟨Z149,(R (R Z4836 u8 8) u72 72),Z149,Z149⟩,⟨Z1201,Z6261,Z1201,Z1201⟩,⟨Z2463,Z7065,Z2463,Z2463⟩,Z3267⟩,⟨⟨(R u91 Z550 91),Z5161,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1425 91),(R (R Z6638 u44 44) u108 108),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2675,Z7261,Z2675,Z2675⟩,Z3415⟩,⟨⟨Z708,(R Z5475 u22 22),Z708,Z708⟩,⟨Z1606,Z6787,Z1606,Z1606⟩,⟨Z2876,Z7442,Z2876,Z2876⟩,Z3665⟩,⟨⟨(R (R u18 (R (R Z908 u2 2) u17 17) 18) u22 22),Z5966,(R (R u18 (R (R Z908 u2 2) u17 17) 18) u22 22),(R (R u18 (R (R Z908 u2 2) u17 17) 18) u22 22)⟩,⟨(R u34 Z2126 34),(R (R Z6925 u44 44) u108 108),(R u34 Z2126 34),(R u34 Z2126 34)⟩,⟨(R u121 Z2982 121),(R (R Z7776 u44 44) u108 108),(R u121 Z2982 121),(R u121 Z2982 121)⟩,(R (R (R Z4736 u8 8) u22 22) u72 72)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z4857 u8 8) u72 72),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1242,Z6477,Z1242,Z1242⟩,⟨(R u57 Z2490 57),(R (R Z7121 u44 44) u108 108),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3283⟩,⟨⟨(R Z614 u108 108),Z5309,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1501,Z6702,Z1501,Z1501⟩,⟨(R u37 (R u21 Z2716 21) 37),Z7279,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3488⟩,⟨⟨Z729,Z5580,Z729,Z729⟩,⟨Z1647,Z6848,Z1647,Z1647⟩,⟨Z2895,(R (R Z7470 u44 44) u108 108),Z2895,Z2895⟩,Z3752⟩,⟨⟨Z1008,Z6022,Z1008,Z1008⟩,⟨(R u37 Z2287 37),Z6988,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R Z3101 u108 108),(R (R Z7797 u44 44) u108 108),(R Z3101 u108 108),(R Z3101 u108 108)⟩,(R (R Z4770 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z415 1),(R (R Z4893 u8 8) u72 72),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u18 Z1324 18),(R (R Z6574 u44 44) u108 108),(R u18 Z1324 18),(R u18 Z1324 18)⟩,⟨(R (R Z2591 u82 82) u98 98),Z7151,(R (R Z2591 u82 82) u98 98),(R (R Z2591 u82 82) u98 98)⟩,Z3309⟩,⟨⟨(R (R Z670 u69 69) u109 109),Z5349,(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨Z1534,Z6740,Z1534,Z1534⟩,⟨(R Z2801 u117 117),Z7347,(R Z2801 u117 117),(R Z2801 u117 117)⟩,Z3546⟩,⟨⟨Z771,Z5719,Z771,Z771⟩,⟨Z1811,(R (R Z6867 u44 44) u108 108),Z1811,Z1811⟩,⟨(R u57 Z2915 57),Z7661,(R u57 Z2915 57),(R u57 Z2915 57)⟩,Z3823⟩,⟨⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u22 22),Z6094,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u22 22),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u22 22)⟩,⟨Z2371,Z7015,Z2371,Z2371⟩,⟨Z3172,(R (R Z7818 u44 44) u108 108),Z3172,Z3172⟩,(R (R Z4793 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨Z88,(R (R Z4822 u8 8) u72 72),Z88,Z88⟩,⟨(R u21 Z1164 21),Z6198,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2435,Z7044,Z2435,Z2435⟩,⟨Z3233,Z7842,Z3233,Z3233⟩⟩,⟨⟨Z508,Z5077,Z508,Z508⟩,⟨(R u27 Z1396 27),Z6609,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u36 Z2655 36),Z7194,(R u36 Z2655 36),(R u36 Z2655 36)⟩,Z3375⟩,⟨⟨Z690,Z5416,Z690,Z690⟩,⟨(R u27 Z1571 27),Z6770,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2863,(R (R Z7382 u44 44) u108 108),Z2863,Z2863⟩,Z3615⟩,⟨⟨Z813,Z5853,Z813,Z813⟩,⟨(R u103 (R u101 Z1998 101) 103),Z6895,(R u103 (R u101 Z1998 101) 103),(R u103 (R u101 Z1998 101) 103)⟩,⟨(R u57 Z2950 57),(R (R Z7713 u44 44) u108 108),(R u57 Z2950 57),(R u57 Z2950 57)⟩,Z3873⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z4844 u8 8) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1219,Z6270,Z1219,Z1219⟩,⟨Z2470,Z7073,Z2470,Z2470⟩,Z3271⟩,⟨⟨Z565,Z5174,Z565,Z565⟩,⟨(R u91 Z1430 91),(R (R Z6645 u44 44) u108 108),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2688,(R (R Z7265 u44 44) u108 108),Z2688,Z2688⟩,Z3436⟩,⟨⟨Z712,(R Z5496 u22 22),Z712,Z712⟩,⟨Z1620,Z6791,Z1620,Z1620⟩,⟨Z2880,Z7456,Z2880,Z2880⟩,Z3689⟩,⟨⟨(R u27 Z945 27),Z5986,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R Z2165 u98 98) u108 108),Z6930,(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7780 u44 44) u108 108),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩,(R (R Z4747 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),(R (R Z4872 u8 8) u72 72),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R Z1251 u72 72),Z6497,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2541,Z7139,Z2541,Z2541⟩,Z3292⟩,⟨⟨Z618,(R Z5316 u22 22),Z618,Z618⟩,⟨Z1507,Z6720,Z1507,Z1507⟩,⟨Z2755,Z7290,Z2755,Z2755⟩,Z3496⟩,⟨⟨Z738,Z5601,Z738,Z738⟩,⟨Z1651,Z6853,Z1651,Z1651⟩,⟨Z2899,Z7475,Z2899,Z2899⟩,Z3759⟩,⟨⟨Z1025,Z6041,Z1025,Z1025⟩,⟨Z2329,Z7003,Z2329,Z2329⟩,⟨(R u57 Z3106 57),(R (R Z7801 u44 44) u108 108),(R u57 Z3106 57),(R u57 Z3106 57)⟩,(R (R Z4777 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z437 65),(R (R Z4899 u8 8) u72 72),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1357 u82 82),Z6578,(R Z1357 u82 82),(R Z1357 u82 82)⟩,⟨Z2600,(R (R Z7155 u44 44) u108 108),Z2600,Z2600⟩,Z3315⟩,⟨⟨Z674,Z5356,Z674,Z674⟩,⟨Z1541,Z6744,Z1541,Z1541⟩,⟨Z2806,Z7364,Z2806,Z2806⟩,Z3566⟩,⟨⟨Z775,Z5736,Z775,Z775⟩,⟨(R u36 (R u34 Z1822 34) 36),Z6871,(R u36 (R u34 Z1822 34) 36),(R u36 (R u34 Z1822 34) 36)⟩,⟨(R u121 Z2931 121),(R (R Z7668 u44 44) u108 108),(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z3828⟩,⟨⟨Z1137,Z6134,Z1137,Z1137⟩,⟨(R (R Z2379 u102 102) u109 109),(R (R Z7019 u44 44) u108 108),(R (R Z2379 u102 102) u109 109),(R (R Z2379 u102 102) u109 109)⟩,⟨Z3178,(R (R Z7822 u44 44) u108 108),Z3178,Z3178⟩,(R (R Z4798 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33),(R (R (R Z4806 u8 8) u22 22) u72 72),(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33)⟩,⟨(R Z1145 u85 85),(R (R Z6142 u44 44) u108 108),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z2388,Z7025,Z2388,Z2388⟩,⟨Z3199,(R (R Z7827 u44 44) u108 108),Z3199,Z3199⟩⟩,⟨⟨Z475,Z4908,Z475,Z475⟩,⟨(R u91 Z1380 91),Z6590,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2630,Z7161,Z2630,Z2630⟩,Z3322⟩,⟨⟨Z679,Z5371,Z679,Z679⟩,⟨Z1549,Z6753,Z1549,Z1549⟩,⟨Z2815,Z7371,Z2815,Z2815⟩,Z3578⟩,⟨⟨Z787,Z5749,Z787,Z787⟩,⟨(R u36 (R u34 Z1831 34) 36),Z6876,(R u36 (R u34 Z1831 34) 36),(R u36 (R u34 Z1831 34) 36)⟩,⟨(R u121 Z2936 121),Z7673,(R u121 Z2936 121),(R u121 Z2936 121)⟩,Z3839⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4827 u8 8) u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1183,Z6210,Z1183,Z1183⟩,⟨Z2444,Z7052,Z2444,Z2444⟩,Z3259⟩,⟨⟨(R u27 Z515 27),Z5106,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u27 Z1402 27),Z6623,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u36 Z2661 36),Z7232,(R u36 Z2661 36),(R u36 Z2661 36)⟩,Z3384⟩,⟨⟨Z701,(R Z5427 u22 22),Z701,Z701⟩,⟨(R u91 Z1586 91),Z6775,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2868,Z7426,Z2868,Z2868⟩,Z3633⟩,⟨⟨Z826,Z5869,Z826,Z826⟩,⟨(R (R (R Z2035 u8 8) u38 38) u39 39),Z6900,(R (R (R Z2035 u8 8) u38 38) u39 39),(R (R (R Z2035 u8 8) u38 38) u39 39)⟩,⟨(R u121 Z2974 121),Z7719,(R u121 Z2974 121),(R u121 Z2974 121)⟩,Z3880⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u100 100),(R (R Z4850 u8 8) u72 72),(R (R Z193 u72 72) u100 100),(R (R Z193 u72 72) u100 100)⟩,⟨(R (R Z1227 u8 8) u22 22),Z6457,(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨Z2481,Z7080,Z2481,Z2481⟩,Z3276⟩,⟨⟨(R Z590 u44 44),Z5195,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1476,Z6657,Z1476,Z1476⟩,⟨(R Z2699 u100 100),Z7270,(R Z2699 u100 100),(R Z2699 u100 100)⟩,Z3446⟩,⟨⟨Z718,Z5540,Z718,Z718⟩,⟨Z1629,Z6827,Z1629,Z1629⟩,⟨Z2888,Z7462,Z2888,Z2888⟩,Z3719⟩,⟨⟨Z985,(R (R Z6001 u44 44) u108 108),Z985,Z985⟩,⟨Z2211,Z6941,Z2211,Z2211⟩,⟨Z3074,Z7787,Z3074,Z3074⟩,(R (R Z4755 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),(R (R Z4886 u8 8) u72 72),(R (R (R Z324 u5 5) u8 8) u39 39),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6510,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u34 (R u18 Z2560 18) 34),Z7144,(R u34 (R u18 Z2560 18) 34),(R u34 (R u18 Z2560 18) 34)⟩,Z3301⟩,⟨⟨(R Z642 u5 5),Z5334,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R Z1522 u22 22),Z6726,(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R (R Z2777 u22 22) u38 38),Z7301,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3517⟩,⟨⟨Z752,Z5636,Z752,Z752⟩,⟨Z1656,Z6860,Z1656,Z1656⟩,⟨Z2904,Z7488,Z2904,Z2904⟩,Z3811⟩,⟨⟨(R Z1036 u82 82),(R (R Z6074 u44 44) u108 108),(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨Z2341,Z7008,Z2341,Z2341⟩,⟨(R u121 Z3132 121),Z7807,(R u121 Z3132 121),(R u121 Z3132 121)⟩,(R (R Z4783 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4814 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u21 Z1151 21),Z6150,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z2395,Z7032,Z2395,Z2395⟩,⟨Z3205,(R (R Z7831 u44 44) u108 108),Z3205,Z3205⟩⟩,⟨⟨(R Z484 u2 2),(R Z4957 u22 22),(R Z484 u2 2),(R Z484 u2 2)⟩,⟨(R u91 Z1385 91),(R (R Z6601 u44 44) u108 108),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2646,Z7165,Z2646,Z2646⟩,Z3337⟩,⟨⟨Z683,Z5403,Z683,Z683⟩,⟨(R u27 Z1554 27),Z6758,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2829 u39 39),Z7375,(R Z2829 u39 39),(R Z2829 u39 39)⟩,Z3596⟩,⟨⟨(R Z799 u8 8),Z5819,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u103 (R u101 Z1985 101) 103),Z6883,(R u103 (R u101 Z1985 101) 103),(R u103 (R u101 Z1985 101) 103)⟩,⟨(R u121 Z2940 121),Z7683,(R u121 Z2940 121),(R u121 Z2940 121)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4833 u8 8) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1198 u85 85),Z6250,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2451,Z7060,Z2451,Z2451⟩,Z3264⟩,⟨⟨(R u91 Z544 91),Z5141,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1422 91),(R (R Z6633 u44 44) u108 108),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u36 Z2666 36),Z7257,(R u36 Z2666 36),(R u36 Z2666 36)⟩,Z3390⟩,⟨⟨Z705,(R Z5457 u22 22),Z705,Z705⟩,⟨(R u91 Z1596 91),Z6782,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2873,(R (R Z7437 u44 44) u108 108),Z2873,Z2873⟩,Z3641⟩,⟨⟨(R u18 Z898 18),Z5954,(R u18 Z898 18),(R u18 Z898 18)⟩,⟨(R (R Z2112 u97 97) u109 109),Z6917,(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩,⟨(R u121 Z2978 121),Z7771,(R u121 Z2978 121),(R u121 Z2978 121)⟩,Z3890⟩⟩,⟨⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R Z4854 u8 8) u72 72),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨Z1236,(R (R Z6466 u44 44) u108 108),Z1236,Z1236⟩,⟨Z2485,Z7113,Z2485,Z2485⟩,Z3280⟩,⟨⟨Z608,Z5264,Z608,Z608⟩,⟨(R Z1495 u85 85),Z6690,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R Z7274 u44 44) u108 108),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3470⟩,⟨⟨Z724,Z5574,Z724,Z724⟩,⟨Z1642,Z6834,Z1642,Z1642⟩,⟨Z2892,Z7467,Z2892,Z2892⟩,Z3746⟩,⟨⟨(R u18 Z1001 18),Z6016,(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨Z2222,Z6977,Z2222,Z2222⟩,⟨Z3089,Z7794,Z3089,Z3089⟩,(R (R Z4764 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z347 u69 69) u72 72),(R (R Z4890 u8 8) u72 72),(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6569,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2588 u98 98),Z7148,(R Z2588 u98 98),(R Z2588 u98 98)⟩,Z3306⟩,⟨⟨(R (R Z666 u69 69) u109 109),Z5340,(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨Z1528,Z6736,Z1528,Z1528⟩,⟨Z2794,Z7337,Z2794,Z2794⟩,Z3525⟩,⟨⟨Z760,Z5659,Z760,Z760⟩,⟨(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38),(R (R Z6864 u44 44) u108 108),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38)⟩,⟨Z2909,Z7655,Z2909,Z2909⟩,Z3817⟩,⟨⟨(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u22 22),Z6085,(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u22 22),(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u22 22)⟩,⟨(R Z2353 u38 38),Z7012,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3158,Z7813,Z3158,Z3158⟩,(R (R Z4787 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R (R Z4819 u8 8) u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u21 Z1161 21),Z6166,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R Z2406 u39 39),Z7038,(R Z2406 u39 39),(R Z2406 u39 39)⟩,⟨Z3209,Z7836,Z3209,Z3209⟩⟩,⟨⟨Z504,(R Z5073 u22 22),Z504,Z504⟩,⟨(R u91 Z1393 91),Z6605,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2651,(R (R Z7181 u44 44) u108 108),Z2651,Z2651⟩,Z3353⟩,⟨⟨Z687,Z5410,Z687,Z687⟩,⟨(R u27 Z1564 27),Z6762,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2860,(R (R Z7379 u44 44) u108 108),Z2860,Z2860⟩,Z3604⟩,⟨⟨Z806,Z5850,Z806,Z806⟩,⟨(R u103 (R u101 Z1995 101) 103),Z6892,(R u103 (R u101 Z1995 101) 103),(R u103 (R u101 Z1995 101) 103)⟩,⟨(R u121 Z2945 121),Z7703,(R u121 Z2945 121),(R u121 Z2945 121)⟩,Z3864⟩⟩,⟨⟨⟨(R u36 Z161 36),(R (R Z4837 u8 8) u72 72),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z1206,Z6262,Z1206,Z1206⟩,⟨Z2464,Z7066,Z2464,Z2464⟩,Z3268⟩,⟨⟨(R u91 Z554 91),Z5163,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1426 91),(R (R Z6641 u44 44) u108 108),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2680,Z7262,Z2680,Z2680⟩,Z3417⟩,⟨⟨Z709,(R Z5490 u22 22),Z709,Z709⟩,⟨Z1608,Z6788,Z1608,Z1608⟩,⟨Z2877,Z7453,Z2877,Z2877⟩,Z3666⟩,⟨⟨(R (R u18 (R Z909 u2 2) 18) u22 22),Z5969,(R (R u18 (R Z909 u2 2) 18) u22 22),(R (R u18 (R Z909 u2 2) 18) u22 22)⟩,⟨(R u34 Z2135 34),Z6926,(R u34 Z2135 34),(R u34 Z2135 34)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7777 u44 44) u108 108),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩,(R (R Z4738 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R (R Z4858 u8 8) u72 72),(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R Z1248 u72 72),Z6478,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u57 Z2499 57),Z7122,(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3284⟩,⟨⟨(R Z615 u108 108),(R Z5313 u22 22),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1503,Z6704,Z1503,Z1503⟩,⟨(R u37 (R u21 Z2719 21) 37),Z7280,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,Z3489⟩,⟨⟨Z732,Z5582,Z732,Z732⟩,⟨Z1648,(R (R Z6849 u44 44) u108 108),Z1648,Z1648⟩,⟨Z2896,(R (R Z7471 u44 44) u108 108),Z2896,Z2896⟩,Z3756⟩,⟨⟨Z1014,Z6023,Z1014,Z1014⟩,⟨(R u37 Z2290 37),Z6990,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R Z3102 u108 108),(R (R Z7798 u44 44) u108 108),(R Z3102 u108 108),(R Z3102 u108 108)⟩,(R (R Z4771 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z417 1),(R (R Z4896 u8 8) u72 72),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1330,(R (R Z6575 u44 44) u108 108),Z1330,Z1330⟩,⟨(R (R Z2592 u82 82) u98 98),(R (R Z7152 u44 44) u108 108),(R (R Z2592 u82 82) u98 98),(R (R Z2592 u82 82) u98 98)⟩,Z3310⟩,⟨⟨Z671,Z5350,Z671,Z671⟩,⟨Z1535,(R (R Z6741 u44 44) u108 108),Z1535,Z1535⟩,⟨(R (R Z2802 u102 102) u117 117),Z7349,(R (R Z2802 u102 102) u117 117),(R (R Z2802 u102 102) u117 117)⟩,Z3550⟩,⟨⟨Z772,Z5723,Z772,Z772⟩,⟨(R (R Z1815 u97 97) u100 100),(R (R Z6868 u44 44) u108 108),(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨(R u57 Z2916 57),Z7662,(R u57 Z2916 57),(R u57 Z2916 57)⟩,Z3824⟩,⟨⟨(R u21 (R (R Z1068 u5 5) u17 17) 21),Z6110,(R u21 (R (R Z1068 u5 5) u17 17) 21),(R u21 (R (R Z1068 u5 5) u17 17) 21)⟩,⟨(R (R Z2376 u102 102) u109 109),(R (R Z7016 u44 44) u108 108),(R (R Z2376 u102 102) u109 109),(R (R Z2376 u102 102) u109 109)⟩,⟨Z3173,(R (R Z7819 u44 44) u108 108),Z3173,Z3173⟩,(R (R Z4795 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R (R Z4823 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1173,Z6202,Z1173,Z1173⟩,⟨Z2437,Z7045,Z2437,Z2437⟩,⟨Z3234,Z7844,Z3234,Z3234⟩⟩,⟨⟨Z509,Z5085,Z509,Z509⟩,⟨(R u27 Z1397 27),Z6611,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2656,(R (R Z7195 u44 44) u108 108),Z2656,Z2656⟩,Z3376⟩,⟨⟨Z691,Z5417,Z691,Z691⟩,⟨(R u27 Z1572 27),Z6771,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2864,Z7383,Z2864,Z2864⟩,Z3616⟩,⟨⟨Z815,Z5854,Z815,Z815⟩,⟨(R u103 (R u101 Z1999 101) 103),Z6896,(R u103 (R u101 Z1999 101) 103),(R u103 (R u101 Z1999 101) 103)⟩,⟨(R u57 Z2952 57),(R (R Z7714 u44 44) u108 108),(R u57 Z2952 57),(R u57 Z2952 57)⟩,Z3874⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),(R (R Z4845 u8 8) u72 72),(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,⟨(R (R Z1222 u8 8) u22 22),Z6277,(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨Z2471,Z7074,Z2471,Z2471⟩,Z3272⟩,⟨⟨Z566,Z5175,Z566,Z566⟩,⟨Z1447,(R (R Z6646 u44 44) u108 108),Z1447,Z1447⟩,⟨Z2691,Z7266,Z2691,Z2691⟩,Z3437⟩,⟨⟨Z713,(R Z5498 u22 22),Z713,Z713⟩,⟨Z1621,Z6792,Z1621,Z1621⟩,⟨Z2881,Z7458,Z2881,Z2881⟩,Z3690⟩,⟨⟨(R u27 Z954 27),Z5993,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R Z2167 u98 98) u108 108),Z6934,(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7781 u44 44) u108 108),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩,(R (R Z4749 u8 8) u72 72)⟩⟩,⟨⟨⟨Z300,(R (R Z4874 u8 8) u72 72),Z300,Z300⟩,⟨(R Z1252 u72 72),Z6498,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u34 (R u18 Z2551 18) 34),Z7140,(R u34 (R u18 Z2551 18) 34),(R u34 (R u18 Z2551 18) 34)⟩,Z3293⟩,⟨⟨Z622,(R Z5322 u22 22),Z622,Z622⟩,⟨Z1510,Z6722,Z1510,Z1510⟩,⟨Z2758,Z7292,Z2758,Z2758⟩,Z3508⟩,⟨⟨Z739,Z5604,Z739,Z739⟩,⟨Z1652,Z6854,Z1652,Z1652⟩,⟨Z2900,Z7477,Z2900,Z2900⟩,Z3787⟩,⟨⟨Z1032,Z6054,Z1032,Z1032⟩,⟨Z2332,Z7004,Z2332,Z2332⟩,⟨(R u57 Z3112 57),(R (R Z7802 u44 44) u108 108),(R u57 Z3112 57),(R u57 Z3112 57)⟩,(R (R Z4778 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z443 65),(R (R Z4900 u8 8) u72 72),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1358 u82 82),Z6579,(R Z1358 u82 82),(R Z1358 u82 82)⟩,⟨Z2616,(R (R Z7156 u44 44) u108 108),Z2616,Z2616⟩,Z3316⟩,⟨⟨Z675,Z5360,Z675,Z675⟩,⟨Z1542,Z6745,Z1542,Z1542⟩,⟨Z2808,Z7365,Z2808,Z2808⟩,Z3572⟩,⟨⟨Z776,Z5737,Z776,Z776⟩,⟨(R u36 Z1824 36),Z6872,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u121 Z2932 121),(R (R Z7669 u44 44) u108 108),(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z3829⟩,⟨⟨Z1141,Z6136,Z1141,Z1141⟩,⟨(R (R Z2380 u102 102) u109 109),(R (R Z7020 u44 44) u108 108),(R (R Z2380 u102 102) u109 109),(R (R Z2380 u102 102) u109 109)⟩,⟨Z3180,(R (R Z7823 u44 44) u108 108),Z3180,Z3180⟩,(R (R (R Z4799 u8 8) u22 22) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4807 u8 8) u22 22) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1146 u82 82) u85 85),(R (R Z6143 u44 44) u108 108),(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨Z2389,Z7027,Z2389,Z2389⟩,⟨Z3200,(R (R Z7828 u44 44) u108 108),Z3200,Z3200⟩⟩,⟨⟨Z478,Z4912,Z478,Z478⟩,⟨(R u91 Z1381 91),Z6594,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2642,Z7162,Z2642,Z2642⟩,Z3325⟩,⟨⟨Z680,Z5372,Z680,Z680⟩,⟨Z1550,Z6755,Z1550,Z1550⟩,⟨Z2821,Z7372,Z2821,Z2821⟩,Z3579⟩,⟨⟨Z789,Z5750,Z789,Z789⟩,⟨(R u36 (R u34 Z1834 34) 36),Z6877,(R u36 (R u34 Z1834 34) 36),(R u36 (R u34 Z1834 34) 36)⟩,⟨(R u121 Z2937 121),Z7676,(R u121 Z2937 121),(R u121 Z2937 121)⟩,Z3841⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4829 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1195 u85 85),Z6217,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2445,Z7056,Z2445,Z2445⟩,Z3260⟩,⟨⟨(R u27 Z518 27),Z5108,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1403 27),Z6626,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u36 Z2663 36),Z7236,(R u36 Z2663 36),(R u36 Z2663 36)⟩,Z3385⟩,⟨⟨Z702,(R Z5428 u22 22),Z702,Z702⟩,⟨(R u91 Z1590 91),Z6776,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2869,(R (R Z7427 u44 44) u108 108),Z2869,Z2869⟩,Z3635⟩,⟨⟨(R Z827 u72 72),Z5870,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R (R (R Z2063 u72 72) u100 100) u102 102),Z6908,(R (R (R Z2063 u72 72) u100 100) u102 102),(R (R (R Z2063 u72 72) u100 100) u102 102)⟩,⟨(R u121 Z2975 121),Z7721,(R u121 Z2975 121),(R u121 Z2975 121)⟩,Z3881⟩⟩,⟨⟨⟨Z247,(R (R Z4851 u8 8) u72 72),Z247,Z247⟩,⟨Z1228,Z6458,Z1228,Z1228⟩,⟨(R Z2482 u108 108),Z7110,(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3277⟩,⟨⟨Z596,Z5206,Z596,Z596⟩,⟨Z1483,Z6670,Z1483,Z1483⟩,⟨(R u37 Z2703 37),Z7271,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3447⟩,⟨⟨Z720,Z5541,Z720,Z720⟩,⟨Z1631,Z6830,Z1631,Z1631⟩,⟨Z2889,Z7463,Z2889,Z2889⟩,Z3742⟩,⟨⟨Z989,(R (R Z6002 u44 44) u108 108),Z989,Z989⟩,⟨(R Z2219 u108 108),Z6944,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R Z3075 u44 44),Z7789,(R Z3075 u44 44),(R Z3075 u44 44)⟩,(R (R Z4759 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z326 u5 5) u39 39),(R (R Z4887 u8 8) u72 72),(R (R Z326 u5 5) u39 39),(R (R Z326 u5 5) u39 39)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6512,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u34 (R u18 Z2561 18) 34),(R (R Z7145 u44 44) u108 108),(R u34 (R u18 Z2561 18) 34),(R u34 (R u18 Z2561 18) 34)⟩,Z3302⟩,⟨⟨(R Z643 u5 5),Z5335,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R Z1524 u22 22),Z6729,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R (R Z2778 u22 22) u38 38),Z7302,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3519⟩,⟨⟨Z753,Z5641,Z753,Z753⟩,⟨Z1657,Z6861,Z1657,Z1657⟩,⟨Z2905,(R (R Z7636 u44 44) u108 108),Z2905,Z2905⟩,Z3813⟩,⟨⟨(R Z1037 u82 82),(R (R Z6076 u44 44) u108 108),(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨Z2345,(R (R Z7009 u44 44) u108 108),Z2345,Z2345⟩,⟨(R u121 Z3138 121),Z7808,(R u121 Z3138 121),(R u121 Z3138 121)⟩,(R (R (R Z4784 u8 8) u22 22) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4815 u8 8) u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u21 Z1152 21),Z6154,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z2398,Z7033,Z2398,Z2398⟩,⟨Z3206,(R (R Z7832 u44 44) u108 108),Z3206,Z3206⟩⟩,⟨⟨(R Z485 u2 2),Z5065,(R Z485 u2 2),(R Z485 u2 2)⟩,⟨(R u91 Z1387 91),(R (R Z6602 u44 44) u108 108),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2647,Z7166,Z2647,Z2647⟩,Z3339⟩,⟨⟨Z684,Z5404,Z684,Z684⟩,⟨(R u27 Z1558 27),Z6759,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2830 u39 39),Z7376,(R Z2830 u39 39),(R Z2830 u39 39)⟩,Z3598⟩,⟨⟨(R Z801 u8 8),Z5847,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u103 (R u101 Z1986 101) 103),Z6886,(R u103 (R u101 Z1986 101) 103),(R u103 (R u101 Z1986 101) 103)⟩,⟨(R u121 Z2941 121),(R (R Z7698 u44 44) u108 108),(R u121 Z2941 121),(R u121 Z2941 121)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4834 u8 8) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1199,Z6257,Z1199,Z1199⟩,⟨Z2455,(R (R Z7061 u44 44) u108 108),Z2455,Z2455⟩,Z3265⟩,⟨⟨(R u91 Z546 91),Z5144,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1423 91),(R (R Z6635 u44 44) u108 108),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u36 Z2667 36),(R (R Z7258 u44 44) u108 108),(R u36 Z2667 36),(R u36 Z2667 36)⟩,Z3412⟩,⟨⟨Z706,(R Z5458 u22 22),Z706,Z706⟩,⟨(R u91 Z1597 91),Z6785,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2874,Z7438,Z2874,Z2874⟩,Z3661⟩,⟨⟨(R (R u18 (R (R Z904 u2 2) u17 17) 18) u22 22),Z5958,(R (R u18 (R (R Z904 u2 2) u17 17) 18) u22 22),(R (R u18 (R (R Z904 u2 2) u17 17) 18) u22 22)⟩,⟨Z2117,Z6923,Z2117,Z2117⟩,⟨(R u121 Z2979 121),Z7773,(R u121 Z2979 121),(R u121 Z2979 121)⟩,(R (R Z4733 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R (R Z272 u2 2) u5 5) u22 22) u38 38),(R (R Z4855 u8 8) u72 72),(R (R (R (R Z272 u2 2) u5 5) u22 22) u38 38),(R (R (R (R Z272 u2 2) u5 5) u22 22) u38 38)⟩,⟨Z1238,Z6470,Z1238,Z1238⟩,⟨(R Z2486 u108 108),Z7116,(R Z2486 u108 108),(R Z2486 u108 108)⟩,Z3281⟩,⟨⟨Z612,Z5294,Z612,Z612⟩,⟨(R Z1498 u85 85),Z6694,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u37 Z2712 37),(R (R Z7275 u44 44) u108 108),(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3472⟩,⟨⟨Z726,Z5576,Z726,Z726⟩,⟨Z1643,Z6835,Z1643,Z1643⟩,⟨Z2893,(R (R Z7468 u44 44) u108 108),Z2893,Z2893⟩,Z3749⟩,⟨⟨(R u18 Z1002 18),Z6018,(R u18 Z1002 18),(R u18 Z1002 18)⟩,⟨(R u37 Z2278 37),Z6980,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R Z3099 u108 108),Z7795,(R Z3099 u108 108),(R Z3099 u108 108)⟩,(R (R Z4766 u8 8) u72 72)⟩⟩,⟨⟨⟨Z406,(R (R Z4891 u8 8) u72 72),Z406,Z406⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6570,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2589 u82 82),Z7149,(R Z2589 u82 82),(R Z2589 u82 82)⟩,Z3307⟩,⟨⟨(R (R Z668 u69 69) u109 109),Z5341,(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨Z1529,Z6737,Z1529,Z1529⟩,⟨Z2797,Z7341,Z2797,Z2797⟩,Z3543⟩,⟨⟨Z764,Z5691,Z764,Z764⟩,⟨Z1765,(R (R Z6865 u44 44) u108 108),Z1765,Z1765⟩,⟨Z2910,Z7658,Z2910,Z2910⟩,Z3818⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u22 22),Z6086,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u22 22),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u22 22)⟩,⟨(R Z2354 u38 38),Z7013,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3166,Z7816,Z3166,Z3166⟩,(R (R Z4788 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R (R Z4820 u8 8) u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u21 Z1162 21),Z6170,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z2418,Z7041,Z2418,Z2418⟩,⟨Z3210,Z7838,Z3210,Z3210⟩⟩,⟨⟨Z506,Z5075,Z506,Z506⟩,⟨Z1394,Z6606,Z1394,Z1394⟩,⟨(R u36 Z2653 36),Z7183,(R u36 Z2653 36),(R u36 Z2653 36)⟩,Z3372⟩,⟨⟨Z688,Z5412,Z688,Z688⟩,⟨(R u27 Z1566 27),Z6767,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2861,(R (R Z7380 u44 44) u108 108),Z2861,Z2861⟩,Z3613⟩,⟨⟨Z809,Z5851,Z809,Z809⟩,⟨(R u103 (R u101 Z1996 101) 103),Z6893,(R u103 (R u101 Z1996 101) 103),(R u103 (R u101 Z1996 101) 103)⟩,⟨Z2946,(R (R Z7705 u44 44) u108 108),Z2946,Z2946⟩,Z3866⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u8 8),(R (R Z4838 u8 8) u72 72),(R (R Z162 u2 2) u8 8),(R (R Z162 u2 2) u8 8)⟩,⟨Z1208,(R (R Z6265 u44 44) u108 108),Z1208,Z1208⟩,⟨Z2465,Z7070,Z2465,Z2465⟩,Z3269⟩,⟨⟨(R u91 Z557 91),Z5165,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1427 91),(R (R Z6642 u44 44) u108 108),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2682,Z7263,Z2682,Z2682⟩,Z3418⟩,⟨⟨Z710,(R Z5493 u22 22),Z710,Z710⟩,⟨Z1615,Z6789,Z1615,Z1615⟩,⟨Z2878,(R (R Z7454 u44 44) u108 108),Z2878,Z2878⟩,Z3668⟩,⟨⟨Z936,Z5970,Z936,Z936⟩,⟨(R u34 Z2137 34),Z6927,(R u34 Z2137 34),(R u34 Z2137 34)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7778 u44 44) u108 108),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩,(R (R Z4742 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R (R Z4869 u8 8) u72 72),(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨Z1249,Z6482,Z1249,Z1249⟩,⟨(R u121 Z2516 121),Z7124,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3288⟩,⟨⟨(R Z616 u108 108),(R Z5314 u22 22),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1504,Z6706,Z1504,Z1504⟩,⟨(R u37 (R u21 Z2720 21) 37),Z7283,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,Z3491⟩,⟨⟨Z733,Z5583,Z733,Z733⟩,⟨Z1649,Z6850,Z1649,Z1649⟩,⟨Z2897,(R (R Z7472 u44 44) u108 108),Z2897,Z2897⟩,Z3757⟩,⟨⟨Z1021,Z6026,Z1021,Z1021⟩,⟨(R u37 Z2291 37),Z7001,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R Z3103 u108 108),(R (R Z7799 u44 44) u108 108),(R Z3103 u108 108),(R Z3103 u108 108)⟩,(R (R Z4772 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z424 1),(R (R Z4897 u8 8) u72 72),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1354 u82 82),(R (R Z6576 u44 44) u108 108),(R Z1354 u82 82),(R Z1354 u82 82)⟩,⟨(R (R Z2593 u82 82) u98 98),(R (R Z7153 u44 44) u108 108),(R (R Z2593 u82 82) u98 98),(R (R Z2593 u82 82) u98 98)⟩,Z3312⟩,⟨⟨Z672,Z5351,Z672,Z672⟩,⟨Z1539,Z6742,Z1539,Z1539⟩,⟨(R (R Z2803 u102 102) u117 117),Z7362,(R (R Z2803 u102 102) u117 117),(R (R Z2803 u102 102) u117 117)⟩,Z3551⟩,⟨⟨Z773,Z5734,Z773,Z773⟩,⟨(R u36 (R u34 Z1819 34) 36),Z6869,(R u36 (R u34 Z1819 34) 36),(R u36 (R u34 Z1819 34) 36)⟩,⟨(R u57 Z2929 57),Z7665,(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3825⟩,⟨⟨Z1135,Z6122,Z1135,Z1135⟩,⟨(R (R Z2377 u102 102) u109 109),(R (R Z7017 u44 44) u108 108),(R (R Z2377 u102 102) u109 109),(R (R Z2377 u102 102) u109 109)⟩,⟨Z3174,(R (R Z7820 u44 44) u108 108),Z3174,Z3174⟩,(R (R Z4796 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),(R (R Z4824 u8 8) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1180,(R (R Z6205 u44 44) u108 108),Z1180,Z1180⟩,⟨Z2438,(R (R Z7046 u44 44) u108 108),Z2438,Z2438⟩,⟨Z3245,Z7846,Z3245,Z3245⟩⟩,⟨⟨Z510,Z5086,Z510,Z510⟩,⟨(R u27 Z1398 27),Z6614,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u36 Z2657 36),Z7198,(R u36 Z2657 36),(R u36 Z2657 36)⟩,Z3378⟩,⟨⟨Z698,(R Z5418 u22 22),Z698,Z698⟩,⟨(R u91 Z1580 91),(R (R Z6772 u44 44) u108 108),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2865,Z7389,Z2865,Z2865⟩,Z3619⟩,⟨⟨Z816,Z5857,Z816,Z816⟩,⟨(R u103 (R u101 Z2000 101) 103),Z6897,(R u103 (R u101 Z2000 101) 103),(R u103 (R u101 Z2000 101) 103)⟩,⟨(R u57 Z2953 57),(R (R Z7715 u44 44) u108 108),(R u57 Z2953 57),(R u57 Z2953 57)⟩,Z3875⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),(R (R Z4846 u8 8) u72 72),(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨(R Z1223 u22 22),Z6313,(R Z1223 u22 22),(R Z1223 u22 22)⟩,⟨Z2475,(R (R Z7075 u44 44) u108 108),Z2475,Z2475⟩,Z3273⟩,⟨⟨Z570,Z5176,Z570,Z570⟩,⟨(R u21 Z1455 21),(R (R Z6647 u44 44) u108 108),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R Z2696 u100 100),Z7267,(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3441⟩,⟨⟨Z714,Z5536,Z714,Z714⟩,⟨Z1622,Z6821,Z1622,Z1622⟩,⟨Z2884,Z7459,Z2884,Z2884⟩,Z3692⟩,⟨⟨(R u91 Z971 91),Z5994,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z2168 u98 98),Z6938,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7784,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩,(R (R Z4750 u8 8) u72 72)⟩⟩,⟨⟨⟨Z317,(R (R Z4881 u8 8) u72 72),Z317,Z317⟩,⟨(R Z1253 u72 72),Z6499,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u34 Z2553 34),Z7141,(R u34 Z2553 34),(R u34 Z2553 34)⟩,Z3294⟩,⟨⟨Z628,(R Z5324 u22 22),Z628,Z628⟩,⟨Z1512,Z6723,Z1512,Z1512⟩,⟨Z2764,Z7296,Z2764,Z2764⟩,Z3510⟩,⟨⟨Z742,Z5619,Z742,Z742⟩,⟨Z1653,(R (R Z6856 u44 44) u108 108),Z1653,Z1653⟩,⟨Z2901,Z7478,Z2901,Z2901⟩,Z3789⟩,⟨⟨Z1033,Z6058,Z1033,Z1033⟩,⟨Z2333,Z7005,Z2333,Z2333⟩,⟨(R u57 Z3117 57),Z7803,(R u57 Z3117 57),(R u57 Z3117 57)⟩,(R (R Z4780 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z450 65),(R (R Z4901 u8 8) u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1377 27),Z6581,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2618,(R (R Z7157 u44 44) u108 108),Z2618,Z2618⟩,Z3317⟩,⟨⟨Z676,Z5361,Z676,Z676⟩,⟨Z1546,Z6746,Z1546,Z1546⟩,⟨Z2810,Z7367,Z2810,Z2810⟩,Z3574⟩,⟨⟨Z777,Z5741,Z777,Z777⟩,⟨(R u36 Z1825 36),Z6873,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u121 Z2933 121),(R (R Z7670 u44 44) u108 108),(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z3830⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z6138,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z2382,(R (R Z7021 u44 44) u108 108),Z2382,Z2382⟩,⟨Z3181,(R (R Z7824 u44 44) u108 108),Z3181,Z3181⟩,(R (R (R Z4800 u8 8) u22 22) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4809 u8 8) u22 22) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1147 u82 82),(R (R Z6144 u44 44) u108 108),(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨Z2392,Z7029,Z2392,Z2392⟩,⟨Z3201,(R (R Z7829 u44 44) u108 108),Z3201,Z3201⟩⟩,⟨⟨(R Z480 u2 2),Z4914,(R Z480 u2 2),(R Z480 u2 2)⟩,⟨(R u91 Z1383 91),Z6597,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2644,Z7163,Z2644,Z2644⟩,Z3326⟩,⟨⟨Z681,Z5400,Z681,Z681⟩,⟨Z1551,Z6756,Z1551,Z1551⟩,⟨Z2824,Z7373,Z2824,Z2824⟩,Z3589⟩,⟨⟨Z796,Z5751,Z796,Z796⟩,⟨(R u37 Z1885 37),Z6879,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u121 Z2938 121),Z7678,(R u121 Z2938 121),(R u121 Z2938 121)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4831 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1196 u85 85),Z6219,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2449,Z7057,Z2449,Z2449⟩,Z3262⟩,⟨⟨(R u27 Z531 27),Z5116,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1404 27),(R (R Z6629 u44 44) u108 108),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u36 Z2664 36),(R (R Z7241 u44 44) u108 108),(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z3386⟩,⟨⟨Z703,(R Z5434 u22 22),Z703,Z703⟩,⟨(R u91 Z1591 91),Z6777,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2870,Z7430,Z2870,Z2870⟩,Z3637⟩,⟨⟨(R Z829 u72 72),Z5871,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u121 Z2093 121),(R (R Z6910 u44 44) u108 108),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2976 121),(R (R Z7769 u44 44) u108 108),(R u121 Z2976 121),(R u121 Z2976 121)⟩,Z3883⟩⟩,⟨⟨⟨(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38),(R (R Z4852 u8 8) u72 72),(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38),(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38)⟩,⟨Z1229,Z6462,Z1229,Z1229⟩,⟨(R Z2483 u108 108),(R (R Z7111 u44 44) u108 108),(R Z2483 u108 108),(R Z2483 u108 108)⟩,Z3278⟩,⟨⟨Z602,(R Z5221 u22 22),Z602,Z602⟩,⟨Z1489,Z6671,Z1489,Z1489⟩,⟨(R u37 Z2706 37),(R (R Z7272 u44 44) u108 108),(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3449⟩,⟨⟨Z721,Z5555,Z721,Z721⟩,⟨Z1640,(R (R Z6832 u44 44) u108 108),Z1640,Z1640⟩,⟨Z2890,Z7465,Z2890,Z2890⟩,Z3743⟩,⟨⟨(R u18 Z990 18),Z6006,(R u18 Z990 18),(R u18 Z990 18)⟩,⟨(R Z2220 u108 108),Z6974,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R Z3076 u44 44),Z7790,(R Z3076 u44 44),(R Z3076 u44 44)⟩,(R (R Z4761 u8 8) u72 72)⟩⟩,⟨⟨⟨Z343,(R (R Z4888 u8 8) u72 72),Z343,Z343⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6518,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2568,Z7146,Z2568,Z2568⟩,Z3303⟩,⟨⟨Z647,Z5338,Z647,Z647⟩,⟨(R Z1525 u22 22),Z6731,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R (R Z2779 u22 22) u38 38),Z7335,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3521⟩,⟨⟨Z754,Z5649,Z754,Z754⟩,⟨Z1658,Z6862,Z1658,Z1658⟩,⟨Z2906,(R (R Z7653 u44 44) u108 108),Z2906,Z2906⟩,Z3814⟩,⟨⟨(R Z1039 u82 82),Z6077,(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨(R Z2350 u38 38),Z7010,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z3144 121),Z7810,(R u121 Z3144 121),(R u121 Z3144 121)⟩,(R (R Z4785 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4817 u8 8) u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1158,Z6158,Z1158,Z1158⟩,⟨Z2401,Z7036,Z2401,Z2401⟩,⟨Z3207,Z7833,Z3207,Z3207⟩⟩,⟨⟨Z497,Z5066,Z497,Z497⟩,⟨(R u91 Z1388 91),(R (R Z6603 u44 44) u108 108),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2648,Z7169,Z2648,Z2648⟩,Z3341⟩,⟨⟨Z685,Z5405,Z685,Z685⟩,⟨(R u27 Z1559 27),Z6760,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2831 u39 39),(R (R Z7377 u44 44) u108 108),(R Z2831 u39 39),(R Z2831 u39 39)⟩,Z3601⟩,⟨⟨(R Z802 u8 8),Z5848,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u103 (R u101 Z1987 101) 103),Z6889,(R u103 (R u101 Z1987 101) 103),(R u103 (R u101 Z1987 101) 103)⟩,⟨(R u121 Z2943 121),Z7699,(R u121 Z2943 121),(R u121 Z2943 121)⟩,Z3861⟩⟩,⟨⟨⟨Z141,(R (R Z4835 u8 8) u72 72),Z141,Z141⟩,⟨(R Z1200 u85 85),Z6258,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R Z2458 u44 44),Z7063,(R Z2458 u44 44),(R Z2458 u44 44)⟩,Z3266⟩,⟨⟨(R u91 Z548 91),Z5158,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1424 91),(R (R Z6637 u44 44) u108 108),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2674,Z7259,Z2674,Z2674⟩,Z3413⟩,⟨⟨Z707,(R Z5463 u22 22),Z707,Z707⟩,⟨(R u91 Z1598 91),(R (R Z6786 u44 44) u108 108),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2875,Z7440,Z2875,Z2875⟩,Z3663⟩,⟨⟨(R (R u18 (R (R Z906 u2 2) u17 17) 18) u22 22),Z5962,(R (R u18 (R (R Z906 u2 2) u17 17) 18) u22 22),(R (R u18 (R (R Z906 u2 2) u17 17) 18) u22 22)⟩,⟨(R u34 Z2122 34),Z6924,(R u34 Z2122 34),(R u34 Z2122 34)⟩,⟨(R u121 Z2981 121),Z7774,(R u121 Z2981 121),(R u121 Z2981 121)⟩,(R (R Z4734 u8 8) u72 72)⟩⟩,⟨⟨⟨Z290,(R (R Z4856 u8 8) u72 72),Z290,Z290⟩,⟨Z1240,Z6474,Z1240,Z1240⟩,⟨(R Z2487 u108 108),Z7119,(R Z2487 u108 108),(R Z2487 u108 108)⟩,Z3282⟩,⟨⟨(R Z613 u108 108),Z5297,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1500,Z6698,Z1500,Z1500⟩,⟨(R u37 Z2714 37),(R (R Z7276 u44 44) u108 108),(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3475⟩,⟨⟨Z728,Z5578,Z728,Z728⟩,⟨Z1646,Z6837,Z1646,Z1646⟩,⟨Z2894,(R (R Z7469 u44 44) u108 108),Z2894,Z2894⟩,Z3750⟩,⟨⟨(R u18 Z1005 18),Z6021,(R u18 Z1005 18),(R u18 Z1005 18)⟩,⟨(R u37 Z2285 37),(R (R Z6985 u44 44) u108 108),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3100,Z7796,Z3100,Z3100⟩,(R (R (R Z4769 u8 8) u22 22) u72 72)⟩⟩,⟨⟨⟨(R u1 Z411 1),(R (R Z4892 u8 8) u72 72),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1307,(R (R Z6573 u44 44) u108 108),Z1307,Z1307⟩,⟨(R (R Z2590 u82 82) u98 98),Z7150,(R (R Z2590 u82 82) u98 98),(R (R Z2590 u82 82) u98 98)⟩,Z3308⟩,⟨⟨(R (R Z669 u69 69) u109 109),Z5345,(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨Z1531,Z6739,Z1531,Z1531⟩,⟨(R (R Z2800 u102 102) u117 117),(R (R Z7346 u44 44) u108 108),(R (R Z2800 u102 102) u117 117),(R (R Z2800 u102 102) u117 117)⟩,Z3545⟩,⟨⟨Z766,Z5696,Z766,Z766⟩,⟨(R u36 Z1773 36),(R (R Z6866 u44 44) u108 108),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2911,(R (R Z7660 u44 44) u108 108),Z2911,Z2911⟩,Z3820⟩,⟨⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),Z6087,(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨(R Z2355 u38 38),Z7014,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3168,Z7817,Z3168,Z3168⟩,(R (R Z4790 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),(R (R Z4821 u8 8) u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u21 Z1163 21),Z6186,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R Z2431 u109 109),Z7042,(R Z2431 u109 109),(R Z2431 u109 109)⟩,⟨Z3219,Z7839,Z3219,Z3219⟩⟩,⟨⟨Z507,Z5076,Z507,Z507⟩,⟨(R u27 Z1395 27),Z6608,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2654,Z7184,Z2654,Z2654⟩,Z3373⟩,⟨⟨Z689,Z5415,Z689,Z689⟩,⟨(R u27 Z1570 27),Z6768,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2862,(R (R Z7381 u44 44) u108 108),Z2862,Z2862⟩,Z3614⟩,⟨⟨Z810,Z5852,Z810,Z810⟩,⟨(R u103 (R u101 Z1997 101) 103),(R (R Z6894 u44 44) u108 108),(R u103 (R u101 Z1997 101) 103),(R u103 (R u101 Z1997 101) 103)⟩,⟨(R u57 Z2949 57),(R (R Z7712 u44 44) u108 108),(R u57 Z2949 57),(R u57 Z2949 57)⟩,Z3868⟩⟩,⟨⟨⟨Z181,(R (R Z4843 u8 8) u72 72),Z181,Z181⟩,⟨Z1210,(R (R Z6266 u44 44) u108 108),Z1210,Z1210⟩,⟨Z2469,Z7071,Z2469,Z2469⟩,Z3270⟩,⟨⟨(R u91 Z558 91),Z5171,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1429 91),(R (R Z6643 u44 44) u108 108),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2686,Z7264,Z2686,Z2686⟩,Z3420⟩,⟨⟨Z711,(R Z5494 u22 22),Z711,Z711⟩,⟨Z1618,Z6790,Z1618,Z1618⟩,⟨Z2879,Z7455,Z2879,Z2879⟩,Z3670⟩,⟨⟨(R u27 Z941 27),Z5982,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R Z2164 u98 98) u108 108),Z6928,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7779 u44 44) u108 108),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩,(R (R Z4745 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),(R (R Z4870 u8 8) u72 72),(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R Z1250 u72 72),Z6486,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u121 Z2529 121),(R (R Z7138 u44 44) u108 108),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3291⟩,⟨⟨(R Z617 u108 108),(R Z5315 u22 22),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1506,Z6713,Z1506,Z1506⟩,⟨Z2753,Z7286,Z2753,Z2753⟩,Z3495⟩,⟨⟨Z735,Z5591,Z735,Z735⟩,⟨Z1650,Z6851,Z1650,Z1650⟩,⟨Z2898,Z7474,Z2898,Z2898⟩,Z3758⟩,⟨⟨Z1022,Z6030,Z1022,Z1022⟩,⟨(R u37 Z2296 37),(R (R Z7002 u44 44) u108 108),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z3105,(R (R Z7800 u44 44) u108 108),Z3105,Z3105⟩,(R (R Z4773 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z434 65),(R (R Z4898 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1355 u82 82),Z6577,(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨Z2594,(R (R Z7154 u44 44) u108 108),Z2594,Z2594⟩,Z3314⟩,⟨⟨Z673,Z5352,Z673,Z673⟩,⟨Z1540,Z6743,Z1540,Z1540⟩,⟨(R (R Z2804 u102 102) u117 117),(R (R Z7363 u44 44) u108 108),(R (R Z2804 u102 102) u117 117),(R (R Z2804 u102 102) u117 117)⟩,Z3564⟩,⟨⟨Z774,Z5735,Z774,Z774⟩,⟨(R u36 (R u34 Z1821 34) 36),Z6870,(R u36 (R u34 Z1821 34) 36),(R u36 (R u34 Z1821 34) 36)⟩,⟨(R u121 Z2930 121),(R (R Z7667 u44 44) u108 108),(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z3826⟩,⟨⟨Z1136,Z6126,Z1136,Z1136⟩,⟨(R Z2378 u109 109),(R (R Z7018 u44 44) u108 108),(R Z2378 u109 109),(R Z2378 u109 109)⟩,⟨Z3177,(R (R Z7821 u44 44) u108 108),Z3177,Z3177⟩,(R (R Z4797 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R (R Z4825 u8 8) u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1181,(R (R Z6206 u44 44) u108 108),Z1181,Z1181⟩,⟨Z2439,Z7048,Z2439,Z2439⟩,⟨Z3246,Z7848,Z3246,Z3246⟩⟩,⟨⟨Z511,(R Z5095 u22 22),Z511,Z511⟩,⟨(R u27 Z1399 27),Z6618,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2658,Z7230,Z2658,Z2658⟩,Z3380⟩,⟨⟨Z699,(R Z5425 u22 22),Z699,Z699⟩,⟨(R u91 Z1584 91),Z6773,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2866,Z7390,Z2866,Z2866⟩,Z3620⟩,⟨⟨Z822,Z5859,Z822,Z822⟩,⟨Z2011,Z6898,Z2011,Z2011⟩,⟨(R u57 Z2955 57),(R (R Z7716 u44 44) u108 108),(R u57 Z2955 57),(R u57 Z2955 57)⟩,Z3876⟩⟩,⟨⟨⟨(R Z191 u100 100),(R (R Z4847 u8 8) u72 72),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R (R Z1224 u8 8) u22 22),(R (R Z6321 u44 44) u108 108),(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨Z2476,Z7077,Z2476,Z2476⟩,Z3274⟩,⟨⟨Z576,Z5177,Z576,Z576⟩,⟨(R u21 Z1461 21),(R (R Z6648 u44 44) u108 108),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R Z2697 u100 100),Z7268,(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3443⟩,⟨⟨Z715,Z5537,Z715,Z715⟩,⟨Z1626,(R (R Z6822 u44 44) u108 108),Z1626,Z1626⟩,⟨Z2886,Z7460,Z2886,Z2886⟩,Z3694⟩,⟨⟨(R u91 Z977 91),Z5995,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R Z2169 u98 98) u108 108),(R (R Z6939 u44 44) u108 108),(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7785,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩,(R (R (R Z4753 u8 8) u22 22) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),(R (R Z4883 u8 8) u72 72),(R (R (R Z322 u5 5) u8 8) u39 39),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨Z1254,(R (R Z6505 u44 44) u108 108),Z1254,Z1254⟩,⟨(R u18 Z2554 18),Z7142,(R u18 Z2554 18),(R u18 Z2554 18)⟩,Z3296⟩,⟨⟨(R Z639 u5 5),(R Z5326 u22 22),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1513,(R (R Z6724 u44 44) u108 108),Z1513,Z1513⟩,⟨(R Z2774 u38 38),Z7299,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3512⟩,⟨⟨Z744,Z5621,Z744,Z744⟩,⟨Z1654,Z6857,Z1654,Z1654⟩,⟨Z2902,Z7481,Z2902,Z2902⟩,Z3792⟩,⟨⟨Z1034,Z6070,Z1034,Z1034⟩,⟨Z2335,Z7006,Z2335,Z2335⟩,⟨(R u57 Z3118 57),Z7805,(R u57 Z3118 57),(R u57 Z3118 57)⟩,(R (R Z4781 u8 8) u72 72)⟩⟩,⟨⟨⟨Z459,(R (R Z4902 u8 8) u72 72),Z459,Z459⟩,⟨(R u91 Z1378 91),Z6585,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2619,Z7158,Z2619,Z2619⟩,Z3319⟩,⟨⟨Z677,Z5362,Z677,Z677⟩,⟨Z1547,Z6747,Z1547,Z1547⟩,⟨Z2811,Z7368,Z2811,Z2811⟩,Z3575⟩,⟨⟨Z783,Z5747,Z783,Z783⟩,⟨(R u36 Z1828 36),Z6874,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u121 Z2934 121),(R (R Z7671 u44 44) u108 108),(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z3835⟩,⟨⟨(R (R Z1143 u82 82) u85 85),Z6139,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨Z2385,Z7022,Z2385,Z2385⟩,⟨Z3196,(R (R Z7825 u44 44) u108 108),Z3196,Z3196⟩,(R (R (R Z4802 u8 8) u22 22) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25834 ok25834)
