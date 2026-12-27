import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1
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
private def s33398 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3522871) (lf 8781713125362212110384) (lf 90117)) (node (lf 11745419427) (lf 8264952079822667284510) (lf 11745419427) (lf 11745419427)) (node (lf 647179) (lf 891811142845382682) (lf 647179) (lf 647179)) (node (lf 140203907735787) (lf 6936768482219049484300) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 11543879812) (lf 3449251) (lf 11543879812) (lf 11543879812)) (node (lf 1369155863667154984) (lf 9150620980841263448104) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 794649) (lf 990895284127760444) (lf 794649) (lf 794649)) (node (lf 2007157) (lf 8117360107336654782484) (lf 2007157) (lf 2007157))) (node (node (lf 7895918115861830975622) (lf 810740301567524904) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8120639529) (lf 8264979113515059462196) (lf 8120639529) (lf 8120639529)) (node (lf 53332690051105) (lf 7305577260705321746440) (lf 53332690051105) (lf 53332690051105)) (node (lf 139104664395965) (lf 8707755000186771390490) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 14966595743) (lf 9150341748868272947224) (lf 14966595743) (lf 14966595743)) (node (lf 12953575583) (lf 806229004821676040) (lf 12953575583) (lf 12953575583)) (node (lf 13208400242012120989734) (lf 8117459179931387346952) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 141304224686273) (lf 7674638258362913259556) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 872488965) (lf 3195211) (lf 8781641074365243818044) (lf 872488965)) (node (lf 11879653541) (lf 9150620975343705309214) (lf 11879653541) (lf 11879653541)) (node (lf 7584096337) (lf 1112497970349654048) (lf 7584096337) (lf 7584096337)) (node (lf 62129856946225) (lf 8117459182130410602508) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 14026940553) (lf 105562780491840) (lf 14026940553) (lf 14026940553)) (node (lf 8855301943827497287824) (lf 864793394579767354) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 16846119067) (lf 1112518863621029958) (lf 16846119067) (lf 16846119067)) (node (lf 16443547829) (lf 8781541973183208931348) (lf 16443547829) (lf 16443547829))) (node (node (lf 720660063086346376) (lf 864786795630952494) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 94905178124558541550665770) (lf 8855446063959214129210) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 70925010214945) (lf 8707556831907562078216) (lf 70925010214945) (lf 70925010214945)) (node (lf 141304358985951) (lf 7305649331493499338784) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 88521357598865) (lf 7896017195049270280216) (lf 88521357598865) (lf 88521357598865)) (node (lf 96716463925156082222497824) (lf 1112518859460280328) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 16711983273) (lf 9445732839631948070920) (lf 16711983273) (lf 16711983273)) (node (lf 3547567) (lf 9445669804630327558180) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1105927) (lf 3293535) (lf 9445723866517553774662) (lf 1105927)) (node (lf 130304812916909) (lf 9297942731852075089960) (lf 130304812916909) (lf 130304812916909)) (node (lf 14295916693) (lf 990890335318802468) (lf 14295916693) (lf 14295916693)) (node (lf 141303419363537) (lf 9445732841830971326476) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10134659219) (lf 102266124656698) (lf 10134659219) (lf 10134659219)) (node (lf 134702859493557) (lf 1144030865128407124) (lf 134702859493557) (lf 134702859493557)) (node (lf 123160135155924) (lf 1062970470351863900) (lf 123160135155924) (lf 123160135155924)) (node (lf 8389615675) (lf 6493974574551758274586) (lf 8389615675) (lf 8389615675))) (node (node (lf 2214813709) (lf 1080981567977685078) (lf 2214813709) (lf 2214813709)) (node (lf 8389107771) (lf 9372062987713613070400) (lf 8389107771) (lf 8389107771)) (node (lf 1153045214430625952) (lf 6936714436824497684488) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 70927023841345) (lf 8781442900588476366880) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 6644080675) (lf 9371810764144247308312) (lf 6644080675) (lf 6644080675)) (node (lf 141300197695649) (lf 891789700019830796) (lf 141300197695649) (lf 141300197695649)) (node (lf 16040943843) (lf 6493947545257412608012) (lf 16040943843) (lf 16040943843)) (node (lf 3490079) (lf 990906273405468714) (lf 3490079) (lf 3490079)))) (node (node (node (lf 92919001325701) (lf 3162479) (lf 9445804936808404729936) (lf 92919001325701)) (node (lf 11142328850567662002214) (lf 7822284270745919422504) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 712789) (lf 936847140595564592) (lf 712789) (lf 712789)) (node (lf 111830139851395718072385586) (lf 8117288049742616723476) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 810731505810817156) (lf 94568201715736) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 2023609) (lf 1144050656337707128) (lf 2023609) (lf 2023609)) (node (lf 123710025195679) (lf 630578717441228808) (lf 123710025195679) (lf 123710025195679)) (node (lf 70926889361469) (lf 7305703371390492999706) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 6241296397) (lf 7084261376612771282968) (lf 6241296397) (lf 6241296397)) (node (lf 9298023808194401697964) (lf 9298240000213807661152) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 15906676963) (lf 6936768480020026228744) (lf 15906676963) (lf 15906676963)) (node (lf 70926084087873) (lf 8191291205416773091360) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 125905692598437) (lf 8486529178191163850776) (lf 125905692598437) (lf 125905692598437)) (node (lf 15302557828) (lf 1112497969544347668) (lf 15302557828) (lf 15302557828)) (node (lf 139104396091565) (lf 8781370831999322030092) (lf 139104396091565) (lf 139104396091565)) (node (lf 3506479) (lf 8191246178216592326704) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 286731) (lf 3506491) (lf 8117459208518689669180) (lf 286731)) (node (lf 8486285992611741450374) (lf 9297969747952281223198) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12175328519692063621130) (lf 990890334647713818) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 140203907735727) (lf 8191147079233580695564) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 11745353863) (lf 3375485) (lf 11745353863) (lf 11745353863)) (node (lf 97318524493969) (lf 9372062974519473537064) (lf 97318524493969) (lf 97318524493969)) (node (lf 6376104027) (lf 1062952878165819452) (lf 6376104027) (lf 6376104027)) (node (lf 8389566565) (lf 9445525680646158417940) (lf 8389566565) (lf 8389566565))) (node (node (lf 2214797333) (lf 1080956279210246184) (lf 2214797333) (lf 2214797333)) (node (lf 12416622745) (lf 8412580087702768582708) (lf 12416622745) (lf 12416622745)) (node (lf 70925010329681) (lf 8707529810309797806088) (lf 70925010329681) (lf 70925010329681)) (node (lf 9445872513900345000124) (lf 8191291202118238208026) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 14966579351) (lf 954857689203769368) (lf 14966579351) (lf 14966579351)) (node (lf 17114325179) (lf 806234502379896840) (lf 17114325179) (lf 17114325179)) (node (lf 16040911015) (lf 9445624753240890982408) (lf 16040911015) (lf 16040911015)) (node (lf 141303956119745) (lf 8191201135623248773156) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 2483134469) (lf 3178833) (lf 9445732868219250393148) (lf 2483134469)) (node (lf 101716705222793) (lf 9372026940224896368670) (lf 101716705222793) (lf 101716705222793)) (node (lf 15034097808) (lf 1112503467907874848) (lf 15034097808) (lf 15034097808)) (node (lf 70926084186193) (lf 9445624755439914237964) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 88520417976457) (lf 756688302966505483) (lf 88520417976457) (lf 88520417976457)) (node (lf 483379) (lf 963875884916981824) (lf 483379) (lf 483379)) (node (lf 6510321755) (lf 1153030364848906310) (lf 6510321755) (lf 6510321755)) (node (lf 974951) (lf 8707800032884510294036) (lf 974951) (lf 974951))) (node (node (lf 828750302635262088) (lf 864790094165835828) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 138001528627387) (lf 9150611983537613340730) (lf 138001528627387) (lf 138001528627387)) (node (lf 141302345490641) (lf 720650709988802568) (lf 141302345490641) (lf 141302345490641)) (node (lf 140204578824415) (lf 891800691847544864) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 106113677861009) (lf 7084387477402337886232) (lf 106113677861009) (lf 106113677861009)) (node (lf 106115691421857) (lf 806225706555179020) (lf 106115691421857) (lf 106115691421857)) (node (lf 131956832239784) (lf 5682263784414951669772) (lf 131956832239784) (lf 131956832239784)) (node (lf 3293449) (lf 9445732855025110859812) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11208302727) (lf 3391845) (lf 8781713137456840015942) (lf 11208302727)) (node (lf 130303739076749) (lf 8264952085320225423400) (lf 130303739076749) (lf 130303739076749)) (node (lf 16443416725) (lf 1153019921904435236) (lf 16443416725) (lf 16443416725)) (node (lf 16175177937) (lf 5903651739295679725588) (lf 16175177937) (lf 16175177937))) (node (node (lf 14161240211) (lf 131952938975299) (lf 14161240211) (lf 14161240211)) (node (lf 6936804533563976614036) (lf 1117010366875762774) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1826911) (lf 1062971569863491678) (lf 1826911) (lf 1826911)) (node (lf 16980599003) (lf 8117288053041151606810) (lf 16980599003) (lf 16980599003))) (node (node (lf 4093861909) (lf 1135030261064368224) (lf 4093861909) (lf 4093861909)) (node (lf 8389107765) (lf 8855446078252865290324) (lf 8389107765) (lf 8389107765)) (node (lf 15772459235) (lf 8191093033839028895752) (lf 15772459235) (lf 15772459235)) (node (lf 70927023743073) (lf 8117414157129253093408) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 15235080355) (lf 9150539907251877609496) (lf 15235080355) (lf 15235080355)) (node (lf 9445602264933595545760) (lf 990890333708189708) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 68727060930661) (lf 8117261023746805940236) (lf 68727060930661) (lf 68727060930661)) (node (lf 3227941) (lf 1153035862406725674) (lf 3227941) (lf 3227941)))) (node (node (node (lf 756683911430455428) (lf 3309935) (lf 8781713149551467921500) (lf 756683911430455428)) (node (lf 16040468655) (lf 9371810772940340330536) (lf 16040468655) (lf 16040468655)) (node (lf 8120967255) (lf 999897535378866224) (lf 8120967255) (lf 8120967255)) (node (lf 2007251) (lf 9445453623052120358932) (lf 2007251) (lf 2007251))) (node (node (lf 954862087049461892) (lf 864774701003046936) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1564839) (lf 9150422825756193669166) (lf 1564839) (lf 1564839)) (node (lf 122610245099679) (lf 7674476113383164837896) (lf 122610245099679) (lf 122610245099679)) (node (lf 114852675792889672121417788) (lf 8781442897289941483546) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10478164998020239884300) (lf 8486213926217247342616) (lf 10478164998020239884300) (lf 10478164998020239884300)) (node (lf 1135012671898681516) (lf 9372081019704308629600) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 16443613413) (lf 8191147077034557440008) (lf 16443613413) (lf 16443613413)) (node (lf 141304359002337) (lf 8191345248612301635616) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 6641602578041397330052) (lf 9298194924635115274264) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15436792007) (lf 999897533499818004) (lf 15436792007) (lf 15436792007)) (node (lf 1135039063399415980) (lf 8117306059743079727116) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3260721) (lf 8117504237917893689392) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 1106053) (lf 3375425) (lf 9445624781828193304636) (lf 1106053)) (node (lf 31339370061833) (lf 8265006123018195828766) (lf 31339370061833) (lf 31339370061833)) (node (lf 6376005711) (lf 1071955127940530202) (lf 6376005711) (lf 6376005711)) (node (lf 1144046262788374758) (lf 7305757406889440149516) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 11678236816) (lf 3539325) (lf 11678236816) (lf 11678236816)) (node (lf 106114751766697) (lf 1080959579624177710) (lf 106114751766697) (lf 106114751766697)) (node (lf 14967087323) (lf 1153057306910392380) (lf 14967087323) (lf 14967087323)) (node (lf 16980582645) (lf 8191201126827155750932) (lf 16980582645) (lf 16980582645))) (node (node (lf 88520954929301) (lf 102266125287482) (lf 88520954929301) (lf 88520954929301)) (node (lf 16711688377) (lf 9298167918430513791028) (lf 16711688377) (lf 16711688377)) (node (lf 8657838173) (lf 6051225685288554807304) (lf 8657838173) (lf 8657838173)) (node (lf 2089087) (lf 8191345245313766752282) (lf 2089087) (lf 2089087))) (node (node (lf 2214846489) (lf 1080958478770372632) (lf 2214846489) (lf 2214846489)) (node (lf 9371810785588751483038) (lf 846775145363636232) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 16175128805) (lf 8781587002582412951560) (lf 16175128805) (lf 16175128805)) (node (lf 9482770506747171569856) (lf 8117459195324550135844) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 11074084997) (lf 3178845) (lf 8117504250012521594950) (lf 11074084997)) (node (lf 6789194545579406164104) (lf 1008900885806055464) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 14430150867) (lf 1112518861070893088) (lf 14430150867) (lf 14430150867)) (node (lf 13577380161132323012656) (lf 8781587004781436207116) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 114909770817677) (lf 810740296400142376) (lf 114909770817677) (lf 114909770817677)) (node (lf 1466515) (lf 1116998272247857216) (lf 1466515) (lf 1466515)) (node (lf 8389402717) (lf 1112511167710609488) (lf 8389402717) (lf 8389402717)) (node (lf 2023639) (lf 8781641052375011262484) (lf 2023639) (lf 2023639))) (node (node (lf 85232590957989897410068490) (lf 1008911879311720512) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1126003273486450842) (lf 8855446067257749012544) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 123709890896033) (lf 7674566185375712411656) (lf 123709890896033) (lf 123709890896033)) (node (lf 9445881521099734106302) (lf 1062937480237760544) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 864779649745617040) (lf 8486340027006813945880) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 141300197744801) (lf 806234502648332300) (lf 141300197744801) (lf 141300197744801)) (node (lf 1925227) (lf 7305577262904345001996) (lf 1925227) (lf 1925227)) (node (lf 3260685) (lf 936852081955274794) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1630343) (lf 3457383) (lf 8707854109065387671632) (lf 1630343)) (node (lf 1062946280693858444) (lf 9371756729744811786280) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 122609976631495) (lf 114361222430762) (lf 122609976631495) (lf 122609976631495)) (node (lf 132507057660081) (lf 7674539170375017906196) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 3556974613) (lf 1080987063388209219) (lf 3556974613) (lf 3556974613)) (node (lf 9002857884217955877012) (lf 1080987067414872160) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 52232909938719) (lf 1153057309192093790) (lf 52232909938719) (lf 52232909938719)) (node (lf 17114816699) (lf 7305649328194964455450) (lf 17114816699) (lf 17114816699))) (node (node (lf 6241624091) (lf 1135039057157390448) (lf 6241624091) (lf 6241624091)) (node (lf 103916399665325) (lf 9150593984532266614870) (lf 103916399665325) (lf 103916399665325)) (node (lf 15772442787) (lf 792708304429465608) (lf 15772442787) (lf 15772442787)) (node (lf 70926889590881) (lf 9445579730438756728864) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 10773132748219717271556) (lf 9298122867041077215256) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 581699) (lf 1153019920293822476) (lf 581699) (lf 581699)) (node (lf 1639378441399517284) (lf 720652909012058124) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3408169) (lf 7305757426680649449520) (lf 3408169) (lf 3408169)))) (node (node (node (lf 106507) (lf 3482023) (lf 106507) (lf 106507)) (node (lf 1450033) (lf 8265105207707556298792) (lf 1450033) (lf 1450033)) (node (lf 8120885273) (lf 1112519961656279088) (lf 8120885273) (lf 8120885273)) (node (lf 2023635) (lf 8707601874500905631764) (lf 2023635) (lf 2023635))) (node (node (lf 10268893331) (lf 1026904287588679704) (lf 10268893331) (lf 10268893331)) (node (lf 2023591) (lf 8855446057362144362542) (lf 2023591) (lf 2023591)) (node (lf 1008928926708973726) (lf 8781280757807751200776) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 139105067049149) (lf 8117414153830718210074) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 86441664369572614550798358) (lf 774711505085333528) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 8523358271) (lf 9372063014101892137072) (lf 8523358271) (lf 8523358271)) (node (lf 16443547813) (lf 7305757404690416893960) (lf 16443547813) (lf 16443547813)) (node (lf 141304358969537) (lf 8707863089876363362336) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 8412526040113556504708) (lf 9298275989428408090648) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 126458200121478) (lf 1112519959777230868) (lf 126458200121478) (lf 126458200121478)) (node (lf 69826572574827) (lf 9445471633052583362572) (lf 69826572574827) (lf 69826572574827)) (node (lf 3391797) (lf 9445669811227397324848) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1335431) (lf 3547567) (lf 8781587031169715273788) (lf 1335431)) (node (lf 97318121824393) (lf 8855446048566051340318) (lf 97318121824393) (lf 97318121824393)) (node (lf 7449862223) (lf 806241101060374560) (lf 7449862223) (lf 7449862223)) (node (lf 1144045712696983726) (lf 8707709956493916209164) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 11879456909) (lf 3441023) (lf 11879456909) (lf 11879456909)) (node (lf 7084346957107568115856) (lf 1008905284121002036) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 14967070931) (lf 1112510067527876678) (lf 14967070931) (lf 14967070931)) (node (lf 16980549861) (lf 7674737328758622568468) (lf 16980549861) (lf 16980549861))) (node (node (lf 101715631349909) (lf 131952939237488) (lf 101715631349909) (lf 101715631349909)) (node (lf 9150449853405299277976) (lf 8265006138411358617658) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 70925010313249) (lf 7305604282303086018568) (lf 70925010313249) (lf 70925010313249)) (node (lf 115457138711704186634616894) (lf 8781650062872800903194) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 4362346521) (lf 7895990173451506008088) (lf 4362346521) (lf 4362346521)) (node (lf 70922862567457) (lf 1112503466297262088) (lf 70922862567457) (lf 70922862567457)) (node (lf 16175128745) (lf 8781641045777941495816) (lf 16175128745) (lf 16175128745)) (node (lf 3195139) (lf 8117504231320823922724) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1155205) (lf 3342685) (lf 9445669823322025230406) (lf 1155205)) (node (lf 103915728511141) (lf 6641611585233067819048) (lf 103915728511141) (lf 103915728511141)) (node (lf 981902380739747986) (lf 846775147242684452) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 132507192107185) (lf 8781641047976964751372) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 114910844690577) (lf 1116985074618228776) (lf 114910844690577) (lf 114910844690577)) (node (lf 93091568025198314593337364) (lf 1008922876307046484) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 139103322218715) (lf 1112519963803762768) (lf 139103322218715) (lf 139103322218715)) (node (lf 17249018041) (lf 8781713109969049321492) (lf 17249018041) (lf 17249018041))) (node (node (lf 119859250970779) (lf 1144019868133081152) (lf 119859250970779) (lf 119859250970779)) (node (lf 4362575931) (lf 9150666030031676768320) (lf 4362575931) (lf 4362575931)) (node (lf 1013431976714698912) (lf 8781370829800298774536) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 2105473) (lf 7674638256163890004000) (lf 2105473) (lf 2105473))) (node (node (lf 8265006124671624741008) (lf 7896071238244798824472) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 141300197728433) (lf 1112485874379390988) (lf 141300197728433) (lf 141300197728433)) (node (lf 7449960491) (lf 8707529812508821061644) (lf 7449960491) (lf 7449960491)) (node (lf 3162395) (lf 936857579513495594) (lf 3162395) (lf 3162395)))) (node (node (node (lf 2751668233) (lf 3244397) (lf 8781650092559614853200) (lf 2751668233)) (node (lf 1433647) (lf 8264979106917989695528) (lf 1433647) (lf 1433647)) (node (lf 1108003719927611542) (lf 130853897093162) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 141303419117745) (lf 6493974571253223391252) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 117108257235091) (lf 1144046255204073539) (lf 117108257235091) (lf 117108257235091)) (node (lf 1515699) (lf 1117024660526923888) (lf 1515699) (lf 1515699)) (node (lf 105785658228184424664121374) (lf 5460866824533992112136) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 70926889607277) (lf 891797393312661530) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 4093911053) (lf 1144052853481914492) (lf 4093911053) (lf 4093911053)) (node (lf 139101174472885) (lf 9371972933313251541088) (lf 139101174472885) (lf 139101174472885)) (node (lf 64328745918501) (lf 990866690986557448) (lf 64328745918501) (lf 64328745918501)) (node (lf 70926889394241) (lf 8707755003485306273824) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 10773348927599102173188) (lf 8855446045267516456984) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 1867988) (lf 98416223141908) (lf 1867988) (lf 1867988)) (node (lf 130307900350637) (lf 7674566187574735667212) (lf 130307900350637) (lf 130307900350637)) (node (lf 3309867) (lf 8707709976285125509168) (lf 3309867) (lf 3309867)))) (node (node (node (lf 147335430619140) (lf 3252619) (lf 147335430619140) (lf 147335430619140)) (node (lf 62126769446953) (lf 9150593959243499175976) (lf 62126769446953) (lf 62126769446953)) (node (lf 991317) (lf 891816088298897468) (lf 991317) (lf 991317)) (node (lf 1859795) (lf 990873288056324116) (lf 1859795) (lf 1859795))) (node (node (lf 14429642899) (lf 1143997877900525592) (lf 14429642899) (lf 14429642899)) (node (lf 4362543157) (lf 8486529190285791756334) (lf 4362543157) (lf 4362543157)) (node (lf 1843297) (lf 6051198663690790535176) (lf 1843297) (lf 1843297)) (node (lf 141304224653501) (lf 9445579727140221845530) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 105014166282395) (lf 7895963151853741735960) (lf 105014166282395) (lf 105014166282395)) (node (lf 4228243487) (lf 806221308240166920) (lf 4228243487) (lf 4228243487)) (node (lf 16443547813) (lf 8707709954294892953608) (lf 16443547813) (lf 16443547813)) (node (lf 141304224751857) (lf 891802890870800420) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 6912548903) (lf 9150341752166807830558) (lf 6912548903) (lf 6912548903)) (node (lf 663561) (lf 98416625795098) (lf 663561) (lf 663561)) (node (lf 110620845065368920025317422) (lf 999876089398771724) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3359031) (lf 9445723854422925869104) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 286725) (lf 3359035) (lf 9445795912016963928112) (lf 286725)) (node (lf 15503515811) (lf 8412526032412612132894) (lf 15503515811) (lf 15503515811)) (node (lf 745539) (lf 1112497969947000858) (lf 745539) (lf 745539)) (node (lf 132507192090799) (lf 7305703363693911605260) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10671497351) (lf 3506553) (lf 10671497351) (lf 10671497351)) (node (lf 106114751783085) (lf 9150666016837537234984) (lf 106114751783085) (lf 106114751783085)) (node (lf 8120967193) (lf 1112510066856788028) (lf 8120967193) (lf 8120967193)) (node (lf 8389599349) (lf 8191147083631627206676) (lf 8389599349) (lf 8389599349))) (node (node (lf 1253401) (lf 864783497096069160) (lf 1253401) (lf 1253401)) (node (lf 8120639513) (lf 9150422829054728552500) (lf 8120639513) (lf 8120639513)) (node (lf 6510338129) (lf 7674512142180183867400) (lf 6510338129) (lf 6510338129)) (node (lf 139104127525053) (lf 8781541976481743814682) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 10671579287) (lf 783720903363379224) (lf 10671579287) (lf 10671579287)) (node (lf 17114341567) (lf 1112473779482869768) (lf 17114341567) (lf 17114341567)) (node (lf 16040911075) (lf 8191246156226359771144) (lf 16040911075) (lf 16040911075)) (node (lf 141304224555201) (lf 8117360116132747804708) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 1409359877) (lf 3260747) (lf 9445723861019995635772) (lf 1409359877)) (node (lf 101716168319113) (lf 9298194927933650157598) (lf 101716168319113) (lf 101716168319113)) (node (lf 1513271053890756686) (lf 936836688792412192) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 70926084202577) (lf 8191246158425383026700) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 11879587985) (lf 131951059927051) (lf 11879587985) (lf 11879587985)) (node (lf 8855301943827363070096) (lf 1008908582655885370) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 9224371956933029675162) (lf 1071965574978715718) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16443416757) (lf 9445624759837960749076) (lf 16443416757) (lf 16443416757))) (node (node (lf 828750302635278484) (lf 1008901983707070510) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 94905178124558541550665754) (lf 9150593969139103825978) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123710025212113) (lf 8781343808202534502408) (lf 123710025212113) (lf 123710025212113)) (node (lf 141304358887647) (lf 7674584212968361459744) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 123705863954585) (lf 8264952076524132401176) (lf 123705863954585) (lf 123705863954585)) (node (lf 96718788228421268288241712) (lf 1071955126732570632) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16712081577) (lf 8781713103371979554824) (lf 16712081577) (lf 16712081577)) (node (lf 3383707) (lf 8707854084876131860516) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4764803079) (lf 3318163) (lf 8707863110767084290118) (lf 4764803079)) (node (lf 130304007577741) (lf 9371729708147047514152) (lf 130304007577741) (lf 130304007577741)) (node (lf 16443482325) (lf 999897534573559844) (lf 16443482325) (lf 16443482325)) (node (lf 141303419363505) (lf 8781713105571002810380) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10403094675) (lf 105564659540032) (lf 10403094675) (lf 10403094675)) (node (lf 101716973625493) (lf 1008923975818674262) (lf 101716973625493) (lf 101716973625493)) (node (lf 138553499295962) (lf 1112518865097424988) (lf 138553499295962) (lf 138553499295962)) (node (lf 8523833403) (lf 6936696432321592819738) (lf 8523833403) (lf 8523833403))) (node (node (lf 4093911067) (lf 1144031962760986710) (lf 4093911067) (lf 4093911067)) (node (lf 4362575925) (lf 9372081002112122585152) (lf 4362575925) (lf 4362575925)) (node (lf 6913040483) (lf 7305649318299359805448) (lf 6913040483) (lf 6913040483)) (node (lf 70927023808625) (lf 9445525687243228184608) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 2886000675) (lf 7896161310237346398232) (lf 2886000675) (lf 2886000675)) (node (lf 141300197630113) (lf 1112497969007476748) (lf 141300197630113) (lf 141300197630113)) (node (lf 16846282987) (lf 6936669403027247153164) (lf 16846282987) (lf 16846282987)) (node (lf 3211553) (lf 999913472794427434) (lf 3211553) (lf 3211553)))) (node (node (node (lf 92919001391241) (lf 3211631) (lf 8707863122861712195676) (lf 92919001391241)) (node (lf 11879702695) (lf 8265006128515753967656) (lf 11879702695) (lf 11879702695)) (node (lf 8120885333) (lf 1112503468981616688) (lf 8120885333) (lf 8120885333)) (node (lf 2023669) (lf 8191075026037589147668) (lf 2023669) (lf 2023669))) (node (node (lf 954846693886673028) (lf 783709907710230552) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1564851) (lf 1144052855360962684) (lf 1564851) (lf 1564851)) (node (lf 140202833862871) (lf 6493884492663606050824) (lf 140202833862871) (lf 140202833862871)) (node (lf 68727329366109) (lf 7674638252865355120666) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 6241624085) (lf 7895918115857467949080) (lf 6241624085) (lf 6241624085)) (node (lf 1135012671898730676) (lf 9372026976508780085344) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 1876195) (lf 7305703361494888349704) (lf 1876195) (lf 1876195)) (node (lf 116061638510497148659695680) (lf 8707800039481580060704) (lf 116061638510497148659695680) (lf 116061638510497148659695680))) (node (node (lf 125906229469349) (lf 9150611964845915668504) (lf 125906229469349) (lf 125906229469349)) (node (lf 1630279) (lf 936847138716516372) (lf 1630279) (lf 1630279)) (node (lf 139104127590573) (lf 738667307521572876) (lf 139104127590573) (lf 139104127590573)) (node (lf 3178801) (lf 8707755012281399296048) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 286739) (lf 3522875) (lf 8191246184813662093372) (lf 286739)) (node (lf 1384489) (lf 7084387480700872769566) (lf 1384489) (lf 1384489)) (node (lf 1925339) (lf 999897533902471194) (lf 1925339) (lf 1925339)) (node (lf 140203773485287) (lf 8707655913298387664908) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 95668115996806) (lf 3391869) (lf 95668115996806) (lf 95668115996806)) (node (lf 106114751783057) (lf 9372080988917983051816) (lf 106114751783057) (lf 106114751783057)) (node (lf 6241869907) (lf 1112518862949941308) (lf 6241869907) (lf 6241869907)) (node (lf 8389566549) (lf 7305757411287486660628) (lf 8389566549) (lf 8389566549))) (node (node (lf 1677893641) (lf 1116985076229275688) (lf 1677893641) (lf 1677893641)) (node (lf 16711622837) (lf 8855401024664405458996) (lf 16711622837) (lf 16711622837)) (node (lf 53332689952801) (lf 8781316786604770230280) (lf 53332689952801) (lf 53332689952801)) (node (lf 9445872513899808129212) (lf 8707800036183045177370) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 14966841503) (lf 963864888458526744) (lf 14966841503) (lf 14966841503)) (node (lf 12819226783) (lf 98415417835528) (lf 12819226783) (lf 12819226783)) (node (lf 15503777959) (lf 8117504215927661133832) (lf 15503777959) (lf 15503777959)) (node (lf 141303419248833) (lf 8707709969688055742500) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 2483200005) (lf 3211601) (lf 8781713131959281877052) (lf 2483200005)) (node (lf 12416589993) (lf 9298275992726942973982) (lf 12416589993) (lf 12416589993)) (node (lf 16107839632) (lf 990890335050367008) (lf 16107839632) (lf 16107839632)) (node (lf 70926084186161) (lf 8117504218126684389388) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 97316510998665) (lf 756688304778575896) (lf 97316510998665) (lf 97316510998665)) (node (lf 1482931) (lf 1008911881190768704) (lf 1482931) (lf 1482931)) (node (lf 8389369947) (lf 990906279244038224) (lf 8389369947) (lf 8389369947)) (node (lf 2040055) (lf 8781587009179482718228) (lf 2040055) (lf 2040055))) (node (node (lf 1269787) (lf 1008905282241953844) (lf 1269787) (lf 1269787)) (node (lf 138001394393243) (lf 9150620990736868098106) (lf 138001394393243) (lf 138001394393243)) (node (lf 123710025113761) (lf 6493974564656153624584) (lf 123710025113761) (lf 123710025113761)) (node (lf 140204578824383) (lf 936836688792338464) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 123705863905425) (lf 7896044216647034552344) (lf 123705863905425) (lf 123705863905425)) (node (lf 141300197744829) (lf 806229005090111500) (lf 141300197744829) (lf 141300197744829)) (node (lf 136354878750888) (lf 5903624713299868942348) (lf 136354878750888) (lf 136354878750888)) (node (lf 3178765) (lf 936845484885409834) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13355786375) (lf 3424613) (lf 9445795924111591833670) (lf 13355786375)) (node (lf 130304812884109) (lf 8486313014205142695976) (lf 130304812884109) (lf 130304812884109)) (node (lf 1098999269653364884) (lf 98418102239274) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16175177905) (lf 6493947549655459119124) (lf 16175177905) (lf 16175177905))) (node (node (lf 7748434236364146507923) (lf 136350985551939) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857885867424759972) (lf 1135024765385277526) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 69825498701915) (lf 1112518865231642718) (lf 69825498701915) (lf 69825498701915)) (node (lf 16980598971) (lf 8191075029336124031002) (lf 16980598971) (lf 16980598971))) (node (node (lf 6241345557) (lf 1144037460319125600) (lf 6241345557) (lf 6241345557)) (node (lf 11658900736126696767540) (lf 9150593983432754987092) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 15369789603) (lf 8707601867903835865096) (lf 15369789603) (lf 15369789603)) (node (lf 70927023743041) (lf 8191201133424225517600) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 1017911383462019235) (lf 8265105198911463276568) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 9445602264933595480224) (lf 999897532962947084) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 13429788193594314408036) (lf 8191048000041778364428) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3309861) (lf 999920069864292394) (lf 3309861) (lf 3309861)))) (node (node (node (lf 756688309476966532) (lf 3342703) (lf 8781713150650979549278) (lf 756688309476966532)) (node (lf 16040452263) (lf 7896161319033439420456) (lf 16040452263) (lf 16040452263)) (node (lf 6510272537) (lf 1112511165563125808) (lf 6510272537) (lf 6510272537)) (node (lf 2007219) (lf 6493992585651732906004) (lf 2007219) (lf 2007219))) (node (node (lf 954862087250813060) (lf 954846693550620696) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1564823) (lf 8265006131814288850990) (lf 1564823) (lf 1564823)) (node (lf 140202699612319) (lf 8117197971152999383048) (lf 140202699612319) (lf 140202699612319)) (node (lf 114852675792886373586534460) (lf 9445525683944693301274) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1302559) (lf 8855148807692109463576) (lf 1302559) (lf 1302559)) (node (lf 4362592315) (lf 9150621013826612281444) (lf 4362592315) (lf 4362592315)) (node (lf 1941733) (lf 8707655911099364409352) (lf 1941733) (lf 1941733)) (node (lf 141304359002305) (lf 8707854082677108604960) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 8412526040113757855906) (lf 9150666008041444212760) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 14362927238) (lf 1062947928283119636) (lf 14362927238) (lf 14362927238)) (node (lf 1135037413930598572) (lf 8191093036038052151308) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3309873) (lf 8191291214212866113584) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1204357) (lf 3408193) (lf 8117504244514963456060) (lf 1204357)) (node (lf 10920724719606218145828) (lf 8855301933377975222302) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 7449747535) (lf 1112519960179884058) (lf 7449747535) (lf 7449747535)) (node (lf 1080995317913796782) (lf 7674692288364302270476) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 11678236806) (lf 3359103) (lf 11678236806) (lf 11678236806)) (node (lf 106114751766673) (lf 837768498280611892) (lf 106114751766673) (lf 106114751766673)) (node (lf 14832853203) (lf 936857586157355078) (lf 14832853203) (lf 14832853203)) (node (lf 16712114405) (lf 8707709960891962720276) (lf 16712114405) (lf 16712114405))) (node (node (lf 84122774184073) (lf 105564660170816) (lf 84122774184073) (lf 84122774184073)) (node (lf 12416524441) (lf 9371954894725486215220) (lf 12416524441) (lf 12416524441)) (node (lf 6510321697) (lf 693629112224530440) (lf 6510321697) (lf 6510321697)) (node (lf 70927023824991) (lf 8707854079378573721626) (lf 70927023824991) (lf 70927023824991))) (node (node (lf 4362346527) (lf 1116987275789402136) (lf 4362346527) (lf 4362346527)) (node (lf 1581121) (lf 891811141637423112) (lf 1581121) (lf 1581121)) (node (lf 16711999717) (lf 9445669789237164769288) (lf 16711999717) (lf 16711999717)) (node (lf 9482770506746634698944) (lf 8191246171619522560036) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 1122437) (lf 3195229) (lf 8191291226307494019142) (lf 1122437)) (node (lf 10994736874783047434250) (lf 1080958479844114472) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14698586323) (lf 1071955128343183392) (lf 14698586323) (lf 14698586323)) (node (lf 16175194349) (lf 9445669791436188024844) (lf 16175194349) (lf 16175194349))) (node (node (lf 114910844559501) (lf 864783491727163403) (lf 114910844559501) (lf 114910844559501)) (node (lf 1482805) (lf 1135012670757371968) (lf 1482805) (lf 1482805)) (node (lf 8389369941) (lf 1062963873282097232) (lf 8389369941) (lf 8389369941)) (node (lf 2039929) (lf 8707863083279293595668) (lf 2039929) (lf 2039929))) (node (node (lf 120409073901723) (lf 1080969473349779520) (lf 120409073901723) (lf 120409073901723)) (node (lf 1126004372998078618) (lf 9150593972437638709312) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 141302345474209) (lf 8117288043145546956808) (lf 141302345474209) (lf 141302345474209)) (node (lf 9445881521099733975230) (lf 1071944679626719264) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1008894837821472912) (lf 9150422813661565763608) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 106115557171377) (lf 98415686270988) (lf 106115557171377) (lf 106115557171377)) (node (lf 7449976939) (lf 7674512144379207122956) (lf 7449976939) (lf 7449976939)) (node (lf 3293453) (lf 999902477677985834) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13355901063) (lf 3539303) (lf 8781641085360360095824) (lf 13355901063)) (node (lf 1062952877965025420) (lf 7084387486198430908456) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 122609976533143) (lf 135803645329450) (lf 122609976533143) (lf 122609976533143)) (node (lf 17248952529) (lf 8117261028144852451348) (lf 17248952529) (lf 17248952529))) (node (node (lf 5704458261) (lf 1135030259721961539) (lf 5704458261) (lf 5704458261)) (node (lf 516153) (lf 1117015864433901664) (lf 516153) (lf 516153)) (node (lf 69825364353055) (lf 1071986465699643500) (lf 69825364353055) (lf 69825364353055)) (node (lf 16846250171) (lf 7674584209669826576410) (lf 16846250171) (lf 16846250171))) (node (node (lf 2214764557) (lf 1144046256412147824) (lf 2214764557) (lf 2214764557)) (node (lf 139100906021045) (lf 9150666042126304673878) (lf 139100906021045) (lf 139100906021045)) (node (lf 1053968771944571042) (lf 846751500763217928) (lf 1053968771944571042) (lf 1053968771944571042)) (node (lf 70926889590849) (lf 7674737335355692335136) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 10773348927599102173218) (lf 9371909843336049639448) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 680003) (lf 806229005626982420) (lf 680003) (lf 680003)) (node (lf 1639378441600868452) (lf 6493974566855176880140) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3162411) (lf 7674692308155511570480) (lf 3162411) (lf 3162411)))) (node (node (node (lf 221195) (lf 3539313) (lf 221195) (lf 221195)) (node (lf 35737416622121) (lf 9150548923247225389096) (lf 35737416622121) (lf 35737416622121)) (node (lf 794709) (lf 1153019922709741616) (lf 794709) (lf 794709)) (node (lf 2023603) (lf 8781388850795878055956) (lf 2023603) (lf 2023603))) (node (node (lf 10671562903) (lf 1080947483117223960) (lf 10671562903) (lf 10671562903)) (node (lf 2023575) (lf 9150593962542034059310) (lf 2023575) (lf 2023575)) (node (lf 1144037465621479582) (lf 9445363544462503018504) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 141304224719069) (lf 8191201130125690634266) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10551960982613777399830) (lf 6641584554839210524696) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4228341807) (lf 9372081028500401651824) (lf 4228341807) (lf 4228341807)) (node (lf 1876133) (lf 7674692286165279014920) (lf 1876133) (lf 1876133)) (node (lf 141304358904033) (lf 8781650066171335786528) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 8412526040113757855876) (lf 9372080980121890029592) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 663623) (lf 806232304564568090) (lf 663623) (lf 663623)) (node (lf 69826572574767) (lf 891789696731267084) (lf 69826572574767) (lf 69826572574767)) (node (lf 3424565) (lf 8191345257408394657840) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1335443) (lf 3408201) (lf 9445669817824467091516) (lf 1335443)) (node (lf 11879653543) (lf 9150593953745941037086) (lf 11879653543) (lf 11879653543)) (node (lf 1712209) (lf 792721503333777440) (lf 1712209) (lf 1712209)) (node (lf 1974385) (lf 8781496932788888633356) (lf 1974385) (lf 1974385))) (node (node (lf 14026940557) (lf 3211649) (lf 14026940557) (lf 14026940557)) (node (lf 8855301943827497320616) (lf 1080962878159061044) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 16846151899) (lf 999907980940656710) (lf 16846151899) (lf 16846151899)) (node (lf 16980549845) (lf 8117459186528457113620) (lf 16980549845) (lf 16980549845))) (node (node (lf 101715094446217) (lf 136350985748600) (lf 101715094446217) (lf 101715094446217)) (node (lf 1531963) (lf 8412580091001303466042) (lf 1531963) (lf 1531963)) (node (lf 8657838161) (lf 7674539163777948139528) (lf 8657838161) (lf 8657838161)) (node (lf 115457138711701987074490430) (lf 9445732849527552720922) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 6509830169) (lf 8264925054926368129048) (lf 6509830169) (lf 6509830169)) (node (lf 35737953509409) (lf 990890333439754248) (lf 35737953509409) (lf 35737953509409)) (node (lf 16711999657) (lf 9445723832432693313544) (lf 16711999657) (lf 16711999657)) (node (lf 3293443) (lf 8191291207615796346916) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11074183301) (lf 3162463) (lf 8191345269503022563398) (lf 11074183301)) (node (lf 97318390243469) (lf 7084333443002902364200) (lf 97318390243469) (lf 97318390243469)) (node (lf 1744981) (lf 891811143516471332) (lf 1744981) (lf 1744981)) (node (lf 17248952559) (lf 9445723834631716569100) (lf 17248952559) (lf 17248952559))) (node (node (lf 7674638256168252833928) (lf 1134999473395925003) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 93091568007182266614972436) (lf 1080980470345105492) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 139103053766869) (lf 1153035865829670992) (lf 139103053766869) (lf 139103053766869)) (node (lf 1153058410315284664) (lf 9445804903823055896596) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 119859250946194) (lf 1080980468466057300) (lf 119859250946194) (lf 119859250946194)) (node (lf 68723839311931) (lf 9298239982621621616704) (lf 68723839311931) (lf 68723839311931)) (node (lf 1153045214564941984) (lf 9445453616455050592264) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 70927023841401) (lf 8117360113933724549152) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 1008911880453030032) (lf 8265006119719660945432) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 141300197728417) (lf 846775145632071692) (lf 141300197728417) (lf 141300197728417)) (node (lf 16040960235) (lf 8781316788803793485836) (lf 16040960235) (lf 16040960235)) (node (lf 3490077) (lf 990900775847247914) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9740061028098481635332) (lf 3260781) (lf 9445732879214366670928) (lf 9740061028098481635332)) (node (lf 26941189349415) (lf 9150422822457658785832) (lf 26941189349415) (lf 26941189349415)) (node (lf 1108007568553853078) (lf 140749501890602) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9445818464107209818288) (lf 6936696429023057936404) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 117110136283283) (lf 1144052852273938499) (lf 117110136283283) (lf 117110136283283)) (node (lf 1564857) (lf 1135039059036438640) (lf 1564857) (lf 1564857)) (node (lf 105785658228184424395685918) (lf 5682227753418909384712) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 68727732019293) (lf 936833390257455130) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 6241394701) (lf 6198817661073102192664) (lf 6241394701) (lf 6241394701)) (node (lf 139101174472877) (lf 9150621011627589025888) (lf 139101174472877) (lf 139101174472877)) (node (lf 1603340847750594596) (lf 999873890375516168) (lf 1603340847750594596) (lf 1603340847750594596)) (node (lf 70926621089889) (lf 8781541979780278698016) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 125905692565667) (lf 9150593950447406153752) (lf 125905692565667) (lf 125905692565667)) (node (lf 1736836) (lf 806241100255068180) (lf 1736836) (lf 1736836)) (node (lf 139104127639725) (lf 8117288045344570212364) (lf 139104127639725) (lf 139104127639725)) (node (lf 3326251) (lf 9445579739234849751088) (lf 3326251) (lf 3326251)))) (node (node (node (lf 9664831620) (lf 3375481) (lf 9664831620) (lf 9664831620)) (node (lf 11216124835161333678120) (lf 9298167911833444024360) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 696345) (lf 1112497972228702268) (lf 696345) (lf 696345)) (node (lf 1859763) (lf 6936768486617095995412) (lf 1859763) (lf 1859763))) (node (node (lf 10671546503) (lf 94568604368926) (lf 10671546503) (lf 10671546503)) (node (lf 3825639449) (lf 9150620984139798331438) (lf 3825639449) (lf 3825639449)) (node (lf 6510338141) (lf 666607514460258312) (lf 6510338141) (lf 6510338141)) (node (lf 141304224522429) (lf 7674737332057157451802) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 122606352326811) (lf 8264898033328603856920) (lf 122606352326811) (lf 122606352326811)) (node (lf 8523341871) (lf 1112466082901360648) (lf 8523341871) (lf 8523341871)) (node (lf 1892455) (lf 8781496930589865377800) (lf 1892455) (lf 1892455)) (node (lf 141304224751841) (lf 936838887815594020) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 6912598055) (lf 8264925058224903012382) (lf 6912598055) (lf 6912598055)) (node (lf 180325276237832) (lf 806241100657721370) (lf 180325276237832) (lf 180325276237832)) (node (lf 110621361578709332567638062) (lf 1062926485121482764) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (node (lf 3424567) (lf 8707863098672456384560) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 548869) (lf 3391803) (lf 9445804919216218685488) (lf 548869)) (node (lf 11745419399) (lf 8855247890182446678046) (lf 11745419399) (lf 11745419399)) (node (lf 876611) (lf 936847139119169562) (lf 876611) (lf 876611)) (node (lf 140203907735783) (lf 7674638245168773726220) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 11745239175) (lf 3187075) (lf 11745239175) (lf 11745239175)) (node (lf 97318524526737) (lf 9372026945722454507560) (lf 97318524526737) (lf 97318524526737)) (node (lf 991257) (lf 999902483382517820) (lf 991257) (lf 991257)) (node (lf 8121131109) (lf 8707655917696434176020) (lf 8121131109) (lf 8121131109))) (node (node (lf 1677910025) (lf 963862688898400296) (lf 1677910025) (lf 1677910025)) (node (lf 12953526453) (lf 7822284277342989189172) (lf 12953526453) (lf 12953526453)) (node (lf 8657838175) (lf 8117233999950018412552) (lf 8657838175) (lf 8657838175)) (node (lf 9445872513900345131228) (lf 9445624763136495632410) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12819095707) (lf 810742501127651352) (lf 12819095707) (lf 12819095707)) (node (lf 12819325103) (lf 806232303356608520) (lf 12819325103) (lf 12819325103)) (node (lf 15504007367) (lf 8707754990291166740488) (lf 15504007367) (lf 15504007367)) (node (lf 141303956250849) (lf 8191147092427720228900) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 2483101701) (lf 3293515) (lf 8707863105269526151228) (lf 2483101701)) (node (lf 12416524453) (lf 9150666011339979096094) (lf 12416524453) (lf 12416524453)) (node (lf 132506252353681) (lf 936847139521822752) (lf 132506252353681) (lf 132506252353681)) (node (lf 70926084202545) (lf 8707754992490189996044) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 14027071633) (lf 131951059927107) (lf 14027071633) (lf 14027071633)) (node (lf 1466419) (lf 1135009372222488634) (lf 1466419) (lf 1466419)) (node (lf 1810525) (lf 1112519963132674118) (lf 1810525) (lf 1810525)) (node (lf 991351) (lf 8117504222524730900500) (lf 991351) (lf 991351))) (node (node (lf 828746454143238280) (lf 1080959577745129518) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 94905178115550791936065562) (lf 9298167921729048674362) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 141302345490653) (lf 9445426594857286320136) (lf 141302345490653) (lf 141302345490653)) (node (lf 141304358887615) (lf 8707601881097975398432) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 106113677910161) (lf 8412526029114077249560) (lf 106113677910161) (lf 106113677910161)) (node (lf 96718788228421268288241696) (lf 1112519958971924488) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 136355549855972) (lf 9445795890026731372552) (lf 136355549855972) (lf 136355549855972)) (node (lf 3211529) (lf 8781641061171104284708) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1122439) (lf 3514795) (lf 8781650087062056714310) (lf 1122439)) (node (lf 103915460010125) (lf 6862999535715749363752) (lf 103915460010125) (lf 103915460010125)) (node (lf 14832803989) (lf 1062947929356861476) (lf 14832803989) (lf 14832803989)) (node (lf 132507191877809) (lf 9445795892225754628108) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14161191059) (lf 123156845822019) (lf 14161191059) (lf 14161191059)) (node (lf 134702591025317) (lf 1026938374328189014) (lf 134702591025317) (lf 134702591025317)) (node (lf 138553297944788) (lf 1071977669606621276) (lf 138553297944788) (lf 138553297944788)) (node (lf 17114833147) (lf 7305631313796454940698) (lf 17114833147) (lf 17114833147))) (node (node (lf 6241394715) (lf 1080987065535823968) (lf 6241394715) (lf 6241394715)) (node (lf 68723839311925) (lf 8265105231896812109908) (lf 68723839311925) (lf 68723839311925)) (node (lf 106993846205060452603936802) (lf 7674584199774221926408) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 70927023808609) (lf 7305757417884556427296) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 11208532131) (lf 8265096191712208519192) (lf 11208532131) (lf 11208532131)) (node (lf 7121298999747529801888) (lf 936847138179645452) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1126030764565946594) (lf 7305604284502109274124) (lf 1126030764565946594) (lf 1126030764565946594)) (node (lf 3293473) (lf 1062963868517138474) (lf 3293473) (lf 3293473)))) (node (node (node (lf 6198790635083801870468) (lf 3260783) (lf 8781650099156684619868) (lf 6198790635083801870468)) (node (lf 12819243183) (lf 9150449844055423057960) (lf 12819243183) (lf 12819243183)) (node (lf 5839167513) (lf 990890336124108848) (lf 5839167513) (lf 5839167513)) (node (lf 2056437) (lf 8707583860102396117012) (lf 2056437) (lf 2056437))) (node (node (lf 954862087250813074) (lf 810731505474502680) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1466535) (lf 8486313017503677579310) (lf 1466535) (lf 1466535)) (node (lf 123710025162911) (lf 6936606350433440595976) (lf 123710025162911) (lf 123710025162911)) (node (lf 68726792364093) (lf 8117360110635189665818) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 6241624077) (lf 8264852997332330070040) (lf 6241624077) (lf 6241624077)) (node (lf 1135012671898730668) (lf 9298276029010826690656) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 15369789605) (lf 7674638242969750470664) (lf 15369789605) (lf 15369789605)) (node (lf 116061638510497148122693696) (lf 8781587015776552484896) (lf 116061638510497148122693696) (lf 116061638510497148122693696))) (node (node (lf 125906229502117) (lf 9298185917435860516888) (lf 125906229502117) (lf 125906229502117)) (node (lf 5839118407) (lf 1112503467102568468) (lf 5839118407) (lf 5839118407)) (node (lf 1135039063399416036) (lf 7305649320498383061004) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3211569) (lf 8781541988576371720240) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 548899) (lf 3277117) (lf 8707755018878469062716) (lf 548899)) (node (lf 26940786647049) (lf 8412553054010376405022) (lf 26940786647049) (lf 26940786647049)) (node (lf 1917146) (lf 1062947928685772826) (lf 1917146) (lf 1917146)) (node (lf 131407411994799) (lf 8781442889593360089100) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10604380294) (lf 3416479) (lf 10604380294) (lf 10604380294)) (node (lf 132504104607919) (lf 864786797510000686) (lf 132504104607919) (lf 132504104607919)) (node (lf 6241869851) (lf 1071960077420576828) (lf 6241869851) (lf 6241869851)) (node (lf 8389566517) (lf 7674692292762348781588) (lf 8389566517) (lf 8389566517))) (node (node (lf 2214797321) (lf 95669055520814) (lf 2214797321) (lf 2214797321)) (node (lf 12953526441) (lf 8855446060660679245876) (lf 12953526441) (lf 12953526441)) (node (lf 70925010329633) (lf 9445399573259522048008) (lf 70925010329633) (lf 70925010329633)) (node (lf 9335178535360133824700) (lf 8781587012478017601562) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 8191210140627843104918) (lf 1008900884732313624) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 17114325167) (lf 806241099449761800) (lf 17114325167) (lf 17114325167)) (node (lf 131407143297191) (lf 8191291192222633558024) (lf 131407143297191) (lf 131407143297191)) (node (lf 9482770506747171700960) (lf 9445579732637779984420) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 9463472261) (lf 3293521) (lf 9445795918614033694780) (lf 9463472261)) (node (lf 11879653513) (lf 783720904437121064) (lf 11879653513) (lf 11879653513)) (node (lf 131956429430928) (lf 999897534305124384) (lf 131956429430928) (lf 131956429430928)) (node (lf 62129722499121) (lf 8191291194421656813580) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 114908697043081) (lf 1080947480969371672) (lf 114908697043081) (lf 114908697043081)) (node (lf 1532083) (lf 1035933478955040832) (lf 1532083) (lf 1532083)) (node (lf 68725987057749) (lf 1112510068198965328) (lf 68725987057749) (lf 68725987057749)) (node (lf 2089207) (lf 9445669795834234535956) (lf 2089207) (lf 2089207))) (node (node (lf 3959676955) (lf 1008908580776837178) (lf 3959676955) (lf 3959676955)) (node (lf 855787295844221082) (lf 8265105220901695832128) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 141302345490593) (lf 6936696422425988169736) (lf 141302345490593) (lf 141302345490593)) (node (lf 140203773386943) (lf 990879885126090784) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 123708011454617) (lf 8264979098121896673304) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115691323553) (lf 1112473779751305228) (lf 106115691323553) (lf 106115691323553)) (node (lf 136355549855912) (lf 6493920523659648335884) (lf 136355549855912) (lf 136355549855912)) (node (lf 3195149) (lf 990888681219162154) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1237127) (lf 3408231) (lf 9445804931310846591046) (lf 1237127)) (node (lf 846773498580074636) (lf 9150395800859894513704) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1761367) (lf 103366105989162) (lf 1761367) (lf 1761367)) (node (lf 141303419347153) (lf 6936669407425293664276) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1220629) (lf 1008901980485607470) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424759956) (lf 1144031964640034902) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 69825498701911) (lf 1071978769118249054) (lf 69825498701911) (lf 69825498701911)) (node (lf 17114816747) (lf 8707583863400931000346) (lf 17114816747) (lf 17114816747))) (node (node (lf 4093861901) (lf 1135033559599251558) (lf 4093861901) (lf 4093861901)) (node (lf 106115557187757) (lf 9150666041026793046100) (lf 106115557187757) (lf 106115557187757)) (node (lf 15772475619) (lf 8781388844198808289288) (lf 15772475619) (lf 15772475619)) (node (lf 70927023611969) (lf 8707709967489032486944) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 1351717) (lf 8855401009271242670104) (lf 1351717) (lf 1351717)) (node (lf 9445602264933327044768) (lf 1062947927746248716) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1639371844329750628) (lf 8781343810401557757964) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3326245) (lf 1062970465587003434) (lf 3326245) (lf 3326245)))) (node (node (node (lf 756688309946753158) (lf 3375473) (lf 9445795937305731367006) (lf 756688309946753158)) (node (lf 16040583343) (lf 8265096200508301541416) (lf 16040583343) (lf 16040583343)) (node (lf 991319) (lf 1062947930162167856) (lf 991319) (lf 991319)) (node (lf 2056439) (lf 7305649324896429572116) (lf 2056439) (lf 2056439))) (node (node (lf 2080579607) (lf 963853892805378072) (lf 2080579607) (lf 2080579607)) (node (lf 2023615) (lf 9371810776238875213870) (lf 2023615) (lf 2023615)) (node (lf 140202699579551) (lf 8190984947447971807240) (lf 140202699579551) (lf 140202699579551)) (node (lf 141304224768221) (lf 7305757414586021543962) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 52229017165851) (lf 9150296712871999160344) (lf 52229017165851) (lf 52229017165851)) (node (lf 4362592303) (lf 9298276032309361573990) (lf 4362592303) (lf 4362592303)) (node (lf 15906676901) (lf 8781442887394336833544) (lf 15906676901) (lf 15906676901)) (node (lf 141304358969585) (lf 8781641058972081029152) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 8412490009117514285188) (lf 9298239960631389061144) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15436669062) (lf 1112518860265586708) (lf 15436669062) (lf 15436669062)) (node (lf 1135039063399366828) (lf 8707601870102859120652) (lf 1135039063399366828) (lf 1135039063399366828)) (node (lf 3326257) (lf 8707800048277673082928) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 1335429) (lf 3440961) (lf 8191291220809935880252) (lf 1335429)) (node (lf 97318121824421) (lf 8412724190796216795166) (lf 97318121824421) (lf 97318121824421)) (node (lf 6375989319) (lf 806234503990509600) (lf 6375989319) (lf 6375989319)) (node (lf 1144046262788374702) (lf 8117414146134136815628) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 9731940489) (lf 3383707) (lf 9731940489) (lf 9731940489)) (node (lf 132504104607913) (lf 864790096044884020) (lf 132504104607913) (lf 132504104607913)) (node (lf 16846135515) (lf 1112503470458011718) (lf 16846135515) (lf 16846135515)) (node (lf 16712114389) (lf 8781496937186935144468) (lf 16712114389) (lf 16712114389))) (node (node (lf 88520954929289) (lf 117659288076374) (lf 88520954929289) (lf 88520954929289)) (node (lf 16711622825) (lf 9150620987438333214772) (lf 16711622825) (lf 16711622825)) (node (lf 70925010313297) (lf 6493947543058389352456) (lf 70925010313297) (lf 70925010313297)) (node (lf 70927023726687) (lf 8781641055673546145818) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 6509830175) (lf 1144008873553674264) (lf 6509830175) (lf 6509830175)) (node (lf 35738221944865) (lf 1112497968739041288) (lf 35738221944865) (lf 35738221944865)) (node (lf 15504023721) (lf 8191345235418162102280) (lf 15504023721) (lf 15504023721)) (node (lf 9482770504547611443392) (lf 8707755005684329529380) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 10000375941) (lf 3277149) (lf 8707800060372300988486) (lf 10000375941)) (node (lf 10994736881380318601226) (lf 1135001675372658728) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 14698602707) (lf 98417296883748) (lf 14698602707) (lf 14698602707)) (node (lf 141303419363565) (lf 8191345237617185357836) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 97317584773257) (lf 864783491928686632) (lf 97317584773257) (lf 97317584773257)) (node (lf 33538661720085) (lf 1144019870012129344) (lf 33538661720085) (lf 33538661720085)) (node (lf 12839492374438441861204) (lf 1112518864292118608) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 13872528070710259515448) (lf 8781650059574266019860) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 102265185853586) (lf 1116998270368809024) (lf 102265185853586) (lf 102265185853586)) (node (lf 1548349) (lf 9298167925027583557696) (lf 1548349) (lf 1548349)) (node (lf 141302345375905) (lf 8191075019440519381000) (lf 141302345375905) (lf 141302345375905)) (node (lf 9445881518900173848766) (lf 6936768493214165762080) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 1008911880453079192) (lf 9297996766251510611992) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 106115557171361) (lf 135799081615372) (lf 106115557171361) (lf 106115557171361)) (node (lf 8255283307) (lf 8117234002149041668108) (lf 8255283307) (lf 8255283307)) (node (lf 3326221) (lf 1062952873400696874) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13356032135) (lf 3178861) (lf 9445723872015111913552) (lf 13356032135)) (node (lf 1062952877763625100) (lf 7822257249148155150376) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1108007568553951430) (lf 120958292295722) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 17248952497) (lf 8781343814799604269076) (lf 17248952497) (lf 17248952497))) (node (node (lf 5704687637) (lf 1144037459110920259) (lf 5704687637) (lf 5704687637)) (node (lf 466983) (lf 1135030262943416416) (lf 466983) (lf 466983)) (node (lf 105785658228184424664186958) (lf 1153051258992459884) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 16846119099) (lf 8117306067439661121562) (lf 16846119099) (lf 16846119099))) (node (node (lf 4093911061) (lf 1135043455203901560) (lf 4093911061) (lf 4093911061)) (node (lf 139100906021037) (lf 9298239994716249522262) (lf 139100906021037) (lf 139100906021037)) (node (lf 1876069) (lf 891787497708011528) (lf 1876069) (lf 1876069)) (node (lf 70926889525345) (lf 8117459193125526880288) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 10773348921001831055364) (lf 8412724187497681911832) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 811075) (lf 806232304161914900) (lf 811075) (lf 811075)) (node (lf 139104396091627) (lf 6936696424625011425292) (lf 139104396091627) (lf 139104396091627)) (node (lf 3195179) (lf 8117414165925346115632) (lf 3195179) (lf 3195179)))) (node (node (node (lf 352267) (lf 3424627) (lf 352267) (lf 352267)) (node (lf 62125695688745) (lf 8486511172588747358248) (lf 62125695688745) (lf 62125695688745)) (node (lf 8120967253) (lf 1153057306105086000) (lf 8120967253) (lf 8120967253)) (node (lf 2056403) (lf 891794094777778196) (lf 2056403) (lf 2056403))) (node (node (lf 10268893319) (lf 1116976280136253464) (lf 10268893319) (lf 10268893319)) (node (lf 9076653869361316282518) (lf 9298167915131978907694) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1144037465621446814) (lf 5682263782215928414216) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 141304224719037) (lf 8707709964190497603610) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 88521357615255) (lf 6862945483724127797272) (lf 88521357615255) (lf 88521357615255)) (node (lf 4228341791) (lf 9372081032898448162936) (lf 4228341791) (lf 4228341791)) (node (lf 16443613413) (lf 8117414143935113560072) (lf 16443613413) (lf 16443613413)) (node (lf 141304358904001) (lf 9445732852826087604256) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 1368103) (lf 6641584558137745408030) (lf 1368103) (lf 1368103)) (node (lf 5436399625) (lf 1112477079225761818) (lf 5436399625) (lf 5436399625)) (node (lf 110621361578709332567834702) (lf 936825693676060684) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (node (lf 3506485) (lf 8707854091473201627184) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 89070240841860) (lf 3490121) (lf 8191345264005464424508) (lf 89070240841860)) (node (lf 11342766217) (lf 9298167906335885885470) (lf 11342766217) (lf 11342766217)) (node (lf 7583965263) (lf 846775146974248992) (lf 7583965263) (lf 7583965263)) (node (lf 70926084202605) (lf 9445579719443640451084) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 10805715081) (lf 3277185) (lf 10805715081) (lf 10805715081)) (node (lf 8855234388183685070992) (lf 1116991675178090548) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14967070875) (lf 1112511167039520838) (lf 14967070875) (lf 14967070875)) (node (lf 16980549813) (lf 8191246162823429537812) (lf 16980549813) (lf 16980549813))) (node (node (lf 101715631349897) (lf 138550009004156) (lf 101715631349897) (lf 101715631349897)) (node (lf 33539064422427) (lf 8412724206189379584058) (lf 33539064422427) (lf 33539064422427)) (node (lf 6510223393) (lf 8117261021547782684680) (lf 6510223393) (lf 6510223393)) (node (lf 115457101795695841518534718) (lf 9445795899922336022554) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 6510092321) (lf 6862999526919656341528) (lf 6510092321) (lf 6510092321)) (node (lf 70922862534705) (lf 1112510063367127048) (lf 70922862534705) (lf 70922862534705)) (node (lf 16712081637) (lf 8707863076682223829000) (lf 16712081637) (lf 16712081637)) (node (lf 3318163) (lf 8707800041680603316260) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1220741) (lf 3211615) (lf 8707854103567829532742) (lf 1220741)) (node (lf 130304007577765) (lf 8264925063722461151272) (lf 130304007577765) (lf 130304007577765)) (node (lf 14832804051) (lf 936847139790258212) (lf 14832804051) (lf 14832804051)) (node (lf 16175194321) (lf 8707863078881247084556) (lf 16175194321) (lf 16175194321))) (node (node (lf 1204243) (lf 1134999473396146216) (lf 1204243) (lf 1204243)) (node (lf 103916265447589) (lf 1117009267364134996) (lf 103916265447589) (lf 103916265447589)) (node (lf 139103322218709) (lf 1153057308252569680) (lf 139103322218709) (lf 139103322218709)) (node (lf 2056315) (lf 6051252716781923729434) (lf 2056315) (lf 2056315))) (node (node (lf 981886983952621714) (lf 1117009265485086804) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 4094124085) (lf 9372026958916594040896) (lf 4094124085) (lf 4094124085)) (node (lf 9445746397716005126304) (lf 738665108498317320) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 70927023841393) (lf 8191147090228696973344) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 1335331) (lf 8855301930079440338968) (lf 1335331) (lf 1335331)) (node (lf 106115288670369) (lf 891789696731340812) (lf 106115288670369) (lf 106115288670369)) (node (lf 15906726115) (lf 5903651734897633214476) (lf 15906726115) (lf 15906726115)) (node (lf 3359007) (lf 999907975236206634) (lf 3359007) (lf 3359007)))) (node (node (node (lf 84122371432583) (lf 3309933) (lf 8781713142954398154832) (lf 84122371432583)) (node (lf 34637904994347) (lf 9297996775047603634216) (lf 34637904994347) (lf 34637904994347)) (node (lf 9076798001593970114710) (lf 891811144321777712) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1007733) (lf 7305631310497920057364) (lf 1007733) (lf 1007733))) (node (node (lf 117108257235077) (lf 711652313672171544) (lf 117108257235077) (lf 117108257235077)) (node (lf 1515687) (lf 1144046258291196016) (lf 1515687) (lf 1515687)) (node (lf 123710025195735) (lf 5903588682303826657288) (lf 123710025195735) (lf 123710025195735)) (node (lf 70926889492573) (lf 990876586591207450) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 6241624097) (lf 6641539518842936737816) (lf 6241624097) (lf 6241624097)) (node (lf 139100905971885) (lf 9298194964217533874272) (lf 139100905971885) (lf 139100905971885)) (node (lf 1603345245797105700) (lf 1062924286098227208) (lf 1603345245797105700) (lf 1603345245797105700)) (node (lf 70926621089857) (lf 9445624766435030515744) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 125906229436579) (lf 9298167903037351002136) (lf 125906229436579) (lf 125906229436579)) (node (lf 1867908) (lf 846775146168942612) (lf 1867908) (lf 1867908)) (node (lf 139104396091621) (lf 8191075021639542636556) (lf 139104396091621) (lf 139104396091621)) (node (lf 3359023) (lf 7674737344151785357360) (lf 3359023) (lf 3359023)))) (node (node (node (lf 94567664820356) (lf 3408249) (lf 94567664820356) (lf 94567664820356)) (node (lf 1369155862660497448) (lf 9371954888128416448552) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 8120868889) (lf 936852088599216188) (lf 8120868889) (lf 8120868889)) (node (lf 1728691) (lf 7305703368091958116372) (lf 1728691) (lf 1728691))) (node (node (lf 14429708439) (lf 94569275457576) (lf 14429708439) (lf 14429708439)) (node (lf 8120639541) (lf 9298194936729743179822) (lf 8120639541) (lf 8120639541)) (node (lf 53332690051153) (lf 6493920521460625080328) (lf 53332690051153) (lf 53332690051153)) (node (lf 139104664527069) (lf 8117459189826991996954) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10805829783) (lf 8486258962213521129496) (lf 10805829783) (lf 10805829783)) (node (lf 12953575611) (lf 806225706286743560) (lf 12953575611) (lf 12953575611)) (node (lf 13208400242012121219110) (lf 9445579717244617195528) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 141304224751809) (lf 990882084149346340) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 11745435815) (lf 6862999530218191224862) (lf 11745435815) (lf 11745435815)) (node (lf 745551) (lf 846775146571595802) (lf 745551) (lf 745551)) (node (lf 110621361578709332299202606) (lf 1071933684510441484) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 3473719) (lf 8781650074967428808752) (lf 3473719) (lf 3473719)))))) (node (node (node (node (node (lf 286727) (lf 3440955) (lf 7674737350748855124028) (lf 286727)) (node (lf 15503581351) (lf 9150395795362336374814) (lf 15503581351) (lf 15503581351)) (node (lf 876635) (lf 1112503467505221658) (lf 876635) (lf 876635)) (node (lf 132507192058031) (lf 8117360102938608271372) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 11745353873) (lf 3219847) (lf 11745353873) (lf 11745353873)) (node (lf 132503030849709) (lf 9298275998224501112872) (lf 132503030849709) (lf 132503030849709)) (node (lf 1794139) (lf 1112511166368432188) (lf 1794139) (lf 1794139)) (node (lf 8121131061) (lf 8781442893991406600212) (lf 8121131061) (lf 8121131061))) (node (node (lf 18143619751945) (lf 1008898685172187176) (lf 18143619751945) (lf 18143619751945)) (node (lf 12416622761) (lf 8265006135112823734324) (lf 12416622761) (lf 12416622761)) (node (lf 6510338081) (lf 8191020976244990836744) (lf 6510338081) (lf 6510338081)) (node (lf 9445872513900345131196) (lf 8117504225823265783834) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 14966579355) (lf 864785696656195608) (lf 14966579355) (lf 14966579355)) (node (lf 12819325087) (lf 1112477078017802248) (lf 12819325087) (lf 12819325087)) (node (lf 16040911047) (lf 8781541966586139164680) (lf 16040911047) (lf 16040911047)) (node (lf 141303956250817) (lf 7674692301558441803812) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 1409392645) (lf 3342667) (lf 8781650081564498575420) (lf 1409392645)) (node (lf 11342749833) (lf 9298239963929923944478) (lf 11342749833) (lf 11342749833)) (node (lf 16107962577) (lf 936836691409895456) (lf 16107962577) (lf 16107962577)) (node (lf 62129856716849) (lf 8781541968785162420236) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14027202705) (lf 139647641436227) (lf 14027202705) (lf 14027202705)) (node (lf 434227) (lf 954868685662224448) (lf 434227) (lf 434227)) (node (lf 68725987057755) (lf 1153030368271532102) (lf 68725987057755) (lf 68725987057755)) (node (lf 1040503) (lf 8191291198819703324692) (lf 1040503) (lf 1040503))) (node (node (lf 828750302635278472) (lf 1144009972528431150) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 105016045559963) (lf 9371954898024021098554) (lf 105016045559963) (lf 105016045559963)) (node (lf 123710025212065) (lf 6051252706886319079432) (lf 123710025212065) (lf 123710025212065)) (node (lf 141304358756543) (lf 8781388857392947822624) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 123705863954577) (lf 8486313005409049673752) (lf 123705863954577) (lf 123705863954577)) (node (lf 106115691421873) (lf 1153019920025387016) (lf 106115691421873) (lf 106115691421873)) (node (lf 1117024664420122792) (lf 9445804897225986129928) (lf 1117024664420122792) (lf 1117024664420122792)) (node (lf 3227913) (lf 8707863092075386617892) (lf 3227913) (lf 3227913)))) (node (node (node (lf 10134560903) (lf 3342691) (lf 9445732873716808532038) (lf 10134560903)) (node (lf 130304812884133) (lf 7084360464600666636328) (lf 130304812884133) (lf 130304812884133)) (node (lf 134705007206549) (lf 1071955128611618852) (lf 134705007206549) (lf 134705007206549)) (node (lf 17248952557) (lf 9445804899425009385484) (lf 17248952557) (lf 17248952557))) (node (node (lf 10403111059) (lf 131952938975243) (lf 10403111059) (lf 10403111059)) (node (lf 103915996881045) (lf 1080981569856733270) (lf 103915996881045) (lf 103915996881045)) (node (lf 138553499295956) (lf 1153042462899437660) (lf 138553499295956) (lf 138553499295956)) (node (lf 16980599019) (lf 7674566195271317061658) (lf 16980599019) (lf 16980599019))) (node (node (lf 1812111373) (lf 1117015862554853472) (lf 1812111373) (lf 1812111373)) (node (lf 8389140541) (lf 9150548947436481200212) (lf 8389140541) (lf 8389140541)) (node (lf 15504023779) (lf 8117306057544056471560) (lf 15504023779) (lf 15504023779)) (node (lf 70927023808577) (lf 7674692299359418548256) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 15235063971) (lf 8855392002071987912728) (lf 15235063971) (lf 15235063971)) (node (lf 9445602264933595545776) (lf 1112503466565697548) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1941613) (lf 7674539165976971395084) (lf 1941613) (lf 1941613)) (node (lf 3195173) (lf 1071971067906097194) (lf 3195173) (lf 3195173)))) (node (node (node (lf 684626317392527492) (lf 3285391) (lf 9445732885811436437596) (lf 684626317392527492)) (node (lf 131404458762415) (lf 9298023796645367906344) (lf 131404458762415) (lf 131404458762415)) (node (lf 794711) (lf 1112510066051481648) (lf 794711) (lf 794711)) (node (lf 2007267) (lf 8781370836397368541204) (lf 2007267) (lf 2007267))) (node (node (lf 7822230218758660702340) (lf 837753103238774808) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1466519) (lf 8264979110216524578862) (lf 1466519) (lf 1466519)) (node (lf 140202699612375) (lf 7305541231908302716936) (lf 140202699612375) (lf 140202699612375)) (node (lf 114852675792889672658288700) (lf 8191147086930162090010) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10478164998020239933460) (lf 8412426949922274918424) (lf 10478164998020239933460) (lf 10478164998020239933460)) (node (lf 1135011022429913260) (lf 9372063005305799114848) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 15369789605) (lf 8117360100739585015816) (lf 15369789605) (lf 15369789605)) (node (lf 141304359002353) (lf 9445669802431304302624) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 125906229436549) (lf 9150620972045170425880) (lf 125906229436549) (lf 125906229436549)) (node (lf 127008023044231) (lf 990890334245060628) (lf 127008023044231) (lf 127008023044231)) (node (lf 1080994218402152620) (lf 7674584201973245181964) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3244337) (lf 9445624775231123537968) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3350935) (lf 8781541995173441486908) (lf 77978150488493595035746308)) (node (lf 31338833158153) (lf 9150422816960100646942) (lf 31338833158153) (lf 31338833158153)) (node (lf 5436465223) (lf 1112518860668239898) (lf 5436465223) (lf 5436465223)) (node (lf 140203773485231) (lf 9445525676248111906828) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 11678122118) (lf 3441021) (lf 11678122118) (lf 11678122118)) (node (lf 132503030849681) (lf 1008901985586118702) (lf 132503030849681) (lf 132503030849681)) (node (lf 6376087579) (lf 1153024870713393212) (lf 6376087579) (lf 6376087579)) (node (lf 7852564533) (lf 8117414150532183326740) (lf 7852564533) (lf 7852564533))) (node (node (lf 3825410057) (lf 98967590404148) (lf 3825410057) (lf 3825410057)) (node (lf 12953526425) (lf 9150593965840568942644) (lf 12953526425) (lf 12953526425)) (node (lf 6510321745) (lf 5903651732698609958920) (lf 6510321745) (lf 6510321745)) (node (lf 9445872510601273245884) (lf 9445669799132769419290) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1318945) (lf 1026915283241828376) (lf 1318945) (lf 1318945)) (node (lf 17114325151) (lf 1112485874110955528) (lf 17114325151) (lf 17114325151)) (node (lf 9076870067985174806694) (lf 8707800026287440527368) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 9482770506747171700928) (lf 7674737337554715590692) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 10000343173) (lf 3342673) (lf 9445804925813288452156) (lf 10000343173)) (node (lf 12416524425) (lf 864785697729937448) (lf 12416524425) (lf 12416524425)) (node (lf 131956429430928) (lf 1062947929088426016) (lf 131956429430928) (lf 131956429430928)) (node (lf 70926083956785) (lf 8707800028486463782924) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 97317584773261) (lf 810740295393411083) (lf 97317584773261) (lf 97317584773261)) (node (lf 1466531) (lf 1080969475228827712) (lf 1466531) (lf 1466531)) (node (lf 6510321749) (lf 999913478498795600) (lf 6510321749) (lf 6510321749)) (node (lf 2023655) (lf 8707854076080038838292) (lf 2023655) (lf 2023655))) (node (node (lf 6107389979) (lf 963875883037933632) (lf 6107389979) (lf 6107389979)) (node (lf 1126004373065261234) (lf 9150548936441364922432) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 141302345474257) (lf 7305631303900850290696) (lf 141302345474257) (lf 141302345474257)) (node (lf 9445881521099734106334) (lf 999887084515049504) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 123708011454609) (lf 8412553050711841521688) (lf 123708011454609) (lf 123708011454609)) (node (lf 141300197744817) (lf 806232303625043980) (lf 141300197744817) (lf 141300197744817)) (node (lf 136355549839528) (lf 6936642381429482881036) (lf 136355549839528) (lf 136355549839528)) (node (lf 3244301) (lf 891816085010481194) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1368199) (lf 3424615) (lf 8191345275000580702288) (lf 1368199)) (node (lf 1062952877965025444) (lf 9297969753449839362088) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 6376054855) (lf 108863664209962) (lf 6376054855) (lf 6376054855)) (node (lf 141303419347121) (lf 7305604288900155785236) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 3556941843) (lf 1080987063388209163) (lf 3556941843) (lf 3556941843)) (node (lf 9002839869819446395028) (lf 1035951071141085280) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332689936415) (lf 1153043562411065438) (lf 53332689936415) (lf 53332689936415)) (node (lf 17114816731) (lf 8781370839695903424538) (lf 17114816731) (lf 17114816731))) (node (node (lf 6241345549) (lf 1117024658647875696) (lf 6241345549) (lf 6241345549)) (node (lf 139101174472891) (lf 8855446079352376918102) (lf 139101174472891) (lf 139101174472891)) (node (lf 15504007331) (lf 9445471630853560107016) (lf 15504007331) (lf 15504007331)) (node (lf 70926889590897) (lf 8781496943784004911136) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 55528894308389) (lf 9150548914451132366872) (lf 55528894308389) (lf 55528894308389)) (node (lf 9445602263833815416992) (lf 1071955127001006092) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1639378441600868458) (lf 6051252709085342334988) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3375401) (lf 1071977664975962154) (lf 3375401) (lf 3375401)))) (node (node (node (lf 756688309946753156) (lf 3441009) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 1071961176731410598) (lf 9150539916047970631720) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 712729) (lf 1071955129416925232) (lf 712729) (lf 712729)) (node (lf 2023651) (lf 7674584206371291693076) (lf 2023651) (lf 2023651))) (node (node (lf 5838725143) (lf 1008889889079164952) (lf 5838725143) (lf 5838725143)) (node (lf 1368215) (lf 8486511175887282241582) (lf 1368215) (lf 1368215)) (node (lf 1144037465621479638) (lf 8707493781512778776584) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 141304224768189) (lf 7674692296060883664922) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 10551816850933027127318) (lf 9297870665461944008728) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 4362592287) (lf 9298276037806919712880) (lf 4362592287) (lf 4362592287)) (node (lf 2007269) (lf 9445525674049088651272) (lf 2007269) (lf 2007269)) (node (lf 141304358969569) (lf 9445723845626832846880) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 8412526037914533249156) (lf 9372026936926361485336) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 126458200121478) (lf 1071955127537877012) (lf 126458200121478) (lf 126458200121478)) (node (lf 1957999) (lf 8781388846397831544844) (lf 1957999) (lf 1957999)) (node (lf 3375413) (lf 8781587024572645507120) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1204359) (lf 3522881) (lf 8707800054874742849596) (lf 1204359)) (node (lf 11342766245) (lf 8486511167091189219358) (lf 11342766245) (lf 11342766245)) (node (lf 7449731143) (lf 792721498770374688) (lf 7449731143) (lf 7449731143)) (node (lf 1144046262788341934) (lf 8191201122429109239820) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 10805715085) (lf 3408255) (lf 10805715085) (lf 10805715085)) (node (lf 132504104607889) (lf 963869287847215156) (lf 132504104607889) (lf 132504104607889)) (node (lf 14832853147) (lf 990900781685899334) (lf 14832853147) (lf 14832853147)) (node (lf 16712114357) (lf 9445579723841686962196) (lf 16712114357) (lf 16712114357))) (node (node (lf 88520954912905) (lf 123156846215264) (lf 88520954912905) (lf 88520954912905)) (node (lf 16711622809) (lf 9150666023434607001652) (lf 16711622809) (lf 16711622809)) (node (lf 53332555735073) (lf 6936669400828223897608) (lf 53332555735073) (lf 53332555735073)) (node (lf 115457138711704186634747966) (lf 8707863086577828479002) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 35736342749209) (lf 6862972505321892069400) (lf 35736342749209) (lf 35736342749209)) (node (lf 70922862567473) (lf 936847137911209992) (lf 70922862567473) (lf 70922862567473)) (node (lf 16712081639) (lf 8707854069482969071624) (lf 16712081639) (lf 16712081639)) (node (lf 9482761497348356702400) (lf 8781541981979301953572) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 11074117765) (lf 3293533) (lf 8781587036667273412678) (lf 11074117765)) (node (lf 10994736881380117200906) (lf 1144008874627416104) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 14430134419) (lf 806241101328810020) (lf 14430134419) (lf 14430134419)) (node (lf 132507192107217) (lf 8707854071681992327180) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 114909770817673) (lf 1116985074618007563) (lf 114909770817673) (lf 114909770817673)) (node (lf 93091568025198314593337380) (lf 963886880033259604) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 123709890978005) (lf 1071971072536854608) (lf 123709890978005) (lf 123709890978005)) (node (lf 17249018101) (lf 9445732846229017837588) (lf 17249018101) (lf 17249018101))) (node (node (lf 119857371898002) (lf 1135012668878323776) (lf 119857371898002) (lf 119857371898002)) (node (lf 35738222026805) (lf 9371954901322555981888) (lf 35738222026805) (lf 35738222026805)) (node (lf 1153045214564942032) (lf 8707583853505326350344) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 9408965512754617893054) (lf 7305703374689027883040) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1008911880453079184) (lf 7822284261949826400280) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 106115557105825) (lf 806241099718197260) (lf 106115557105825) (lf 106115557105825)) (node (lf 7315742763) (lf 8191020978444014092300) (lf 7315742763) (lf 7315742763)) (node (lf 3195157) (lf 1153024867290284074) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1122313) (lf 3195245) (lf 8707863116264642429008) (lf 1122313)) (node (lf 8707709976289488437388) (lf 7896044225443127574568) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1108007568553951382) (lf 122057803939882) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16174948529) (lf 720657307058569236) (lf 16174948529) (lf 16174948529))) (node (node (lf 83418980840614172431630340) (lf 1117024657037197379) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 93696104730989123072213014) (lf 1144037462198173792) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 105784551419033653416149022) (lf 1153052358504087662) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 2072701) (lf 8707601877799440515098) (lf 2072701) (lf 2072701))) (node (node (lf 6241394709) (lf 1144050654458658936) (lf 6241394709) (lf 6241394709)) (node (lf 106115557138605) (lf 9372026971011221946454) (lf 106115557138605) (lf 106115557138605)) (node (lf 59930162520101) (lf 936823494652805128) (lf 59930162520101) (lf 59930162520101)) (node (lf 70926889525313) (lf 8191246169420499304480) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 10773348927598900822020) (lf 8486511163792654336024) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 15369674885) (lf 806234503185203220) (lf 15369674885) (lf 15369674885)) (node (lf 132507057873069) (lf 7305631306099873546252) (lf 132507057873069) (lf 132507057873069)) (node (lf 3244331) (lf 8191201142220318539824) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1155085) (lf 3539315) (lf 1155085) (lf 1155085)) (node (lf 62126769446959) (lf 8855446054063609479208) (lf 62126769446959) (lf 62126769446959)) (node (lf 6510256153) (lf 891816092325429308) (lf 6510256153) (lf 6510256153)) (node (lf 2056371) (lf 936830091722571796) (lf 2056371) (lf 2056371))) (node (node (lf 14429659287) (lf 1134990678645768216) (lf 14429659287) (lf 14429659287)) (node (lf 1515577) (lf 9371954891426951331886) (lf 1515577) (lf 1515577)) (node (lf 1144036915530088606) (lf 5903624711100845686792) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 141304224653533) (lf 8781496940485470027802) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10805829787) (lf 7822176175558769311768) (lf 10805829787) (lf 10805829787)) (node (lf 8523341883) (lf 108863664611398) (lf 8523341883) (lf 8523341883)) (node (lf 15906676901) (lf 8191201120230085984264) (lf 15906676901) (lf 15906676901)) (node (lf 141304358772929) (lf 8781713116566119088160) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 3154452519) (lf 8264898036627138740254) (lf 3154452519) (lf 3154452519)) (node (lf 581641) (lf 806234503587856410) (lf 581641) (lf 581641)) (node (lf 110621361578709332567834670) (lf 990868890009813004) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (node (lf 3522869) (lf 8781641067768174051376) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1089541) (lf 3162443) (lf 8707854098070271393852) (lf 1089541)) (node (lf 101716705222821) (lf 9150611968144450551838) (lf 101716705222821) (lf 101716705222821)) (node (lf 62128917192783) (lf 891811143248035872) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856946257) (lf 7674737324360576057356) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 11879456905) (lf 98965710725172) (lf 11879456905) (lf 11879456905)) (node (lf 8855301943827497320592) (lf 1135006073687605300) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14698569883) (lf 1062958375723958342) (lf 14698569883) (lf 14698569883)) (node (lf 16443547861) (lf 8707754996888236507156) (lf 16443547861) (lf 16443547861))) (node (node (lf 6789122479188201341064) (lf 139649520631934) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 67623924883483) (lf 8486511182484352008250) (lf 67623924883483) (lf 67623924883483)) (node (lf 8657838113) (lf 8191047997842755108872) (lf 8657838113) (lf 8657838113)) (node (lf 141304358985967) (lf 6493992592248802672672) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 10625756967207516225560) (lf 7084360455804573614104) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 70922862469153) (lf 1062947927477813256) (lf 70922862469153) (lf 70922862469153)) (node (lf 16175112361) (lf 8781650052977196253192) (lf 16175112361) (lf 16175112361)) (node (lf 3326211) (lf 8781587017975575740452) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1351813) (lf 3277151) (lf 8781641079862801956934) (lf 1351813)) (node (lf 103915728511117) (lf 9150368779262130241576) (lf 103915728511117) (lf 103915728511117)) (node (lf 121510330785941) (lf 1112503468176310308) (lf 121510330785941) (lf 121510330785941)) (node (lf 16175194289) (lf 8781650055176219508748) (lf 16175194289) (lf 16175194289))) (node (node (lf 1812111379) (lf 95669054890030) (lf 1812111379) (lf 1812111379)) (node (lf 103916265447573) (lf 1135023665873649748) (lf 103916265447573) (lf 103916265447573)) (node (lf 1135030266232520916) (lf 999920075568562268) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 8523849851) (lf 720660605593452570) (lf 8523849851) (lf 8523849851))) (node (node (lf 2214813717) (lf 1144030863249358932) (lf 2214813717) (lf 2214813717)) (node (lf 68723570860085) (lf 9298276011418640646208) (lf 68723570860085) (lf 68723570860085)) (node (lf 1153045214564843680) (lf 6493992579054663139336) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 70927023841377) (lf 8707655924293503942688) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 2885984291) (lf 9298023787849274884120) (lf 2885984291) (lf 2885984291)) (node (lf 141300197695665) (lf 891811141905858572) (lf 141300197695665) (lf 141300197695665)) (node (lf 16846266603) (lf 693631311247785996) (lf 16846266603) (lf 16846266603)) (node (lf 3440927) (lf 1062958370958917674) (lf 3440927) (lf 3440927)))) (node (node (node (lf 92919001325703) (lf 3342701) (lf 9445795929609149972560) (lf 92919001325703)) (node (lf 61026184060971) (lf 9371783751342576058408) (lf 61026184060971) (lf 61026184060971)) (node (lf 6510272597) (lf 1112497971423395888) (lf 6510272597) (lf 6510272597)) (node (lf 958563) (lf 7674566191972782178324) (lf 958563) (lf 958563))) (node (node (lf 117110136316053) (lf 756688309945958424) (lf 117110136316053) (lf 117110136316053)) (node (lf 1515671) (lf 1135043457082949752) (lf 1515671) (lf 1515671)) (node (lf 140202833862875) (lf 6051162634893771505672) (lf 140202833862875) (lf 140202833862875)) (node (lf 70926889492541) (lf 6936768489915630878746) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 4093812749) (lf 6862900447727854010392) (lf 4093812749) (lf 4093812749)) (node (lf 864795044787683500) (lf 9150666047623862812768) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 1603345246266892324) (lf 1071931485487185928) (lf 1603345246266892324) (lf 1603345246266892324)) (node (lf 70926620958785) (lf 8117504229121800667168) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 95119098552453) (lf 9371954879332323426328) (lf 95119098552453) (lf 95119098552453)) (node (lf 15302557828) (lf 891811142442729492) (lf 15302557828) (lf 15302557828)) (node (lf 132507057823917) (lf 8707583855704349605900) (lf 132507057823917) (lf 132507057823917)) (node (lf 3440943) (lf 8117459201921619902512) (lf 3440943) (lf 3440943)))) (node (node (node (lf 11543904397) (lf 3424633) (lf 11543904397) (lf 11543904397)) (node (lf 1369155863667154990) (lf 9298185926231953539112) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 991329) (lf 1112503469786923068) (lf 991329) (lf 991329)) (node (lf 9224480056518695862450) (lf 7674638249566820237332) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14429642887) (lf 783718703803252776) (lf 14429642887) (lf 14429642887)) (node (lf 8120705081) (lf 7084387492795500675124) (lf 8120705081) (lf 8120705081)) (node (lf 70925010329693) (lf 6936642379230459625480) (lf 70925010329693) (lf 70925010329693)) (node (lf 139104664527037) (lf 8191246166121964421146) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 12819112095) (lf 8855193843688383250456) (lf 12819112095) (lf 12819112095)) (node (lf 12953575599) (lf 1112470480947937288) (lf 12953575599) (lf 12953575599)) (node (lf 13208400238163494748198) (lf 7674737322161552801800) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 141304224686305) (lf 7305703376888051138596) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 15503532199) (lf 7084360459103108497438) (lf 15503532199) (lf 15503532199)) (node (lf 876623) (lf 846761400327438362) (lf 876623) (lf 876623)) (node (lf 132507192090855) (lf 1152998479011069964) (lf 132507192090855) (lf 132507192090855)) (node (lf 3506487) (lf 9445732861622180626480) (lf 3506487) (lf 3506487)))))))
set_option maxRecDepth 524288 in
private def p33398 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x464404b808d009e01348cb872309e6466e27a849923331ac422c5197994a328c8cac3b1036d4646209917d0e4613cc24e91911c4a059481e519388020ffc12c918b1f7d46468b78e2102a237128c7d16922fa460c8bf904322de388a8c1d04b22de38a28bed04922de389a8bcc41322c610448c1807722f60fe48be918522f1463620083ff04b23ca48c5c31d0469462624884f2a307106c1389183072a454444387e504fe09648c3c0910126011405d515187fe215c2e79150a30b360c6c38d8922ff1244391917ea30710442098f5d1eae3d6c8a287231eaa4606248917f8a4a13ca8becdd722f634ba8bbc527092213cc26084c30e5245ae34d8706a2c745ac1ff91630b9e215c44387e507f245ec6b8839704fe0964048809722ed45ee0228095011945de3f2839704fe09640488093012a00440268d2f22ee45e60ae8d80a2ef226c69785210eca1c445ca84111b06124427b8459087a0f6a8bac03922e715cc1ee516b87fe458c2e78857110e1f9420d83f922d645b46738d71229a05940a680271b023464680917181861c3a8b6c045013a02328b5d16d008a45ac049516f804245328b6c271017602448b5c25904fe0e5c1cf8f44a2c740341cb916b22c645a604b808d002245628b1d00d072e458c20890430e72106c13883cb1eb214848b4903d092245528b5d00d1c4a454444387e504fe0964049801702ca053481e870f1e0145467129151008a0564046809d1eb1458e8068411208645a481e852722c63d628b4d00d0822410c0a881631e023a7c8b3c0c322cb127409b5163a2c6056471251638072458603d809522bf0fe46c2515da0221c8c807515b87fe173c8215159812e01ea8abc3ff0b9e3d628aac4f31662454e889865aa2a31eb442b83ff0b9e3614712914f8042424a8a6c3ff2269452e35886ad09ed452635886ad09dd451e15981eea28b05946eb51438302061c76251418e4613ca89fc03300d544f60e68250a277081c1375135a26a424a89cc23905310ec61d883c105e944de15882af003944d683d85cea267143c28e8f68a2630474033512f863a2442896c8430fd544ae0c084f0a25344a489585030a1e419a895d12920aa13ec82d51298a0a146c288904ea24f449410e82f4a24b08bc08d806aa24700f422283daa24301a403383130245447e0be817f05e9447601983dca0df07e4837511ba0f6173242ec84310b9446601f83dea22f0c4c0935115881613c2889c6010819444607c84568ff31ab41c487f88e671ab4399510f86aa1b2c383510d818600722f9c6bf0d4e1cf42f98716865b0ab4196510b8c8210b2884c4410cfd441e2b585e4a20b06fc3e451038ca6109a880c653085943fe6e9814f1e7543f629384c2a1f715541f050f98f6a16dc4078827904e1022417c7b5101e20ba196c387065943de1c183c68d771aac35d50d5804e424a43cc0e108951e9e43c87a69127435444950f5910e215a847c6ab211d43ce18b908ea1e3056c7724323855204b419150ef85520c8a876c81121d7225444950e985d60f32873c0fd21cb10c422c50e38aaa0f723f9c8810fe5200e44a8802a1c3053c68745618ac219fa86fd0cf05711efe317862b0c4a4172181c2a906ea04b4352830301da1efa86ec3810799436e33a8708a1b30e3430945dd8d32177214ac30d07060a541e347fb8ad60f723dfc17105ae1fec3df47f782c637223d0c7a10fed0ae615382b8a1af1ab4362872ea1ab225443d50d3902a21fe440887e85a30aac16850d18d8a1c1a2eec5dd0e0d433e3f8887c9c9b052c6de48719c9a053c74748178f42205a428c87110a11fc644687f08ff31b4439947a38f461fe416b4e4982b63922866c67705e9432e2c482f4a1931a8416750c7829e050473042cb85560b2a167c2ab059d0c861548320a18b16dc2e750c38d8a1cc2860c0f1024911d64c98475131142fe07b812484130714104470f892e04da164c2ab05911c2e38786650e1542f6523833d14a542ee17f82fd148d42e635880f70862115a85bc2ad06590f3e34d870c8253199433a844a824304a416f812087970f3c16d83caa16b2cdc5b1875d16cd42ce59c8b6f0e822dc2858c445098142be0618136a15b00e403d4a7395561d1c56b43af877e0ebc17a4a71806a01ea537c03907b91f7e13082d70fbe1fee44087fa94db00e403e49c5938a0bac39a4a6b861a0c4c0dc423b847601f24e4c0f7024d271635684570cea1cba22fc9c51392273c22f89da88d311a45398a7908be29ba234c46914e2118c536446988d211d453549c59386272c23189c4938711a423a89c2a15714ac27a50a981fa13b41c784570cea1cca853c029212609f4852c7ad110e1f9283cc08d011e01a403380fd07160c4c83c50a380ea08ca850c8850fa520d64338834a13f1a6433f479d8f3a1f6284ec5bb0819426e08b80e08f97210c3e55099893219fa3eac8870fa9425e24e840c8f9300a43e49092a12b18f4215509380e201e2848c5b904be08ca847c6910d7542361168068a1170c3c1e650898c421732843c5b70b99421616b87ef112a1fe2841c58707d942063e988850f5541fe1138068a0fb045417a507b90ba210c3d947c983aa1ebc345c8790f9112b6256868b0dcd41e635781ff05e941de02583eca0eb081c2c7507381ee115a838c22b04360bd2837c5430af9) (ReplayFast.packedGroup 6 0xbd28bcd03b0dca410a751cf590dca3d52119c0590f8a32a4751818704663c167ac815d207908ce3728f551dfa0e541198e9d1dff011404a808e9d4701643e28ca922f6457c3728e9d87f23602119c25922f208ca3e2cca904e246dc654841100b21b5c7518f57072a3c140b581431dfe125c26184f90f8a067c0aa810d1d3a360c8dac09514e11f163e288430fd60a0410583f91b060114016809500d13c16208917b1e070fe46c14ea38826016436b8ea3030e062478186df1eb2050c7804f039e0645847ae81431e09460e826840ca2c312442928723097e451627790e58d624392826c5c30b8219fa781cf5b02863c0a751c4911952016436b8ea30dbe413409b801322c1413602c86d719523a8c36f83971e02460c049801122c13a8e248904d22fe3d740a181551e0a42bc751504d882612448268525098532a602c8ca922fa47842098411228a46d48f491cd239e060439191eb22da102c24e91c90042424c3d988430fb2059477e91d7046709641198fbaa3d706048a051e98dbe1b8481e51e1a06a1b94818514580b232a48be8159228945f671286e51c4145168a28f549953016465491e122fa40d470f86df207214cc8f1849723cf053477d517d8822410c36f90470a66478c24b917ca3cb111426351e38dae130a8f0c6d721fb124487e518f87620bd435c8796995332a48ef8411231e3d5a8efce1f02b23d4a8eec2c305e9476e2089042a3b3411481b84192065411620984112089475e31d8614a3ab18248e9c253155d474642a85cea1a312448bf90d109e5450629691408e5b1cb427951cf82ca40ea8e6ce2902ca41028e5c5310851472667381651b01471e3918614a38b1e4c27987950d92470e348870ca3831a6c33f51bf870e46f6365832ea317221c8c54e4f9ea6055472751b98c0610328c5c8570b9d08ce20083ff23150166138823300b246de04b919ea2a3025c8b481771df60524727ca711d31016611980591c9e4034708900722de45340528d71003e009c02291c11d15393e1198059237a46dc052915102ee45f420c91b9237e3714780916f229a057c68c801f1c9e01148e0c11700cd46fe0528151029a3884298863d085946e6713814d1e0545f6711814d1dfd45461198059236e02948de827122a245f404888870a6209643f291b9036d46de70f91b7029a45b40bb8efaa37b06048a8916d110e1f948db80a50a5602440db91bb84b246e61c9827ea36f40d470f916f1afd46d67138165207d45f6052916d236a10648be825312322474320870aa36b410c711916f1b0546ce05291b18a5610a28bed17d1b0d46ae368832ea287046417a867d08b108ce02c82710466450c8d79006a28708cc8a1805904e246c41ca91af02ba05540a183ff206640d48d38e99206246842e780350186125c0b5885710b604ec443886706361f0c406834b056646aa8d8cf53235f026c8cfc07b00fe00dc127423380b210041ff919f201a3844803916f229a173c6b8800310aa01140508885011e1f4c12c82331f5d467e8a183ff233e0e548ad815902aa05747118e251b6238842e780c30e1e125c42b885b02d604ec443886706361f0c3f2880d06960a0415991ab005e00ec67391ad841a37928d5c0e10206141c0cf519f9bae45140af8f55224639728abc045011d450e02c919f22863d14803809b14e201ec7458011027e02340c38eeca287467c02c9157030e469c04d8a712352450c0aa8e4ea353050c0a48e5ca34f3d4c0a18efaa2af467c02c9157028605540ae91a10136469604691a3802201ea8d0cefb1d3245c48185157a33e01647a991570136215c048888704b21f9413f83971eba194c294842ca33f32a47a28e110282054c0ad8eed1d1640248cec18722e132a68ce818722b632a4762519da33a375c8ad8155093a42bc6d8519d82b205940a6815f1eaa3b148b88e5ca32f0114050808e9f7b203c3da471b8a4e124485840598e36104402c818102ee402c77f8fbd029a388a7dec097029229c474e40598e3605ac2088fbd201640347a2818703123bb402c8d71028238448c9c02d012a01ea02cc3ff0b9e215c44387e50f8631ec209900f0822402c0a2813f20123a2c8c890110a420e7c02c51918e46124429284c112b213ba8c7c1591c453ef67de84111eae057481d8c9b0e36050c0aa8eff1d3a0614061849702760cbc369840ca31b18ec38f861480b3067c02c82809f7b0fe438d81871f7a0e548ad814307fe3c0468c85cf008a025442b808f110e09648c2c7e504fd460e12c919322f309fc8b1c7d3110a1f8a8adc159028637127dec71b22ae34bc8a18855008a22143e9918d011e0254654c14d1bad20ce443883292b310fc22c471b8826458c208871b20164044806900f18f645748bf900919523d148b6852d1ae213cc27a916f093225647084ca98822402c0a281571dda459c745471b8826458c208917922da1c6c6c18d87172a36248c2852d0e46360427984f502ca12646738959812e02344a6c04d08b11c6e8bc841108020ffc38d91912086456c8b7885510ae388c4428887012e1f4c3f2809104b209fc7de833904691c6e209841122c6463c1ff904d209632a438591830b9e025c42b809112a2221c12c86070c121f944a6895904fe09f40fc858106e21c6c44cc84f110222628c8c4130822458c8bc918f0a5a)) (q (ReplayFast.packedGroup 6 0xfdc6c746d98262016436c8c7b081e061c0a1815d1e0d31ee2078aad828605540ae8a8d9e0e459c75249598126005c09e480d87ee362a3e0c01903d91b660988059081e3d7c36c818702a23b1a36cc059081e04c42c0cf5f02a2058c76391671cbd0e4682781651c590d2e42287c084b70574715413184b61b6429f86d900b2160420781310696050c0aa8f0b233a3aa21a5c05904b6160436c8271079604c41ca84f9081e0ffc0a1834b02d6061c63c8f0f14e21b7c04a85cf1a36215c08688870f86067a1a5c15502860e542488059081e0ffc8a587d30dbe173c42b885b110e219c3f2889b101a1d9438884f7069631e438780c9018e11621a5c271006a256404082ab056609fc1a582590636024c1c8804f009a477412747d39d5a45c478747b99e1a45c47554131881e10041ff83fd1ec63d9c36f85cf10aa22143dc87d3151a2ab40b581871d8e04c400582371e552ab68bd83f71a61256601a827f04b2024c00b804d12b203a2546c49106363cac18e8ec71427061c09c46d980b2096c2c08415081e14947b081551d4e29c404a86b387ee36322c0c40f04662ab436c8159028605546e391711b65096e02c858118f6105420786b31ec2050c0aa825b1e123a9c24b803501861304040813b0d36443a359c2710796103c3598f63072a103c2488a8d14253a8e307840c8d67124413883cb081e1acc1ca8e8b030e42c463c4e8b84e2284e279915522a6284a359c49104e20f2c20b840f07fe3d9c7b286df072e173c42b88870fca226c35981871d8e103c0a484c1088a397a359c49109e61c443b186b3092213cc140820b081a444c3058b3b0b4e1a648684c7b8466103c2488aad18f605647174c7b881e31ec36cc1870db131ee1ca8271082e103c1ff918709e6096463d86df0b9e215c443918498f70f2c8ea9060955b37640a6815f1d8e467472f4a8d830e050c785458180b210542078a8d195e3d842c086ed028605547848ea7092e030c09d870f070e0cba546c417081e12443e28a8d155a1c8c8bf84ef030e0624358919118f3050c0aa8e50955b0e54556818702863c32556d1810ece1dac5988a13832a284a546c417081e30a47b2917f030e062476391910292397a119c415081e08ca36cc1590286371a2c0c40f082a3d8412dc1430986125c78442339c5a05647b041e18e461b6202cc0590466403412d81e10b02402436e9011129b14d4880458183c247f412d41e184b608cc806805903c2402436e90110b0238448f785292016106480786410bff026c21541e184b608cc7a280590dae09c48e7900b03c2026c5388e8b0bfe14bc80883cb02120e7c04d88e9024201148bd802d113303cc89045ff813610648078f4504e210b4320901107960e7c286893083c308cc7a28e112246054c74541df83be07841ee425b846631dc63d900d00b2401c208900b04b6402436e90110bfe2264296803907f235c4022917b012a062c0c48069224e448244cc5ff0466401c20984112016403402c825b20121b748ae9011201e31ec36b8899012e06048f5808d09ea12644a648998822402c209900f04e218ec36c47eb830e459a38ec857110e20aa36cc7930f1a0c441e2818b04da13cc20586148bff08cc806805904b6402436e9011200e10448058e110bfe14b42c045ff8466401c70884130822402c806805904b6402436e915d2022403c36b85ff030247ac8b6840b1ae2008484987b310861fac31d8793237618522ffce11201216060ad8f4484b708cc80384112016104c80780590dae09c4248825b236e3d143e2852520220f2c1cf8581081a180c77f90408b03401c49980952081096e11990070822402c2488413201e31e4806805904e23a8c292852720223d141e586d9073e474c20691130c0617fc1298faf151a2ab455a825b04ba160444c871c9d4708cc80384112016104c80780590dae3a8c7ae818122da41061fc8d709ebb404480382711e8a0f2c1cf852104a62aaa751d17f03124582119c0591eba47a411991fb1d46026c820904b0a5245e420c917d2091410611980591eba47ec751809b23d21b9482085292076106481f917d8c8210aa751d17d02ca45f48f490410a6a056475147b7910e1eda8fdc0591eba08cc8fd91e92206412a8fdc0591eba47a43729041220608ca880c0a52201475e17583c49ebb3d74119915b813642b27aec2331eba38948ad853102b23d628adcf5d23ae410c20c90491c4a327c650823300b21b5c8fa84971e0205048ad51f5a3ea12fa8f1c443087a41328add1fd1eb13d7611980590dbe456c298852f1eba0564714515b80b21b7c8eb823323fa47ec8f1849722b5480e22291f6a403173487dc445007a43ea8ffc03f07b947f605291caa3f73d5c7ae84191eb647e63208426a3ef00f41f051f5888647ce21e9182a1cf1ac487351f18c7a109a4d4c99f067e26a28f7c09b085147b60fe826ea39b452c27891cd0119475e02c86d70466473e29187c4a39b10c44a651c9855a0cba654c04501420232119c05904e232a411991e1236e1b5c7a991a7092e13140aa84451d3146867a991a7025605548d04c998a4a1f1624884c2846732a402c841308221f148bc823323d21b5c04b818101220234027804d19321b946508c9f209247248254c998302325c64c903f208247261d8826d0a5a1c8c3c881b9062e) (ReplayFast.packedGroup 6 0xf96248805907ca11642078ef7028605543e981871e9d1f4e3e9862b1e1642bc7544f4f9e1618ac78747b98f7e41821f2c49100b2186c13885250f721c8c8bf81e107ca13bc0c381890de61ac48c88f4f081e31e27a7c059234e46a43168f008f7301640f4840f082e3d940a181551e1a061c3dc4f199c5e18ac7194ef79ec618ac7b34c798d6213042189155209a31e46124c2d8aaa4472497c31d1545116622c90350c5e412a22cc62b0c5a40e21f2c72322fe021c30a41e983d240d4209904883d31884316903680b307a40988059082e10541388459190a409c8d78e171dee0f948e5901d029e05847798e9102ee030c0488137026a09b48a143e5882a321464382711e96054c0a0815b1d223bcc80e80c3092e1c3c09d8185030630b4297845b20520f2c1cf83e5125d3bde8128271235e385c05080a51aee3d2c8b7814102b61b5c779901d092e130c29784251e3111660f4813100b2105c13890ab08b246bc8858ef71e9e3b0a885c49d030e45c27a7c4910a46130488584c3085a1a6c8b087070312451277bce1b1e9e46940a084910a46130477b8187239911661388131215607a402c84170136459c8d28ec3093a061c09b914b002e032406384590126103430784f69d873b0c6ea8dc3028a3852761cec30282056c7784ec39e92053c76151a59c3640840ad8f4ea2cf04c4050809b03d2016420b84910a461304261869b0dae459c8158e1b22de35ea8cec3f71aed45f644387ac9e333c648144c838c7a17fa640cc8119060bd28bdc5230851402629491029e330f2c1cf91d29b97124426041e983d204c402c8417082a09c4855894d1e3246bc80480a502ee472c6e55009814a0244046826d002e40242988dcb026a04dc156914389420cba78cc0a5228638fc538807b1d6a00440a4808d02ee3c628b8c1371e23005c0464dcb9e2238d40a88dca9e2305340b28f10a28705340af81651e323ad483290bf82ee45c2855c0a50a5606046548091011a06cc0db837f009e01341879009085a1dd485586b1228642fa8bbc6cf0e65457637285cea14b42941405153803e0f6a893c2db04dd3b2e052910a8e5b14ac21741e98e5a07a40988059082a09c4765815902ba46bc71a4ecb9ed205948d78ddc9b6f1c9413686148e5b016420a8417026207a48938271235e1cb41ca8159028605545e58dcb1b6e125c061813b026e0e1c616852f22b930b68de84c28e5b09c40988059082a105c0f49127235e30b47b88ddd0e5a05340af852f1d96398c1e58f75092e030c1cb86df027604dc8df9152a24f3dcc0ac81551c7e3ad404d8a708e5b10547b88ddd0e5a449c69a472d882a45bc36f91f91ee907a60988059082e09c40f4852322ee46bc8bc849d030e452c09b8139002e0ac406480c70126116413684f70e520cba0f4c27103d245dc39691af22f345e40ac814302ba3722396c49d030e04dc09c84f30e5a0ac48d55179a2f205940a88dbca2f3376c0a68ec8a2ef45dc8bc809b030e46928bcd1790286057478a51799eda05447675177a2ee3db40b28de0a2ef05640ae8e3883d3124426184c10d3607a48b3d0d10312459c38391458e5245128b3c723228907a68bb8159028605542489167013607a453881871ca9459e6e691671b7545de24891771bc2026c0f48a71030e399c0a48ecea2ef05340af8ecf1cce459e0c390aea21714a48855161a37202428aec3cb0c7a474a8aac431088e11641739182a2a7094c5595127814210a2880c39504fd07a6248914b0a4613cc04d842d012247341c684bf0ece430a098c05903d24404098512183022a32880c40f082a40540c0916d1eb93a2e8bf917683d304c413891b703d1213e74590510dc2213a745c6df0dca4154546c08d009a226e2968723233647aa427c08d009a32d482f852d0e4647ac27a849908b11d96440884e83d304c402c8415081e07a40c0817707233c240a68e2c83d301640988765082a103c8b6839103d233a40a6815f1a3645c4681439187221fb63f68e2b02a2058c6e391671b651fb60a6815f02ca2a320f4c89b03d238b40a6815f1e1245c475341e98fda149c248917f22961cb40f48e8a8fdb38bc0a6815f1e1645c475441e987fe1b7c2e7916f10be07a440787eca01306dc0d9830f078d07a65e2827104fe0a0412c820b041a024c6f3801700220064027804d026e0bd46e38253029207a41618db29d1738cc0a6815f0fa5226e8b68397113633a46c68d9302ca45fc6c5489b868e0e5c745889b201245bc0b29050a01338ac719815123d612746e34e8b9c5a45bc82b489ba2fe38cc8b7905e90af14b4391863b0f251d9620b8415081e38c482c818102ca414c0a6815f0f711b66218867e82631b6402c840f02623d1c20b9019202e105480a8c7f07fe410480990090dae173c42b88870f861f9444d876502d6061c0c48eef027e3a345389191012a406c6b9839f0a3e04340cf47658dae12447a3901918fe09c48bf901b07960e7c13f8e8b04b213e40498765009a1c4420684f70b8611643348706a08305140ab8eef0fd63a32804c40f1e8e105480a8491098a40240c38eef027e1114746500f8d720bd2804c40f22f63d761fb8d728db3016420781311e8e105480a8e130282054c0ad8eef1d1a4674809413180b2105420781310db23d16827815d1ec13bfe2b981ee98f7))) (q (q (ReplayFast.packedGroup 6 0x222a423c88d1091201644688048fbb22543ee47bd912a1ef241dc86711391ff644287fc904b22144304823910a20ea330c8770cc1208643a86608a8b211c2a244099046102240fc82108111ffe41284088ffb207c20442d78ffe0b5a3ccc7fd05ad003e3cc800e8f3f1e7c007479b8f36003a7dfc6ab21e517ce1bd85f29ebb10dc8884f458d5a430a14ac77505293c6618090ba9e0b1ab4854472f8d5a1cba199c2ad06651cde35687368e631ab439847358d5a1cd2065c2b101950b3615582cc9e031abc83a458f8d5e163a0e5c2af03953bde358907288ab1ac422a445d8d62117222bc6b108ad116e358845a9d4717ec26c8db790ca20fe433883e98f3012c546c033211929ae01f9172922300fc221857907c1243e24a8c7891fb045c017806691f7448c74648698ac619fa427c26304110eb605181770e1e06dc00b80c7075a0ef4045884384c60bd23ecc84310d11eb62b1856f0cfd1da638a85fa899f1244293912a88b309a430944018b6e3ec2197c8870f5a424a0f4c04703d107ce054807883d3012417a41e1815e42b203cc02d00f501be116806d80da0044037405980b201e40f09007202e105420b862b202a406480d832f224201e40f0805918fa401c20b9019065e393c63f8415202a07cc0c5818905ea07a47ae804514d507a67a39019202e18ac80d90151c2607a40c381411ddd07a60f48f46865f01e40f0901700b2401c20b90190c56406c20a9015065e06048a0809722fe127470990130723053c777432f80f2078402c9007082a40540f981871dde0cbc04a8d7300f20784198c3f7200d0cbe7a381411c2508ce017912483e7105480a8f47082e406480b862b203607a68bf90412025078602c840f0c5a403203cc05903c207a403c8459082a415c315905a80f301640f081e907ca08cc197807903e610548a8805903c207a41f28233065e01e40f98415072205dc77d861b19260cc41388253225e3ee21c8c05903c207a41f28233065e01e40f9841522a209c412988fb123a133c26989170ed2247a0f9c27103e605dc8db839083e732c46578e4f012202341368011009a0ec417a807b195e09c4129891d122646f413c891111fa0cdc183890e80f308cc02c81e103d2025c54684151c3e01e40bb91e680f3105404b8e1f080202746bf802100f21ecc42187d923ce07cc0b29030844b089417a41f388020ffc24b870f0272005c18d809304b208d47dc41eb83e600540f5432f8466078402c81e907ca186c36b832f0a66213c7278ea3082a324c64a8db69d47393c30d8caf196236de6db817f02fa463a727c04f04d6023a6dbc091011a09ac136804d231d213e119827103c201640f483e5065e46dc29986d7151a10546498c951c3e213c8f34a8d846602740f0805903d2183e3599032846701640f081e90466183c20a8f4494d700b411780688fa71a6438644a38866128a307c1e90c1d1ed60c182f4865f478420a904f0dca415a119c32f03c209c43da919f04651ed6197805903c207a472791de865f01640f081e907ca1ed40438a8d082a32bc6588f6114d6125c0c287d3098a05541978ea694d710545354c79892619fa546c7b5010e01640f081e907ca3d4c6498c95234e125c0c287d3098a055474c832f818610fc223813b209a463419747d3892e1bcc37687d3065e04ea3e9c0c923051ed602c81e103d20f943da8415195e3d843e98a6b82863c22427c49723e92006003805a8fa7125c3878139002e024c206826d0b860cba198d0b70662170c6db47b9892e04e23dac4a503c201640f491a087cb476420a841720b107a620784110c5a410a0f0c05907ca07840c081e908b2103c20b87b90f6a1c2c427808d002209c448e807b04a51ed602c81e1030207a422c840f07ca024420b87b9083b12442938ea309e507a61f281e103020234026804f0122016420e87b5151a14b402c861b03d2105c65b8cb90762471429683b103721c9c39082f5231e29ac18b870d0cce1a6483a85a68f6b14b40c0808d009a013c8b6861b080212448bf91692302452c0f48727082e364465b905d1c62008417a83b100f229ac0dc87b5062e463c40786d70fa510760f083e500b2103c89081e883c30f9402c81e108b2103c77b8159028605548858f1914e239420f0c3e503c210748858aac883f08bc17a441d83c20164207862d1e09078602c861b04e21244292841d083e1c8c8bf81e109de061c3798c790819107e20f8417083a0f947b2814322163c323f6c2b51f3d160616b88191001107e20e805903d245fc0c391a6883b14941f28059081e18b420f81e922fe062c0c38fbf216e3c0418e892c87cb01641f2841d0302025c2c08459081e1fb22c0c41d012e06041f285810fd924be3c991c30f29160620e852d012e060402c861b04e2103c316841f03d24504205849d04a63efc6db90b7125e3c0220ec3e5083a103c55681870b012ab6556815102ba3b1a556cf5f02863c1a2c0caad0b013d3e2d785ad0a8e163a3e9c3ff10be1f4a20ec3e5083a183e7a9815d2061107620e805887cb016424883e50302149c8a584f31e9e116420784170f72412c659860ea097016422c840f082e1ee424884f3229618ac65d860fa3ea1034868860f0d361a64049902980220f827a7c49107ca027402c91eb03d2103c20b83f71b211f4e2e885550b5d) (ReplayFast.packedGroup 6 0x80e2a3820303b6072a911c7230c2148862db90a2a43f04ec8e1813690ef012c1f6887707d5487617e86a4a4370bbc13746d18986130434d86c70cfd0e2636883890e6148661c3813a912b011444a52178862112a90ac1290b89484e250849f0ac1410604c904098f3012c1f583ed012a21da44cc89900cd02ae0558c78a4230264856520f803a153e101854f0395483601784452406038c07486a102360b2a905c455089e2b0a904c0fd08b542262d99088883f087420f520788321ff2421c08d1086023a166c30905994816135826d05e9480621f91baa3f7024c8fcc18903160bd2421c38b108547a62b99118a02710dc8cc4f4784e628c2746c259011d384e061813a8423384c1088f471d1a056c8094e8d84223d1c709912302a63a328f3c40d02761b4c8e451e19f7a424a0eec1dd0039477e877880b0cc1477616d818ca3b316e485151d5809a013c17a51d3807e128424f857907c11ed60c287b4a39b00640f746198c2a164430c44478dfa111c26251c58b76425a8e1c3871089084644282108f3713fc25a43318f3a1e6a108c21122c20cc28d2c697234901be05a806ea38306048b651bf813a393c88f916ca37b14cc26151bb8b7e46e62de867e9ae71a841684c7d8dae12d2198ce13042235cc1988c7d202546de03885b9229e31fe7de882698fb15ac1ee803d02c23a32198c21118fa31fc19891af80a20fb48d5c5850ad60f6421e8443121e19fc2df840ca35300f41ee51a7903e20f28d2c30b0d754686062843881d7006c0f640e581d6004c072519f82ee024a8c8c0a3208a09a4727817f02fa447c83883bd054146362f286fd121e10328c0c177215d45ce8be914ea2e31bdc2f25167a1021ad28b0c56b2239455683e806ca2a315ac537514587c2450e18386a3059902be057912f848629b2895c56b081a0fb41f583d90bca161421886c92381449601f857707c14486863824c90a31b1439b456987121b4439b45618ad215823ccc8510f314446046804d05e9431e01f90c6a1e710c422b50d18b7618cc2f350c78aee0f7283ec11d20f9430e2b685e6a1771a6c384508d8c9615ac2f35029806a03a280cc0032145405e39184eea02b21743cd4211842222147095007a2ea093a7e9c6dd0c56174a7c3c1bf21453bbe2c383e8938b012c00e48fb8dba18ac2e7489587b6019c85c83ea8f3f16dc0df879f104d222e2aa8a6e910b025c856480f901e428a440c5732239203e3ed88268423203c10888812032060444548818832060480a4211a02e08444078881203241148468fd2910318844408fd2901f22140bb880f1ddd221610888fb2026405c0388885208a45b47e98d730c56453c80d87ab200e22522b2c1c70ac923f68149082911b012c8414885a02e23ec809821118fa31fc80c861d0c42406c7e983c30146058474681b1011a0244027826520dd0e463d683dc842323ec8098391202e08444408fd322da35cc0988051012609648a787b3225a09f41068f8704160ffc42e85cd0f3a01dc442421191f6404c108839182ee0e42407c8fb029e404a108c8fb202608440b0914f1d1a35cc200c04511f9084680b88fb202601c43d987ab10ba084480c888d0802173c3fe86dd200e406a108c7b310ba42ec7e9818f0b66173c2e686dd0dc645b46b9821104b2271404942118f661f6489685fb0bf209f413f8543042208341b883a5102a203c2ae49c5a2da27146b950bb81460584746814f1dde030c85781350daa024485bc265239142ae0288259012542a60e2801c8af3159c2bc867e843312748a04115822a0862803c4870912450480a4fb1843201b247dd01711f63ec48038fd30c424064846c22900b1401e84688fb0302405420c84152032401c848c05120f142367d888fb202e42347e9862b0c42406c80c917f1117405420a888aa11b220447d4fb191f60ffc80b8fb1030205dc80a8eef082a051c8038e8d00a242348a78d7311fb027447e508d8f6621749005079814641d6134808e9f6323ec1ff9017110245b47e98d73026245bc8a780510dae1ecc049885d225a09642e6827f04fa15541c9820b041a3e1c7d88527202a106484190189f6323ec0288093110201dc63e8c7f036a43f480a8419203209b4135858704a60fc40f580f706120bd247dcfb102ee3bbc0a388faa0e7161c309506f8222046417a45658aca412e2c18552a08b028c820c26901213ec67d8914f22da35ca7d8d0170f663ef43ce916d1ae6410438784970272005c18d809304b23ec42db8234a083405c0388eef208209647d885b7046a428c097800d104d410604989c580a20cc24e1c051012522763688389239122567d885b70ffa22361e8888ba00e08a602890828433086411482f4910f014404648858aaa3ec412990a3037a00fc0f6488181460244046826900a2406420b900690ef011483c430383220c0a43ac5c32319219e354906e90c3051c863484b8d5a271238cc483138508de03a82368aff1aa42bf457d8d5215f211ac07504691ad603a90908d4b1a9435a46a78d4e1c6238bc6a70e2d0c961548324856f0a9c15b42bb854e0aea422c2ad23790f961f28819881e4112405c819101520864408820901f2204425479f901e1e7a3edc80f0fb51f3640787cc903f221c40f400f910e003a3e3c8870f8d2076422881c8f7721143dd4849911a)) (q (ReplayFast.packedGroup 6 0x1f6420385f4a5db09a404c928490d709a494247c180221f023edc7db10d51f7e1b687de82eb031c0ba8136a5ab0c1c16452c78b724b52751c08d011e05ac12c8ea2a50320b441487d91046136426a816b089a024c1f882590af617f20d3c093034e023a93ec4fd23df104421151ab85fa0aea75dc2a906ea160275cc1f90aff150c2bf4eb586b61c2a74ac4130c3e108a72ac4a1081931e6324842a80ff092c03f4bf1872a0a024f7c0a1008a226465449d182d6451a425c62d0b6e1f0e211871d0b99175620585d50989134e36b85ca833f27440cf8c7923fa3aaa0cfcc791d56067c685803307ba1f0c75084d3014210aa3e1cc791d56067c68589d1082a3ad4050917a89a7012c2c883ec833f31e475589d11caa148c75a84151d4201441f5819f084a221c07e8457087a49f20cfcc791d56274472a85231d6a1054750805107da14bc75d8bef17e210ac0538e87033e18ac8d58eb8833f31e475589d11caa14bc75d8e670a463ad420a8ea10856029c743839f013636ec010805107d6212c0868057024213e44f784d3033e0cbc3e14e559caa36ec63c91ef1d5539560108e6718f23aac4e8814102b2395474a849709861b5c3818eb9229a186c21349f18d9a4a024e8cc791d56274475089f101420fdc68549f193a23a8420a8eb518f23aac4f88d0b008a32a48e08033113127c64e883f71d4106e604681b9009a013c1d849d193a2014463c8eab258e27c46dd809b110e0fac975c43125d303f422b49f19d6231e44f88eaaa58f4b1c75852e78ada17b2971c56b07b14b1e1ed8c791d5600e46dd89f182b6053c7338e55014a05dc44349d19d624b8c4e883db18f23aac4f8852b1cce056c01c8dba93e33ae401c89f0885f02e421749f19b76007c63c92c71d5527469718eb91d6231e475589d107d61144225869f07ba29bc00f8dbb13e24b1e213861b229a1b748818eba93e331e4755852b02b6399a4e8cc791d5604a49718eb91d62004402583dd1a161a7c225845107d216442c984270a5614a473381211d764b1c08686dd13a211b44f852e5819210e2971cc791d563ac497184270a56399c2b58a6f02b636ea971cc790c923aaa970c69b08954b6e04a8a6c98f3103c7508bef25b636ec01c83f918f2342a96fc09725bb0604443524b8922149492552db881e3a845f783f91a1600cc43b809f1d0e4b6c31691611d714b6e1fc8d0b223a458475c83ff0aaa15cc2e68e7325b3217c01491e0a5af061c09e52d58e2a17d2582c15f02a63d32073c03907c1005600d801501cd267e569847d1571034e4cf80d301a22c124dbc15302aa38624cfc99f01aa26da969c05107d54b4617582db024d4b3e14983caa59b006c0f752cb80660f82964c69907b14b1e25e869b0e092a961f6919881bb037406c801c8843108448b4a9395260ce419e8a94953f0aac55292c706822a7a550c58700a2115c1f84a9395260d0c55052c7867a2a9615682ab154a0d2454952bd855a0aac95e52b5a56a380a962d2c515662a7c19b8aa4a58b4b14550833f15294b1619d8345152548b603a922c939f037c4e740f181ea03c400e52c3888a00f407452c18c0e0fb2814c2ab056240a295fc6fb098d4af61dd86fb06c52d4607c801c939f1a8c167446f88de2d444e5847f139d2d46242848116a111be233846d08de276a90ec68724394aee346834905721bac3d08890a57321fc43752b7900622225a5c40b168f1abc3568610968b014c1f6471980760382235c0c101c1117e22f8719168a11ac2328b4a968b2d1c23b8b508e3311f438c847116894ad62278e08a56716cc20987fca56318b421152af82d6113426d52ad8c42173a955c4890822207a912c07524494aa61c5826ea54f026c03d40fb81f603cc03352a5847e01fa951c03310ed22560198894a5430c7441387db04694a7e08c83bd03754a760bb808ca53720bc211529982364a5e15f80e0a52b16dc11b5293893a04e2948c01d226e080417a528f8d8e1b242064717862e049a1bdc37b0e2d4a36008801903e14a2e136817f01214a2612f8234a50f1b0c877528580a2023a941c37107494a068898730a4ff1b14399527d87b20f6c2c8801107d949ee3248426a4f3124420652778052424a93ac3ff0b9949ce1c78736a4e30c6c11a526f806e456290cc4c1098e121c36b91d18ffa474211dc0370475445688a84ef071e1cc2857d219215d464631f9190a4db1244278526b8816179a934c4970981499e42387d0a4cb149480b5263806a0202884c4492211498601c82430101497e24b813aa4bb1f548be80710b6e207c849812f000608da204c40924b720d425a525982f642ba92bc6ab0b4d46e62f685e70d8e46e292ac56b240543462b590d0a4a706040465251830206da927c6f70a66130c20585e4a28f096404840d7a28e035a926c5bf0b7a110c21e867e801f06fc007479f817e12343cf47cd8f9a217a925c6f7097d49260df81d4853341e40278298a48f00842e69245a0f6424a921c48d103d49060c090448533028c8228269223e0ef410f8298a47f151c1f6523d8b160bd291dc5bb0c2948e626292338d8e1712108c211007202049198a6b14de15ac127523787b60fac91ac43d08ad48ce9088210a463113c26b522f83120232916c5b70b9a48ae42e87fea45308040e552278b6e1ff2912c5b7103d) (q (ReplayFast.packedGroup 6 0x1f929dfc0c30e314e2e039938a8d43127435053bd8da21032954c88725524a129ddc25f0bf14ee60b589c29d930e7c1404e13892e384a724c15902be397a430c045006244da14fc26501220e0414f41e790c2079c0a981611d91079e4308e491ca507760f381dc81d7004c07553b7843e0b0c0f553b582b205947af522f809a48ba9d9cf9920a647647e053b1830e256227bc6ad0d62060427b53af876e0da29d6c40b0bd1210e0278842a757028c028888702fa210a7a4c6af0d6201441f845eb82ee04e22eac5ed0baa17aa72dcf4902ca058472d4f499e92057c73053a9829a057c67a53a7814609940bf808aa74b104c2089064a747104c2078d86a7430ef411582a2a73f05fc838539d881e10446c1539b84824e6638185eca72f34ec28a8d32a72b13f428a8f74a7271abc1f84877808a44dc43b5391848243da8ecc1bf23b14e3e2f2840b097d4e36208938b891e1ff2903c4890b72481a9c4c64b25cd0af610f82bca70f12342448f08a70b0aac1568366a7070ac4156813aa703142c2909066a6ff061c04682850125088e0bb8f110e1d01961118064a6fb030c01d82c701d147be28591eea6f720ac93e53798302024215ec2bd03d51a86061813c85971a841655111a23e44429bbc05107d94dd637c927ea4af1abc92b53739fb607429b8d06f03614dbe38190fca6db2094414476988321da29b5c71515b94cfe38a891ea66b0b1c0f54115816a0452992d0d7267d4b1e20c92c6a19f0bf486752998e9e4cd22a2c02f2531068e1ea8544816f02dc0d1437186e24c9298cc377263146ae34391aaa57f14cc95f536981ee1c5a943c377250d08660bd8218a6cf062c1c68092a65f0d64997536580720f6a4e7c309139d4d8e07b90e48acb17042b24f5d8d623d7211bc5b9046d4d8637b84c2a6bf125c261535d873e09fa9acc7031d2d455e31085f8a1b3122426b502fa4d60d542f2502da1b21842811c4910a4e130280dc6d70ba5404601c80809f6314bc2134f51892a158274bc497098905e619381790269045674b8067022a01a274bc049008e41f47d84d7d82f6459203ec24b00f93246328842a991f167c215407990d235f403c901b1922323c6dbc0a1008a32a48ab838b006636da70ec3170d7501e603c83f3202101e64348d7d111a40bc03c8e1d191e00cc8b08877205a02747a8851d1d2a20ac8be8e9702b6408a04fc09f008a2a3274bc0791c3a448c86a8e9680f321a46be807903e63d4203cc079042214749ac407990d201e46be535990d235f41f990110096420c8b0911d205e40b49abc5550f87104c30f85b30f854d4e28e84229fb71a2c3eb4f8d813241d2434d34910d23e347ed80b381663ede32b842a9f1b4d4c4348a6b14de3e342aa8025041a4d5c81793591f6d4d6e02d800703a94d6612f924904fa1a2c3f35357990621a29a9c8690c3617fa85dc43d096e460a434d0bb205a38749a4935326ae3f6c310902f10d24d629abd349014e4d5a9a9ce1d26924d5c0538fdb07ee404453582291f1a40bc1069353214d4d5e9a48e1d26ae4d665358f8ca6af425481790bb205a16cc01090930f662174215861b0cae17347ed8555041a429c1ee82590022023a9aac3d1091210543fe50b78942024485b9342a69b15541ec5259893a49629a3c1070242237a85dd0bb26914b2605192dca1774d1c9a68649217615ac2f650bba51e1c2485d92c8a6a7097c7db534da18e4d449a6842b01364d448905347a6924d1c9a8c6512697029c2155347a5c632446479347088646ec9a4934b084e4d3e25b840ca6974d2486392e31922323c9a3844323764d2c9a6c5df14de09329a5c649084e12f42f4534987f208429a3c43d25c54d1601983daa663148c2134ef9886211520d1c045195200cc21481a300cd27be24492068c8b1914215486993de408c6488c8f02c2053c74b8ef9007a0f6c1ee869f0882413420684a110d127be01489ef1afa08348a787b30f964cc42aa92031d2e18f40a984270a623d42998d2491f6d27be4f78f51016e472a4f7c033031e056c811912313dd02b6034859f223901e60568078a19f4cc4867921ca687030c09a50a980aa42a29a0c16102be35d299fc7350ff20e0c1b2533d8d821b9a8bcc68f05713b0e0a3814b1c6d0b368bc8ec281bf1a8c06f82cca6771ecc849533990061fba99bc333070a0a6a99ac6830d494cce34682b8a6631a1c15b532f860a1a74165477d8efa0c44847532d900643ba80ac5b7037e40542e6532b8d1a1b9a994c6c121dd4c9e1c68734a64b1d04353c6bf0d4d4c8e1b19321870a0cca3cfc02b0f3d4c7e373884910f94c7629381b4a6371bec26153198d861a9a98bc3070d42078c167531587020f22989c30b0d2e0b2a988c7a700b543de38185e891330c443b890f681f70e2c033806901f6226408d81fd05e936de03480fb083d17f62fe8db709a94c3e18982f4a61b140c2115231891248c2985c4f909e54c262878422a60f06fc35a47018e0219fa97fc49125fd4c161068280a60704d4048832704dd4c06028801ca5ff148c27952f9814a10a201bc03725f102c60588a70a5fb145c21152fb87260d8297cc24501014bde027826ea51316e49444e8d80823a3297ac31304614bce18482c8a5e3014407e83eaa5df072c00e50a38b7206fc2fc87db21454a06028882d2502) (ReplayFast.packedGroup 6 0x131291bc09f29324edca548e991b66008491b84c914d6424c3d9879d284650844e1542384b2508a91bd479276e3a6402883ed0b0a4b4c2e385ef0282394424b840d0b8a4a3c36984c5246e04eaa54c5c7276e17bc0a98bc7178a387c02892d307da16140ab813f1c56371c24b840d0b8a19d494786d30da2131409d813909ca48de06390f2877f19d42e243198caa01441f6858b25a606143da80fd20e21ae41df8457246e0c643c78669007e1bec16854a7a0aa140482d54978d720c628fdc71513292fb68fd8beca76f027c99a83f707e634c299ad497266a0264538533587ee525c1f9809f19d2027c891815b1b1535d6849815b005235d43e08d46a47300f43fd51fb807a15ac32583e1088251aa5f6c4452406158c2b7890f247210323e0c2210ae64cd2075c03b276e07b43e080eb038a2fb48fd54a587ee340aa4bd211292d528e04c823aa9430fdc674549f830e024aa4ec49d030e13c2269c55509a53d462498f50a7bb12449ee428981260a24046549787ee525aa4dc43b07b1525e1f99496a73309042b59398a93333a40a98d02a92f027c6818ce902a634c2a4ac5210c46108a0e0c1870d41068e0e081a28b971b742e5479f80ea1e7aa49c3010425524637d8e96a91f1f342e6548d806644da26dc4170e2a141422784daa8cf193ca33515580ea4552a45c43b259503de07b845a846f06fc11b5353a2fa20ac9a954898a3a3a525f6c26525212fae5f68beb05e92eb65d68bab05e92ed65da8bb305e9521e38a8b56a90b19bc0e54ddd8a2e13f46ee546f8826104471f546d828e3bc2a31c15b28c5436ea36816128dd394e33490da90e321c40a681651ca530c66178c3105e9520e0a0815b1e0d5206381935ea8ff139422b547d8df64d7a380c6f10e0110862108918a703145c9c0547b8a32413aa3cc15328ef056c75250cd8cda4332a38c30f02455166a2c947119ed50c621f80c501c54386870815b0282347260acc1502b631029d4d3a91a2e051c67f4b05a8623bd40ac8ecc843f2c1473281591d25085610f821505e951d6a3a815902ca3daaa3acf4d02b6407a102d291040a0bd2a39c6f70a664e3aa38d45902be34b2a37c15f203d51b674981651d5d51ae12085ed0dfe46e20ddc3b7037551a69cd91c9108a16fc2f254678dee14cc3c95465881613126e5c5231b95518e0a08f12a8c3030c070545f9ed6053c766435386a603a2a2ec5211b3543868708d32950b1c5454253998c964e622eac7030ba939267248210a8b71abc35585aca8b3054c0ac8cfea8af01341c0884ea8ab056c0a98d049aeb05640ad8d74a8a7440c35d85ae853b41c414e484fa4ae213aa28c54d0819513e84786bb0d2a1312a0ec3af0541213e0f782ab2839163602882150b1a213aa26c23901d61c3aa25c655289508260278208a8970ee414d4fdb9fb64922a24c5c508194f7e0b2814d1e0d1b7e36f93de857b08e415e5139876e44e2a23c5871dde2d14308902d08ae19d43994c139822304c17a536b8c3a4daaa22c6dd27bd510e92285d287df012c1f754418cea1c122e5c5b30c3a172aa1fc7f906c550f63568616a877101c25a53df8c3a4f7a99ac23926690a8e1db82a2a8731aac3568794a86f06ec07981b680ab19542c38055168a099c83854358b66187c2e7540f8b66187c2e640558caa0152151c239054501562c390830b5a2d1402a86b905ea099e13387250c2d4efe01780fa99530b1c9df40fb808a02848cb80fb1951440e297910281af503c22b400b801606f406b507f808a027483f4065808a027403291bea76312749d8543384a2245aa18c14d02823d32a17c37d069e2112a16c4970bd550ae20a938aa853491484454278f6a270aa12c1c70039508e73b93d51cdd4d76315935ca843054c0a08ea7030e3942265c5b30c3e01c484987b30f5645f43ec92b3105617d426584228be317c426a541f88265042a0ec30505e941fe018907e96972d2c8a5541b80a20fb494282072551502ea059158a83310649c54225844a07baa0bc31d2511505636b8362a827060404954118b6617e2a07c43101c55036226816b21b1502e008809725395026046801701c20c140d854078b723572a02c6b10d5a13d2a01c25f22ab16e40df880e883f107c8aa5401891e207c431522780ea489a9ffc18122fd4ff62db8dfc9e8b1dac7a253fb82ee1c3a9fcd0c519c14fde1288368a7eb140c4a2411d9eba0fc2032c031023a01929f9c37f04dd4fc62d989eea7df0e5c7b353eda1e627229f5c4311dee03829f4c6210e314f9e2d984170ff94f962d98417103d1cd61c18734a7c705b424784d893933d7407480e306122722903c075240d4f8610581eea7bf16cc2e753dd8a4a12fa38cc25f04fd046e08d8718a4370bac90d53db85ba449a9ecc5171fe54f5e317935c8e330b0c38c40c18226030408053d58b6e3e1a9e8c82d0fb24f4291ec233247a0fb2854d0a927a70e1413753d19bf64eee2dc93baa15705ac85553cf90ba16dc9e790869e23061c788813ca79f1e743e5924904ea3e1a9e6c25925094f0e315839f27863f4a8e8c5b30c4247429adc7a726b54f2e00b870f010601ea9e4c26d0316024a9e3c073091a4bf49598828844b085c112530b8b6620ac4318e950bf61c4498553c590963552104c58904110026345800903a94f0e14093c1a1ea))))) (q (q (q (ReplayFast.packedGroup 6 0x2a861389277182a091c3cf4a0b90d222ac38186f910f201645e8815b198d22ae17288dd04e20b8c13786331155239e46e862f05ca09c4171826f11ce08a44ffcca707ea45845d348e790d21be430d88ab85ca237413882e304de22a62dd910690d3237402c82712242106c46e805910f222a413882e305b20f14172867d05ce51e405d8b9112260e7c43483f518ee4aa42dd86350b0e488c55048a991ba09c417182d9078a0ab41558a9290f30fe45ea4343868629123cfc2e305b20ab4155835f06ce1be41e64059855e0aac01c80590f3e09142b981f08f3f52dc02294b7141652dc46e827100b2404412589ff10f21e7c16c82e5046201044548b9b17162df45cf8bed00ea00ac3168b81017e01445c983d111164052454c8dd05ce0b644ff811f296e014410688e7004a010415682ab0562041c45488df12ea016c455897301061e9409a895b025a033c0078bf88f3f27fca5b879f14172e141fa8051183d27fe01c89a985b20b9c15582b1246d1e7e02c9011049652dc02082ad056242b40288083026a1e7c0ab88e68f3f2e2c5c08b7d173e2e4c1e8840f0f3d239e1fa8bde90f301445c4805d87ea30ea02cc05900ba52cc1f98c7680bb239c02cd0ad28f2237402e839510f209c417182d9078a00e4a5b841b05ce0aac158808300a2016457f9011049e27fc91b88dd0c5a0e5416c82af05ce0ab4155811f032213e4211882b105a43d48968bf1041607bc2aa85d3109626a4a578bd893ff0ab415589ff067a282a0c8c191032a26ea57fc2ad056204d40a18c0c92532e8c1068c4690f3307446e805d04e20b8c16c83c510f231341ca9161186a09c417282d904622e2c1068afe90f3237402e827105c60b641e2887922c2239e5c894b700a2239a43cc8dd072a24a48b088dd072a307401c866b05b219f417382ad05560ac45c4856b01ce049c28e810d135226ec4df84bd10f124a646e8c1d296e09c417282d9055a0aac8b08231125215ac584833d16352bfe15682ab217924a615682ab1252020c85e82ad05560ac410681cf15fe0c7409a8b809253240c0e78928983b00e4124938297ab45845c2405d983a40a461590ad007252dc16c82e705560ac40b18bd500ba0382814cbed17e640a40a48bd4a9730cc494a54b7807244daa59c02d138952be0838b8aa95308fc8085029888a40a29c2c8291d294e0e15782ab0aee07c277fc2af05563bfa46ed38311ba4e12a41c161028e30ac5f68bf2a70b027c1fc8b8491bb4e0c04f82af056223749c28051003a00f41fc8b7902a62df29c2c3f9295d4a96381938491cb18fc2c383eb09da185a46ed38311ba2392473c3f518ed239604c841b055e0ab415888e51e224cd4a548c9a91cb0abc15894a90132027c20d82d905ce0ab4a5993351802313c538811f17be041c473831d254a31da46ed38308360b8c17384c911ca0634a5b8099110e29c446e816d266a300246ec8872966027c16c82e7023e23740839482a96f027ca5c83f9296d52e604f83f9170152de0a08b78a96b0fe45c954b3813e4cd45c95483a66a2f7a472d38317da2394a4154b184d216ec31c861291cb0fe4472809f295a0abc1588051293300f400e48e5813e0b6415782e70562047ca4c88e5295252be04f94ad87e62e4a472c09905560fd4a558bdf020e08ec53688e5187608fc15a8c76a9570abc15894a980a200e400e5499a932055c5d45499813e0fe40b08b7ca913027c1fc8b78a9074e0c04f83f91735271615782b113893c4624e8f10a8f30114a465383a70651661fc8b8ca707523402583f318b94cf6346933ca46f049c070405d80ba049a5f6c49727050c665c686271745038e071830901d1096e02892d307da3d742c592ee81d74edc18c825b01d62fb404f8d7497db027c1fc8bec9aeb0fe46734beda246056c6c0496b865e20aa075c25b0632027c891896b17da03ac1fc8ceb028a336a5f6c31904b625ac891947900a20fb42bd92d3007a187c04f8e95105a1f64a0f8259138603f49f6496ba246027c1fc9489105645f46ba425ba76e096c70f8319276e17bc6498c9502b208445f6815b2061096e12d923706322f147a485ef17da38ac4b587eb028a371a4b5c05107da162c2c2831904b64b4c01e8f5d12d6007212dc25b042151362b385c484b748dc18c912304b54dfe061832b027548de18c9237224603aca414285850a270a075c05107da16142c592d308a600f489b8f490186061c9bf801d0512072c2b980eaa46f0c649698f5d00a200f400e83ed0b0a162c4b58159042125ae3e081ca89971e5c3c986b90e4e0bd2201d4a9110d0c669db809f06325264680815319cd0c6691b861f013e526418c812108063364084809f027e25ac0c38cda8807027ca2a80511e92027c0a98b7d0a3a3a54415917d24ee33e4a2c814119ea061c94982890e1e0caca2680c90af10c66a4c9237013e100c66c831902ae33aa18cc09f293248dc2018121013e33646769489027e336c41687d902122de40288f490c3e104c2d983ed0af617d4388871512d60c646794403813e52240a9851d1a0e01442098a6b07da52ac67c857b080600a426554ab80a20fb42bd92d3089a187c209882d10521f64411941f2156135aa54c28f138525ae44389c3051e0a2c4b58193137952661fc9236a8f3145c2858e34a847147c4ec5421a1e6) (ReplayFast.packedGroup 6 0x48d2643cc87204e3a46841858700220fa41ed4c87990e40946488a6b1f1249dc3d9912d10ba1884844827d0aaa09641ec92d325d6270a643cc87203a1fec01e81611d214ab61cf80789faf29ac12b4fb38b664ab27a5cc91223a155453591611f12409493b80290f664f3c7d94c919fae029c7a58c9120493d2e7a5923594d63e227a5cf4b0cb210aa7a5cc87203a01e436e85c70e16073495d8c87203a48d47a58a7102ae3a4295dc2551239199e33c8667089548d605c8fb6990f321c8fe8f4a990f448c64351c3807a0f6a779d15b1c2d321e6438ef3027e3a42643d1c3201646746438c851b6d014e0088053246a0f6a8e1c4972576470c09d52bba576005c064845707d5470e95d92d3092e43cc7ae84c523861c3a95dc053018e0fac07e870e87d30fa45a2cb4521e5088e0528222a5230fe46bb4b4d89ca43ca4e3c9c7090a2d3292ece451c1e188472352378c12488e1c68730a42f289c13751cd8cfa46628ded121216646ae89091aaa2ff46f4859912122fd46f63a1874b0e7a2cfa8d5c75716e944863ae8747224145fe3a1873b167544863a98b72a2031cec3a28b34a1cf0b9c33e8456a1371d0c3a58ab0a0e7029c216502989424dfa80bc03301861114906835386a63a5a80ac6f7237931f621d8c7c9b87222c8434ccd88620faa662c24b010132fe926840c992f19fc220843898b7013c9e98090989316cc310915c9887061c2794c358aaa526a617d365183b478c93c4c159116212a5fbd285258210aa5f8c0a525b92f7e2b085e497ab18dc2ff4bbb8c4e104c2114bb1808a024a1a9c0c306a6384a58dc695242d2c2615c81670f761fd257fc0d1235503d607a8aff16661d2c5b34aff8e921d845a040f58eba1d6c3a18b3681e703cc07a808c954338546d7814b1b852a46248901721ce45fa513c08f07160232018c031239a01aa512c6c30641242621b80f90195240e34a86ba91ff2424481827711fd27fe01f82211dfd24b68be9093000a4972495c57b2775239e00186b491bb00bc84d413d893a0ab4158813c9157025c94240e185560ac401a80e090f3025c5384869855e0ac49804673855a0aac11f86728c0f24b4495833f1291018630387fb0c0e0abc158801d00a251e40308b9e8ce70edc1af413d82f604f2303c3f9007200cc5bc8059007a2df43038635855a0ac40bb81348c0f051c5c044d984be0c668b1827c82db083412f8a2c80c30fd464f405988360b9417182d905ce2374138805900c205b4617947901762e7c18c9137007e00f4622823117d6047c106810711bd0c66030816d28f22e7c02883f7193d05b6a3c805911ba09c420d80bb02da18b4030831900a24a141f6913704b215ec00f90930f6644b43ec827d283e13643038919007e094226cc03f12510c6618c84d914d630ea26cc31907ea29ac5c4431987e60c6402c88dd04e2106ca3c80bb250a52d218cd47911ba05b43168259214e083493b87b30f3a4f545c5416d80b22374138841b02da461c18c9285011e2efc02283f516f10c6605d8083291905b602c8061179a0b8c16c82e705ca2ed42db88dd0c5a09c45d782ad055609640b68bb104a23e1c85088550fc64314880827f0dae4bec5dd416d80b20b8c16c867305ce0ac4430803f16f24a441fa8051177d018643488dd04e20b8c16c82ad055613641e6836300c20c640b6886910f22374381815b1409018646e827105c60b641e6863522fa20ac3d9879d225a0c64030886910f20ab415593d718b6335c20991d913fe3124381824706c1136631a864709b11e7e666825f18ad18d60b6886910f22374138927711ce05045f6879f048e2fda26cc31900c222ac43c805911ba09c420d917d1056136431a8a0525fa104c2078ca300a24a14a4680ba940b331412f8c548c6b237443c88691156018437c87b306321e748be882b23de326431a44d984e2136231acccd18ae097c8ec8a91048e310a18cc06102da22ac43c805911ba09c420d85bb140a18d48c3831917da061c473917d105647bc0ad8cbe940b281446e827105c60b641e682ad055621a438183629417124484e4a058c6628142dd88ab20e5281643c816d00c2239c8be882b13fe103c0ad8c9693ff108c97e8521198d018645588dd0c3618bc313806119ae16ec83989fe80c3186c43486f91152018218cc2e305ce461c30a87230319018646e827122c20fe418c405f80c2017c00e48e782da21a455088dc89b32494a3c80ba82db0b8c16c82e710d201641728bb5115621e42e388dd04e20ab415584d9094a1c0c5f6836317560f3409f8c9917960634285816d11ce281431a878b179e097c4fd4a058e72281450c8a2725761e2417e8a2491cf237443484d90e06016450544d985c60b64173886900b20b945da88dd04e21e7c1238bb1037e22ac43c82ad05622f2428b8145175a04ec09a840b090e12740b58bcb0822239c5e886f909b24bf4505c61b0c4e22a45e744d9905620a43ea88230d6a13645e787110c6a1852473c8dd04e221a43cf887908360b8c16c82ad05561ce4317839f079a14f41b185e1166122ae434887900b2237417282e305b20b9c12c88e711561b5c3818a0b0a424f5c3f2912d10661f544168aff176a2f2497e83fd07fe12d47c38157028a10ec5d88ba926fa2eb257fc8dd10f2096450593d70fca45f443488ab0e06)) (q (ReplayFast.packedGroup 6 0x472c7ea43e99c020fa40b08e7a87d33bac6b09349007a3f447758d61096a0f6c1ee842b0b220fa47444fd19dd635849a48edf1e6a12d48d84f4b8b424472775cedf1e6a225405b8f4b1fa13b7e7758e011dbe3fc47ea4fe7805244d2775c4b521592fde5fb941a9dbf12d40ad90ad1c0120e62e1840c896b12d404a8e01013a3cd4775815b1fa912d66b093491fce38047758fd502b63fe473d803d0ff63bac7ea8ff91cf63cd47f38e010156053c76f9259190a13ec244803d1ac200841ed843b129a01e436e84b523c220e27fccfe71c023bac0b08fd49fcf358404d93489e871b7430e89ec9dd73f9c1088eeb1e860254700488b9d2a20ac87a888b281d3f9e7a1809b1c013d0e7a180a51fcd3fc689181531cf53d0e03b8f43013a38047f3d1231cf6054c79a4f4384223bae1fc8d6097ef01445fb4e8987ee3f42707d02d24fd35be3ea922504be354e006922081e70114727806700d2289c079930e9a830cf4068917898e71b34397423b80064a52059c099016644bc05540b3816608ec7a58d70847708440288f8d1af6187c04c928504b231cc6a9823b1a82428c63ac57b26ed31ce209840f1af64bb46b844f38e4e0e2c2794765910e1d940464b118622513a0ecc02500b5074e0ec800303a525ae1fb8f5890ef0fdc7aa486f8a96072a3e6cb11066e2cd2374c7890a751a9637486a487cf3d7400e83e70ecb03fc22d457d8c6221bc3b2887f0afa197c352454985d20b6c118411ba4921f3484340b181623f9c08d83f31fe1046e8988fe6816344848808e89007a48e411492d326ee02c41ed83dd0236164421340b1a00640147fc80b11ffe44047448ff10cb6143c30f84130a923d0c2a088d1278e1fac775454981623ffc8e09156885b14ac0c080a5245e024421686eb21be4662058c0b11fe245fc7f385491c1e455c8808e89006a025443b46a182ee45b22a4c5491ade44847fc91011d1210040ad8f428a930084906900312d644847fc80b11fe213f48bf8fe71d2a08a480240b189924484058853b1e8610a48908ff902b61a82058d1211ff2440474480b11c1e00f41ed8549029e3baa2a4d1011d12110401e83dd18e631d406187ad0a9240a477fceff23cd48ae052929ca41b440491c8e88a37f4acc9c2517f87e63fc4898c3f7237e35ba890d10122463a22880d101224244c405b8ff0a26344c4890889522014486880917f224247f47fc519d84b24092890cd6f233a35bc90681611c1e136626c8a6ea2033d0c8809120a41b0fdc7f351018072440403d51f3886651228dfcc7518e636da8cec3f91fe144068808ff11e86455c04a9120a2ff3fc48abc3f91add44c61f98fe6a243054c70751019e86054c350c09b1c1d09b613680928a93128424f87ac8a63092c931411b94d615245a683e91eba43cc1f382ef0a620f5c08d453194de0f74707803d1d121a8429881611ff11a867a1853b027e1c3c7754549969a10c429584dd0a463d0c7fc854914de056c70745499ff210346398c750d3e152433f844b0da61a840a28eeaa1bf19d424c923709e51bae27884f5093648da374d2b90c611976374865d0dd521461c68850a1b71d2c5b450d38d0e437c90e50b3a1a64872857d0072166448459e502b85ba0bbc093501f921e47ca809c051250a504c05d500d8066012c0354e8f82b6054c7474895a3822252803c71122fd3f663a391009f6f0cfc99e4217831e4cd2104c21704113ed61e8942a9f17145c9ca4f4d9e924eaa77fc0c3215d3bd60a994829d4700fc77f4a2586ee2892749d4791b6d3866a3c92a28183011c0604d7980224f2a659c23d27110c061809298969b03f45a640f981f2404a612c0591849322e0308cb299131064751480f80ea203a2fec4190bf91b4620c928083d3102c36841db8d9a1032055c0ab042207a46bc81db14de0fdc80684d981364ddc2c8842a83b729ac26c85551c3207a46bc81db1fb23e2c10691310f912c161068021136f49dc3e487af000e4c4226cce1907b21364221844921b513660f48d7903b63f648ff8f8b041a02ac10883dd002200f41fb900d21060fac81584310896440c03c86251f6a136498341e9815608446458c891b6d077622087ac83b702ac10880a701563edc108411b8a8e4bba055c1e91e9a046c8918e93136e07741fc8d7901560fe46bc900725b5046e0ee83f91af2012c01981e91e9a407c08d8e1914de2c14055814502ae3bd474980c3003a076c1274b0587f235e408d92db1c31046e1fc8d791912322c0f4811a83d700cc2b9822707be07ac06f913e951b05dc051888683d307a464283f9238235e20f4c1dd099222540f4421f816a2a320f4c3f91af107761f9900c823700cc8ab821f160a51d4906870f24061114709811b01d20e1c0f481dca2af087c0618b04a26306fc7da50279c9e4a2c88850258c3e507a80ec04b24793e262d9841922ad385e1e893e6990b321480e4d77808a46fc04e9130912b027444a4c87a6a649da642cd7722c235dc4408c851c2e40946bb8c8704223e24805d2770f662174813492b92564dda642cd77012a321c64292a31e96402a813cc2d281d40768138d77111a402c6438f4b87e6084214ed075009a09a431f829f05393bce84180110ff535de6439291042132462d9922b2111321e7798c8720163d2c8ce4c8799223d2c6bb8c87041a) (q (ReplayFast.packedGroup 6 0x2a7c751825701c2045ca2c42d38c363ffc63080610b8e196c13d82d302c63192169cbed02922fea13dcc6100b20fa495e83bb18ca31bc630806100b2104c15682ab06c61b5ca1a885510be21747de882d04f62edc03890931d2a001425492b284f731bc2d982e505c60c820cacfff0c360b9417182ad055628b40ca8c6f18c2104c02c80610b6609ec1f492bd077631941b186d705a60c861378c4b00ea31a44558c5c85a7318402c8bb7029e18d45fd427b85a628b20caca2d032a01847ff82d304f60bfe2db85b318b10b4e15682ab067242f4521909884f71ce415682ab05fe09ec5298a450eea1e1c3c0878b14be296c52e8a590d7e1a1c90e84b1263d09ee17f806100b21ce47ff861b06420dc41bd836b06860b4c1b9837704f61f9487a87d50b9e0c94532877515110c96360921d219e434c43e8f8710920c940a58fb686f71ce430d86d70f021d9c3bc85cf116a22cc5348a6510aa4a1c90e938d11250d0e17f8fff00b20c841b880610b8e1ce415682ab06d60d0c17e921d219e21ec43e87f106f628bc533836307350dee39c8fff0c360eec3ba8c8d06f62a2c1cd8a3686f728941bd930722c609ea1a1c7391ffe186c53288b906862a1c1dd877511121b046468a8921d60dec87786a704f650643f1436b8e721e1c3b6878514d2298c1b584ad11110dc639c8807101621fc448921d06d60d0e532878106850dae39c87870f0a4404531850f1f6d0d0e39c8a65150e1e2c7db84b114f10c8639c82ab148e0eec3ba87870f021e2c6468a51149a293c52484b30d860ddc34184b106424adc37342ff80b2063c39c8fff055a0aac1c98343148a0dac17f8a4f06c61b0464684b30642201444b8813074a3c64526876d0f0a2944524850306e112ce17282e30556097c1378a3885ff0dac39c877f0ece1de45248a51149a0bfc1d28811095b43ac281931886870e4c02c818f00c21ce430d82f906860dac1d288151022204c3f9887f100643ac424921d095a1b5c3b387790b9e22dc45c8a8910aa4a1c9c69318895b018439c8fff05ca0b8c16c82e7055a0aac1b18c8d082612b46408fb717da22ec45e8bfd025e4742256c4ad0d824ccc0a590ee895b22ec45e8a8723a21e142548a7a87371a3415b81cd049d0d0e1c98059031e3ffc17282e305b20b9c15682ab068629741b184ad07363202256c393055a01640c7834314ba0be439c853314b212b43b68a5f0a060dc48769282895b14cc33b82e30f2243f439b439b855a016417384b10966296452a87850a5a43cc52d846d14ad0d0e17c87390ece1de44574195945a1ce47ff861b055a0aac65b8a41191616cc0ca8393095a0e6c0c7833904224af41b18cab0ece1de42e7885506860be43b988af94be296c85992828ee70be41b583a5102a204443f90eb243a22dc45c8a8913de4c621a1c2ad055622bc4588a45149a29444f782ff250643b498c4339855a0aac19c834287370654612839504220e6c1c98a2d0e720ab415583630df61dfc3bc8cab0a26292453c815721a512b60ca8393055a0aac36b8a3b06c608420caca2d055a0aac86f821122421b5c0ca878706c5065689082111ffe32dc39c861b0cd619f415682ab032a291c52988b514ca1b0417e921d21a621ec43e80cd10923edc252890114d21dcc53184ad08962982480d0eb10060dec512931904f6481c3f141958e720ab415583bb0eea1e2c6128a3f148a29245268a510d821a0c25881950dce27d44808889010e0dec51c4a3f855a1a348978a5b14f22a2436084b1032a1b9c4fc890b1112021c1bd8a3ea25f1a3417e921d21a621f4424912f14be296435f84b10dcd44be0ab8fb6a243084439c82ad0556440489083bb0eea1e046128a8b14ba293c54386c306ee0bf490e90d310f604fc9965121a202084439c82ad0556291c5298a6714ca1bec3b382fd243a32ac53490d310f6052c3618377265944063c3877914cd437e5168a43055a0aac85e9099855a0aac3c08a5d067a293a521c2ad05560d241a08a449483191c5164a3b855a0aac19d8345148928b67ff867705ca0b8c16c87310cb6171c0308cb718c232ec1378c5104be29045168c3d048e0f1c51d821094833ffc30d82e505c6097c983826f145a290c85085e10fc629043a0827a94770e5c51d507390ba49d2616cc2d0b994016012820d02353ffe31e94791ffd400e1fb8c929fff08a47ff8c9307ee2e5a7ffc3f9295931a61e885cf10aa4d543fe8c69091a04f45fd471d8e3a4ac27fcd08300223bbc2e183db07ba10c43d64ff189ce45da7eacd6719c6058467e4eeb9e7a3bac79d4fd1a8ca43da145c37f05160f32789c3830e6537261c18771079936a60f38da91b9236d409f8dda9d871b3c84c4eaf8c5618a47f44e4d8ce2112a6d4cda91c9a36aa6d4c157028a36a255fd46328bd2ae67578ec31e2512be55c84af15a92ae625984b1157112be2578abe90870bc44214f35a8ee397a191c37506453bae28084fd1e71224e44993189543140c899487186821d4403c46598cb241ca3fbc7f7154221c40b0946c95431fdc5504edf8d561abc2d54e898d561ab43c647f79d121fdc6d481511b691fde0a487f69d13057c4384e7b86fa4722700c04f01193586027826301150dee361880321d6289412f837a896b025470c43e9896a42b47758d6126923b7c79a84b507d2) (ReplayFast.packedGroup 6 0x31441b58377180a028c612814106410dde0518c2506ee0c82158c2ad0562127496b437782b62fb4655436b93fe30f43d9879d06ee0dac5cb437784b209a48ec8cb686d74a148014343804200a45c44321864248445e28339816a4d2a190c05903c2522213dc0a5085503860708a6b186d0386a3c8b8d01c20fe4630422da00e46f45a140e181c2317411690e725a508b60708c5d05ca073416c8231171a02d433b866b05b20b9c21393310a5214ac63280b10d76306409385af0b5a04342b5858718da1c147a18c6e81c30fdc5c640b584f602d419080e0816b038404f822d06f652d407086550b8e19ac33b8339066a1c1c05a865706860ab41559285051a0a1c962433986f608b402c836b01c202d432b8343067230ec61c9285076e0a1c1bb433986f602d4116841301c2195c1a1861b067231dc942937704b231342bd90a286730dec07080b50cae0d0c11683390826016417186771ffe195439885b3076e18d41bb8287250a4de46278ca7177e300464d80750e2a123c93b88a718fd0dee1f9822c8673078402c422d81c2195c05a822d276e0ce4a558c92845b038432b836b016a0d0c2d98fff0c360dec10883b70ce618d41bb8bc5180a0a1c942937918a2324c1f28caf07a208b21bdc2ab056207845e2815f02ca2f8c9618caa845b4e2c42a822c86ef0ab4155835e86e3149c0c0918886d727fc07043618b224dda1a1c09901460ce60758c24864b026453643218c96322a116c077055a0aac2e390c5282a095205ac0e11ffe0c845d1822d01690c867ff827b07f232da157c0a310d24a1462c803f04b24f5462340b59ffe09ec65b80e100b202d4019806907e6012c651427b8cae0386070864901c23ffc30d867705c619f417382af19a609ec05286530e623354190832503024de429591990dd50c9664f867d05ce332422e8715089e250a190c0a500a22fc4942922b199209648e5937725a630342478715198215ec22684ff0bf909ee157827b06422f3417182e705ca0b6461880e10c36194c66a839f064a2fac891815b19810c9686a87b3225a09fc12c9197173e4c145358c44855f0c8413d80e11ffe186c33b82e505c60b64173826f05fe0abc21280a5064a2f3c5da8baf04be194c39883cd17a20e7c9ae8aed15d61f9439f918a864b038415780a505c63ffc172826f232e0c9419c8b8517da05045c04339864a038415780a505c63ffc172826f0cee19ec2e2827b0c36453c3d987ab225a194c19c8cd718660e7c9828a6b188d0ce6171807105ce10342438491092e385c0c689c3183e0504600432581c20abc05282e31ffe0b94137919705fe0c8413d861b064a05941a1865319ae2e9c19c824486871b740ad913500422e1219cc5550cee19ac38282d905c60f3415682ab00f20d848ff8250864b03841718fff05ca09bc8cb827b17362814615914f0f6644b4329935d198d0abe07082e31ffe0b941379197064209ec30d92a9011e004419283390686053c5cd8a0518aa453c3d9885d225a421c2aa82ae868701cc0708fff04f62f3c5df8bc9082e0f4424691d10dba0daa19cc32505ca3ffc95480e105c609bc8cb82ff06420ab419c8b8b189e2ecc5fc8c55229e01c478887ab26aa315a19ccfff04f60c8407082e305ca09bc8cb92a901220c9419c808f0022186c33b82ad06862f3c5d5825f1e221cdc5e589270e2a0dae3298bd086870d0c5cd815b17090d0e03a82e525520bfc171826f05b20b9c156914f0f661eac42e912d210e15541578a0504be304c7888ca326aa1e7a157c2af0556243413e93e104a10ce617282e305b20b9c0c08177181630445c08bf9175a3024600841909120f448db432585c63ffc172826f01c2024433b867b0b8a103424b82e70922472c0c6432181c23ffc17282e3013609bc04782d380224a9a13dcfff01c20b4c13d915b176d0b4e63785b9189509ee0708fff05ca0b8c13d826f232d09ee13d80e10c362e34324924718d909ee2aa83dd007a2f6c0b08c6517da051c5fd4245a29e41ec84440e185ca038416c859f223a29ac11840e1a8f203820caceb9027b150c42688470ab903867ff813d00c2171c32d80e104f606547518929048a0fe403085b30826016430d8b8916f200ac93b91350f6645f436b87d910563a5427c94ad26ee15ec2cb85f5204a1c4412c8791138606949424245910a016209ec27b027a0652070c27b032a038409ec13d28f22e5a09ec20d1d4630f2070c0591ffe01842e3865b0c36065413d80e1257a0aac15892c317ba01645f68bd3029a2ea40f98b7d041a49bc5eb40e180c201640708bef17ce16cc09e8ba900e205945ee83250dae50d489a885510ba001441692b309523a5209ec06100b20ab4155813d17ba0eec192835f0dae0914a1a8bd917ae21548509306827b01842d98be700b2457442e882d02a22f4c09e927d17d1038607082d300b23a8c19c832112510ce615582b111b90c86030805906720c9436b943510be3ef41908bc924ee310219ccc39041a2e42192c2ad05560eec1b1432180c22174416850f1d290386030805901c20c847518117125229bc2aa850f0f850c860708ea3022e31041068b9a85a7018433b866b0b8e0cd438680591d462a7c43c825684f73ffc30d8c6100c2171c32d827b05a62f6c63082ab05624b0c19a80610b8e016433b866b0e1a)))) (q (q (ReplayFast.packedGroup 6 0x1de4415917d0faa08ec8494779a4fa2eec3bc8d1e8ee70c2468e81651a2e1a5c1dd8d210c5a49dc8be882b24fa347c3b986d709622eec3bcc8571a451dce316927722fa20ac014914d26111a5e6908d250dba19ae6898d210c5a16dc862913510aa000c85086b51a460fcc1148d18861301bc05bd12319e901be0668153028e009c07d8309016e1a5c03793a91a3619ac68a8d13212645f441587790ee634823bccb8317024dbc08a8d1f1a4a1044284862f08451dce84987b310ba18b486286d721fa347c28187848cd719ac36b87030df634946898d210c521b062db91348cd719ac360470787e63462360cb8317020fcc3838d188d7f2d7c5b08753166119ae1db82410c964ebc3358364865314cc98d4115a02a191c35f406f816e1b040a3806f1dc6054c07d80270066458488e8f0b0aaa0454a148f0c822b301c6028d7680df057c05b86c104221a5c0a9814701f60edc6038c05006644743b9806f14d604541ed85630ade273c21e867f06520d8a3b9c0330d8612f41ed46c1813e1b048b0869702a6051c07d802702be1de43b984f90a4e1dfa3c2c4110ecd1dfe88e8a6b0aaa1dfc78e8f171dae18bc2088781a53649da3bfc62d21261d9c83987b28ee71dcc3bf47798a661de43bfc0610156303c36147798a661dce31690930f6621741f98779223a1dcc2aa901b09851de67768c0118061b0a3b9d345087a110c88e804b006612547a489c5247e19fa3b6c7b307fe21746164767a12620bc95846c1828e054c36080fa8d8700cc88e83db0ac615bc21e890f0e02130a360c89507e63b8235fcf51249d1a5e0b0814702a603ec1848d1d016e3c1c44a83f31df902de0b086bf028e054c07d8309016e347233dc90f27790c2633d83f902a6051c07d815f0d2e01743608ee3180e464478680a304220edc085876707ee3bec0288f4d25ba4e9c9d08f090d8619541848f0f264a47ea3b3cc070422090438383f71df51c1e8c880a31e9a4b7400c82df26ee4b4c206858524665082361c35f275e1bc419946c18d7e19ea34bc67b0d2e1afe0a9814723fa03ea34bc67b07f2054c0a380fb004e057c108869707ee3bec02886c10d851a5e38183f71df6014435f86968dd7124c24a8bde8d873c2c84987b32106217434b8f0d0dae3eca360c2590d7e3c2c53590831da63c341068621214d1afe6038c0504e24dbc38186bf081a124c7a885e50c664b4c90d84568d7f301c60286a7a49a519234bc9c3034e131c261843d09d24b4a33dc3f902a6051c07d8161004e033403b8f070cf63b94085867d1572424c3d787a7014a42545358f151daa188410690a71d1a016a33ec0a518f119ee0b083f9028e3c1c32b8153028e03ec0b083f91e0e19de05c842a8aa749348834019892612543d683d90886102c48785850aa600641f6467396ce2da43a98b368cd709049c8939b0b7e4c5c99b45fd807e24442b98565203e0f822cbc59715661cec55845978e8e1d0456f455d95c62ad43a98ae086a700f422283528a87122436e879a80ff025c03f452ba51e45aa274c4e925d114a60fb82752925136621e83d88117028c9fd8177002e022a254c4912635111e51392f1031910fe8c08177014642da207c0c500760b1c21f80e887eb126420643a18816111c900411b84be428a07dc0fb14d63af207dc11b1d9e03ec1148ec486331a6c219844a81f703ec1fb8d0e81f703ec8b08ecc823703ec766840f1d82046c10683a083cf0c64983411b81f63b341d080fb1d9a046c1fb8ec50c922fd45f9915125c61fec91c8dbd002244ac92681e682373b1c08d83f51d89046e2078ec11d8e189c02b811b1b7a02ec1bdd3cd214d046e07d91511d9903ee2078ec1095236f407d8d0f004a0834537855506f63b1c316811a87cb496c42d437b89b20f9208dc11b1d7d03ee07d8ec706f612a46de840f1d8229bc2aa908910aa428429440fb895236f40168bf517e603ea254c52b1d9e12a4687822907c914ae2078ec10952343c8a787b30f3a14a69838ebe89532fd45f985291b6e3b1a207c4a9081d14a601490930f66217488e8555281e0dee1f9837a896703c409144ad87721e3a254c3a507f23b1a20fc5bb0c724e42207c09f1a1d0f961fb8ec487ab110c85d43a58cae4d2a1d0d1611a1d0e6e87c909286f73b144468ece86ef239c849436ba84a19fa1a1c269041218fc110907501220a84008801928ad0ce61c19176863f0f2498a837d02710bfe34a8e1c832f065c076816e855f1a5c18582ce81ff03fc5a842a588622a92024cc7321ae17a2023c2a50092011c20f42a580ce01a410e907c825f01d42dc8417104d0176070809f00ba0ce4070405d81c20c844ff834306d604bc5c490930f661f6402e89ff00b2028c0308051250a41d41f68259188e15ec812412f81c20c841b589ff06860164030863506ee424c3d9879d0fb2028c09782a500a24a1483a83ed04b20abc17f857b0826187c2fc412f864204bc1fa8b8a825f1ecc3ce87ab081e0f440308071037e16dc94a812f0ff90a9607080590146063c0308071016a0a941558b77189e06fc84985b70f661eac3ce93d5252a09641b9831d063e4de463b8c9b076e4e3415088a107aa0f4c44f820b05f20e843e488150ab220821bbc059014601845c090930f661e745fc93d504b24a141fa8c0086d70c845cb80212126) (ReplayFast.packedGroup 6 0x27c059468f8e961a3a274c3111b9108261358208886b10d4274472d87063d1238ec61f2615132ea1c84ca8dd70464a0446cf80ea500a354d45b1e9d1a3e30d91aa8cef1494548465f88265252075c18f01d5181620093be8c030f449f243ad97da0eb22f0c1af0799177e04781a5012517760ff858e8b031a8c1684571893620e228ac2df21d113ae6e38db3029638aa23bc6290c4640020bdc17b25250d2623b834902b205740aa8db489cf139c2758ad70e862b4a275c7490eb62b82273cad915ba1d1456844dfa1ea20cc28a86dd096350ec47d44838726186c13c88fe88ef396c1a48dab02c6376a23ac47508ee120c55e437f9e76143c79c43759b5a055c703434986923a3c32f8e148693396c6ea433d893a310a181d01921250b5e1c0837f01210ade07e947e8553178c3e9429786da0e8a0fcc5a10bd9059e208930c825b4ca40b387bb101101e603c812d076a0a5c3ba86cf03f248dc1c186ad016a0a9e8ea8092852f444c1c1877503b61cc214ac4c3025104b614b877500f20a54125812d0cb60a9c88984df06710a9e03c8295049604b414b87750cb60e0c1538ff122250a9e3ba829707060f34188816908dd04b61c18775025a0a5c1c1877502d20f341888425054e444c273846e854f1dd419c81db1e250a563ba82950672444c39a4295852e0e0c3ba8169079a0c4414a82a709ce109423742a793e2103214ac383052e1dd41e682dd03f202ec14a826f17610a56304918683f307e40d28383052e1dd41e682df052a1ccc2759112852b18043948e55031907e61c18775025b04b439841718622240a0b4c1a9211501e603c812d8d9a03b6367840c80f30a5c1c187750dd60a5496781a9034a22741e382f7035e063c44c83930e6648dc39884c925261814076871d0ef215542ef85dd21fa05a403c8b5b162a279c51084b116d901e60b8834100f202ac36e87511de204b450b417194462bf439689e882d329d45258a81067a1a3a076c29707061dd43758295259e06a40d2889d246e1cc439983c705ee06bc44c816901da17740b889b309022c8a0b8c171090a26720b8c485135a0d244da40ed8bde05c407689fd141e28344af8867039e21343f88afe81db07e435485ef05522ca458189b315d2219c15380ed056d0aa61548b0109062672154c1f90d5217bc15382a901da120c58e8ae710ce0ade1bc8798855307e435485ef135e265c43383792226214c273858101de26aa0b8c97514b2120c52d4169852e0e0c3ba86eb052a4b3c0d481a5246e1cc430285ef0e6613241e382f7035e063c44c8711072605a418185710bc2177c88984e703f20adc1ba82a90d520b5c0b886768ae30e4c14b87110eea0e0c3758899052a4b3c0c781af03520f1c17b92370e621ccc26481a50c0a17bc0b48303016a093c7458eb50aca444c0e681f906ea0aa435484c90d5a139c76182b70d0215c416b867701da1e8c3f780d1057519de4f289d513c60d263a8834900f10b5e4d2837505521aa40b8c0ed05ae0d2c0968170856f07e4354886710a63aec07680ef1342219c42687f1056d0c0e18186770aaa16aa181c973149a0c0c51c46778c360cf403c83e905021fa43c2883b14f226043b184b1825a12c433b47858d1e25ec51e830383f60c0a347c61b00f20fa43a882810fca43d42e980ab0bc2177c53f416982d227e44fb848312b505a634787850f22286c4b68a1f01a2177c2ee833d145612c40b493328f231a1c3c88a1512ca0cf42ef85dd01a201e40558a1d05721b740b4c7f50f7605a403b82528f230cf403c87510906259c2ee896e8f0b281c5008a030bba21c4504468f90ce21343f882b712ba281c2418a00856f1a3c0e7833d056d1de639886050e664a4c26492370e3a1de451089690906285a3bcc77914ea2a04241897c8ef31de43c28b6b13c21cb457c478586ea0aa43c28afb13ce07dc19e812d1a8203b45ff90848f0b1e144eb833d00f2146c31e82108f0b0c0c0fb848315dd1de65728b15134e1cb60fb83028e3b26c45958483163d1bae1828357078d19de068868d06922c2232fc15702ba36ba2afc5bb0c6618422adc55b0cbe157a322cfdb260d165e2d9855da23649da217c5970ab90c2628a871d1fa508ee7a8909c81731314a3286ea816f29ac0378cf50476346c05b91231a3a059468b87790612348405c86451a4a14d403b842f04a119163c28d1d1a4200f401483dd0aaa1e4433b8d14817300f48918d1d14d63444014894d1a4a0f742aa87911a2a02e4322872d1a464c949b58d1e8f2349147e94787848e17b23bcc23b1a3619243bc878594d634423bfd28f0e091de6690823b1a3601bc67a91231a3a1de436e86531a491de60378cf5005200f41ee8d210c361554a2140b780de02dc87043a18e060e823b9c1bd27c11c1e96c9088881f480c20785788d2f125494784c4847701bc67a823b224643821d0d0f707423f42335c181036908ee11d830980de48e467a423b97062e04690823b1a2a0c24314861f1a4a348c02a870686130c2468e81651a2e08ec68a806f19ea34843e08d110d2e349436e866b1a251a5e1848d1d02ca345c11d8d1500de33d434b823b1a2a2e047a687068d2f0edc15f81190456525a335c5b71fcd08ee335806f19ea0c2468e81651a2e1dcc68882c70d2e0eec690862d0dae12c41b18d130636)) (q (ReplayFast.packedGroup 6 0xb6c1be90c906d127f61b38365060a4322405c6d523911fd628b93968c67282c531441f871e49fa073c41f0fea039c7798f8e883f1fd48b080e70b763bcc6bf8e1f0c66202c4fe841f0e063f742f2820d141d27f607387f51de6387c108880b0c6616ec883856b029a27f477d480b8fea45840738ef31016285c7dc80e71afe387c7ee9031041a18cc2dd91050aaa056c0b0814f1ea63a6477d9181205e1bfa50dc31b02f5285e405824d21a1202e3fa8ef31016039c70f9031142b05941084a0f8aaa44147dc4a0d8e7214da505ca7b0e8229f245ac051250a467c05d47f5916a171c03087f4916b45841fc88b501ce3bcc6a14a07882249dc3d58823140d282622684d4940f13542268eee916b3bcc45a80e722c23a7245aca0722c20fe407392770f6220d431988b4940f45840738d74916b16ec45a8d83212e280a502c3f91ac5280e0a78d189403009c73649ff805e4432235c24d0bd904460b08e7c807700ec163811108d5201e77c84550926131231cc4972139039e31c880701cd27de6c58d3102ae340a31cc0e70c72202e12090d08c730fcc4fb863907e608448b08165101918e640585bb01ce18e42b5910713fb125c49383dc93f3004c3fd480ba472202a4fbd1612941202e40587f693eb00a40138e6e9017039c138805d101527c60a88dc681cf039c8b083f322a252824f3c06f029a394219cc3390c29039e8b080e693c70fcc4f140e781ce0fcc1fb85bb0c6649548838d030e0627160af82108fd32f945f1867e8dff05dc9a140e7a472039a18cd28f2211039e4f383f30c6616ec883909d06324a3c8688ea5195a32ac0738077049a1be41aa86ff00de127c4e287e90cfd27a61fb8d5693cf279c0b080e693cf0fcc8b094a493c70fdc6b240e793ce18cc2dd909d0ad6039c21989e293cf45844f2c3f32941278e2b5910725c2039a18cc319224914661cf851916612786394871f0a75275e909840c912f084444b93ef1e712756289810d137527168e28733030a09b400b8134936b16ec12390c2936733fc0b28d049363030c138805d007e08e416389a1284a159c94649af8aee1e1a4d6c14f016d26ae05b89a10ace46a21a0c205054d04b64d38838800745f484980030faa43d48629295068204b24d3d17d0faa0dda4d2c15b02a63ac24d0d02922124df24cec15b02b24082401d217011d1e1e3818786881f111434b840e8a4b124440185250df61ac48fa4997a2120f6a4bec32b027125d621e912492e70fe4678496f892232fa4b6c013259925a632392e692cf046c670495f871e09b24aec0a324a1157e299855e904314cc24b926909860ca4410495b892a1032494c5371289249e009921e916b13f424488b491cf18fc473490d888a4afa480c4970651157e2b5864b04e201741e194730abe50e492648e784d2204c8c848dd87f2338a45ed2ab26f520ce019867187b620cc1ee44df80660114350916d013a51e46bb840102fa393c03380690cde19c406581cb00bd0c26415830909be1554a4548b984ae246245bc4990f5a447245ac56b220e31f41ec413b893e04ea459c075037e52e2458c49122923072457cc1d204500ae28b8706801f00ac00741158dee3a2408a41eba2c2094c0f5400b8006002a0e2c1c527a521c61288ad08feb16ec319880b213a2d1c3fa8f5110e122ae6bc8f8c847716ec3198b470475229e9ab911c914314743e14897912e02c41cc83e891271f6c3b447758c5a1dd22abcbbb10561f549838dfa8917110481487ac84bb1f5487a81bf0b6e421c86293d5244a4a5444985570ab21b6c12e848b23bd227e0618efe9133097c9104897872a4ab2079c02d012a03ca449c073248521ee9838d588e0f0fcc1fc8d2f013e1c1a413c59322391c1e1fc83f31a5e308402c80330e0e209c7aa911d07b620ce2b78563203d209e1f988271e6e3d644198dd70a1e21ec20881611eae3974448c7eb10cd21ee1f9862d1066375c3b392b102c2000c002882b02ca04b4794470787f20fcc69788271eb220cc6eb8f371eb629ac88e8f210aaa1c1a438c7030bc9219e0a780fa90af1c8c29c412d8faa43d4862892d244a488494a84ab04ba04b2429cf8b1edd213684090d4908f091c97347f58c6642747a887f4904f45844134405801a1014a4781d49077468c7c64833906642b241cc863277520ce04a882787f20fcc697455f8c8e45c21a1c573068508ee2dd909d0c66282c11d8f510b0617948b88e0f0abd2086376921f087a006c40ad04d0cfe1eb482548138d5e50f2040c23f0101202e2dd864b29622d1c2c1823a901337746ed4807848643423b5c3830ed649fa402c493087a4b92401c49124c91fd6126926a8fe71fac07d47ef8c5a189c7bb423b8b7608ec8c647e98b06157a0f3c25f041a079a3e9c0c329311f261fb8e1e860f1a8c18382ce8323064c0c846d98d3e1b623e0d3770f77161412d447f88fe2ccc2338b2e88ff11fc2368b2c859712f41b441e3860e078c16547a38dda130a3cfc35b04a51e6e21e84c08f3345dc0ed87328ee31dc40a090f08ee343fc07d40df86a2037a1e4c38306221dc41e4432385be475a15cc2b926720c8a3c8c35b259d1e1655682108ef309dc14b47758c3e3832356c6ab0d5a1e3a3b1c40b222911de31784768bab092c2ea44a98a4a12a20cbc36f032d04be1e8812e8167) (q (ReplayFast.packedGroup 6 0x58473f41cf81ce01248299151073103d628282410092090c37e9399042249540738739129215ac8b085c701ea08f416882b90e2a2d8c5ac8b1305f62d9c2418291050629f457b81cf0a52499c2ad42fb8efa423c59b82db066e211459342b98e7236447558f9f02160ad44d18b13161a3efc3a18b0e81eb090402482430dfa4e6492a827100ba039c39c850901a308440738cb91d56034456887ed01e9090e138805d0ad6441c2f6938f249a1aac92b850505221afa120c7392252012415c871501ce1ce44a4856b05f62d642bb8241047a090c108868705224cbc53e8b13039e379c0b28f988d0f1ce42418b370d224c4c3848b130d960cdc59345778092039c39c82b90a131c5451044e78d5e1aac2d242b981ce414c15c83250733039c718923902c23aaa17dccb30bda090410882b90e2a2d8c5ac8b690db21d3c370829116ce3e6453e9313039e2c4a15cc24301ce414c7188241142903462bb89752371012635380490d1e1ce429b804989ce14248b08049128a03448a880ba81a3142427380e70e721a9c86b8b630e2a012406883f322c2171c03080e7128e46bc1fc8d8681a3039c2848b630e2a0e644a287130e7203447298273a4724b8497140d18e7203443be908f16620b7416d831514ee09cc1378af081a30cd45af848306b20d3c0d281a9161a2c8450c89d901a20bec34382b88d4f441c07387391292139c2e380610e9214fc39e85370d561a9a3a4c5090e721d6c3ae831112064b8a39ec22d035e24c2273c04901ce18bc3118399a2c202be1fc8d6c8093142439c80e7009202bc2b589490a7e139c5b18715073223442f644e78e7202bc29f80e712920124284873d0c460e661cc926112950e661cc84830e920a4c27343998e72394c2b591610b8e018435586910efa3efc8dc8243119e28bc70d8e3919e20e644ea473d81ce1ce44a4856b0bda14fc39e41f98aea1792057c5090b8e018439c80e7015e1c54311856b12922d8c0fc874b141907e60738739129215ac88385ed081607e429b48d1928a0a4c3ad40af815e0124073894b11a11a3e25e92e283f307e411682910d1e13124a5d16112e649548b083f91af6057c68548d18092039c468494998e6435c88348d1a2c202bc4b988cfa2c20fe46bd81651b311cf636c829312961cf44a446d98db2436c59a474b897a0f62347d257249907e63558171a49a4b8a024c5090e72039c120874b0d1e012438a853f03f10126347874b0e72039c12080490a12233c29f8170919f1a3c3a5873901ce0904284853d119e23448b0908d0b6222f41fc8d988d1f1d2c28480e70d1e1ce429b80a312891d2e9cc91510e96039c3118a2f146e38e40ab92391b7528de91c89a4945f37847b6923902c2399a3a5c62301ce063c34780e70e9645841fc8d388e971ce428485370e72039c1208049076e028c3a544bf84be269c8c2417184821c0c9d68739097e1d740b8875a945b3a640838d7e850b0a1444342c9a0a618947f441f98e720b245b1839321ae4c9c35f81f9053528860248ad6928f3d2465240ed98e603b439746d180a21c5420885091052251c368882304b215ec4e192af07e10e8612083a081eb1ce402480f5153117ee12f85fa943f269c4314a1da70e123c7834a0981463d3412093a0936737cc9838de4928f0144311850908321c5441688290da21f64411857b0ed20fc42038a0891ff0fcc6b14853a7f601ba39ac1e71f8517ee2dc85fb260d0b265b18735166103d61649313060a03d2347c7390e064e4412083b7275e31cc8d2822c8bf71f6c2fd447588ea214a241c0f50d1e120c3af874d16e1120e34780f5167a1d1459c427591fe251c2418274928f24cc13989249017202c2064749928e1d244a7874512a5251e4a589470e8625124cfcf49284d1fd625287f48673102c19c4955a68226ca45bc49b116d003e03a800e83d745d40f5477180ee1dc21d0d2a5074110de009843690c31d5450f46d98eae287226fd07f09bd1ac635886d890870b94421406590c20192133c64304cd1c76209871c926f3a248c743038b6e0c0a421c2ef108510b65f8842c9243058474c427584ea248248fc1fd0c2d24763838f528223380c0888fde88bb246c48e873b123d10de21b80ff08b924d6282851b1fd5214e4cf898c8a43214c2908a2d28f63d823aecb5f14422d823a9c753126a1d5c3ae8954926b24d43a789368ec31d543b0485390a6529c7b34a2d8a1a13fc7af45218a423e2c2848f68945705dc09b4a259dd6142c9ec4931929e254c39d89508eb72d8c5b0874116611d2e49889450e96252a3a4c75b0e92255a511ca930421215e3cb88570f1d288639d8b62927324e4510875d0e96255a505ca0b042128864a7874712a51d4e4a8894f0ea624ca191c32328e11d863ad8761167d1afe35f8a2116ca1d7459a4a218eae1d543a78b32943f1d843a48b42943b1cf43aa8b36871f0e3c3cc433f95aa2a6419f8aa2942f19d422b4a0f830a09b2339c6731fb22d943a08b328f9b1ac49c940e7a18e039a19dc33b0f9a2c9219dc33b068a0cfc58c433b96020cec5834939926624d43a1893893e327c4108438b871e0e2c30a4a0b941638ac0b18db2941705940af8ea493e34f7c4f88e2a8d1f03d485a8b5f0e8e2cc2116d007045a42bc347874f1681214e9c0885281cf4544073437d93fa) (ReplayFast.packedGroup 6 0x182e090893b08f623ca21bc80d20610bee70f8d7f1f1e28b4582421d9c663d9c6c98fa11d5a041c5824063a326220412182fb0c42018c71884df00c6387c054844f05f618847188bc7178a376428380330ce214e410e80f704a22b0a031c06305f6137c310803320c232e465b8437022e3aac0b09053223a14cc1ed85630ade10f4487867f06521bb4108935f13cd10de01980f1808a0274033406385f610dc357806328b603c42d6c03328f219c2078c2fb086e1abc031945b01ee00cca3c804501e244742b185ad04f2182c29c8123061e0c5c23f45ad806610dc17d80630d5e0114078947928b6158c2d6860b846648148c3860b0b86265a305c6130716432a2d6c56f00661abc078853901ee048c18783170b5a11a4225860f08661e54305840c81e30bbc078886f0a9e16a2031c0f7223a018c3414437886e0bea341c5a104a22454236891a886f00cca3c804500d6082c357821d223a19c42aa8682843b00cc022806b0a72087477c8f4b08dd0876019804500d608741ef85a110de007421b845e8d5f18847b2868722461a9e0a98eaa8d0f3d940ad90528d0730fc8828c528c1f41540b08eac87df3d2c80693452172209c1f745b5915a121446b4249849240c2259c44f139a12145a942fb85f600cc44a809d008a019c03480f7223a16841fdc3fb12810bee44082fa87f711b44a742fb80660bec1ed80a904863be4019912307b601142109479087a44742b785630aaa129402b84b30d060fec343887d10921a3412b83350b6a387c7198bc7089e1bec33f8b0b16aa1af499545b593ea424c3d9885d0b9a174c2da860f0dcd1a362368ac68d0f11b434343fb96a6113c1fd44b38066448c022911d0ac616840358317024612cc17781ca8d0720744418687089e387c341891c8d0f2d4c90e8b0a8d07206c42489f521261ecc42e85cd0ba616d430781590dcd183e3468683162d10864e7830700d50bee17d84208aef094456c44219ebe02a429c850710e10f1e00d843685f702a427d853910e109264908e1e81e7153c1f340d1a1724b2a054c0d1049203cc1e383f31fc202a417d43c7849203447fd8e0905f60fcc7f0888d11023ff48058f848493092407980d107e60f1c8368c8b1996410c2998509003229ac8918421098229bc261843d0dda1eb2210c257084232147d38eb3056a02741148d9d20d608343138a330a534b5454d43c781e622141e34509a57a0ca41dd943900310f1e06880f304920f1c1f98f031e9229ac96990e7003214241fc8da08a1318b41bdc5330652095c568837b08e62aea1bdc5330652095c568848108ce264485c8ac6815302a470c40d79eba035a124c37b04910fb62c38b451ddd0b2601c886914de4d9496982b98ac604a4358424981a20fb4164824901a20fb4079822925a63d242bb82b90a5214222bbd0e70ae64464218855b88ae0b7c175817d24360a9a294c4130a52143c1fc8d948a5318b43c0876700423522284c3f91b3d0926068824907db03441f68e3d20c60fcc821888d20d6189c20988811f4e143c3c043ed81a203cc1e3c62d04810e6629c8aa1128903ce079837b81a200e48c98249066f014453587bb07d903d602883ed0b0a29ac01c825a81e7034407980f485f70fe46b440f587e63f840289083048602eca0d40f381a203cc07a42c987f2367207ac3f3208638f4114906b0c4e29ac1218fa701763674106837a81e7034407a80f285730fe46764053a106014c777424987e63c0a07ac62d01ea092405d83f328363c0a124ca6b04860fcc12442438066090a141ca6b04b5092640c87071f26321c71140f58c5a016411483f3193a20cc05d8919227a17f47c940f381a209241f980bb01ea506c079870681eb08a407a424981a200cc07a824391021f0207ac70707e603ce81d815b1c45034682d905701a203d4442905701ea3fac7b080f320b2464c6c682431f3600dc8918c8502aa3a9a079d19301e503d67f58e2d01ea14cc5358f9b00520a0c82c86210b660ae46c691350dae092215cccb1195e00cc88e83db0ac615bc21e890f0f4619fa141c0f51c5a03cc6588caf22464474753856f104201ba07acfeb1c5a3d845358f9b24ee03d43d9905910ba188484485552406447475381211b1a02ec11ec10711e503d66588caf045240cc41986b281a3415c07a8885209e3d84068815d190903467f580d11b1a00dc7cd823d20b2090e3108734847b0344079cd8d04520fdc81940d1a2ea3e6c88e855501e64164068908881e732c465780f281eb416c07a823d20b2415c2d98feb0c4238b41218d8d229e00843d991350f3a1b5c1248f9b007e0fdc81992d326ee0f9c0de86b51f850926657820d214e09641fb903300a24ddc2c5817f9386069c0be817f126d090e82b8feb0c42090683f809d039d08f611484df0c1d073e128891881eb413c716815b1ec1034642a90a1260e3f0a024c0490e72039c8b0894901ea073c92a80d10e2a08f438182410a0a2d8c4ef86251aca042c73f42418e723efc241830f078e0bac092423d8e2a14145b1862500ba318c11e40d1839e49540738739129245840248cb719723aac282823d0e061bf410880d1048209240af8e308483084416882b881a3039c65b80d0847b15ac883924d271d073e39c912901ea039c39c89490092073c38a8b630c4a0b248a892391c0a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x47bc41584111c4205746f28bbd178209446f988c904b9019600182b3001218b4054841107e6019408187070a16056c3c087671f22009c0a08e6d202e3b42081c2430565019644082b280070acc0048003013a18b40e74003815200241598103000618b41f98e290a06059c4148bc3013a019445189451c4e14cc1248e20820722041f785030c5a040a0bfc9d9090a2d7a081c25115a2246456c81ab02fd000e0c7862d08220fcc44a81030a061e0495887671056001401380031ef1040e2088503256220ac3b38027000a063c31680030066135c1bd811724061114a1880e508aa079408144d78822140c958882b0ece009c002818f0c5a000c1f98fbb08224ac44158767000a009c0c7862d00060dec08b83f302ca053c76c8ca91f5d0dee1f98e748567002405482b306f6140c31680bb073210441fc84d7240615544258ce089af33740908cd9021223ca21bc50b10110dee00482b3017618b4054837b0a7e4fd21bdc009056618b405d8399123202a41fc8503128a09442088503256220ac3b38027003e01641bd8141016e10dc8918d0b134e33ea21bc49704a61bec1a984c516fe0f521bdc91100b22e1c67b9203088a15542b389c90f86243c8d091831a710ace00482b306f629ac00482b30c5a02a41fc84111a9e140c3c044059ff2511a1bdc3f919e50ace00480a914d618b41f982b307f22de45bd8ce70a06059c41688290fb21014675801906f5101641183f319ce1044114937706be33c42bd919c880328cc15a852886bf4b4ca0689c2856710441fc82b30a0614cc31687810ece2b440138257121a33e2159c62d0822140c3c092b10ece351c41580050912489469e41d3a4121d92004c1d3232600240e98d8f07ee03d481a428394de158c14141d38012074c1598e2f1ec6448c0a98ea8856738bc7b1815b20a1074e0048a6b1f3a417c6458cb501520acc8288401206a0d7c6c78033089e448c88e8ea907b61a7c2b1890f0652084412b82b503a50d7e004905f14d60acc828835f080314cc71791230a12271475442b39c5e0acc202816108023aa2202cc7b20690ace7178f9d056649dc3d9879d111a41749838fc4856738bc7ce8d8f229e1ecc3e5820d00520584754803d25a64ddc1f381bd03a20acc074435f87ee40d2168c4191ade20e2074cf5d27d603a20bfc4851321040e55d899108ca2b1a031c35f1445002608180f5020645d408188850206018c054817f080a00240bf803907ee324c64a8671206e18840f38fb8801305fc202817f086e14e41689365088211242448a6f0aaa00241fb90391926325481b87ad209a1c7c94786110b261e3221bc3f720610b4621b82d10d6510161fb8f8e85a3055c341417f82fe448c6988d7f089e04846818109172e2e6401c93650ce23be46c88621139905fe6988d8b13ee2e5c5cc8a6f26ca057410881450916346a004c4190c42083401284050011040e53582d10206018c05484d9178a379c7198bc719d208340bf8e2b00320dec31084d682ff122427d817f09af08a4718417f978a18842d992d326ee0144226857b0b16135c42a87e30b9e09f436b825902fd135e20c8823104a135c8558f8889b30b440818063015214042ee9123229e1ecc3ec885d25a608a48738f5d27f613640378eaa89b33d2400c840d26ee16142bd805121123e242aa825909b2069c0f445dda29e1eac41187b30fb21f2c42e802125a64ddc114844d1eba15ec2ee90531f3e05841068eab007a0f9c0de81d503a2155415993eb07bd17760288621083216cc7d98f890bea1b5c12c8711138622d42ef81a702d628743c9912909ad1406168810300c602a46c98b99172e14046c5801906f618847488d908a03351493b87ab10461ecc3ec84fb25a64ddc114844d0af636447c4841904b24ee486c42d18206018c05482d10176379c6748dd9041a141c08685010a72448c090825111c11406477890720564bd2168c0bb05a2448c2808e910d4e3d92280c621039d0b4605d853905a208a48a787ab0d0e01c43108249128a141c7af42d19b16056c69842498c4216cc45289ee820729ac081421d8dae4d7a0e9c4431df20b4454b410380c602a410e8249224600f41fb8e1f1f1e40c48a787b30f96438c10681d3160a0acc0819461029e3bea124cce91afe3514038927700521eac1248d8b0a02480a124c5dd26a90876031821d1b260fdc81c421d843a018c054860b04921f241fb8f8f1d32042c582855507ba183e009885284930fdc124460b99d235fc6a28d0300e249dc0b087ab086e182c24383291389182e20a83d10ffa17762db89e88a0349dc3d98555279e27a217dc5a50bba16ba004d0891922002442c421d80c602a405d86b3043a0bec89184370a020fdc0ad8e1e8a03056c67442fb82420bec29c850711de04340848d0285f715cc01f83e11df2141c17d810d11e623bc47884bd0b9223da17dcd7f1a06113c08488ec843b02a403186b30176087428084a50a7250ca10ec063043a448c21b421d80c602ec0548121086e1acc357810911e6238412b821d1df223b417d85c911ee1bec0a98e3285f71acc22782fa843b018c05d80a90d661abc090860b07b2155410e860f0b42141c08488ef11be1e2413c88e88d6734c4309c3f71239183e30786130d5f340c341c3f71d31184e084847911e9183e49e848511d5) (ReplayFast.packedGroup 6 0xfb42b886b08783057438341c58daa10320e0c045030e07044ff81c5176109063c08f950f0228043b341f3920611ba056c57923fd00c60198031013a011405640f187e63882057c6e507ca4572054c7150bf500c68b08030808f20ac3ea89b28063225405780a9112a29ac02381f301e200c431780af013a09047128f950a3625143c0852723b509061f98030808f03c4018862f0e7202748e0851b125100c6078803109be1efa018ca6b015e00c40f98cb5191600cc078873904820f0489186c3008e44741ed8527097a0b6c1d483ef045a4324a1f43c1815e40d4018824103e632d4645803301e21ce436183db0a4e06ac77c905707de12ca120c0af006207cc71780f10156095c1cb8aaf117202ac0d78ad10a0a057c82b871b1d5100c60f980f10e7200c40579051196a322c01980f10e720f04288809d008e0b6c1d4824112061aec34992ca848303c43a986d70e7225144a883fb0482138c29b43c18e7202ac37083c0848324641ad8938815f03c405787390063089c2b991e90b5e469417f8030815f22141208401015e225408840af912a100412080af01e21004120862907e649dc8be882b02ce47047f04467805249dc8a6929a880309040788f811c0a1004233911d0aaa22342cb8fee88cf18744468fee8803090407884010c3a137c7f74401848238147c0927708020904702911d0aaa448c73f803307b6057c1088fdd01e21ce43d987ab10ba208c93a85d30b9a1b5c20390fd07de201c7f58935089e135439d8b52880309047028fe9029e1a8477143ef8d56469448182d9076a1b0c12882ca848303c431582408783095c3858ada8737489c42a90c481e347040784399876a0ea417a42838f66435208bc3f3207d03c68b08009800600247f680f11fda0fcc1218fe281e30fe46b540a99fda0fcc7f14009801200e400180a905060fcc8c98a04815300e48c9828301523592057c3f31efd02a61fb8fdc8013000c057800911ba0fcc1218e02801300240578003015202ec23380f10732448c0908117021a054c479861f04523a1a1ccc3990c3e0fe41bdc2291ad9045e0a98cfc81e30fe469540a9800602bc00482430e0e0fcc054912302a639f2054c70707e6056c7ef4009815e000c07888dd022e002400180b1015214cc28440a9822e03c405780a9000611cc1fc84fd045229ac6b68d3f1d2a20bc93b43378b6e0004849411781e202bc001846681e3000c058800901e202ba088c3f31c0503c602e80f107761bec356837a81e3027470c80330222045c078411187e60442057c0031c0a02bc79c839b015e000c19b439ba246054c73f43379e7238140ad8fe8815f000c00480b1015202bc70283371fd21bec29992bf088a4d7c0378e7e866f359470281611cfe00f41cd83371fb90e6e2448e05004201c41e8841507363eaa057c003001202c40548c6300ba02bc7f4837b8a661b0a057c8951c0a058473f8117015e15cc11382c7006102be7ee8e05091210541e88f8107de49da004c003016202a400483c1015e0dec05d8a6b2246095c09088e107f234ac0848cfc86f70fa41f982431c060fcc0ac8f36815f100400483c10a66119c535825704520dec30f80ae88cf0fcc502440187820024299809d0a063f5c48b43c1878200220d9c533217e05dc0d993fa878338141f4912302be39fa0d9c1b3036e0f04860400987d200242008dd302ba381a200c3e902ca056479d40098802119c70388dd09fa12241f98e031102223412b877500123832233c40108ce0fa40b2847387f2359a233c40107d20fcc0b288951fbd10061f48fe902ca38121f7c7ab244e3eaa1c1c9cf27ed0dee568848108ce11cc4c88ac721722aea081c79707061e32004c8c9118e46fa001c0a90012000c645810306f60fbc8c984110a060fcc7128ca114d63e543c08627106641221f7c37b23260dec05480090006040c1f78c8b08220fcc81e8e251f2a13f43c086272092100426bc15b0e0d10061f98ca1006635da1f7c3ef0e0e0fcc81e815b1c490fbe113857307e640f471281611d3e045c01882c702ca02aa1bdc103000600241f9915e820703d4081425d9a12042469b424982163992081c2430206000c00480a904ba02ec124837b224629ac208850302421e044798f25021a352a12ec003001209741bdc6271d220dea12ec103224629ac001825d19de39146f68db90a66142410680ab04ae100212ec1030012000c054912314d610449698f5d27f6140c3c08ed7028e39c2081c003015200240818881111a097415983ef1bda155c72143ef81520024001825d020622341f786270fde056c83443ef8566220420887811f46056c79242b389fa142c7b5425d912a040e004825d0006040c12480090006322c05482b30c4e12241fc8ba11b46161c1f68ff90c2223f43888573140e352a1bdc3f91b45097600480a90006040c12e42b387f2365a12ec41104921e0412e8a6b1a9509762119173105509261fc8cee8207002428180a88007040c8c98002839f198c726410380060024054841102062214383850b07e60fe453785552789000600080051179040e00180090152104453793650aaa0fb408185031095040e28187c307f2357a032c3f91ab1000e00480a90566000c03281030e0e0fcc28581cf03ca229c71341e587e62f0c02c8832839f1c1c1f98a6b0c5a)) (q (ReplayFast.packedGroup 6 0x45441fc806108020fe40308ce70836039c6c3801524ee1ecc3ce93071aa9046e04b925280c329ac03083f91aba352c1fc8061002a08a49bb8da30af6104c313811a80c3454400a806107f209cc0288cef1aba188c8418da284e7431c7a491af04e50b0e00a827108360b0a2adcf47155509ce20d801504e2039c9bb858b25a648e49718b1b086201442ad82730896404c351826f27a64fcc31493670c8e19941b1824d085d0b0e05d82c28ccb33cc6cd81611a19188e50f86228cbf158c12d462fa436024a2eec10d0bb9156e97192d30862106c00a827101ce506c05d8f490ab518a691c937725a6081c26c854904dd05a696881688c47104c313892a8b2f09641af40cb819600e43e043198b2e0c62185c30b05e9182e04680110dd517d69b693ba8be3050405b45dfa72e1fd4a2e45dd8216399a1bdc82306f517160c388868aaf496468045098a1e177a1f6c497113d0dee24485f113dd0b360a680b6857f4ea466d814919b10a26391863b0c21078620984111ff901ee24b807b124e130a0e7c075091e4a820b3c1450fd63712040c26900a223944e1401581020fe447f83f901020dec04083f9039e35ac1fc8081002a359c0b388851a56448c67e8039198a05541f441cf81020fe40b38885051234aa0b3c08107f20fcc6b181670bde0dea0b3ca6b01020fe41f98d63171e00546b3805d1a7e059c8d78d6a82cf02041fc8d6d07e6358c67180151ace106c30f927722fa072c41581671ad1032e93c803900a2448c537936526ee4b4c2b1843d0a9e1ac4229801d0d8e1b4c2ee80ca8343068400441cba0264ddca0d858b017609bc1c6837081030fe400a81cb07da073c89183f303c21c1c6808039010205546b841cf802a0fe40e583ed00ba0afc4738707039e0fcc89184d2857f00541fc81cb07da0afc166870708364edc0758ce71b0a4954269c1531a010afe00a83f903960afc1f683f319ce361492a93991a02057c6b842bf859a0fb41f9861f19ce35548918d01057e29ac6a142bf8b66028c0af8d7109a6360c0378177011606cc15f825911263622271c3f31b090fb61f98d80839748440e542898a3a222a0e5c05d07da017400a83f903960a24192cf49235d0a2619291230512138c2ab8d0889c70a24192912309c6142469c44e39e92006420693770b0a15ec9698a6b0836104c30f80eb1a4e34a42e290a30cea199412c89c3056e19ea192cb7b064a46bc677432599e2106c2e3828909c508ae971864b097a0c920e5c3ed039608ac6cb41cb9b3233ac20d81cb1a0a03ac6998a8d028e34722efc5031b29072e6cc841b01d6072c69945dda6ca1ee43e2925f169a005c1f545d3856a2612293d39f036d134e1db852712b90a269bb85851e92006420692d325923d3416f8a170b8908ae02892390c964b4c26c822b0511132e65f92e2886f111490184d30989087610e9134864b4b8c8838f492499080621b8e34802b0fe400a82010bde0fcc1bd8d62840300541fc82011ada143c8a88d6b0c3e3a5441590f51b863542100c01507f2338c100814f1a29080620d83f31ac622d40288ce3094a056c69583251fa9068632f86230da100d601a93430402443206bd285138605f40d080d6876338343688e08863314b41d891c30632132a2cbc03d0aeb16441ee4477a5a61fec0098d7d24360dfa11fc4a5083608fa1e0c10d02163962102d21b00a23d2413782dd040e081206bc03d01ad08161f88f5d04090dfe7ae8457093e04da192c6ff0fa6080610093d2847f145c1bf40b38836186c23b8008802b0fe400a8575064a08fc05981e1078115d61f98ce700ba280c673857509ae2e540518177076e35840b08d01018605e49b8457599ce05946b84401a18e350a166c3f31b0d073e1f98ce6802b484411483f90802017400a84a5039e438467841cf859a0054252841b039e138c25290e089c733bc0758cdc89bf058468442cd802a0b32223c1411a710b3625282cc880301741fc840100ba111c26f84e319e1137e00a844709be106c2ba8d0902c233ba2bac0eb0a0233722abc1531a6d14a625294550a03058467b440188021402284c1531a15140600a8d39094a26746784401802a12941a48015083610040758d2d02ca3372200c015247202ac0ae8d36802b2a340e580151a16052c69143fb8fb220b474a4015a5922a34051888702d63d3400a81cb250a4b4c22684130802140430f825926ee15ec8128a6b10ca20fc1fd8d5b21463522280cd21029634220e5c051274e3d3496481ca802b2a3425287f705ba0b7c9648051023200549694337a4fa20ac8be833689c7058468544df894a073a240c14b19b5071636981c4888f01447a489b108e61f4a124c10d04910b0e0288887088e060c24041cb85ba0b7c0288f4925a641bc00ac03d1eba115c00e86790882072c161801489031fac24092d2837715d40dd422ba5a603f49bb858b1e924b8c32584d9086208ac8fc845689b34b8c2b58b1b0b5d12ce8e486d31015120601e93ec88e7153c9bb41cf8c964b8c3fd92390ad6073c0088ccd28d50afe2dc91471f0d06ee8dd89d681cb046415f81bb01ca10165a692d28803192c50443fb882213f486c43ef87ee38921f6c3ef1e920fb21f7c63f1dde161c7a4845308a23fe4308902d0e5241c43d685a887db18fc02a840487cb29bc2b193651dde) (ReplayFast.packedGroup 6 0x36c79d8e070a3a3a5441581531d021fac7d6892d1dc9036e30f85b3002a4ddc2bd809f096a012c11f8e95105a1f642fc8259293e1dc46e981451b81034600a809f000201867fb8f41002a027c25a815b1c19001600a937725a6012c2cc859101a244fa000c015096a00143168001082651bc9d2815b01e9000600a8005096a0184316800101b6188c7e58f2d0a161e044408f7c81b7001400a84b500c2000431690651eda142c3c0888101b50006316815b01ea16cc3118f2f09fa00043b340f59e660cdc7b94061a6ee15ec31680611c7237dc10085f51d2901869bb857b0c5a3774958882d10521f6441180610b664eec2fc85971bf101869588829104620ac3ea862d1bfa38fc03a85b7117a01841af400b8a1e03d2002c01500ca0014209800b1bfa3ccc0ad8fce80170014209801500960fac83b827100b21f34019800b02623db40bf81411e2a07044d2417f88a6012c2a78fa5003a49dc3d9879d27aa09645d8949f0316407448441318826056c0b08891033d002e0028413002a01946f08e39028a37343f581571b750016002800b0a1e1474796400b800a18b4958882b105a45f43ec800b21aa04c47968e7902821fac76e4131a1aa056c0a787f31cad002e00a806520ee15ec0258df71ba237f42d985f904b2527c0a28dbe800b005403290770af6001400586230a1e14747b6400b8b6e18b400593bb10c643d46b785cf094e03d628e8dda8017378428b8e38800b16dc03a801500ca41dc2bd862d009600cc958884b105620b42aa917d21ea1edc3ea87d92596173c9dd80f501b6002c3b3892d0606001412c881f293e12ac78a400b887600546f08e39028a37343f5949f1b7609640849221044e002a07ad27727aa378471c8259028a527c6e640db9bde3e940ad8f2680cb012c1f5845120ee29bc9b2869f0b2a112c89f80dd04064042030c2591aa500561fc83f300ca06540bf8b93172a4e7407a8d81183a01848118d2f0a3a0052030cb95172617f200ac17f07f2005406d83f3172606549ce841b00c218b42e3813100ca03d46c085251b1234bc1cf807704e202ec2488d4304a2119c48c89130dae444c16b83cd0622117207ac3f901b60fcc0ca817f273a03d41fc80db07e605fc0ad8d2e832b01941f983f902fe0654281850f0a3a146c6c18d810e0e4ffc6c44195802a036c1f983f902fe2e545c980610c5a1d9c3c080271a8610dc6808165029e26ac6b8417f8452019207ac14f02c2155c05b4065832a03d406d83f307f205fc03285030a1e360c6c084cf0e3603e44298d0080cb03d40ca817f01b60fe400a827100c2171c20d80511e920194284851b001202d432d83eb224600641948f5d27f64ea2032c01501b6188c0bf807704e2018420d81812026096403290d500de45f424e871c80cb143c1fc80650e3633ea0bfc3f307f205fc0e5851d1a5d072e06d8077002a09c420d80bb07f2188c2e280b7028234a20cac0f5002a036c1f9807707f209c420d8d870a06143c6cf81cb1b3103d606d83f901ea0654209827f24ee0ada13fc0db00ee106c1fc93a3002a09c420984111b3e404c5d18ba507fe01843d9885d25a64ddc22982070b0a072c6cc816111f6067c18c8da6832b03d400a80db07e601841fc862d04e2106c3b387812562007c013882b105a43d489687d90586101c2e685cf0d121b5c25584371e9221a41fe825904fe06541a383fb1af50ff602880772026069c1fe88b5091e02da1fecd9523ca341a0cac01507e60184316827d032a40921fdcd4d1a16103c6cc42c3802a018406d92b110561d9c002807107f246fc9128d5e81eb005406d83f300c201dc1fc862d04e2106c05d80f507fa101c24387672562009c415917d21ea1f542e784ab07f610dc942825906060b0a21bcd0122463602161c0db00ee0054138841b0176442c1fc82c319f50fee05b90e1028210dc67b42b794d6353207ac01501b60fcc03b807107f2018407a84c908221d9c0028027237e342c1618d8681eb036c03b801504e2106c05d80f507f2005403082b70ece104c9d18d9f0b8a348a15bc07107f201840028027237e342c6cf87eb1a4503d606d83f901ea104c22340f5802a01c41fc80610ece00148df844681b7036c1fc83f319ce2e4c5ca82b701ea36042bf851d0e0e22bc1fd457f87f20fcc6aa83f900c200542bf939d182915fe1fc83f301ea360415b8b95172630ba07ac3f907e6018400a862d0afe360c93e882b01ea35522bfc2b70ae20fcc1fc88851a5e0fcc1fc8b95172629bc9b285632212055c68042b7856e221438343fb8a06360a15bc51d07e60fe46c393a3002a0184958882b105a43d43ea87d91aaa018400a862d260e04f20bfc3f90a06147469a40f5a1ea018400a862d1b85036e11493770af60fe403080150c5a036c07a8cf128de29ac4b38cde81b74ddc2bd83f9002a09c4030841b01b633c480981cb04b233ac812850f07f5036e9698051296e29bc01c923f26ca1ac424d840d0da61b34947811b08a24ddc1fc8061002a18b413885c722ea032c2c585910b260b242a780dd003a036c808824f06c64fcc4e182b70f1a177c0bf455b88ae10d43cd44e384e638a2200c55b151d032e535803910d2032a0e1c12923e6112a09ed087218a1a2444c93bb038604f2139c63b001104f609e857e80c301841fc84e307e6))) (q (q (ReplayFast.packedGroup 6 0x4520f6c1ed228607c23f4d0fb08a51f360b084528f9313ec05747c5894225f23e1c6530a751f061fb8f288f7700f41ee848b07b51ee61fb8dd68f6f0fdc74d455d8b6618742ae47a385be08c23cac79510a21e5a3cdc3f71f211e161fb8db08f034584356477582aa08423b8c10d0212114a2e9c1090ba51db61fb8e28864314bca3e422b864208aa3b3d3070c611d961fb819e8ebb0fdc7ef4753a2ea02ca3a7c3f702791d2e2918dcb0a561f123a4c20d01b51d0e4f1818a8e7b018c671473599be1c761fb8de48e330ec4a0b84aa80c70fdc70140018002018a389c00113e11c460008a0a8e13000444b470780024e1a37ec0010fd11bae000878489d7000427546e780023cd22bec0010af91a9600086a48dc3000472446d580024eca369c00127691b460008b968d97000482e46c780022e62361c001180d1af60008cb48d670004656421180020842358c00117891abe0008e308d5b000471746a78002324a350c0011ec91a7e0008cba8d2700046284689800232da343c00118451a0e0008c268ceb0004674467180023762332c0011b8d18c60008df48c5b00047194629800232f2313c0011961188e0008c288c3f000431845f98002363a2fac0011f39177e00090348b9f00047e245998002415a2cbc0011ec515fe0008ea88aaf00047f6452580023fba28ec0011fd1146e0008c628a2f0004715450f80024142285c0011955142600090548a07000482744fd800238b2271c00120b5135e0008f60896b00046c644ab800239da253c0011d4d119e0008eaa88bb000475244538002340a228c0011b65111e0008eac886f00045f244238002397a20dc0011cfd104e0009058882300046c8440f8002414a203c00120c10ffe0008fea87fb000479c43fb80023d9a1fcc0011ebd0fce0008c5287630004728436780023b6a1afc0011e150d1e0008f0c866f0004769432b80023012194c0011e110c660008f068613000478743038002346a161c0011df50ade0008ee2856700046ab427f80023eaa121c0011f8109060008fb8847f00047e1421f80023f22101c0011e5508060008fc683cb000481b41e1800240ca0e5c0011d3107060008d7e834300047c7419f8002387a0cac0012061062e0008fdc82ff000464a4167800240e209ec0011b1504c60008d9282470004698411780023592088c0011f3503d60008f8081e700047d040f18002351206dc0011e4503460008f7a816700047cc407d800239ba032c0011bcd01860008f9e80b3000461e404b800230fa023c0011c0900ae0008bc6802b0e7c25f400b84b2203a000c01500022234005841b0166011c015400b8002005444680b307e6002c20d80150062016400080e7194220cc81e402b87e6002c20d800101ce005444691931c49007683b8033009603cc1f5400b802a002c00a8881002a000420d80b300620164383801d07e600ac31680610a3a056c7c892770eda1e02030c8332246054c5f0402b805602cc00e841b008f011c00a402b800202cc1f98c5f08360054018805910663f7a00ec061083600540598031005603c400e870707e6000431680e700ca388c2718411061247ba032c015083602cc018802b01e21c1c1f9806502ce36c2032c41b002a02cc01887070056055c078402b8002106c00a80b30062079200ec015232602cc088400b911a000653580b300560fcc20d80150062002c0009123003a106c00a80310e0e054c750402b94d600541f991930836005405980310016000400e8e2680170fcc00a916114d60184059802b0002106c00a80310e0e002c209911d224615540328fe31c4a147412040658836005401888a10e0d00ae53580150002106c018801da23a448c025803325a64ddc12184530a9e16542c5801d201a24240919127293d0016195836680030004002811707e601840008015013e00147ef8e210836005401887070a3a2eec41589a71f7500161f980050002106c00a809f00621c1c0ad91931c4d00161f980050002106c00a809f00621c1c030815b005501868c9801480570054005841b006200ac3838e031c222eec1ca882d225a1c646f9400587e60004002841b002a027c023c03109ad002e313861f01a23f8a002c001002a00cc0058061008e0012030c0152326104c20d8015013e00c40158e031c4a189c5dd882b105a43d43ea87d9027a37ca023c09500f9002e00081cd002a027c8c9841b002a00c40158e03008e2eea002d0c71bc9000600a916100ca0184059800b0002106c83490631ed600140d04065802a458406d806500c202cc00580011ee23cfc7bb82b301e9036e0ad8065802a01948b080610002005425a8dde80cb00548b080610002005403284b51c85019600580b300c2000400a841b096a00140d08e3c801702cc0308001002a0194068800b20d238dc7b58ff50826147431384231056269c7e6400b81a2018405980010016036c79f8f770a1e03d65dd882b134e3cc206dc15b0017002c068d1610029002e030801500ca002c83b857b016600047218e0b0826189c9e88bba8167027c00a4061802a012c20d821f0061000600085c7002a106c04f84b500c202cc0f08005144a108c00483b101a23fdc0ad8f4081a3005404f841b144a108c2e380090da23cf40ad8ff280c3005404f800101a2104c03040d1802a027c25a800101a2) (ReplayFast.packedGroup 6 0x1dc4090915107e702ec43743e782b60d921c9ce0127a50d961b29239025f058421140f581ea0f9c1fe40f5842203d41f38163084503d6108812f0726057401e8671236a084407a885521421a842cb81230c26014410181511132208c07d439387260f9e0ae8210806b021c01a4393825e0d968a88670825f1b4c10840f58d4231242cb40d78216108a01dc0d700762244018813d0a3a103c07a812f0a1e16cc8a787b30fb21e741fb819526ee090c2bd825f046a3e2418d850302f6228a097c45d048604bc86380b2825f079c30d862500de14242b587fb0df21794009840b145503d6018813d0a3a48e4287914f007a01fe3d9879d081e090c12f86d5058e08da01dc07f007603d41b2812f110a011a1b2c031110a19d2097c8850d5e1884535812e84ff21e43b2423784be188442e912d0f3a422413e86b50aaa1dca097c88500ca079c31840f5910a1ab201dc07f01ae00c401d87cd14d61d9c3e480e902ee03d4097825904be270c425412fa29e1ecc896862104fa08340b0807c81eb05842bf40e9829e05841d8403b806200f407a803b01d21b1c368827f006226b4074c0f5058e00f409783f703ca01440a788af01d104be07a803b007a04bc070851b046e09fe0bb8ca901864d0c1938119068108de097836481d303a41f5412f81ea00ec01e812f0c6a05dc65487eb01864d0c193811906820fcc4688626825f03d4163814f00420d7c1b385b30c42453c12f84bf226a1ecc1c986d70f3a49c41b140f5807a01dc01880f501e2045c20886d1135a05dc3f5918126860c9c44a84870832094415986cf04be0f4445f8205038103d601e8077006203d434483f703ca053c1a381770fd64d0c193871881eb04bc07a914f0f661e7413f823706361bfc1b2c14f056d04be01e80770062453c3d9879d025e18d40bb87eb26860c9c3df88d10e32212a097d14f0f661e7442e8fbd06ca212c983833703421234097436580ee094401e80311e9221a49bb92d30a9e162c07f83e70732404c9e983650dae3ecc0a7835e80ff035c26c90c700fe00c433a87d708a20fdc0a5819f0cca05dc23b88b48faf01fc0188675008e01943578631007a083401293070fae1a2c3fed0e32491136626c92390f93058423344d9a18e136491c876782c2106a38cc2051169136601892390f9a453c3d9879d0e324c1c468928909b2286c088471982c212aa06bc7fd01ae1c644488211006204f403b914f0f661e741fb81950e2201dc01f840f00621d9c18c817701864d0c85488b48ecf1474a0b82428e3308443b387190d5e502c0a883468e3308443b387c91106084446b821118922154850871928161c4238cc71902c60ec246bc6ad281605441af47c9842221e435686b10056011c2d9862111ae19948c09259090e474c27e843b0f91235e0a882108ecf059410840d781ae1d9a448c8850a2d220e0b1841a8ecf221438840d78422035c43c86ad00ca1abc28b804718922154850876681af084406b8165081d035e03b803102ca143c28e813d0166188410690a704b20fdc0ca901301ae4b4a3fed0c704221ff420781650d5e502c43c83470296119a3fec8d711ba00c444188dd042200c447287fd0cea502c0a883028ffb1d94a05889102961ff2472c8dd006221e444548dd8422237405980652816054419b48dd8422237428b940b10f20c640a4845c91bb084401888dd0cea502c43c83030292114a46ec0510422237491c88eb25be025ca5b803911ca4a12475c1bf004a011c228820d260e0ad49b948e5944e081246ec8dd0c62502c1b3814b0955237643c863091af01dc91c871091a3008420c8489236e424c0069166919f05141d848c98d820902433c15b10cd231e091815b027922f62ef88ad031522e636e81668f4743cc2c587a305a122de1fb8fe4915f49641a348a98c6e22a2308c6370b7618448169374915b186c315800884e71ce413948a7807a438c84348a587ee059a451c06f08b922861fb814f0585227e3349440912f49643e64895806212d241bc83710ba4fe2448c3f7058522360b087fc911727940cf48838e9e0652440d123094d21f689184528a23478c0fc44b18dba14442584619a3e200f40ee83dd0b86278430c45e19a76042c73441f9892e10320f7c2ab055a0b6417185e106c5071e97081f90895070e33381c280bf030c01e89a1058e32a42b381c700be07ba438c34d1cf506664b28199142121be29c88ef10cb141c289850290a329ac128484b87ee0902424c5070a3e138a422c109021a3362421c5b7056520fe884936490730fdc7f14833a09a22dc206482f8b86170488483e0905b0fdc71041dd807a0772415c3f703c907761ee81dd07b520a63339214904f17740848d0a904706f488643ed87ee177a1a9c35307d920861fb8194903f05040a98e4a903b12940ad83749037448c0ca481989162afa406c14502b61992405c1530dcd20267a483d9249a4d3a15cc3db05720f72403c3f71e411ff61fb81ca8fef0fdc0d042f3936232a417982e1024d1efe0889307047d000e30d87bf00051c66095814b0e31136603e814b066d0b4691c84d884bb1884168424984920972378c415246104562998114800b1bc4002400384e2000a024c4c900911fd631b89b48fe70b7442147efa6a2039a31bc63701cd1fb6221901e83e316cc9fe41158c8e)) (q (ReplayFast.packedGroup 6 0xdc298824b0baa13144fe837d092a0cca2c0c13d03d60844381824f1d2e0c0c0a08674849f063c0f58211049e15ac09e86c70da216044b784b48b0304f407384110e0613242c080f1006e091c4b480bb026203b499f4581827a0acc08b80e708221b1c36880a90262191c92691708647191c3a7424f83d608449cc813c83d707ac12780f123d207ac09e84450ea507ae1278335013e01140f58322872b094c0f6417f9e9205fa191d19302b2019215ac09f03d5093e19a81cd056a04f4005809f01ce093c1918a6d0e310c8e04a8718856b1d8c8c99345088a027c19a81cd268a16041268159066a063c2288047056a174c1ca832315291d8e8918753866a1dd4229474f826202a4159471982b2057428b4713894a002a378c5c711591b9e27283ea802b189400a40a988321894054447182c21b9a1c9c80b07251196232898b159211f455b446588ca26242388abc88cb119423189928dab1bec74b93dd03191b4e367867100de108a367c6690cca04fc228466980de05041d846278c4e050415b839f0611189e023839f0c591716239840e81eb203407a44efa76e072a0b5c0eb03c904f609e84ed0bf104f615985c5027a171c27784b50912189c33a80970132048c08b88ad02ba084401b80f102d607041e884150d9e0e6c20886dd04e604c20b5c6270cea05ac1644627827a05ac3e645c58da605ae09e84ef001608a407385f9096a13ec24481c107a210541599225107a1bc40b586690cea189c82285c48c4f12d424480e70bf2070420a83d10566489c42a86268cd3070425a84fb082a039c2fc83d109120acc912883d0de205ac91388552082189e08b88ad114d13be2778627027a19a427786d3a15a189a334c453012e055c0914627827a114c0b0867489df04f4277867510f21fac0918145060517160ad812289df04f44638897029e0c0a276c0e700150fce1f98319027e117226dd3230dd503de22d80f708aa3be416f86690d7613664e3847908f627aa25fc0ed16ad11ce23984bf09b214746338e9289b3027c25fc4731ace0e9409e4477907a218c26d89d104fd11ce239804508ee126e0508033223a323c03444778bde002a239c13d08e6456c675447394d6351c93b87b30f3a21ea1f3c3e7081910fe3128a8487e313b41c4929287cf1d8c27781db8936076a1efc83110aa172c61a854286cf235486b88d284ff16cc13f42f3a472071c971427f8c3a1da20ded24d272101fe0188410806b1804431400b806a002c908807f032a027c3a7407f80fe06f428b8a8d10160fe20dec517114601fe207807f151a06f203fc40f00fe06f61fc80eb2472143a03fc27100ba01fc389403ba76e177a005c035242200d401d8367025e002c10b827f07ee079407585de825f19c435680eb0d5d002e0ad8035007604bc0ad805106ce00ec04f86a10b2e16cc01e88670fa606f436987eb042214e426b82f309f6122420c82030a9e002c1f8818327d90d9e01d923906ce19c41c9c15708a10d9e0ad9239007604ba005c285138623140054337a76e067a13fc09f276e070210bd3b7123903a626b821703c10396086886e8077027c01d80e5151a222c44687cc81cb03a4275403b814609c402e809f00760edc0728a8d02ee4d0c1938d6126e21b1c1fb817e81cb00ec138805d013e01fc072827f0ce9039604f88a1135901fe0518f4d01ca221a01dc43f0e2500d601d803500fe464c03f851d081e04f419b850f0c42090c0f38752866f454403f42c78486079c059407f87f2145c405851d0a2e1acc207850b058e0d9c01783930a1e0cdc108805f016601fc93b43378c420fe41ca8336872745841b3c2c70a3a145c20780bb027a48e4287914f007a1ecc42e908907ee15540ca85c5110e4b4c0c190f307bd0cde25f8242858f0fe407ac51702820c6201ac03b006a0ff423b80f5007a0b1c15b8393236a00dc08b83f706ce062a163c14507f900d601d82c7232600ec01a82c7066e055c0ad845086cb058435643378846464c10242c7806a0d9407a8121058e1dc419b83e7006e11cc0ab846688e718840ab807d08a6079c25543f382ae233a1f3c0bb1b52442c1f9433782ae15fa163c365006a03d43508597024618841638237884608160b08670806b00d410291b5046e056c357423786ca00d407a91b5040a144ca3c8045046e1fac4ff8539037a0cdc2d9815b005618c427e805f04be10642448251118a203a19bc15b0d5908de8da880c840b0d9401a947901ea1a8431191b50ce2080c12f814f01f6017c3f580db04a2135c29c841909f612244629154806b0d9407a82370a2608148568037066e1fac29c83e70bf2104415980f1096a16cc12f81bf0832122440788cd010a00d21f3c00308e620ac1f387f688e700f41b3c05108e6443219bc14506be0c0c1a38367066e123631081e687cf079c4254205807a03d41b282370a2602ec1f387eb0a7226a40ad86af0cea18c4086825f07ee0fcc491819f25a208121f3c36501ea203411bc6a10b2e048c310803d046e0b1e101803703ce036a11bc621024619c405d914f0f660f9c06d82c7046e080a1f3c20d214e0fdc12c928512390d961b283fd07ce11de0ab841a87cf0d9407a853107270ff40ad804686cb458491c83e702420d943b8847722a21abc05d86311b52097c0c38f110726238a23bd23906ca) (q (ReplayFast.packedGroup 6 0x138c7ba809b02b6390220bc38b09c50fd602884e3014a48ac78d814b1d6e0e2e01e93770aea10aa197c3f7208d04c6098800500620fea060c0c10eb21d3454540b7800a0cbc04d80b6865f0cbc05bc0b719b50cbe538832e86fb0e940024367a2060012197c00522b60bce2f88cdb027e3362167c67d22a201448638f4925a60bcc891832f016a1944326856b07b2110c21e924d049e115c0fc8495086a12ec16f851501260b3c99182bf857e4ea4672432fa5a6109c873856b10110bce96990c726ee19249a587a325c50b360ad8d948497029484a412d8a0a3222091c089084e0012044c123015a31e4044812324f602b2044c123011210940964089824602b40448d390c9a17fc215842719ba14bc23f8d32825b022469c8d3b014e34d438a812d015b34dc05680891a72029c21b812308521f0c21540ad811234e40538d37086e02b409180a71a6a022469c84290a5e34ec0768715127e11e423d846112ae23e49b48942815b022469c80a71a6e10dc05690ad19b902b609180891a72029c21b8429088a33dc01380891a72029c21b8d35024614bc69d832f097d029e09180891a7202b404d8cdd06ce34cc29180a724f634da053c123011234e4056809b19ba0d9c69980a71a5618846948dcb239e111436b837d19ed02b609180891a7242b466e836722f634ca044c123190602b46998cdd011234dc69484731a5616dc03a812314d608a46938d2f24ee1ecc3d5885d26aa23ec69a90091a7502b666e84731a5629ac69380292676022469b80ad19ba34a45358d270052048c5c38b85279e15548f883d507b102b66418122811318dc09185ff011222a466e80ad059a34b2056c0890e064382044c1230b7618dc179838b238a18e41fa8d330bca179c0568417049618449ba8cdd0a9e48ec04481610fa633da056c0ad2139105e3f78bd504990bce179909d082e02b624f84a1170e2e1405644178c6e16ec17983f50bce179431c8d330fde454466e824d06aa4d0c28043f5a13a127c2508b87170a1582179c2f31152178c86842f3970a08ec31b85bb0bca4a3c179909d09464b8a179c5bb24f20fd431b82f286cf135469b84551a76105c1b344d588fe31e4091447f884210dc69b8161247233da22ac45508fd10de091809b19ba10dc23f8d32886f048c21b91031a7510de09180a71a5634d420c87150c4229ac21b44bf90c611dc13f93cd1a5d11fe69a84731a561884244841900e211fc648855502c246a467b447f8a020f44697805107d64ddc01e91c307ba42e42c885930b690d9e69a84731a56122420c84a500e217bc39c86dd0e2a13fc8e8853b06cd11ce1d2812288ab4024091442190ce1fac294441782c233dc3f588668727469c26a412d824617fc66e8d390726109c215934b1a56105c0968d34882f10846978417218e10de69385fb1a5110869bb805125a615ec26e84e5081a024c2d88d2904b2269c43185f6825b048c0538d2b0bfe337469c83930e72106407b8d2f26ee15ec0968d2881ef13241f1844f01ee12fa1c9c1230c4a187469593511a6d00c604f8030870f225404f84b486a7374c0238bb91d26338c2e3832106a602c41e081210a3e21441c0c04717723a4c4c685230702109439e899100a218748418e0c8703011c5fb81d3256a262a1bec0270d810cce02b8120852b1d241fe428985ba200a136c1eb0835093e7a48cbe84670e343cc41eb80fa12ac0f3846683934c8419983870125064e9398737071a0242089c4731b310306534873f14cd00be99885230b3e25ea00ec69b0efd00160c99345003a00bc00294790cd201ac2888153086d01ae0c7880a800b002c0608bed005e01dc00e8193008a027c9a281eb042200cc21e806b02a610dc535911d0f5a09442108004818300bc03b801d0d9d01ae8b08192805f064c8c981930f0200bc5358064805f064c0228033268a00740e684210b8e00bc005911d087a1ac4015809f03d608440c787ad0da60944002402f803a064c0c79193005616b41c98516803b064c9a2804503d60844017913700d646d4222802b0a2e007402f8112803b01ac0c9818f0182039c8da9345088a145c2898441013e09440e4853909fa0074905819e8393064c8da9345088a145c3f58113828a1992060c0c1268903d62c1828880d7064c9a2806b01831114005406b832601140179137268a1104224806b0fd620cc0a086c280d7064c9a28441088a01dc022802f226e07ac108822908aa01ac07a80c313fe40a450785450182044c3da81c92211044e1789484818301144ff80c3005e44dc04980c1068219bc914406b83264d140c780e7088a110429c822908aa112403b8045005e44dc04f81eb0422089c11982730ae615941048edf00d61aec02f91090226433413683810c4e11fa0c9c1eb042204f40c994a9049e19d20c9c1930cea04f4127c15310f9064e09e81eb0422093c09886fb0325093e0c7813d049e4d9422281210ee2114c221843d2022045c2fc86c70da21ce4315839f0a3e0a5432d904d03f204fc1814295827a07ac108818f137a276409f834d096e14fc5098302832729bc127813d031e04c464c8009096a4d9422281210ee2110c21e82b3215a045c36386d10ac6032c3d68273121e070477c82950822113c3c5825f137226640c9808712c5093e09e81eb04221c0c1278e970b02) (ReplayFast.packedGroup 6 0x44c00080a7000a03c40a080b703661d2a0ddc001014e001499881bb02b6044a0ddc5710002029c00293310002029c0dd8b9b173a0774a2a41bb800210820d9c001014e00140ad81130a460c84a4e83f1067905c616e830d0d51046e078811b074a17e208dc11b074a04f208dc171036606ec08d8269264e0a1c14781e90cae12d499f813083d3046c0d982690cae104208dc1b30236022432b80048237028c045928523fa06cc30d817101fe19d425a83030382123c1e88415023648b40a387e8837719540d9c0f12696001405680a3037606cc18180ff0cea051c43e41bba69603c400280ad0da2239c9a5813101fe19d40788005015a028c0388171096a10442d984190e2a18740dd81c1250a2a34076825906062364a00827e83774d2c098841102e212d420c85b301e2001405680a301fe19d403886d10d8e0f440dd83ad0606123ca0c87ff10aa1f6436f827f042209641db94370a4e0a820ddc3d1269604c4208861d02e212d438a84190b6603c400280ad01fe19d403884f9089e0e4c243848f060605dc045817506fe4c9c5ab417180020df405341498d320f8208dc3a5056503de0c3833d113a4a4a078c0f1011203dc00240f18cfa046c86380f08237052408d80f7000a0224000838702e2104436886c701fe19d409e925508a60c8c0c087030373441c92680b88303057c108414981ee0014044813d0c9649542b5939908a608440a48303285a022c1c2946881ef0e9407b417182e2039a0bdc1f9100a49340dd83e082e31fbc07b416d81fe0004053815702da3362091d28f213d03de07b822901ee0b3c07b927b00a24ddc373858b138609bc07b92d30c9249ec29190c70a920b4207bc0ff18f249ec32480f70a5e29ac971856b096e12f4206846b03de139c92640159a1a342c00a8cfa81ef03dc33e80892472515207bc0ff19ce046c63c80f719d60294044923902ae336207bc0ff014a192407b8ced0a46048a07bc0ff16f208ec0528649024603fc678852f19e6189438a80f682db03fc0a287eb19b5046e08b811b014a022407f8ce30be205b46b380e1171e05c40fc416d822e046c052808901fe056c671411b98f2045a07fc8850112456c00240f9892245246e5843103d100068d98000807f1b741cd4001807e000407f826b0922133c20686cd0e620bac9b3801100a243941ed403f81fe0dc400540018236000402e827105c60ab4155803f01f2025c126825107761be41b1411b80020b64172803f23820174138823105c603fc07c826f014a1a24368805902da1a4a000c11b01fe002c29681812312000439690fc800303fc08d800b02f606048b482250a5a462444e803f049a00040dc89cf0cd506e60bd8225007e4c4c07f811b001606048b4824d0a5a11d438d92f282f714b40c080ff0236002c8c48721092205eca0280a3259248bc0dc919926c619e49259448844b060407f811b001645a401f86fb07764afc9b78383263905ee07f811b030214b4936800a823706042968bf1014a48bc9bc811b09e60e348cd411b814a14b40c094051c0206e49bc80ff02360894137411b814a494c0088bf126c60f6a01fc1810a5a501408d803f17e20294700922f239a465207cd3790302380407f826e807f046c0bd8431030214b4a02803f04d612448b484a92312244438d840d0e4203e496488690cfe093c2bc8551072903e621880f921ca0b9c026836a84d703fc005417b830214b407f803f224a002c248918907c21034390944c823703fc0c0852d24da08940bd811b24a50896296818124da03fc32c800a82f714b40c084f50e4e49b407f92f726f2046e052800a81ff22140c08225085a046c0bd80ff002e459421b422581fe01340288181113505ee0bd8225081a039c92084f723d6470408d813d01fe004413586ad0d62011c31686310c5620bc2aa8573200a0192135d1c101fe004408d817b044a13dc20691eb027a4964135882f0ae610d2135c32b029e142a112c57101fe0044112802b0d6212641c84225823612642b880ff002208940a786b30a160e42112c49924b20cac361839082f73b2c216411b899e03fc026805121ca408a07fc1812826107407f91c302f503fe2b89253014a05ec01e913724b2046c112910901fe0f72112c02b0d86053c35940ff81fe494c05291c1027a046c2b3843481ff05ec01e91370ae206048a0852d0e461264a0284f5044a44241ee854b0a8e03fc55242258f5a47da10cc6910e0905ee92980a5023610dc2b89253014a039c0c093c902364904158849d026e031c27b801300360324388817b044a046c92980a527920604a09826b0ae20ac424e8137018e13dc1a88711240a032400d821901ce0b041b4870525c21a449298181093a04dc11480f909e206ac23242c1858220521a8c399239205ea112c25106a215e4112443789d601bc1d8814f08b910d6114924101ce00c41fb87430bbe067c0b381a1229e0084315820d0f661ebc3d890a710ba1e9c41a82592826010402d810b08f6072c258881a882f22e42ef43f580ae04342f0432f94d63ea420b8eb7086a3684271832f1eea0e94058820d07ea054c72043f5813629bc2ff859f268d0cbe21a8da1065e138c05291cb07ea419a21ac4e319a23a4a20bc4e319a2333c20b86051b41105e19784e3082e02941c54417882e448c8334417882e))))) (q (q (q (ReplayFast.packedGroup 6 0x10349b29095105103c647988e904f2237a071c001015e36a2062c2290f71030e086810b1b5502de211857f01d6119a057c49d030e452c15881372526004c06481c5072102b60c88199033606744b040a78f3208b2044c6e30ab21742029c3f7002900a605281090c6a05dc3059026802b03140448053005234141418053011200a46828027014e356400a8a6b1a8d005608d80151acd00a602980890476014c01480f102b6092c0564015802a4d349e740a78112014c07884df1b2d022605b80a7018a014c0578089028233d4061811b19fa00a431591031a19034e74b8701100a0324904870e816f03c405391231a11029e02980af016d014e01480ff018a336407180a719e6034c675832100a5034e07f80c519b205e407f80a719e6038c0628cd90052029429a83bb090205dc0db40a781fe031466c80f119de33842db811b19c601d40538ced0052034c67588fb10aa4d54673805102ae052c056922b19b5034e07180ff018a3364078811b19c60054057808905e60e7c74b8121108a034c4c3898906b203544c240d38f3e0d7406940e381fe031466c802919ca038c089822302aa0222089c0ff057d038e07f8ce502c633aa062c0152385030e0fc85b1002a030c42f8fbd22a6424a061d34d0b9902be8fe802880a703fc66d802901e204fc0dd402981fe19d40148453027a03c400280ad002a014c30783e080a7005409e80f1000a02b407f86750052114c34b86d10d8e1eb403780c927f500a609e80f1000a02b4029802908221b44363801523ee00f434b87ad018a50c407181ab204d014e07885f91086005409e811b01e203fc33a81170bf201c405386f1096a014c0e083d1082a4862029c13d005210440538052805304f407f8675002a00a49348303044a00a409e86d10d8e005426391f721621b2424987ac8053029c25a84190bde04f408d80f101fe19d408b85f9000a02b403886f1002a14cc32d81310e2a00a4181848f015e114c8fb8555192203b446c40af80520c0c07f81470ce900a605384b5027a03c400280ad0a6604c438a811b0bde196c07f8675022e17e437880152246125ca1684530ad213140af8add06aa084200ac0a7023603c401480c3015e044c0f483e3002a00142fc84b508221bc405685b31df2113c2228453004e051c181942d0ad20874299865b290e04c200ac02901e2005413594071b4509ae00a80af088a00a42d98d0b022609ac0574015815e111408980a7002a341c135d1fd016f054c0444015802a029c0f483e3015e3be4222802901e2368c8fe844f04d602240908249016d005605780c30052005430d86210c563ec46d34015814e07a41f180af1df21114014801523fa113c0448121104e02de28388ed139a10944e54015815e03c40dd8113018602bc22280150aaa173442a885f21423ef486a837719f5005608980a703d20f8c77c811b01e203fc8ff83dd003e424c3d58fb5016e005412b8507089e2b1c5618425122900560618113015e1114014832102a600520f4c113015e0a3c0f48089088a134a0f4c28f03d20702147c0af087a00a4053811b00a24b4c22b80fd0c5d09ae05780c301e2186c31284270a5e3692089c0ff0cea02bc0788113037507a68fe80ae8227029c07f8ced0a0e063c01480af16f2046c222843d19b22114090811319ce4b4c22b813f05be0bbc66d921b133d044e05780ff0cea00a467880a719da0f8c2278ef9139614bc67980ed0e2a274a057c26b01fe07a466c8029022602bc044815d19ca2de45bd81450f76336a0f4c029022602bc0bcc157011102be07f802904d633c40538ced0226122406180f119de18842d9813d0876046c05284fb015e33940bc8cd9029607a466d417981fe029467880a719da03c467781790716336c67380730c0211dc4a68cf284d700a4089813d01e2056c4d680ad047605e608d8178847703c4089815b015a26b409e811b12aa02940f4d22b02ee005c027930282f30294084c6ff245605dc62d40c38052042408981e90236045c07080ff19c62e3c078815b1faa059405680c3007a0fa4052922b02ee05e4026860b068107a608d80ff135a338a084c11b022e03c408481bba3fa02b2084c11b088a33f407f815319c500a608d8109047602240148b8f01c206ec2228511103d06ee0f48088805308ec04480050212046c01484450c7a47c453584b7081a17040b687ed1dea2df20b6c2e105e208c4a2d4029821208ec04480a7059a029c11d8089000a47c429d8e911df229ac31e81090376046c07880ff02b636046a3844f005249dc0b682510f664f3c0df8ac70f3a48842e4827715961e0c554423b8212092c36886c7027a14442228303044b051c22941e98236056c6b341bb81e2056c6cb41b38c563b220b6c15b1ab1042605380ff19da05b4675848901e233bc33a811b16f22dec21d84fb021233cc3208a6b1d2225346738ef901120f4420a844f19c2094403a85b7158e0574204814502ae33942e48cdb19b2122c562410981fe03c4677816d19d6046c67180a719da10ec2a1862b021105b607f867516f22dec1ea91f082131b7441b40a794d603fc08d81b30002029c002816d19d6148c07881bb19e6448c66c81210212147c128898c837703fc0d9816d19d600041b380a682db05b40d9c001014e001480481bb0002029c002863d02b6) (ReplayFast.packedGroup 6 0xe9410b8055013e0054057853f00f60fdc01d40b781a603bc1d2808300aa027c00a80af0a7e03a403d83f7016d03be96980af00aa0e9429f808324d23d7487981830e1d034e02a82690c7e034c028858713860fac782861681a709c41d2805d04d218fc409813d0106039c24b8055013e005405780d301de185c2c48105023a384c4ac87b508b614fc0878121076614ac22f411d820a18fc13480550106125c05780d301de0e9404f8015285e043e29f84831149041631f826900aa020c24b80af01a603bc30a861710260e94073827100ba1a442cd904d0192497c588910f053503be3fc841f12b1034e31f826900aa02bc04183a5102614fc24b827100ba47d204cc6bf0ec202643ac8751167102663b08b3b0ebe2dba041c0af074a002c04c8083074a0154290853d04e2017407382690c7e204c09e833901a6185c2c4810505b60ecc18280ef0e16084425992cf0c0d041602a827100ba0bd41d3831e81df01541d282db07660c14385821109660cfa069c271074a0174134863f1026039c02a8f130ff21dac06983b3060a08440778293067d03be134863f10260a741a182548133026441d83a50015034e366827100ba11643958589026d033636c875a816f0e9410b805502ce012401d4083874a0154290853d04e2017404f800b0bde039c134863f102604f404191a501a602dc38b80cc816f01541d2800b01ce09a431f808301a6027c29e852104e20174409813d234a02dc2f78015021a0414343868307f20fec2cb86dd15ea2cd43ef81f703f629ec2cd8b5c819b27644cd89bb134603344ee40d384321b1409c40cd86da0d143ab811c816f005417b810f024e26ec17c89a2810709c41d2805d001618fc1348813027a039c02a85210a7a027c04186bf0906227c93f86c508ae4b44382869b08bd020e1d2800b00aa027c00a850907f60fdc0ad816725da18b202ac271074a017439c80af02f202dc00585390bde039c1348643102604f404180d300aa033409d816b075e24bc3929071026e0a6c17b86b901de1e5c22d83cf0e1a11a4340816f16662bcc5af836d03ee187c13087dd10d905be3528b4f08c62d220b5c26901ce17bc04f801504e207d410d902b0b12095430b829b15a2263456783c9021e15f4569413b8e3e04e2066c3a500aa02bc0bc80b704e20174005864304d2204c09e8539019a01444e1858d141e1ed41d7821501de0a6a09cc5c30c2903be43a85870d72169c1548796819b0e9405b800b0c8609a4409827100ba073402a80af02f2034c09e80e70bde14e439c809f08b621d41108209075e24bc392889d026e0bdc35c8797079e1c3422f84690d020b1409080cd01de2bc43528af281df07dc10987cf0fa21f743f8826105760dcc580405582720e9405b800b04d20154057827100ba190c409813d1386116c1dc833502f2034c04185ef0a721ce4095813b165a2bac59880ef06f2187c43687bd02e605bc2278163833e056c0ca413b813e09c41b7813b15e2187c43688730f7a205c0cb83a302c6266a09dc36f013e09c408e813b04c21f843ee834b1022065c14b89d902c70bdc093413b86de027c13882d503ee0e8c53b8811222e1ef40cb89d8827301541dc8335074a02bc0bc80b701a6002c32182690bde14e439c8271143228444fd836d023b187c43688730fba205c13082d50ef1015602a86f50dde061413883a500ba02dc005864304d2204c09e90712896058c1aa80c9027501561dc808304e20e9402e80b70016190c134881302f202bc29c809f002a215c3c9871f0d6e058c33c80c9093e0fdc02a819f123a482464b880a81af1dc406b40d390ca0fe427d84d6810709c41d2805d016e002c3218269102604f40bc80af0a72027c04c8f8d25da41047278083241206140c38136816f0e9424b817904e20174891811d016e193c9718131049e06f43ba84ee816f48441d2809f023a05e406980b7092e02bc138805d002a04bc1fb817f007605ac1dc86fb2922101409c89c308060a143878569064e098c16580c7061612b20b5c159042100ee0b5803a823b0e9489180d302f21a8421192110ce20474101884d04b2476453580da823b05e41d28217242219c489180af0c4609c402e813d138606140c884230daa0602069c179015e09c41d2805d013e09a432188ab102604f40698229002a448c211810b01ce125c26b840d0b820484288845b0bfa047448e40d3892e10342e08179074a448c138805d0c8609a44098511027a02bc0cc819b01a61b820cdc0511386283c36a86e083330e9404f91230ee205e4090827100ba190c1348813027a22ac0578229092e039c27e840d0b82144422d85fd033e0476069844f04aa262a05bc27100ba02dc3218269102604f424b80af23ea1034379904d100a08a422d40b7892e05e40578271074a017405b8623042e014420684c309821bec37686f3087a19fc2a6811d243d02de1d2817900f6125c9b09123016d064687992d2816f04bc0a980b6830f445c18a846e82f30e940518177078641140058533036d01ee04c94a900f5058e33f904d0b061162041c04f0106507209ec2df05d6060c15341378f6a0a9a098d3b702fd046e3ca9439201d045e1a781348227043447440ff93be27743a089ba811b038c04d80ff05a60232084c3f71cb903fe071809b0852038c04d915109c2)) (q (ReplayFast.packedGroup 6 0x152075c01b0512240a074c4cd065d028e05191f081bf06441ec40b980360b7417483cc81230e3c1198090814729bc05140b7932611b44c540a387b246a400d80df0b7602dc29786410a6a028c88e8a6b1d22094407485af0dd20abc3bd80b881d3006c074859b062a1dbc48f823081d3006c2dd825102421ce42f780150b4a18342c4823105ee0c3407583c11326263c074899081d704840758987132209dc4c140eb802a0434085810881d31a1435240df816e14bc3208535081a10cc1ee803d038e4b8422586a30d2a006c1ee803d23fe190488e85a50b5e09442c48231061a02e61b48348816f028c05b842507ba0f64008803d011e180c20684b7025214ec91584a2816f0f6400d80a3223a09ec29d844314d605b41ea82d905ca08c4a2940a787ba29bc01e80e2814729bc05191a90a46038a051ca6f07ba0f64213803d016a22c4071409f8a9247b2041c67301061d443a2875f1685020e041874d0eb22dd2041cb3f0e7e2d02040c1c50266514433f405580aa16aa039c01b04a10156513913a8077006c92e4035a43643ca015cae115c61d4456b401b874a00ec3f7800b00360004098827100ba015200dc03b0056192c01a801b014609c402e809f002a10343f985db053e4e8488883f702fd00ae01d864b0fde002c138805d005615ac2f681b924ae0bb435586290522029a015c03500761fbc2af800a803700ec325840b220e00ec32587ef0016102c9c88211003601cc01586f7097201240a68308806b00ec32587ef001609c402e81310102102c7a880350bc90206206803b0fde04c4005827100ba00d49268080806b00ec32580730fde002c38186f7042214fc0248034810300ec3f781310c96002c138805d017100d601a83fa80e700ec3f7800b01be4954253403b80560e9401d807300020204005801b00de2202040c07304e201744734073874a020c03980e9123901ce015814100e600ac03b83a501d6020c01d801b06520d1c04082c28077027c00a83f701f603bc01d83a5016e247207dc3a5010603bc07d80df039503ee1d280bd014603bc01d8271074a0174015809f002a41e400b8011029a051c10883f702fe072c8138119252d03be0748271074a01747a682df2122002c26480199e9200649699377081a115c2c283be81d30e94114802b001601dc00d91230da502de0a0802a80770e94039802b00ee006c04182c3007603ec0758229068d00ee1d2801b01060b0c01d827100ba01cc01580a321223d340058347016e0c240378533253e0ec201dc4c900360e94015803b224601bc1d84073874a00ac00d835f00e6002c89181470afd037e00d806f005502f6891800a80e708a4039408b8a4612441f34073813e00541d283ec80771c1c281848f063100d60ac802b874a484404f80150eca022c32a862d007600d4097800109fa028c35686af0b6600ac032861b250a0964318889327a900d631f808a8057528c039803500361994138805d042200ac0a885fd0a2d01cea51809f002a1d9401d808b294600d4108801b0cca04bc31886ad0d5e000427e8419063a028c0f88403250a0cb412c82871182073a01ac08b294600ac138805d047202f414c8035033e3d341b082bc806b00ec04594a30d5e1ab405e801b0cca000427e848f014601cc110913904b21954316803504fd02f601d808b294618fc097408ba422027c00a87650076022c051812f04d2270c05e80df0b0e0e3c30b40df8116028c01d8081025d02f604580a3007604bc05e808109f9034e16f91dc817b022c051803b025e09a44e184c925e209a44e1801b031a161c133408b80a200ec356801b0cca00ac138805d10d6221c94287f3144e1abc097817d223e00041de84fd091e002c04580b7023618b205bc5b300a21c5430e812c8117000427e85b300a213e4299862d0e2a1874644403b81ce002c8a8803b0106067a01dc01b04e24544332803b000213f424780e70d5e028c02e80511e9a4e9c31883bd0b7201eca33862d0e2a04b41389151007601747a683bd01ce000402893a700f6519c31684fd0c3608ac024407b8e6e1b344ad403ba2a200ec31680e70016193c338801b0cca00ac0a1821107421b4a01dc0e722a20cdc338801b0cca1abc03d84fd0076143420c87150c364f8c42087d90c6231d4963407b81ce09c48a8802b00ba002c02ac491099500ee39c84fd0a7e012200dc271074a017401d88e7001600ec0bb80a31ac242fca1693fb0116004c00d80c704ca02dc02a8221054647a42b981ed12da213c06f81b080ab03a401d808b04b24fec05e90bf04e20e9402e88e7151a502c0008055013e005406983d1008601ec31686af0d5a18c4228806509fa09fc007886280f703a405b803b01160964546800127f60f1c05e8055285a1fe418d817704e20e9402e88e7013e01ec00a40e9816e00ec0458265285a15aca34407b804201c406983d1008601ec077810501d208fc4598110820b087c45980f281df173c2fa85b9037e0cc411a40e98e2a01c430e827f14522d5c43184d10c01034e0f2816703c209042ef81a104fe1f6c9ea40b780762a3400093fb078e031c02a942d0ff2022c85f8271074a017447381770146027c143828d0362049418b808303ca059c0f0871515c211b45664083813e014a03dc6cb040222cc030403b8106034c07780b70c96) (q (ReplayFast.packedGroup 6 0x38dc8919103021a0484722851f005e38f41fb8e2504524ddc72180ed0b2a164421f4035802215ac006818f006a01548e191231982330c0ac88190155015601a80110ad60034535805502a639c202ac029002215ac006818f04920054010801f0aaa08344db4035803e29ac0068029002a00442aa8035045201540868b0507ee054c736405594d600a401a8229003e0054008800d0aaa448c02a879a806b00a400a80110aaa007c1228a6b001a00d48918fa500ab04345824035803e00a400a80110aaa0914535800d031e177458281531ce5007e00d915b001a007c0589103006a015470381531d01015600d881c806b006c00f80b12206456c0068029002a00d402a815b00c5015600d875c806b006c535801f016200f4804865f0021007e00f80350e72456c006818f00aa47c429d801b14d600a4006915b006a007c02a863d02da03842b881dd0119015600d8e0d02b63fda00fc01b006a00a400a8011003e4cc42c8863d26ee22da00fc01b006a448c8ad800d003e38340a98e86803f006c01a805522461ce4070915b002215ac2b7856314d600340c78029002a155431e91f1045205b427c83c10242243c3f6840d07b616c482682510026007c1c0909308721ecc22d885d05be0bac28a85d10d761e6436b842e80ab006c008856b005200548008229107100d600d915b002215ac535800d0aaa00d402a912300e2382c0a98e8480e3006c00680110aaa456c53580710ad600d402a91231b5a05541f4818f027e0d4c6e040718c3a16cc008855514d615ac8ad803500aa448c006911b003649dc0a98e6a80ab006c7038ff50aba3e0a01ac00d02b6006c00684a522b600442b585551c16172c42d8835028a370401a843b0a860dd43f58e08806b006c8ad84a5001a470c1ba400d80aa221402a80a5212a01c402a8001014a4be429a8091002209ec8fe8029002a0034535856f0b3e16443bf937701020fdc01a8e2481030fdc00d91ad1c0500d61fb8e271c46388471486dd07be22ec01a40718ad6004202ac07100520054006805501360312038c01b00aa026c0148015001a37846e980110aaa29ac2b58dcf1bbe0094106862121121ee442c93770f4e1a2c2c985950b2207545418007090a076202ad0ad002210ac2c88029002a4ddc00687b88053011424d400d80221554006802900020294535856b212a09ec2cf859d0b224ddc0e983f700aa08347ca82451f2d0156482846d121500a601480110ad60154114896a80ab00442b58029001a29ac792820d004215547bb86451e6100a60068021002215548a782450f6629ac0148f27279e3cca014ca6b0452201c1148011001a453c3d980210aaa4f3c3e0400d8052029400d8c171836008403880110aaa0fdc79b8a6b0ad608a49bb92d31e3e3cfc7a0857b0b22113493b85b3084e1ecc3d58fbd09f221743e581a30b9a174430e80b12012440c79e8f3b083205841bd86e501121b6c00683d30cc207540eb87a1041e4cca014d0950052006c008842b0b224ddc045402980360044014856b085616449bb88388053006c0708011005231c48fe8ff702ca05841f48e87029e470c2458ee88053006c2e38001002215542b7894d085647f405880910b221dfc9bb875d0036000403885cb10aa053c01a8c6b1dce00a40b08e82806b1b749f8871511b5004602a80a50136028c88e801507ba0f64008803d006a024c040900922064bac969809f016e030c0b088768187006c72c8e631cae39844688e66816f056c0a987b6813f00543dc878502ae20b2047c62112fd022e1fb8f368103447453583dd002200d40498055014a00f4090801f00260f6404d80a3011603b404f80c325d6020425e846e81030f641ee8011006a024c04592eb223a015404d80a514d6004c00f803d014603b404f80c3088610f40698121002a023c05b82ad0101034e17880de811f006c1ec809f088610f4535805501364474128824d24f61924883816d03de46ea040c1c503920204047842526bd02de00d80b721ba497c06940b7885e0fd405b40c380361aac8d2890306220b7c16c82db01a643cc0fc924d04a2497c0fc924d0b62110c21e8121010212cc04782cb06d2186c36b80c3130e262c4ca898d0e9a03a2061c015049244d4061409f8146022c1ee8055014a00f41ec853b24f6027c07140eb81fe03ac4f98759138103ae39f874d137d038e0458055014a0f641ee8011006a024c88e803d0242026c29d8da90306029e879846e81170f7401e80550136038c1ee8011006a024c0c483d90146022c291933124f2439415280b50b0a03e201ac0550146021c01a9103014e4bfc0ed9222814f00d488183d900aa029c07580ef084a12dca28808e81df006c053805507ba029488e803d02420f6477c80352206028c9ed81f281d700d488183d900aa028c780808f016a109407582dd03fa240c2d540eb806a0f64221843d14d6447433d80df80360b841188ede814f006c051921b01bd00d600d83dd007a0f645358055014a028c88e8667014e00d4212853b01d63c0410392d301be2c6c16f82310b5d03ae00d85a90b4a07f435c8230806b029c1ee803d07b229ac051911d24f600d404fc695038500d600d8667006a4b4c780809f0b5500d600d8034811f16a42d28315120501561ec842b0ca60f74008808f014603ac00d8a2723da) (ReplayFast.packedGroup 6 0xccc2a0851f13ba276c39d89de819f043400240bf81ba0c3c02b400f801a00dc002821f00fa041c8ba807d002603cc10681bf091a101c067816707a2010c0ec87a50f521f54007912d27aa4a5405f828104b20c6c18493b10035033e34f83e4806f0014009818f073e038410f869f006e03cc2468407019e0f940b340cf802600140df820d00fa041c01183d1008607643d287c7001e033c0e84113800a063c01883330225020604091c92589046e0338119800a19c2084c00d0015022616e82db011102de084806880af015c08f406780ae02da014c05700510056033801480d301a400a406d80da0052087c22f002904261138014806700cc00a402d805a0052050c0a10029027604e8014812b025400a4045808a0052008c20d0021041601881ea80bf017c00941018062041207ec0fd0ab503e6188817081eb129423840ef81960b22074c0310df9035e01883f2819300c436940c181ce03ba001c003002502f60188710816300c421b40ab80621b82026c04d0201019e022806680d30114034401b8036004a051c001070d027e0bb87c4813700c42bf4091806212aa046c031094d022e0188466810f00c422e40858062114203ec031088d0176018842280ab00c40e54035806201f200fc03100ae035a00cc0050b2d004e02e800d013601540458001017a021400c80ab010e027c9fd80131eba05ea00cc00d0192003402a808b017a0214a05801f006202440c0800d00aa022c05e808500024fec7ae80c7018250b42b485c70146023402e89010162023c00c861d0e2a2d5c22780348193002c060c00d00aa022c04d805d010e027c06080bd010903069fd84970a2207e400980c907c213142e08122817b003402a808b110a007c0188091025601ba043c00d00620244043814b0109021e006803101220154045940b02c2007a02ac00d00aa0304114803480ab0034005800d0062024402a8153003d0156065800d000a0fdc01a4031a24602f402a80870062058c48e4031817a0154043819f0062005401080012246002c0ca84ed01de177c07c84171191021e43c9123017a01548a885df048216dc01a891d000a1a9c005819502ba084401b81a1010e08340b381b3278223ea05ec2290179021e8a88a7101de18ec07a80e91696021c40940f58b8203d2074c571107d0156029805501830fdc002405f80620054010800101d244d2029c03100a501560298055268a111400580e70b2e19c41fc8449184a188c220904d0876022c02f80db24ee1ecc3d8885d0f3a20d425883fb01de18ec8e3825927aa080a02fc045268a11141fc8623184a0ad402f886680ab0fdc8da8014805f0304319401180aa0a02006c00d005e056c008401b80361bc2082c01b04d903fe00d829481f7006c2bb40f9803622f203fc01b00fd03be00d827281d3006c45640e3803611aa004c01b0011038600d870881bf006c8f640dd8036145206cc01b09d1034e00d8eae8163006c05840c58036461a061c01b283502ee00d921a816f006c05d40ab8036155a051c01b0a49027e00d851c8137006c28d40918036106a047c01b0cb5023600d83fe8117006c1fe4089803609ba042c01b056d020600d83c480e3006c1e5406380360f32023c01b04a500f600d824c8077006c12b40358036062a014c01b0461007e00d80468023006c00f8029002a00d4106802f094a456c008856b14d600340c7810d007600f402893770b2a1644213853b011a470c128854f01ba25c201ec03b22b600a400a876d005e00a4008856b001a005400f8035041a456c2aa93c307dd00ee00d802f001a00a400a803522b60044535865302da00ec9bb8063007a0fdc5df815d028a38442458dc4807b00d401d9377005e0034014801522b600f2031c03500764ddc0068029002a00bc8ad91c3007b0fdc0ab8db0807740240068029002a043400f820d031e00442c98595007600f4090898100c611e477c8976807b006c00885950b2629ac014865302da10ac804800d002a043401784a50ac6063c01e91c31df2018c81580d90b1e26a430c8085241d018e4bc846d130100ee00885950b2629ac0149009002a007c106802f094a158c96990e7007600f412d403ba5a600340148015021a063c0088121057226041eb847912ed00d6017801f22b600442b58a6b1bda00d46f890091bd6122401d822926ee37bc2bd825d1bc500ee8ad8a6b00521cd201ac02f001a29ac8ad8029002a0434008856b1bda129400f856f0e720e7c31586dd0efe00d42c893770e3900d600d800d031e00a421589ed02d22cea017c01f22b600442b5856314d600340c78029002a00d40178ded1bd2448c88181211be218ac1fb8de526ee164c2c884d926620f5c12d402f806a007c8ad800d005200540088555041a00bc01d91c32246043402a81b31c76194c80483f71c4208a49bb92d31c72165485c808e8077007c0148015041a00bc01a915b001a063c0088555021a048402a81b3007638ec5e4865307ee3884114937725a60ae471c859307ae188426c403b801a007c0148015041a00442aa915b021a01540d99103007608a43b6403ba206007c8ad80110ad6018c315803a80c7440c00885550052005400f820d00aa00948ad800d05020e7c72386451bfd015601287e50fce1f1c9ad402f806a007c8ad80110ad600340c78029002a)))) (q (q (ReplayFast.packedGroup 6 0x5dc443819f07a210540078630803300ec01a8019002600840b0809b0c561b7436080908077000c00c80130076039c8a8840f0c4a02f400180e7081e004c12382c68077000c04380310e72143c06990ad0a2e057c108803b011e103c058806b22160fe4281809f0e2a1cbc4a9403b8006006401bc229104100d600184ec80330064016d151000d009e0018025800a046400fc05d02c20fe200cc00309da00cc05b8072802b000c50640118006145c36e86ac8013002406687590e9a2dca004c0cd167a1cfc59d4003801a002400180310666007c00a806711c2005400880730012000c00a8067003e00c4199801903be237a00cc003001200545358013041a019407f8153006900560088006801329ac00680010012006c4428003002600540428035041a429c12c83f700aa014400c92d2802b00340008009003622140018013002a08340328111229e0fdc3d981a10fb201449bb92d3045215ec00c806104b21064a084015801a0004004801b110a000c009801509fa1d94028937725a615ec00c825904fa1f8c11488251f121aba00cc0010126069c07e40158006042c011800d0002002400d8013229e1ecc3d7912d0f4e09f402d82590082467c037400980220034001809b110a1ab400083f70bbe4b4c7ae8852800700cc0229137003202740008011001a00c405183db07ba29ac0348015087a158c2d080370b3e0c1c77b9377004a1af42ef87ed089e000c00440258032000421e8ef714d6003401280110036009a004c0110032000400480a300fe1c542828739004a2d3c5638b57097a06b401d838906c5009e039868d01f500660088007001a001408c805d004e424c0088007001a0464002805d004e00cc00c820300261ecc1ee8a6b0aaa4f3c06d4011801a00fc8a8801100620ccc016801f00ce191c01e853f11de212426b850507f500f601f9151002200c4199802d003e019c93c85d711c1004601f802d016a192401e8325002100f601e89f927f500f68a8806f007a00b431b86490232027402180c3033d010e01e802d0c92014c08c403d805a19243b2802d016a0c92016c00d22a2039c01e8049009600b41fd815300f900b60738049002600b402e808b000a189402c8104805b4544073803d0092004c018802d04060804002839f020e18940338933017e23ca016d15101ce00f4024804b005a054c350402d802600b402486250086015c00240438092010a02cc9af0059015e009825f01ce00c48a8806703ce249448c80890176091c02b823d01b5012e00980310c5a1abc04286710232046c318862504be041c49288f3011202ec02b4049805a01240738001007a45443818847009601642b5843d0886441c2f685bf0b7a0d34074942d00dd0166009862d09fa1abc31880a900c9012602580590096012401e802d0e0608b421e8443220e1aac48182d9237501660168703007a18a434f8552809700b43819465220d0126000803d01ce03b201ec02d007a4af408a403d8ad600f4073802d22a21e1c021800500ce004c00280310226043419980f111e609dc471808903fa00a201ec02d077600f4021c02d184a188c8a887030192154c9ac403d805a0eec19a9151000a019c1d5873901ce00c438185c7094a043419988f711e61974447888910fe43ac01e9481019100f63c4877711ea23e418085f311be037c471402d805a45442b590c701c500b6021804b01ce1bdc016908f01121bdc02580e70d1e4544016908f062a3efc108801300b201241cb8063014600f40364063802609d4033800108260234312810b137901668a886f70c5a057c03e404b8d1e109a021c77d005900f60338042805b0034073802d0dee012c01e8533020601ec3c6403da2a200f4055811a807b012c01686f7042200c48a880e700b217a42f2856d007901662df85bd0186064c17d878f0ada35cc2ec80f905ae0202025c02d0dee3262016c21122a2039c016800124f201c407085bd0086019c06189130bb20bea021c0050232057c02e402d805a00fe2b5803307b900b6016856b0b5d00b68a890c70ad60f6407185a5097a07fc01482df0626029a012c02d22b1003e315803e800f003c003800d22ea221410190ad012a184c00980db091a1a8461283e4801f001c00688850b2d001e0068007000a00c407783ec800f0034003800f018202bc01280d6806f16541ee4025845219dc9b2401187ee0152007c00d000a04348ba800d001e001401880ef1095003e0068005001e004401280390026123401b87a50f8e1ff201bc0050062016c02180ef03c90046002801301a2018401a862104be008c13e87e50fce1f543d388011131003e0028013041a1c4c0084007801a00e40028013006e003c8ba80cf0096001c10680d100c24fa43f290f5288a004605980cb0fed001e00280130c56040401181b30fca1f9c3ea87a700b6001c1ee85550022034435a8060809745d4007800d215a00dc9b28005002618ac01c805900c6129402583dc80c7063c01880050666150400e80d701d602b4057838e80b3063c01880050666004c315807901ba018c02c85412845018e16c82e300c50376170828b102501660c78031000a0ccc1ea94228097004c2aa85630022016402587ed016501e6009862b031e00e400280b507ba15542b1859d00224044025879100f21fb40c78031000a) (ReplayFast.packedGroup 5 0xf60018013010e29bc01e85168083003439c801500060034009802b041602642d08a6f00862cec598801100821b7401e80868083000c009850f0a3213fc0204043800600ac04c85a114de0034009862b0a1e0d9404d40418b3200042cb403da14a435200ac0030a82000429b4009801a000c00480bd0006006404b86ea8013010401e801500110106001803d0012006439c80a50a7500f600680010075002607b8003007a00ac39c80090ff2003401880270422148419d803903c64512004c02b0106168c004403d8006010400c402f8006006404b80a5000213f427f85168057000c00c8739005e00f400080a5012e004c00585372252039c0158083013218242008043008e005e0bb8001002d010e00180b0802f027c00b402b8006006401e81a5014a025c00580e7006200ac0218357069a01cc21b81350ae625b2021c003003200f4020c0a5012e02f2015c003003200f40528097017a000c00c803d034a02940008739225214dc0188097005e10dc5698ad5013e1cec01580178ff21cbc3998135002e257a01bc003003202540508024805b00b4033402f80060064017800d007a025c0bb80b08067003401b402f805e01040198739046501060498017003200f404b8739005e00cc3fc800d000604d4058403f8006042201ec00d007700d401bc007004f00640338026806700bc00680030002036439c800b234a039c0578729000e136c062402f8006003439c802f000200d42a084f5000e000c0188b1b0032019c01983da805f000c006800b0006003439c802f006e14dc0044037800600bc006801901ce001c0138067002600c43558311006e06a405e80b1075218d404f82a7240a05d4063804d026a2c6c43891d3007612bc10680b2805f003400c80e7000e009c03380b50b3a00bc0d48003062200c435580bd01620ea41539205018e013458d83d8804f006404e8026805f000c006873901ce14dc001800d0e7200640038067002606d401782ff041a47a40598073095d00de00180190e7206bc29e4009806e002201dca3114661d5451a40378c36218406640238006198c33687048033003400184ed0006008c28586b30076006401985c5204e043c03440198006008c28780d300321ce448c8037011d00ee00180230026021c00c80310e720fe4002839f020e244c05f88e08047008c04d800706c9008e00386dd004602140ad805d00be16dc0484023800e00c40118157046d008e00186dd002618ac003802302c218c403a85b7218a02c442a817726aa221c0cf40238002028c27e823f00461b0200cc02d000600d401d80130162442c00c86ad010a13f40ab84890ce2)) (q (ReplayFast.packedGroup 4 0xd6c39c8013113e00640d781a90efa4b8423a4013800604243fa8011801a000c01f8015066a002400c873901ce008c01d809700e60074095809f0c6a005c0bb870504321a0434d869d001e0ed408b83a9054e031c902400f8032025c0c7800f156a2b84560875f08fa29cc0d58994801f004400980090dae426c00f839d0e8e232c55e800f1539007e008801300121b5c4618a9515622a9c17e800f81aa2c2404d808501220234244916f001d007600180190076025c05840158006006404a80a1013a0092008c0030002002400c873900ce454401c877f003a0522004c019005600241868011013a06945358029009e07f404940118056002418680190e7202e40388037005200cc8a888470c92019a004c003001a13b439c800d0022004c01e839f001200ac01785a3003e010400a80828083000c03b8739008100be015802f0b420f6401583150e72240a020c0170161007e001801e802300ac00885a10b3e00be02280988023003400980190e7229bc00886ad023618ac0178041002a2d82020c0030a2e006408d800109fa122400986ad0c56004439c808f0452067c1e88415073618c201ec00d0056082c00c80410c36167c5378045007a004408d802f166900f6021803c808b003439c80148087004c01882810fca45f48a7809d01e9) (q (ReplayFast.packedGroup 3 0x1419980e480030034007801100060024000800b0182221431640118006002400780010022002c060816100f90046004800300021424060800a801f000c00683f900ba00d4003820480130034001800f00121ce401a870a801f000c00480190e720cd400880130046005400e809d014a025c00d86b10a2e0214058814b013e005c10c87050d021a6c34e91d3001e0d542f5401b8006006400e809d014a000400486d70042007c00d86c1048600740008019014a007c00486d7013a008400d86c102c2024200fc0030032007405280130a1e058404d401d802600ca00ac00d00120d6c00a9011004d005600180310012) (ReplayFast.packedGroup 1 0x40c7800d000a00b4001800d09da001c001800d001202bc0584009800600040c7800d0062)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33398 : (runProg 6 (evenMask 217) (s33398,get4 s33398 0) p33398).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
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
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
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
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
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
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4057 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4261 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4269 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4305 := (m.poolC true [19, 61] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4323 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5919 := (m.poolC false [34] [24, 58] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6251 := (m.poolC false [12, 29] [58] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [58] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [58] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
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
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  intro h8 h14 h22 h36 h38 h44 h71 h85 h98 h102 h103 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u78 := (R u14 Z671 14)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s33398 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3579,Z7685,(R u1 Z4 1)⟩,⟨(R u91 Z973 91),Z5240,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1881 37),Z6258,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2834,Z6971,Z2834,Z2834⟩⟩,⟨⟨(R (R (R Z298 u69 69) u78 78) u102 102),Z3861,(R (R (R Z298 u69 69) u78 78) u102 102),(R (R (R Z298 u69 69) u78 78) u102 102)⟩,⟨(R (R Z1227 u8 8) u22 22),Z5409,(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨(R u44 (R u36 Z2241 36) 44),Z6510,(R u44 (R u36 Z2241 36) 44),(R u44 (R u36 Z2241 36) 44)⟩,⟨Z2946,Z7232,Z2946,Z2946⟩⟩,⟨⟨Z560,(R Z4786 u8 8),Z560,Z560⟩,⟨(R u27 Z1403 27),Z5591,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2439,Z6755,Z2439,Z2439⟩,⟨Z3203,Z7367,Z3203,Z3203⟩⟩,⟨⟨(R u71 Z759 71),Z4949,(R u71 Z759 71),(R u71 Z759 71)⟩,⟨(R u91 Z1585 91),Z5966,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2619 u52 52),Z6850,(R Z2619 u52 52),(R Z2619 u52 52)⟩,⟨Z3305,Z7504,Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3663,Z7721,(R u1 Z36 1)⟩,⟨(R u116 Z1028 116),Z5304,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u36 Z2028 36),Z6316,(R u36 Z2028 36),(R u36 Z2028 36)⟩,⟨Z2863,Z7003,Z2863,Z2863⟩⟩,⟨⟨(R u71 Z386 71),(R Z4007 u8 8),(R u71 Z386 71),(R u71 Z386 71)⟩,⟨Z1252,(R Z5443 u22 22),Z1252,Z1252⟩,⟨(R u101 Z2322 101),Z6592,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2981 121),Z7263,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z613 u108 108),(R Z4815 u8 8),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1469,Z5689,Z1469,Z1469⟩,⟨Z2455,Z6776,Z2455,Z2455⟩,⟨Z3240,Z7402,Z3240,Z3240⟩⟩,⟨⟨Z808,Z4983,Z808,Z808⟩,⟨Z1627,Z6020,Z1627,Z1627⟩,⟨(R u116 Z2688 116),Z6877,(R u116 Z2688 116),(R u116 Z2688 116)⟩,⟨Z3339,Z7545,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z88,Z3755,Z7786,Z88⟩,⟨Z1136,Z5338,Z1136,Z1136⟩,⟨(R u98 Z2152 98),Z6378,(R u98 Z2152 98),(R u98 Z2152 98)⟩,⟨Z2893,Z7030,Z2893,Z2893⟩⟩,⟨⟨(R u65 Z434 65),(R Z4323 u22 22),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1346,(R Z5480 u22 22),Z1346,Z1346⟩,⟨(R (R Z2377 u78 78) u102 102),Z6662,(R (R Z2377 u78 78) u102 102),(R (R Z2377 u78 78) u102 102)⟩,⟨(R u57 Z3112 57),Z7295,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u14 Z673 14),(R Z4879 u8 8),(R u14 Z673 14),(R u14 Z673 14)⟩,⟨(R u14 Z1510 14),Z5751,(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R Z2487 u108 108),Z6795,(R Z2487 u108 108),(R Z2487 u108 108)⟩,⟨Z3268,Z7432,Z3268,Z3268⟩⟩,⟨⟨(R u1 Z840 1),Z5011,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1651,Z6067,Z1651,Z1651⟩,⟨(R u101 Z2738 101),Z6920,(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3465,(R Z7606 u85 85),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z181,Z3818,Z7817,Z181⟩,⟨(R Z1173 u7 7),Z5364,(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨(R u44 (R u36 Z2225 36) 44),Z6462,(R u44 (R u36 Z2225 36) 44),(R u44 (R u36 Z2225 36) 44)⟩,⟨(R u57 Z2929 57),Z7196,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4736 u8 8) u22 22),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u91 Z1382 91),(R Z5507 u22 22),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2412,(R Z6718 u85 85),Z2412,Z2412⟩,⟨Z3174,Z7334,Z3174,Z3174⟩⟩,⟨⟨(R u14 Z689 14),Z4926,(R u14 Z689 14),(R u14 Z689 14)⟩,⟨Z1548,Z5848,Z1548,Z1548⟩,⟨(R u116 Z2568 116),Z6818,(R u116 Z2568 116),(R u116 Z2568 116)⟩,⟨Z3284,Z7463,Z3284,Z3284⟩⟩,⟨⟨Z922,Z5042,Z922,Z922⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),Z6200,(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨Z2794,Z6944,Z2794,Z2794⟩,⟨Z3542,Z7655,Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3595,Z7699,(R u1 Z13 1)⟩,⟨Z985,Z5245,Z985,Z985⟩,⟨(R (R u37 Z1888 37) u38 38),Z6270,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2841,Z6977,Z2841,Z2841⟩⟩,⟨⟨(R u71 Z343 71),Z3873,(R u71 Z343 71),(R u71 Z343 71)⟩,⟨Z1233,Z5416,Z1233,Z1233⟩,⟨(R u37 Z2278 37),Z6522,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z2951 57),Z7237,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u44 Z578 44),(R Z4795 u8 8),(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R u91 Z1423 91),Z5602,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2443,Z6761,Z2443,Z2443⟩,⟨Z3207,Z7372,Z3207,Z3207⟩⟩,⟨⟨(R u71 Z768 71),(R Z4957 u22 22),(R u71 Z768 71),(R u71 Z768 71)⟩,⟨(R u91 Z1592 91),Z5974,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u116 Z2627 116),Z6855,(R u116 Z2627 116),(R u116 Z2627 116)⟩,⟨Z3309,Z7517,Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3689,Z7726,(R u1 Z41 1)⟩,⟨Z1032,Z5309,Z1032,Z1032⟩,⟨(R (R (R Z2059 u100 100) u102 102) u103 103),Z6320,(R (R (R Z2059 u100 100) u102 102) u103 103),(R (R (R Z2059 u100 100) u102 102) u103 103)⟩,⟨Z2873,Z7008,Z2873,Z2873⟩⟩,⟨⟨Z390,Z4057,Z390,Z390⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5456 u22 22),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u14 Z2333 14),Z6599,(R u14 Z2333 14),(R u14 Z2333 14)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7269,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R Z617 u108 108),(R Z4827 u8 8),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1477,Z5695,Z1477,Z1477⟩,⟨Z2469,(R Z6780 u85 85),Z2469,Z2469⟩,⟨Z3251,(R Z7414 u85 85),Z3251,Z3251⟩⟩,⟨⟨Z820,Z4991,Z820,Z820⟩,⟨Z1635,Z6034,Z1635,Z1635⟩,⟨(R u116 (R Z2696 u100 100) 116),Z6901,(R u116 (R Z2696 u100 100) 116),(R u116 (R Z2696 u100 100) 116)⟩,⟨Z3357,Z7560,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3776,Z7794,(R u65 Z117 65)⟩,⟨Z1140,Z5345,Z1140,Z1140⟩,⟨(R u98 Z2163 98),Z6398,(R u98 Z2163 98),(R u98 Z2163 98)⟩,⟨(R u116 Z2897 116),Z7173,(R u116 Z2897 116),(R u116 Z2897 116)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4355 u22 22),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1354,(R Z5485 u22 22),Z1354,Z1354⟩,⟨Z2382,Z6678,Z2382,Z2382⟩,⟨(R u121 Z3137 121),Z7301,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u14 Z677 14),(R Z4887 u8 8),(R u14 Z677 14),(R u14 Z677 14)⟩,⟨(R u14 Z1519 14),Z5798,(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨(R u121 Z2519 121),Z6801,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3272,Z7438,Z3272,Z3272⟩⟩,⟨⟨(R u65 Z872 65),Z5026,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1655,Z6078,Z1655,Z1655⟩,⟨Z2764,Z6926,Z2764,Z2764⟩,⟨Z3491,(R Z7611 u85 85),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3824,Z7840,(R Z190 u100 100)⟩,⟨(R u71 Z1184 71),Z5372,(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨(R u44 Z2229 44),Z6474,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2933 121),Z7201,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4740 u8 8),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u91 Z1387 91),Z5529,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2421,Z6723,Z2421,Z2421⟩,⟨Z3182,Z7341,Z3182,Z3182⟩⟩,⟨⟨(R u14 Z697 14),Z4932,(R u14 Z697 14),(R u14 Z697 14)⟩,⟨(R Z1552 u78 78),Z5852,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u116 Z2578 116),Z6824,(R u116 Z2578 116),(R u116 Z2578 116)⟩,⟨Z3293,Z7474,Z3293,Z3293⟩⟩,⟨⟨Z930,Z5049,Z930,Z930⟩,⟨(R (R (R Z1812 u97 97) u100 100) u103 103),Z6214,(R (R (R Z1812 u97 97) u100 100) u103 103),(R (R (R Z1812 u97 97) u100 100) u103 103)⟩,⟨(R Z2803 u102 102),Z6953,(R Z2803 u102 102),(R Z2803 u102 102)⟩,⟨Z3548,Z7661,Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3614,Z7704,(R u65 Z19 65)⟩,⟨Z1006,Z5261,Z1006,Z1006⟩,⟨(R u37 Z1960 37),Z6286,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R Z2853 u103 103),Z6983,(R Z2853 u103 103),(R Z2853 u103 103)⟩⟩,⟨⟨(R (R u71 (R Z350 u69 69) 71) u103 103),Z3879,(R (R u71 (R Z350 u69 69) 71) u103 103),(R (R u71 (R Z350 u69 69) 71) u103 103)⟩,⟨Z1238,(R Z5427 u22 22),Z1238,Z1238⟩,⟨(R u101 Z2304 101),Z6532,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2973 121),Z7243,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z592,(R (R Z4801 u8 8) u22 22),Z592,Z592⟩,⟨(R u91 Z1427 91),Z5636,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u44 Z2447 44),Z6765,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3211,Z7383,Z3211,Z3211⟩⟩,⟨⟨(R u14 Z778 14),(R Z4962 u22 22),(R u14 Z778 14),(R u14 Z778 14)⟩,⟨Z1603,Z5986,Z1603,Z1603⟩,⟨(R u116 Z2674 116),Z6861,(R u116 Z2674 116),(R u116 Z2674 116)⟩,⟨Z3313,Z7533,Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3742,Z7770,(R u65 Z64 65)⟩,⟨Z1036,(R Z5320 u22 22),Z1036,Z1036⟩,⟨(R u121 Z2093 121),Z6340,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R Z2884 u52 52),Z7014,(R Z2884 u52 52),(R Z2884 u52 52)⟩⟩,⟨⟨Z394,Z4263,Z394,Z394⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5461 u22 22),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u14 Z2345 14),Z6612,(R u14 Z2345 14),(R u14 Z2345 14)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7281,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z644,(R Z4852 u8 8),Z644,Z644⟩,⟨(R Z1498 u85 85),Z5734,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2476,Z6785,Z2476,Z2476⟩,⟨Z3259,(R Z7420 u85 85),Z3259,Z3259⟩⟩,⟨⟨(R Z824 u78 78),Z4997,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1642,Z6046,Z1642,Z1642⟩,⟨Z2700,Z6908,Z2700,Z2700⟩,⟨Z3376,(R Z7580 u85 85),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3789,Z7805,(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1144 u85 85),Z5351,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z2207,(R Z6418 u85 85),Z2207,Z2207⟩,⟨Z2901,Z7180,Z2901,Z2901⟩⟩,⟨⟨(R u14 Z471 14),Z4659,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1358,(R Z5490 u22 22),Z1358,Z1358⟩,⟨Z2395,Z6688,Z2395,Z2395⟩,⟨(R u121 Z3144 121),Z7311,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u14 Z681 14),(R Z4899 u8 8),(R u14 Z681 14),(R u14 Z681 14)⟩,⟨Z1531,Z5820,Z1531,Z1531⟩,⟨(R u121 Z2532 121),(R Z6806 u85 85),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3276,Z7443,Z3276,Z3276⟩⟩,⟨⟨(R Z904 u22 22),Z5034,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6098,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6933 u85 85),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3509,Z7634,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3830,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1201,Z5390,Z1201,Z1201⟩,⟨(R u44 Z2233 44),Z6488,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2937 121),Z7212,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u91 Z541 91),(R Z4745 u8 8),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1391 91),Z5568,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2430 u103 103),Z6729,(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3194,Z7347,Z3194,Z3194⟩⟩,⟨⟨Z747,(R Z4937 u22 22),Z747,Z747⟩,⟨(R u27 Z1560 27),Z5870,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u116 Z2582 116),Z6830,(R u116 Z2582 116),(R u116 Z2582 116)⟩,⟨Z3297,Z7480,Z3297,Z3297⟩⟩,⟨⟨Z934,Z5054,Z934,Z934⟩,⟨(R (R Z1817 u97 97) u103 103),Z6228,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨Z2808,Z6958,Z2808,Z2808⟩,⟨Z3564,Z7666,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3620,Z7710,(R u65 Z26 65)⟩,⟨Z1021,Z5294,Z1021,Z1021⟩,⟨(R u37 Z1972 37),Z6302,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R Z2858 u103 103),Z6989,(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨(R u71 Z382 71),Z3883,(R u71 Z382 71),(R u71 Z382 71)⟩,⟨Z1248,(R Z5436 u22 22),Z1248,Z1248⟩,⟨(R u101 Z2313 101),Z6580,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2977 121),Z7257,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z603,(R (R Z4809 u8 8) u22 22),Z603,Z603⟩,⟨Z1446,Z5656,Z1446,Z1446⟩,⟨Z2451,Z6770,Z2451,Z2451⟩,⟨Z3234,Z7390,Z3234,Z3234⟩⟩,⟨⟨(R u14 Z789 14),Z4971,(R u14 Z789 14),(R u14 Z789 14)⟩,⟨Z1622,Z6000,Z1622,Z1622⟩,⟨(R u116 Z2680 116),Z6872,(R u116 Z2680 116),(R u116 Z2680 116)⟩,⟨Z3319,Z7540,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3749,Z7775,(R u98 (R u65 Z68 65) 98)⟩,⟨Z1132,Z5327,Z1132,Z1132⟩,⟨(R Z2112 u97 97),Z6358,(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨Z2889,Z7025,Z2889,Z2889⟩⟩,⟨⟨Z399,Z4303,Z399,Z399⟩,⟨Z1330,(R Z5474 u22 22),Z1330,Z1330⟩,⟨Z2358,Z6624,Z2358,Z2358⟩,⟨(R u116 Z3096 116),Z7290,(R u116 Z3096 116),(R u116 Z3096 116)⟩⟩,⟨⟨(R (R Z668 u69 69) u78 78),(R Z4858 u8 8),(R (R Z668 u69 69) u78 78),(R (R Z668 u69 69) u78 78)⟩,⟨(R u14 Z1503 14),Z5747,(R u14 Z1503 14),(R u14 Z1503 14)⟩,⟨(R Z2483 u108 108),Z6791,(R Z2483 u108 108),(R Z2483 u108 108)⟩,⟨Z3264,Z7426,Z3264,Z3264⟩⟩,⟨⟨Z828,Z5004,Z828,Z828⟩,⟨Z1647,Z6056,Z1647,Z1647⟩,⟨(R u37 Z2716 37),Z6914,(R u37 Z2716 37),(R u37 Z2716 37)⟩,⟨Z3441,(R Z7597 u85 85),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3813,Z7810,(R u36 Z161 36)⟩,⟨Z1148,Z5356,Z1148,Z1148⟩,⟨(R Z2220 u108 108),(R Z6442 u85 85),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z2905,Z7190,Z2905,Z2905⟩⟩,⟨⟨Z489,Z4719,Z489,Z489⟩,⟨(R u91 Z1378 91),(R Z5503 u22 22),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2406,Z6714,Z2406,Z2406⟩,⟨Z3160,(R Z7323 u85 85),Z3160,Z3160⟩⟩,⟨⟨(R u14 Z685 14),(R Z4903 u8 8),(R u14 Z685 14),(R u14 Z685 14)⟩,⟨Z1539,Z5842,Z1539,Z1539⟩,⟨Z2559,(R Z6812 u85 85),Z2559,Z2559⟩,⟨Z3280,Z7458,Z3280,Z3280⟩⟩,⟨⟨(R Z909 u22 22),Z5038,(R Z909 u22 22),(R Z909 u22 22)⟩,⟨(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102),(R Z6182 u85 85),(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102)⟩,⟨Z2786,Z6938,Z2786,Z2786⟩,⟨Z3524,Z7640,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R (R (R Z270 u8 8) u22 22) u38 38),Z3854,(R (R (R Z270 u8 8) u22 22) u38 38),(R (R (R Z270 u8 8) u22 22) u38 38)⟩,⟨Z1219,Z5400,Z1219,Z1219⟩,⟨(R u44 (R u36 Z2237 36) 44),Z6499,(R u44 (R u36 Z2237 36) 44),(R u44 (R u36 Z2237 36) 44)⟩,⟨(R u121 Z2942 121),(R Z7221 u85 85),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u91 Z554 91),(R Z4750 u8 8),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1395 27),Z5572,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2435,Z6750,Z2435,Z2435⟩,⟨Z3199,Z7352,Z3199,Z3199⟩⟩,⟨⟨Z753,Z4944,Z753,Z753⟩,⟨(R u27 Z1570 27),Z5954,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u98 Z2587 98),Z6836,(R u98 Z2587 98),(R u98 Z2587 98)⟩,⟨Z3301,(R Z7492 u85 85),Z3301,Z3301⟩⟩,⟨⟨(R u27 Z945 27),Z5205,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u44 (R u36 Z1836 36) 44),(R Z6242 u85 85),(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨Z2829,(R Z6966 u85 85),Z2829,Z2829⟩,⟨Z3572,Z7677,Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3589,Z7686,(R u1 Z6 1)⟩,⟨(R u91 Z977 91),Z5241,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1882 37),Z6260,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2836,Z6973,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z331 71),Z3863,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1229,Z5412,Z1229,Z1229⟩,⟨(R u44 Z2242 44),Z6512,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u57 Z2947 57),Z7233,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z565,(R Z4788 u8 8),Z565,Z565⟩,⟨(R u27 Z1404 27),Z5595,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u44 Z2440 44),Z6756,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3204,Z7368,Z3204,Z3204⟩⟩,⟨⟨(R u71 Z761 71),(R Z4952 u22 22),(R u71 Z761 71),(R u71 Z761 71)⟩,⟨(R u91 Z1586 91),Z5968,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u116 Z2621 116),Z6851,(R u116 Z2621 116),(R u116 Z2621 116)⟩,⟨Z3306,Z7506,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3666,Z7722,(R u1 Z37 1)⟩,⟨Z1029,Z5305,Z1029,Z1029⟩,⟨(R (R Z2035 u8 8) u38 38),Z6317,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨Z2867,Z7004,Z2867,Z2867⟩⟩,⟨⟨(R u71 Z387 71),(R Z4033 u8 8),(R u71 Z387 71),(R u71 Z387 71)⟩,⟨Z1253,(R Z5447 u22 22),Z1253,Z1253⟩,⟨Z2325,Z6594,Z2325,Z2325⟩,⟨(R u121 Z2982 121),Z7264,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z614 u108 108),(R Z4819 u8 8),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1470,Z5690,Z1470,Z1470⟩,⟨Z2463,Z6777,Z2463,Z2463⟩,⟨Z3245,Z7403,Z3245,Z3245⟩⟩,⟨⟨Z810,Z4984,Z810,Z810⟩,⟨Z1628,Z6022,Z1628,Z1628⟩,⟨(R u116 Z2691 116),Z6881,(R u116 Z2691 116),(R u116 Z2691 116)⟩,⟨Z3341,Z7554,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3756,Z7788,(R u1 Z92 1)⟩,⟨Z1137,Z5339,Z1137,Z1137⟩,⟨(R u98 Z2160 98),Z6382,(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨Z2894,Z7034,Z2894,Z2894⟩⟩,⟨⟨(R u65 Z437 65),(R Z4327 u22 22),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1347,(R Z5481 u22 22),Z1347,Z1347⟩,⟨(R (R Z2379 u78 78) u102 102),Z6664,(R (R Z2379 u78 78) u102 102),(R (R Z2379 u78 78) u102 102)⟩,⟨(R u57 Z3118 57),Z7296,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u14 Z674 14),(R Z4882 u8 8),(R u14 Z674 14),(R u14 Z674 14)⟩,⟨(R u14 Z1512 14),Z5752,(R u14 Z1512 14),(R u14 Z1512 14)⟩,⟨(R u57 Z2490 57),Z6797,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3269,Z7433,Z3269,Z3269⟩⟩,⟨⟨(R u1 Z842 1),Z5021,(R u1 Z842 1),(R u1 Z842 1)⟩,⟨Z1652,Z6068,Z1652,Z1652⟩,⟨(R u101 Z2740 101),Z6921,(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3470,(R Z7607 u85 85),Z3470,Z3470⟩⟩⟩,⟨⟨⟨Z184,Z3820,Z7834,Z184⟩,⟨(R u71 Z1180 71),Z5366,(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨(R u44 Z2226 44),Z6464,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2930 121),Z7197,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4737 u8 8),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u91 Z1383 91),(R Z5508 u22 22),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2414,Z6719,Z2414,Z2414⟩,⟨Z3175,Z7335,Z3175,Z3175⟩⟩,⟨⟨(R u14 Z690 14),Z4929,(R u14 Z690 14),(R u14 Z690 14)⟩,⟨(R Z1549 u78 78),Z5849,(R Z1549 u78 78),(R Z1549 u78 78)⟩,⟨(R u116 (R u98 Z2570 98) 116),Z6820,(R u116 (R u98 Z2570 98) 116),(R u116 (R u98 Z2570 98) 116)⟩,⟨Z3286,Z7465,Z3286,Z3286⟩⟩,⟨⟨Z924,Z5044,Z924,Z924⟩,⟨Z1765,Z6202,Z1765,Z1765⟩,⟨Z2797,(R Z6946 u85 85),Z2797,Z2797⟩,⟨Z3545,Z7657,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3596,Z7700,(R u1 Z15 1)⟩,⟨Z989,Z5247,Z989,Z989⟩,⟨(R u101 Z1901 101),Z6274,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2843,Z6979,Z2843,Z2843⟩⟩,⟨⟨(R u71 (R Z347 u69 69) 71),Z3874,(R u71 (R Z347 u69 69) 71),(R u71 (R Z347 u69 69) 71)⟩,⟨Z1235,Z5417,Z1235,Z1235⟩,⟨(R u37 Z2281 37),Z6524,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u57 Z2952 57),Z7239,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u44 Z580 44),(R Z4796 u8 8),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u91 Z1424 91),Z5628,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2444,Z6762,Z2444,Z2444⟩,⟨Z3208,Z7374,Z3208,Z3208⟩⟩,⟨⟨(R u71 Z770 71),(R Z4958 u22 22),(R u71 Z770 71),(R u71 Z770 71)⟩,⟨(R u91 Z1596 91),(R Z5978 u85 85),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u116 Z2630 116),Z6857,(R u116 Z2630 116),(R u116 Z2630 116)⟩,⟨Z3310,Z7519,Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3690,Z7730,(R u1 Z43 1)⟩,⟨(R u116 Z1033 116),Z5310,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R (R (R Z2060 u100 100) u102 102) u103 103),Z6326,(R (R (R Z2060 u100 100) u102 102) u103 103),(R (R (R Z2060 u100 100) u102 102) u103 103)⟩,⟨Z2874,Z7010,Z2874,Z2874⟩⟩,⟨⟨Z391,Z4059,Z391,Z391⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5457 u22 22),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u14 Z2339 14),Z6606,(R u14 Z2339 14),(R u14 Z2339 14)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7270,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z618,(R Z4831 u8 8),Z618,Z618⟩,⟨Z1483,Z5699,Z1483,Z1483⟩,⟨Z2470,Z6781,Z2470,Z2470⟩,⟨Z3252,(R Z7415 u85 85),Z3252,Z3252⟩⟩,⟨⟨Z821,Z4994,Z821,Z821⟩,⟨Z1636,Z6038,Z1636,Z1636⟩,⟨(R u116 (R Z2697 u100 100) 116),Z6902,(R u116 (R Z2697 u100 100) 116),(R u116 (R Z2697 u100 100) 116)⟩,⟨Z3372,(R Z7570 u85 85),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3778,Z7795,(R u65 Z118 65)⟩,⟨Z1141,Z5347,Z1141,Z1141⟩,⟨(R Z2166 u108 108),(R Z6402 u85 85),(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u116 Z2898 116),Z7176,(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨Z455,(R Z4359 u22 22),Z455,Z455⟩,⟨Z1355,(R Z5486 u22 22),Z1355,Z1355⟩,⟨Z2385,Z6680,Z2385,Z2385⟩,⟨(R u121 Z3138 121),Z7302,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u14 Z678 14),(R Z4888 u8 8),(R u14 Z678 14),(R u14 Z678 14)⟩,⟨(R Z1522 u22 22),Z5799,(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u121 Z2523 121),Z6803,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3273,Z7439,Z3273,Z3273⟩⟩,⟨⟨(R Z878 u85 85),Z5029,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1656,Z6082,Z1656,Z1656⟩,⟨(R Z2774 u38 38),Z6927,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3495,(R Z7618 u85 85),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3825,Z7846,(R Z191 u100 100)⟩,⟨(R u71 Z1193 71),Z5382,(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨(R u44 Z2230 44),Z6476,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2934 121),Z7203,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z511 u78 78),(R Z4742 u8 8),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u91 Z1388 91),Z5535,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2424,Z6725,Z2424,Z2424⟩,⟨Z3184,Z7342,Z3184,Z3184⟩⟩,⟨⟨Z724,Z4933,Z724,Z724⟩,⟨(R u27 Z1554 27),Z5854,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u116 (R u98 Z2579 98) 116),Z6826,(R u116 (R u98 Z2579 98) 116),(R u116 (R u98 Z2579 98) 116)⟩,⟨Z3294,Z7476,Z3294,Z3294⟩⟩,⟨⟨Z931,Z5051,Z931,Z931⟩,⟨(R (R (R Z1813 u97 97) u100 100) u103 103),Z6222,(R (R (R Z1813 u97 97) u100 100) u103 103),(R (R (R Z1813 u97 97) u100 100) u103 103)⟩,⟨(R Z2804 u102 102),Z6954,(R Z2804 u102 102),(R Z2804 u102 102)⟩,⟨Z3550,Z7662,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3615,Z7706,(R u65 Z21 65)⟩,⟨(R Z1011 u52 52),Z5264,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u37 Z1961 37),Z6288,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R Z2855 u103 103),Z6984,(R Z2855 u103 103),(R Z2855 u103 103)⟩⟩,⟨⟨(R (R u71 (R Z352 u69 69) 71) u103 103),Z3880,(R (R u71 (R Z352 u69 69) 71) u103 103),(R (R u71 (R Z352 u69 69) 71) u103 103)⟩,⟨Z1241,(R Z5431 u22 22),Z1241,Z1241⟩,⟨(R u101 Z2307 101),Z6570,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2974 121),Z7245,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z593,(R (R Z4802 u8 8) u22 22),Z593,Z593⟩,⟨(R u91 Z1428 91),Z5637,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u44 Z2448 44),(R Z6766 u85 85),(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3214,Z7385,Z3214,Z3214⟩⟩,⟨⟨(R u14 Z780 14),(R Z4963 u22 22),(R u14 Z780 14),(R u14 Z780 14)⟩,⟨Z1606,Z5994,Z1606,Z1606⟩,⟨(R u116 Z2675 116),Z6862,(R u116 Z2675 116),(R u116 Z2675 116)⟩,⟨Z3314,Z7534,Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3743,Z7771,(R u98 (R u65 Z65 65) 98)⟩,⟨(R Z1065 u22 22),(R Z5323 u22 22),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨(R u121 Z2096 121),Z6342,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u116 Z2886 116),Z7015,(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨Z395,Z4269,Z395,Z395⟩,⟨Z1307,(R Z5462 u22 22),Z1307,Z1307⟩,⟨(R u14 Z2348 14),Z6618,(R u14 Z2348 14),(R u14 Z2348 14)⟩,⟨Z3052,Z7284,Z3052,Z3052⟩⟩,⟨⟨Z660,(R Z4855 u8 8),Z660,Z660⟩,⟨(R Z1499 u85 85),Z5735,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2477,Z6787,Z2477,Z2477⟩,⟨Z3260,(R Z7421 u85 85),Z3260,Z3260⟩⟩,⟨⟨(R Z825 u78 78),Z4999,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1643,(R Z6050 u85 85),Z1643,Z1643⟩,⟨(R u37 Z2703 37),Z6909,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3378,(R Z7583 u85 85),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3792,Z7806,(R u65 Z129 65)⟩,⟨(R Z1145 u85 85),Z5352,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z2214,(R Z6420 u85 85),Z2214,Z2214⟩,⟨(R u116 Z2902 116),Z7182,(R u116 Z2902 116),(R u116 Z2902 116)⟩⟩,⟨⟨(R u14 Z472 14),Z4667,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R u27 Z1363 27),(R Z5491 u22 22),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2402,Z6702,Z2402,Z2402⟩,⟨(R u121 Z3149 121),Z7312,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u14 Z682 14),(R Z4900 u8 8),(R u14 Z682 14),(R u14 Z682 14)⟩,⟨Z1533,Z5832,Z1533,Z1533⟩,⟨(R Z2537 u97 97),(R Z6807 u85 85),(R Z2537 u97 97),(R Z2537 u97 97)⟩,⟨Z3277,Z7453,Z3277,Z3277⟩⟩,⟨⟨(R Z905 u22 22),Z5035,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6170,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R (R Z2779 u22 22) u38 38),Z6934,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3517,Z7635,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3832,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1206,Z5394,Z1206,Z1206⟩,⟨(R u44 (R u36 Z2234 36) 44),Z6490,(R u44 (R u36 Z2234 36) 44),(R u44 (R u36 Z2234 36) 44)⟩,⟨(R u121 Z2938 121),Z7213,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u91 Z544 91),(R Z4747 u8 8),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1392 91),Z5569,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2432 u103 103),Z6730,(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3196,Z7348,Z3196,Z3196⟩⟩,⟨⟨(R Z750 u7 7),Z4939,(R Z750 u7 7),(R Z750 u7 7)⟩,⟨(R u27 Z1564 27),Z5871,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u116 (R u98 Z2583 98) 116),Z6831,(R u116 (R u98 Z2583 98) 116),(R u116 (R u98 Z2583 98) 116)⟩,⟨Z3298,Z7481,Z3298,Z3298⟩⟩,⟨⟨Z935,Z5056,Z935,Z935⟩,⟨(R u44 (R u36 Z1823 36) 44),Z6234,(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨Z2815,(R Z6962 u85 85),Z2815,Z2815⟩,⟨Z3566,Z7673,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3653,Z7711,(R u65 Z31 65)⟩,⟨(R u116 Z1022 116),Z5295,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z2011,Z6303,Z2011,Z2011⟩,⟨Z2859,Z6990,Z2859,Z2859⟩⟩,⟨⟨(R u71 Z383 71),Z3888,(R u71 Z383 71),(R u71 Z383 71)⟩,⟨Z1249,(R Z5439 u22 22),Z1249,Z1249⟩,⟨(R u101 Z2316 101),Z6582,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2978 121),Z7259,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z605,(R (R Z4810 u8 8) u22 22),Z605,Z605⟩,⟨Z1447,Z5657,Z1447,Z1447⟩,⟨(R u44 Z2452 44),Z6771,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3236,Z7391,Z3236,Z3236⟩⟩,⟨⟨(R u14 Z790 14),Z4972,(R u14 Z790 14),(R u14 Z790 14)⟩,⟨Z1623,Z6006,Z1623,Z1623⟩,⟨(R u116 Z2682 116),Z6873,(R u116 Z2682 116),(R u116 Z2682 116)⟩,⟨Z3325,Z7541,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3750,Z7782,(R u65 Z69 65)⟩,⟨Z1133,Z5329,Z1133,Z1133⟩,⟨Z2117,Z6366,Z2117,Z2117⟩,⟨(R u116 Z2890 116),Z7026,(R u116 Z2890 116),(R u116 Z2890 116)⟩⟩,⟨⟨Z405,Z4305,Z405,Z405⟩,⟨Z1331,(R Z5477 u22 22),Z1331,Z1331⟩,⟨Z2361,Z6626,Z2361,Z2361⟩,⟨(R Z3101 u108 108),Z7292,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R (R Z669 u69 69) u78 78),(R Z4872 u8 8),(R (R Z669 u69 69) u78 78),(R (R Z669 u69 69) u78 78)⟩,⟨Z1504,Z5748,Z1504,Z1504⟩,⟨(R Z2484 u108 108),Z6792,(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨Z3265,Z7428,Z3265,Z3265⟩⟩,⟨⟨(R Z829 u78 78),Z5005,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1648,Z6058,Z1648,Z1648⟩,⟨(R u101 Z2729 101),Z6915,(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3456,(R Z7599 u85 85),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3814,Z7811,(R Z162 u8 8)⟩,⟨Z1149,Z5360,Z1149,Z1149⟩,⟨(R Z2221 u108 108),(R Z6446 u85 85),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z2909,Z7191,Z2909,Z2909⟩⟩,⟨⟨Z495,Z4731,Z495,Z495⟩,⟨(R u91 Z1379 91),(R Z5504 u22 22),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2407,Z6715,Z2407,Z2407⟩,⟨Z3166,(R Z7324 u85 85),Z3166,Z3166⟩⟩,⟨⟨(R u14 Z686 14),Z4921,(R u14 Z686 14),(R u14 Z686 14)⟩,⟨Z1541,Z5844,Z1541,Z1541⟩,⟨(R (R Z2564 u34 34) u52 52),(R Z6813 u85 85),(R (R Z2564 u34 34) u52 52),(R (R Z2564 u34 34) u52 52)⟩,⟨Z3281,Z7459,Z3281,Z3281⟩⟩,⟨⟨Z916,Z5039,Z916,Z916⟩,⟨(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102),Z6186,(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102)⟩,⟨Z2788,Z6940,Z2788,Z2788⟩,⟨Z3525,Z7642,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u78 78) u102 102),Z3858,(R (R (R Z295 u69 69) u78 78) u102 102),(R (R (R Z295 u69 69) u78 78) u102 102)⟩,⟨(R Z1223 u22 22),Z5401,(R Z1223 u22 22),(R Z1223 u22 22)⟩,⟨(R u44 (R u36 Z2238 36) 44),Z6500,(R u44 (R u36 Z2238 36) 44),(R u44 (R u36 Z2238 36) 44)⟩,⟨(R u121 Z2943 121),Z7227,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u91 Z555 91),(R (R Z4769 u8 8) u22 22),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1397 27),Z5578,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u44 Z2436 44),(R Z6751 u85 85),(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3200,Z7362,Z3200,Z3200⟩⟩,⟨⟨Z754,Z4945,Z754,Z754⟩,⟨(R u27 Z1571 27),Z5956,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2594,Z6837,Z2594,Z2594⟩,⟨Z3302,(R Z7493 u85 85),Z3302,Z3302⟩⟩,⟨⟨(R u27 Z954 27),Z5228,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R u36 (R Z1841 u34 34) 36) u52 52),Z6246,(R (R u36 (R Z1841 u34 34) 36) u52 52),(R (R u36 (R Z1841 u34 34) 36) u52 52)⟩,⟨Z2830,(R Z6968 u85 85),Z2830,Z2830⟩,⟨Z3575,Z7679,Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3591,Z7687,(R u1 Z7 1)⟩,⟨(R u91 Z979 91),Z5243,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1883 37),Z6262,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2837,Z6974,Z2837,Z2837⟩⟩,⟨⟨(R u71 Z332 71),Z3866,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1230,Z5414,Z1230,Z1230⟩,⟨(R u44 (R u36 Z2243 36) 44),Z6514,(R u44 (R u36 Z2243 36) 44),(R u44 (R u36 Z2243 36) 44)⟩,⟨(R u57 Z2948 57),Z7235,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u44 Z574 44),(R Z4791 u8 8),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u91 Z1421 91),Z5599,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u44 Z2441 44),Z6758,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3205,Z7369,Z3205,Z3205⟩⟩,⟨⟨(R u71 Z764 71),(R Z4953 u22 22),(R u71 Z764 71),(R u71 Z764 71)⟩,⟨(R u91 Z1590 91),Z5970,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u116 Z2623 116),Z6853,(R u116 Z2623 116),(R u116 Z2623 116)⟩,⟨Z3307,Z7507,Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3668,Z7724,(R u1 Z38 1)⟩,⟨(R u116 Z1030 116),Z5307,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z2057,Z6318,Z2057,Z2057⟩,⟨Z2868,Z7006,Z2868,Z2868⟩⟩,⟨⟨(R u71 Z388 71),(R Z4035 u8 8),(R u71 Z388 71),(R u71 Z388 71)⟩,⟨Z1254,(R Z5452 u22 22),Z1254,Z1254⟩,⟨Z2329,Z6596,Z2329,Z2329⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7266,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z615 u108 108),(R Z4822 u8 8),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1472,Z5691,Z1472,Z1472⟩,⟨Z2464,Z6778,Z2464,Z2464⟩,⟨Z3246,Z7408,Z3246,Z3246⟩⟩,⟨⟨Z811,Z4985,Z811,Z811⟩,⟨Z1629,Z6024,Z1629,Z1629⟩,⟨(R u116 (R Z2694 u100 100) 116),Z6882,(R u116 (R Z2694 u100 100) 116),(R u116 (R Z2694 u100 100) 116)⟩,⟨Z3352,Z7555,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3763,Z7789,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1138,Z5340,Z1138,Z1138⟩,⟨(R u98 Z2161 98),Z6390,(R u98 Z2161 98),(R u98 Z2161 98)⟩,⟨Z2895,Z7035,Z2895,Z2895⟩⟩,⟨⟨(R u65 Z441 65),(R Z4343 u22 22),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1348,(R Z5482 u22 22),Z1348,Z1348⟩,⟨(R (R Z2380 u78 78) u102 102),Z6666,(R (R Z2380 u78 78) u102 102),(R (R Z2380 u78 78) u102 102)⟩,⟨(R u121 Z3132 121),Z7298,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u14 Z675 14),(R Z4885 u8 8),(R u14 Z675 14),(R u14 Z675 14)⟩,⟨Z1513,Z5789,Z1513,Z1513⟩,⟨Z2511,Z6798,Z2511,Z2511⟩,⟨Z3270,Z7435,Z3270,Z3270⟩⟩,⟨⟨(R u65 Z859 65),Z5022,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1653,Z6070,Z1653,Z1653⟩,⟨(R Z2748 u85 85),Z6923,(R Z2748 u85 85),(R Z2748 u85 85)⟩,⟨Z3473,(R Z7609 u85 85),Z3473,Z3473⟩⟩⟩,⟨⟨⟨Z188,Z3822,Z7835,Z188⟩,⟨(R u71 Z1182 71),Z5370,(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨(R u44 Z2227 44),Z6470,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2931 121),Z7199,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z508 u78 78),(R Z4738 u8 8),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u91 Z1384 91),Z5516,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2415,Z6720,Z2415,Z2415⟩,⟨Z3178,Z7337,Z3178,Z3178⟩⟩,⟨⟨(R u14 Z691 14),Z4930,(R u14 Z691 14),(R u14 Z691 14)⟩,⟨(R Z1550 u78 78),Z5850,(R Z1550 u78 78),(R Z1550 u78 78)⟩,⟨(R u116 Z2571 116),Z6821,(R u116 Z2571 116),(R u116 Z2571 116)⟩,⟨Z3288,Z7466,Z3288,Z3288⟩⟩,⟨⟨Z927,Z5045,Z927,Z927⟩,⟨(R u36 Z1770 36),Z6204,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R Z2800 u102 102),Z6950,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3546,Z7658,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3602,Z7702,(R u1 Z17 1)⟩,⟨Z1001,Z5252,Z1001,Z1001⟩,⟨(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),Z6282,(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103)⟩,⟨Z2845,Z6980,Z2845,Z2845⟩⟩,⟨⟨(R (R u71 (R Z348 u69 69) 71) u103 103),Z3875,(R (R u71 (R Z348 u69 69) 71) u103 103),(R (R u71 (R Z348 u69 69) 71) u103 103)⟩,⟨Z1236,(R Z5420 u22 22),Z1236,Z1236⟩,⟨(R u37 Z2285 37),Z6526,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 Z2953 57),Z7240,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u44 Z583 44),(R (R Z4799 u8 8) u22 22),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u91 Z1425 91),Z5634,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2445,Z6763,Z2445,Z2445⟩,⟨Z3209,Z7375,Z3209,Z3209⟩⟩,⟨⟨Z773,(R Z4959 u22 22),Z773,Z773⟩,⟨(R u91 Z1597 91),Z5982,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2639,Z6858,Z2639,Z2639⟩,⟨Z3311,Z7521,Z3311,Z3311⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3694,Z7731,(R u65 Z62 65)⟩,⟨(R u116 Z1034 116),(R Z5313 u22 22),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R (R Z2061 u102 102) u103 103),Z6330,(R (R Z2061 u102 102) u103 103),(R (R Z2061 u102 102) u103 103)⟩,⟨Z2875,Z7011,Z2875,Z2875⟩⟩,⟨⟨Z392,Z4107,Z392,Z392⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5459 u22 22),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2341,Z6608,Z2341,Z2341⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7271,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u14 Z621 14),(R Z4842 u8 8),(R u14 Z621 14),(R u14 Z621 14)⟩,⟨(R Z1494 u85 85),Z5725,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2471,Z6782,Z2471,Z2471⟩,⟨Z3257,(R Z7417 u85 85),Z3257,Z3257⟩⟩,⟨⟨Z822,Z4995,Z822,Z822⟩,⟨Z1640,Z6040,Z1640,Z1640⟩,⟨(R u116 (R Z2698 u100 100) 116),Z6905,(R u116 (R Z2698 u100 100) 116),(R u116 (R Z2698 u100 100) 116)⟩,⟨Z3373,(R Z7572 u85 85),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3786,Z7796,(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1142 u85 85),Z5349,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2170,(R Z6406 u85 85),Z2170,Z2170⟩,⟨Z2899,Z7177,Z2899,Z2899⟩⟩,⟨⟨Z459,Z4395,Z459,Z459⟩,⟨Z1356,(R Z5487 u22 22),Z1356,Z1356⟩,⟨Z2388,Z6682,Z2388,Z2388⟩,⟨(R u121 Z3142 121),Z7304,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u14 Z679 14),(R Z4896 u8 8),(R u14 Z679 14),(R u14 Z679 14)⟩,⟨Z1528,Z5811,Z1528,Z1528⟩,⟨(R u121 Z2525 121),Z6804,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3274,Z7441,Z3274,Z3274⟩⟩,⟨⟨Z883,Z5032,Z883,Z883⟩,⟨Z1657,Z6090,Z1657,Z1657⟩,⟨(R (R Z2776 u22 22) u38 38),Z6930,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3496,(R Z7620 u85 85),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R Z192 u100 100),Z3826,Z7847,(R Z192 u100 100)⟩,⟨(R u71 Z1194 71),Z5383,(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨(R u44 (R u36 Z2231 36) 44),Z6482,(R u44 (R u36 Z2231 36) 44),(R u44 (R u36 Z2231 36) 44)⟩,⟨(R u121 Z2935 121),Z7206,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u27 Z518 27),(R Z4743 u8 8),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1389 91),Z5541,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2427,Z6726,Z2427,Z2427⟩,⟨Z3187,Z7344,Z3187,Z3187⟩⟩,⟨⟨Z728,Z4934,Z728,Z728⟩,⟨(R u27 Z1558 27),Z5866,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u116 Z2580 116),Z6827,(R u116 Z2580 116),(R u116 Z2580 116)⟩,⟨Z3295,Z7477,Z3295,Z3295⟩⟩,⟨⟨Z932,Z5052,Z932,Z932⟩,⟨(R (R (R Z1814 u97 97) u100 100) u103 103),Z6224,(R (R (R Z1814 u97 97) u100 100) u103 103),(R (R (R Z1814 u97 97) u100 100) u103 103)⟩,⟨(R Z2805 u102 102),Z6956,(R Z2805 u102 102),(R Z2805 u102 102)⟩,⟨Z3551,Z7664,Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3616,Z7707,(R u65 Z22 65)⟩,⟨Z1016,Z5292,Z1016,Z1016⟩,⟨(R u37 Z1969 37),Z6294,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R Z2856 u103 103),Z6986,(R Z2856 u103 103),(R Z2856 u103 103)⟩⟩,⟨⟨(R u71 Z380 71),Z3881,(R u71 Z380 71),(R u71 Z380 71)⟩,⟨Z1245,(R Z5432 u22 22),Z1245,Z1245⟩,⟨(R u101 Z2310 101),Z6572,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2975 121),Z7246,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z596,(R (R Z4805 u8 8) u22 22),Z596,Z596⟩,⟨(R u91 Z1429 91),Z5644,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2449,Z6767,Z2449,Z2449⟩,⟨Z3219,Z7386,Z3219,Z3219⟩⟩,⟨⟨(R u14 Z781 14),(R Z4965 u22 22),(R u14 Z781 14),(R u14 Z781 14)⟩,⟨Z1620,Z5996,Z1620,Z1620⟩,⟨(R u116 Z2677 116),Z6869,(R u116 Z2677 116),(R u116 Z2677 116)⟩,⟨Z3315,Z7536,Z3315,Z3315⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3746,Z7773,(R u65 Z66 65)⟩,⟨(R Z1066 u22 22),(R Z5325 u22 22),(R Z1066 u22 22),(R Z1066 u22 22)⟩,⟨(R u121 Z2102 121),(R Z6350 u85 85),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2887,Z7022,Z2887,Z2887⟩⟩,⟨⟨Z396,Z4271,Z396,Z396⟩,⟨Z1324,(R Z5463 u22 22),Z1324,Z1324⟩,⟨(R Z2350 u38 38),Z6620,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R Z3074 u52 52),Z7285,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨(R (R Z665 u69 69) u78 78),(R Z4856 u8 8),(R (R Z665 u69 69) u78 78),(R (R Z665 u69 69) u78 78)⟩,⟨Z1500,Z5736,Z1500,Z1500⟩,⟨Z2481,Z6788,Z2481,Z2481⟩,⟨Z3262,Z7423,Z3262,Z3262⟩⟩,⟨⟨(R Z826 u78 78),Z5000,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1644,(R Z6052 u85 85),Z1644,Z1644⟩,⟨(R u37 Z2708 37),Z6911,(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3380,(R Z7585 u85 85),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3810,Z7807,(R u65 Z130 65)⟩,⟨(R Z1146 u85 85),Z5354,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R Z2217 u108 108),(R Z6426 u85 85),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u116 Z2903 116),Z7186,(R u116 Z2903 116),(R u116 Z2903 116)⟩⟩,⟨⟨(R u14 Z478 14),Z4671,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u27 Z1364 27),(R Z5492 u22 22),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2403,Z6706,Z2403,Z2403⟩,⟨(R u121 Z3150 121),Z7314,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u14 Z683 14),(R Z4901 u8 8),(R u14 Z683 14),(R u14 Z683 14)⟩,⟨Z1535,Z5833,Z1535,Z1535⟩,⟨Z2541,(R Z6809 u85 85),Z2541,Z2541⟩,⟨Z3278,Z7455,Z3278,Z3278⟩⟩,⟨⟨(R Z906 u22 22),Z5036,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6174,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2781,Z6935,Z2781,Z2781⟩,⟨Z3519,Z7637,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),Z3837,(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨Z1208,Z5398,Z1208,Z1208⟩,⟨(R u44 Z2235 44),Z6492,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2940 121),(R Z7218 u85 85),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u91 Z546 91),(R Z4748 u8 8),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1393 91),Z5570,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2433 u103 103),Z6748,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3197,Z7350,Z3197,Z3197⟩⟩,⟨⟨Z751,Z4940,Z751,Z751⟩,⟨(R u27 Z1565 27),Z5872,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u98 Z2584 98),Z6833,(R u98 Z2584 98),(R u98 Z2584 98)⟩,⟨Z3299,Z7482,Z3299,Z3299⟩⟩,⟨⟨Z936,Z5195,Z936,Z936⟩,⟨(R u36 Z1825 36),Z6236,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2827,(R Z6963 u85 85),Z2827,Z2827⟩,⟨Z3569,Z7675,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3658,Z7718,(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R u116 Z1025 116),Z5296,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u36 Z2017 36),Z6306,(R u36 Z2017 36),(R u36 Z2017 36)⟩,⟨Z2861,Z6991,Z2861,Z2861⟩⟩,⟨⟨(R u71 Z384 71),Z3890,(R u71 Z384 71),(R u71 Z384 71)⟩,⟨Z1250,(R Z5440 u22 22),Z1250,Z1250⟩,⟨(R u101 Z2317 101),Z6584,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2979 121),Z7260,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z608,(R (R Z4811 u8 8) u22 22),Z608,Z608⟩,⟨Z1455,Z5687,Z1455,Z1455⟩,⟨(R u44 Z2453 44),Z6773,(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3237,Z7396,Z3237,Z3237⟩⟩,⟨⟨(R u14 Z793 14),Z4979,(R u14 Z793 14),(R u14 Z793 14)⟩,⟨Z1624,Z6008,Z1624,Z1624⟩,⟨(R u116 Z2684 116),Z6875,(R u116 Z2684 116),(R u116 Z2684 116)⟩,⟨Z3326,Z7543,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3752,Z7784,(R u98 (R u65 Z70 65) 98)⟩,⟨Z1134,Z5333,Z1134,Z1134⟩,⟨(R u98 Z2148 98),Z6370,(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨(R u116 Z2891 116),Z7028,(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨Z406,Z4307,Z406,Z406⟩,⟨Z1344,(R Z5478 u22 22),Z1344,Z1344⟩,⟨Z2367,Z6628,Z2367,Z2367⟩,⟨Z3105,Z7293,Z3105,Z3105⟩⟩,⟨⟨(R Z670 u69 69),(R Z4873 u8 8),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u14 Z1506 14),Z5749,(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨Z2485,(R Z6793 u85 85),Z2485,Z2485⟩,⟨Z3266,Z7429,Z3266,Z3266⟩⟩,⟨⟨Z830,Z5008,Z830,Z830⟩,⟨Z1649,Z6065,Z1649,Z1649⟩,⟨(R u101 Z2732 101),Z6917,(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3460,(R Z7600 u85 85),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z172,Z3816,Z7815,Z172⟩,⟨Z1150,Z5361,Z1150,Z1150⟩,⟨Z2222,Z6458,Z2222,Z2222⟩,⟨(R u57 Z2915 57),Z7193,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z500,(R Z4734 u8 8),Z500,Z500⟩,⟨(R u91 Z1380 91),(R Z5505 u22 22),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2409,Z6716,Z2409,Z2409⟩,⟨Z3172,(R Z7326 u85 85),Z3172,Z3172⟩⟩,⟨⟨(R u14 Z687 14),Z4924,(R u14 Z687 14),(R u14 Z687 14)⟩,⟨Z1544,Z5845,Z1544,Z1544⟩,⟨(R (R Z2565 u34 34) u52 52),(R Z6815 u85 85),(R (R Z2565 u34 34) u52 52),(R (R Z2565 u34 34) u52 52)⟩,⟨Z3282,Z7460,Z3282,Z3282⟩⟩,⟨⟨Z918,Z5040,Z918,Z918⟩,⟨(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102),Z6190,(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102)⟩,⟨Z2790,Z6941,Z2790,Z2790⟩,⟨Z3536,Z7652,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u102 102),Z3859,(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,⟨(R (R Z1224 u8 8) u22 22),Z5402,(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨(R u44 Z2239 44),Z6502,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z2944 121),Z7229,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u91 Z557 91),(R (R Z4784 u8 8) u22 22),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1398 27),Z5579,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2437,Z6752,Z2437,Z2437⟩,⟨Z3201,Z7364,Z3201,Z3201⟩⟩,⟨⟨(R u71 Z755 71),Z4947,(R u71 Z755 71),(R u71 Z755 71)⟩,⟨(R u91 Z1580 91),Z5962,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2616 u52 52),Z6838,(R Z2616 u52 52),(R Z2616 u52 52)⟩,⟨Z3303,(R Z7495 u85 85),Z3303,Z3303⟩⟩,⟨⟨(R u91 Z967 91),Z5235,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1879 37),Z6250,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2831,(R Z6969 u85 85),Z2831,Z2831⟩,⟨Z3577,Z7680,Z3577,Z3577⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3593,Z7697,(R u1 Z10 1)⟩,⟨(R u91 Z980 91),Z5244,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1885 37),Z6264,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2839,Z6976,Z2839,Z2839⟩⟩,⟨⟨(R u71 Z334 71),Z3868,(R u71 Z334 71),(R u71 Z334 71)⟩,⟨Z1231,Z5415,Z1231,Z1231⟩,⟨Z2276,Z6516,Z2276,Z2276⟩,⟨(R u57 Z2950 57),Z7236,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z576,(R Z4792 u8 8),Z576,Z576⟩,⟨(R u91 Z1422 91),Z5601,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u44 Z2442 44),Z6759,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3206,Z7371,Z3206,Z3206⟩⟩,⟨⟨(R u71 Z765 71),(R Z4955 u22 22),(R u71 Z765 71),(R u71 Z765 71)⟩,⟨(R u91 Z1591 91),Z5972,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u116 Z2626 116),Z6854,(R u116 Z2626 116),(R u116 Z2626 116)⟩,⟨Z3308,Z7514,Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3670,Z7725,(R u1 Z40 1)⟩,⟨(R u116 Z1031 116),Z5308,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R (R (R Z2058 u100 100) u102 102) u103 103),Z6319,(R (R (R Z2058 u100 100) u102 102) u103 103),(R (R (R Z2058 u100 100) u102 102) u103 103)⟩,⟨Z2869,Z7007,Z2869,Z2869⟩⟩,⟨⟨(R u71 Z389 71),(R Z4047 u8 8),(R u71 Z389 71),(R u71 Z389 71)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5455 u22 22),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2332,Z6598,Z2332,Z2332⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7267,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R Z616 u108 108),(R Z4825 u8 8),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1476,Z5692,Z1476,Z1476⟩,⟨Z2465,Z6779,Z2465,Z2465⟩,⟨Z3247,Z7409,Z3247,Z3247⟩⟩,⟨⟨Z812,Z4986,Z812,Z812⟩,⟨Z1634,Z6026,Z1634,Z1634⟩,⟨(R u116 Z2695 116),Z6883,(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3353,Z7558,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3774,Z7790,(R u65 Z116 65)⟩,⟨Z1139,Z5341,Z1139,Z1139⟩,⟨Z2162,Z6394,Z2162,Z2162⟩,⟨(R u116 Z2896 116),Z7036,(R u116 Z2896 116),(R u116 Z2896 116)⟩⟩,⟨⟨(R u65 Z443 65),(R Z4353 u22 22),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1350,(R Z5484 u22 22),Z1350,Z1350⟩,⟨(R (R Z2381 u78 78) u102 102),Z6670,(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,⟨(R u121 Z3136 121),Z7299,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u14 Z676 14),(R Z4886 u8 8),(R u14 Z676 14),(R u14 Z676 14)⟩,⟨(R u14 Z1516 14),Z5793,(R u14 Z1516 14),(R u14 Z1516 14)⟩,⟨(R u121 Z2516 121),Z6800,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3271,Z7436,Z3271,Z3271⟩⟩,⟨⟨(R u65 Z866 65),Z5025,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1654,Z6072,Z1654,Z1654⟩,⟨Z2753,Z6924,Z2753,Z2753⟩,⟨Z3489,(R Z7610 u85 85),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3823,Z7836,(R Z189 u100 100)⟩,⟨Z1183,Z5371,Z1183,Z1183⟩,⟨(R u44 (R u36 Z2228 36) 44),Z6472,(R u44 (R u36 Z2228 36) 44),(R u44 (R u36 Z2228 36) 44)⟩,⟨(R u121 Z2932 121),Z7200,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z509,(R Z4739 u8 8),Z509,Z509⟩,⟨(R u91 Z1385 91),Z5525,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2420,Z6722,Z2420,Z2420⟩,⟨Z3181,Z7338,Z3181,Z3181⟩⟩,⟨⟨(R u14 Z694 14),Z4931,(R u14 Z694 14),(R u14 Z694 14)⟩,⟨(R Z1551 u78 78),Z5851,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u98 Z2577 98),Z6823,(R u98 Z2577 98),(R u98 Z2577 98)⟩,⟨Z3292,Z7467,Z3292,Z3292⟩⟩,⟨⟨Z929,Z5048,Z929,Z929⟩,⟨Z1811,Z6210,Z1811,Z1811⟩,⟨(R Z2802 u102 102),Z6951,(R Z2802 u102 102),(R Z2802 u102 102)⟩,⟨Z3547,Z7659,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3613,Z7703,(R u1 Z18 1)⟩,⟨Z1003,Z5255,Z1003,Z1003⟩,⟨(R u37 Z1959 37),Z6284,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2847,Z6981,Z2847,Z2847⟩⟩,⟨⟨(R (R u71 (R Z349 u69 69) 71) u103 103),Z3876,(R (R u71 (R Z349 u69 69) 71) u103 103),(R (R u71 (R Z349 u69 69) 71) u103 103)⟩,⟨Z1237,(R Z5424 u22 22),Z1237,Z1237⟩,⟨(R u37 Z2291 37),Z6530,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z2955 57),Z7242,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u44 Z585 44),(R (R Z4800 u8 8) u22 22),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u91 Z1426 91),Z5635,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u44 Z2446 44),Z6764,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3210,Z7376,Z3210,Z3210⟩⟩,⟨⟨Z777,(R Z4960 u22 22),Z777,Z777⟩,⟨(R u91 Z1598 91),Z5984,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2646,Z6860,Z2646,Z2646⟩,⟨Z3312,Z7531,Z3312,Z3312⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3696,Z7732,(R u65 Z63 65)⟩,⟨(R u116 Z1035 116),(R Z5316 u22 22),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R (R Z2063 u100 100) u102 102),Z6338,(R (R Z2063 u100 100) u102 102),(R (R Z2063 u100 100) u102 102)⟩,⟨Z2879,Z7013,Z2879,Z2879⟩⟩,⟨⟨Z393,Z4261,Z393,Z393⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5460 u22 22),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u14 Z2342 14),Z6610,(R u14 Z2342 14),(R u14 Z2342 14)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7280,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u14 Z628 14),(R Z4851 u8 8),(R u14 Z628 14),(R u14 Z628 14)⟩,⟨(R Z1495 u85 85),Z5729,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2475,Z6784,Z2475,Z2475⟩,⟨Z3258,(R Z7418 u85 85),Z3258,Z3258⟩⟩,⟨⟨Z823,Z4996,Z823,Z823⟩,⟨Z1641,Z6042,Z1641,Z1641⟩,⟨(R u116 (R Z2699 u100 100) 116),Z6906,(R u116 (R Z2699 u100 100) 116),(R u116 (R Z2699 u100 100) 116)⟩,⟨Z3375,(R Z7579 u85 85),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3787,Z7803,(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1143 u85 85),Z5350,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u44 Z2175 44),(R Z6414 u85 85),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨Z2900,Z7179,Z2900,Z2900⟩⟩,⟨⟨(R u14 Z465 14),Z4657,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1357,(R Z5489 u22 22),Z1357,Z1357⟩,⟨Z2391,Z6686,Z2391,Z2391⟩,⟨(R u121 Z3143 121),Z7305,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u14 Z680 14),(R Z4898 u8 8),(R u14 Z680 14),(R u14 Z680 14)⟩,⟨Z1530,Z5819,Z1530,Z1530⟩,⟨(R u121 Z2529 121),Z6805,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3275,Z7442,Z3275,Z3275⟩⟩,⟨⟨Z898,Z5033,Z898,Z898⟩,⟨Z1658,Z6094,Z1658,Z1658⟩,⟨(R (R Z2777 u22 22) u38 38),Z6932,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3508,(R Z7621 u85 85),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R Z193 u100 100),Z3828,(R Z193 u100 100),(R Z193 u100 100)⟩,⟨(R Z1196 u85 85),Z5387,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u44 (R u36 Z2232 36) 44),Z6486,(R u44 (R u36 Z2232 36) 44),(R u44 (R u36 Z2232 36) 44)⟩,⟨(R u121 Z2936 121),Z7207,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u27 Z531 27),(R Z4744 u8 8),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1390 91),Z5567,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2429 u103 103),Z6728,(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3188,Z7345,Z3188,Z3188⟩⟩,⟨⟨(R Z745 u7 7),Z4935,(R Z745 u7 7),(R Z745 u7 7)⟩,⟨(R u27 Z1559 27),Z5869,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u116 (R u98 Z2581 98) 116),Z6828,(R u116 (R u98 Z2581 98) 116),(R u116 (R u98 Z2581 98) 116)⟩,⟨Z3296,Z7478,Z3296,Z3296⟩⟩,⟨⟨Z933,Z5053,Z933,Z933⟩,⟨(R (R Z1815 u97 97) u100 100),Z6226,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨Z2806,Z6957,Z2806,Z2806⟩,⟨Z3563,Z7665,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3619,Z7709,(R u65 Z25 65)⟩,⟨(R u116 Z1019 116),Z5293,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u37 Z1970 37),Z6301,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R Z2857 u103 103),Z6987,(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R u71 Z381 71),Z3882,(R u71 Z381 71),(R u71 Z381 71)⟩,⟨Z1247,(R Z5435 u22 22),Z1247,Z1247⟩,⟨(R u101 Z2311 101),Z6578,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2976 121),Z7247,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z602,(R (R Z4806 u8 8) u22 22),Z602,Z602⟩,⟨(R u91 Z1430 91),Z5647,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2450,Z6768,Z2450,Z2450⟩,⟨Z3233,Z7389,Z3233,Z3233⟩⟩,⟨⟨Z783,Z4967,Z783,Z783⟩,⟨Z1621,Z5998,Z1621,Z1621⟩,⟨(R u116 Z2678 116),Z6871,(R u116 Z2678 116),(R u116 Z2678 116)⟩,⟨Z3316,Z7537,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3747,Z7774,(R u65 Z67 65)⟩,⟨(R Z1067 u22 22),(R Z5326 u22 22),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨(R u121 Z2106 121),Z6354,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2888,Z7024,Z2888,Z2888⟩⟩,⟨⟨Z397,Z4301,Z397,Z397⟩,⟨Z1329,(R Z5473 u22 22),Z1329,Z1329⟩,⟨Z2356,Z6622,Z2356,Z2356⟩,⟨(R u116 Z3089 116),Z7286,(R u116 Z3089 116),(R u116 Z3089 116)⟩⟩,⟨⟨(R (R Z666 u69 69) u78 78),(R Z4857 u8 8),(R (R Z666 u69 69) u78 78),(R (R Z666 u69 69) u78 78)⟩,⟨Z1501,Z5737,Z1501,Z1501⟩,⟨(R Z2482 u108 108),Z6790,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3263,Z7425,Z3263,Z3263⟩⟩,⟨⟨(R Z827 u78 78),Z5003,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1646,Z6054,Z1646,Z1646⟩,⟨(R u37 Z2710 37),Z6912,(R u37 Z2710 37),(R u37 Z2710 37)⟩,⟨Z3413,(R Z7587 u85 85),Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z141,Z3811,Z7809,Z141⟩,⟨Z1147,Z5355,Z1147,Z1147⟩,⟨(R Z2219 u108 108),(R Z6430 u85 85),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u116 Z2904 116),(R Z7189 u85 85),(R u116 Z2904 116),(R u116 Z2904 116)⟩⟩,⟨⟨Z483,Z4711,Z483,Z483⟩,⟨(R u27 Z1377 27),(R Z5493 u22 22),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2404,Z6710,Z2404,Z2404⟩,⟨Z3158,Z7317,Z3158,Z3158⟩⟩,⟨⟨(R u14 Z684 14),(R Z4902 u8 8),(R u14 Z684 14),(R u14 Z684 14)⟩,⟨Z1537,Z5834,Z1537,Z1537⟩,⟨Z2548,(R Z6810 u85 85),Z2548,Z2548⟩,⟨Z3279,Z7456,Z3279,Z3279⟩⟩,⟨⟨(R Z908 u22 22),Z5037,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u98 Z1758 98),Z6178,(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨Z2783,Z6937,Z2783,Z2783⟩,⟨Z3521,Z7638,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z247,Z3841,Z247,Z247⟩,⟨Z1210,Z5399,Z1210,Z1210⟩,⟨(R u44 Z2236 44),Z6498,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z2941 121),(R Z7219 u85 85),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u91 Z548 91),(R Z4749 u8 8),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1394,Z5571,Z1394,Z1394⟩,⟨(R Z2434 u103 103),Z6749,(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3198,Z7351,Z3198,Z3198⟩⟩,⟨⟨(R u71 Z752 71),Z4943,(R u71 Z752 71),(R u71 Z752 71)⟩,⟨(R u27 Z1566 27),Z5919,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u98 Z2586 98),Z6834,(R u98 Z2586 98),(R u98 Z2586 98)⟩,⟨Z3300,Z7486,Z3300,Z3300⟩⟩,⟨⟨(R u27 Z941 27),Z5201,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u44 (R u36 Z1827 36) 44),Z6238,(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨Z2828,(R Z6965 u85 85),Z2828,Z2828⟩,⟨Z3570,Z7676,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3661,Z7720,Z35⟩,⟨Z1026,Z5300,Z1026,Z1026⟩,⟨Z2019,Z6314,Z2019,Z2019⟩,⟨Z2862,Z7001,Z2862,Z2862⟩⟩,⟨⟨(R u71 Z385 71),(R Z3999 u8 8),(R u71 Z385 71),(R u71 Z385 71)⟩,⟨Z1251,(R Z5441 u22 22),Z1251,Z1251⟩,⟨(R u101 Z2320 101),Z6590,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2980 121),Z7262,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z612,(R (R Z4812 u8 8) u22 22),Z612,Z612⟩,⟨Z1467,Z5688,Z1467,Z1467⟩,⟨(R u44 Z2454 44),Z6774,(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3239,Z7399,Z3239,Z3239⟩⟩,⟨⟨(R Z802 u8 8),Z4980,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1626,Z6018,Z1626,Z1626⟩,⟨(R u116 Z2686 116),Z6876,(R u116 Z2686 116),(R u116 Z2686 116)⟩,⟨Z3327,Z7544,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3754,Z7785,(R u98 (R u65 Z71 65) 98)⟩,⟨Z1135,Z5337,Z1135,Z1135⟩,⟨Z2150,Z6372,Z2150,Z2150⟩,⟨(R u116 Z2892 116),Z7029,(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4315 u22 22),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1345,(R Z5479 u22 22),Z1345,Z1345⟩,⟨(R Z2376 u102 102),Z6654,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨(R u57 Z3106 57),(R Z7294 u85 85),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u14 Z672 14),(R Z4875 u8 8),(R u14 Z672 14),(R u14 Z672 14)⟩,⟨Z1507,Z5750,Z1507,Z1507⟩,⟨(R Z2486 u108 108),Z6794,(R Z2486 u108 108),(R Z2486 u108 108)⟩,⟨Z3267,Z7431,Z3267,Z3267⟩⟩,⟨⟨(R u1 Z836 1),Z5010,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨Z1650,Z6066,Z1650,Z1650⟩,⟨(R u101 Z2734 101),(R Z6919 u85 85),(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3463,(R Z7602 u85 85),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z175,Z3817,Z7816,Z175⟩,⟨Z1152,Z5362,Z1152,Z1152⟩,⟨(R u44 Z2224 44),Z6460,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u57 Z2916 57),Z7194,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z501,(R Z4735 u8 8),Z501,Z501⟩,⟨(R u91 Z1381 91),(R Z5506 u22 22),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2411,Z6717,Z2411,Z2411⟩,⟨Z3173,Z7332,Z3173,Z3173⟩⟩,⟨⟨(R u14 Z688 14),Z4925,(R u14 Z688 14),(R u14 Z688 14)⟩,⟨(R Z1547 u78 78),Z5847,(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨(R (R Z2567 u34 34) u52 52),(R Z6816 u85 85),(R (R Z2567 u34 34) u52 52),(R (R Z2567 u34 34) u52 52)⟩,⟨Z3283,Z7462,Z3283,Z3283⟩⟩,⟨⟨Z921,Z5041,Z921,Z921⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u100 100),Z6198,(R (R u98 (R Z1762 u97 97) 98) u100 100),(R (R u98 (R Z1762 u97 97) 98) u100 100)⟩,⟨Z2792,Z6943,Z2792,Z2792⟩,⟨Z3539,Z7654,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u78 78) u102 102),Z3860,(R (R (R Z297 u69 69) u78 78) u102 102),(R (R (R Z297 u69 69) u78 78) u102 102)⟩,⟨(R (R Z1225 u8 8) u22 22),Z5406,(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,⟨(R u44 (R u36 Z2240 36) 44),Z6504,(R u44 (R u36 Z2240 36) 44),(R u44 (R u36 Z2240 36) 44)⟩,⟨(R u121 Z2945 121),Z7230,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u91 Z558 91),(R Z4785 u8 8),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1401 27),Z5587,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2438,Z6753,Z2438,Z2438⟩,⟨Z3202,Z7365,Z3202,Z3202⟩⟩,⟨⟨(R u71 Z758 71),Z4948,(R u71 Z758 71),(R u71 Z758 71)⟩,⟨(R u91 Z1584 91),Z5964,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2618 u52 52),Z6848,(R Z2618 u52 52),(R Z2618 u52 52)⟩,⟨Z3304,Z7503,Z3304,Z3304⟩⟩,⟨⟨(R u91 Z971 91),Z5236,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1880 37),Z6251,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2833,(R Z6970 u85 85),Z2833,Z2833⟩,⟨Z3578,Z7681,Z3578,Z3578⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33398 ok33398)
