import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s24734 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3195211) (lf 155655) (lf 155655)) (node (lf 123708011454617) (lf 92369580261406) (lf 123708011454617) (lf 123708011454617)) (node (lf 860241) (lf 78074720927756) (lf 860241) (lf 860241)) (node (lf 1974385) (lf 127558247841886) (lf 1974385) (lf 1974385))) (node (node (lf 1216014783430647814) (lf 10604339230) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 4228243471) (lf 138551351017536) (lf 4228243471) (lf 4228243471)) (node (lf 1540282755446259734) (lf 96766553096206) (lf 1540282755446259734) (lf 1540282755446259734)) (lf 136905641238713)) (node (node (lf 88520954912905) (lf 1008913529518686238) (lf 88520954912905) (lf 88520954912905)) (node (lf 12416622745) (lf 9372080982320913285148) (lf 12416622745) (lf 12416622745)) (node (lf 1144036915530088606) (lf 129752305074196) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 140754602934462)) (node (node (lf 121506840682637) (lf 1144021520621748288) (lf 121506840682637) (lf 121506840682637)) (node (lf 12953575611) (lf 9372026958916594040896) (lf 12953575611) (lf 12953575611)) (node (lf 62129454243941) (lf 114361021104176) (lf 62129454243941) (lf 62129454243941)) (lf 3260687))) (node (node (node (lf 7158066364012550996100) (lf 3195229) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6912548903) (lf 105564391079976) (lf 6912548903) (lf 6912548903)) (node (lf 1794187) (lf 6936696424625011425292) (lf 1794187) (lf 1794187)) (node (lf 132507057856689) (lf 127558247841886) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1220629) (lf 14362435670) (lf 1220629) (lf 1220629)) (node (lf 1369155863667154990) (lf 138554572243056) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 14832853147) (lf 9445723835731228196878) (lf 14832853147) (lf 14832853147)) (lf 17114816747)) (node (node (lf 10404369013426501156891) (lf 1144021519011135528) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1126004373065261210) (lf 9150611973642008690728) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 141302345490653) (lf 108861986488346) (lf 141302345490653) (lf 141302345490653)) (lf 70926889525345)) (node (node (lf 52229017165839) (lf 1144031966183538774) (lf 52229017165839) (lf 52229017165839)) (node (lf 70922862469153) (lf 9372081028500401651824) (lf 70922862469153) (lf 70922862469153)) (node (lf 8121098345) (lf 120958896275516) (lf 8121098345) (lf 8121098345)) (lf 3211553))) (node (node (node (lf 11208351879) (lf 3309933) (lf 11208351879) (lf 11208351879)) (node (lf 57727649128457) (lf 16107536496) (lf 57727649128457) (lf 57727649128457)) (node (lf 1712209) (lf 8117459182130410602508) (lf 1712209) (lf 1712209)) (lf 2007251)) (node (node (lf 99516339626117) (lf 878297595049787416) (lf 99516339626117) (lf 99516339626117)) (node (lf 1482805) (lf 783720903631814684) (lf 1482805) (lf 1482805)) (node (lf 12839492372788973043740) (lf 9445453623052120358932) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 141304224768237)) (node (node (lf 51129505521691) (lf 878307492130979886) (lf 51129505521691) (lf 51129505521691)) (node (lf 106115557187757) (lf 1026937274816561236) (lf 106115557187757) (lf 106115557187757)) (node (lf 15504023779) (lf 96767761055776) (lf 15504023779) (lf 15504023779)) (lf 141304358772929)) (node (node (lf 122606218043535) (lf 1117024662070427760) (lf 122606218043535) (lf 122606218043535)) (node (lf 106115557105825) (lf 87970057289736) (lf 106115557105825) (lf 106115557105825)) (node (lf 1117024664621449384) (lf 120959567364166) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3326251))) (node (node (node (lf 1269899) (lf 3539321) (lf 1269899) (lf 1269899)) (node (lf 163834346553390) (lf 125356405981236) (lf 163834346553390) (lf 163834346553390)) (node (lf 8043744303020015894674) (lf 8560280119092047478796) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16712114405)) (node (node (lf 10671546515) (lf 864776899690758172) (lf 10671546515) (lf 10671546515)) (node (lf 1515671) (lf 9150539909450900865052) (lf 1515671) (lf 1515671)) (node (lf 69825498701855) (lf 8191291198819703324692) (lf 69825498701855) (lf 69825498701855)) (lf 9445872513900345131228)) (node (node (lf 51131384569869) (lf 954865384912748602) (lf 51131384569869) (lf 51131384569869)) (node (lf 139100905906333) (lf 1144046258291196016) (lf 139100905906333) (lf 139100905906333)) (node (lf 1099008067021611234) (lf 122056528871456) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 9482761497348356702400)) (node (node (lf 53330676293661) (lf 136349643374616) (lf 53330676293661) (lf 53330676293661)) (node (lf 827477) (lf 8560226073697495678984) (lf 827477) (lf 827477)) (node (lf 132507057873125) (lf 122059750096976) (lf 132507057873125) (lf 132507057873125)) (lf 3309885)))) (node (node (node (node (lf 1204357) (lf 3342667) (lf 1204357) (lf 1204357)) (node (lf 1008911880453079196) (lf 105563719991326) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1477237857751449608) (lf 7305577262904345001996) (lf 1477237857751449608) (lf 1477237857751449608)) (node (lf 70926084186193) (lf 129757942218856) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 95667109314694) (lf 1409163) (lf 95667109314694) (lf 95667109314694)) (node (lf 104465417232550) (lf 131955623329876) (lf 104465417232550) (lf 104465417232550)) (node (lf 122060220809366) (lf 108861181181966) (lf 122060220809366) (lf 122060220809366)) (lf 140754200461496)) (node (node (lf 6789122479188201341064) (lf 1116999920575774750) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 16711688377) (lf 1008900885134966814) (lf 16711688377) (lf 16711688377)) (node (lf 53332690051105) (lf 87971265249306) (lf 53332690051105) (lf 53332690051105)) (lf 70927023841393)) (node (node (lf 121508719730837) (lf 1035944475614822484) (lf 121508719730837) (lf 121508719730837)) (node (lf 12819325103) (lf 9372026969911710318676) (lf 12819325103) (lf 12819325103)) (node (lf 66528037642343) (lf 129754184122416) (lf 66528037642343) (lf 66528037642343)) (lf 3277077))) (node (node (node (lf 81373256810629) (lf 3162463) (lf 81373256810629) (lf 81373256810629)) (node (lf 11342766215) (lf 126455112319016) (lf 11342766215) (lf 11342766215)) (node (lf 15906513101) (lf 8560009903114404757516) (lf 15906513101) (lf 15906513101)) (lf 141303419314385)) (node (node (lf 46732801187861) (lf 15301959780) (lf 46732801187861) (lf 46732801187861)) (node (lf 106114751783081) (lf 139654889193596) (lf 106114751783081) (lf 106114751783081)) (node (lf 14698569883) (lf 6936669407425293664276) (lf 14698569883) (lf 14698569883)) (lf 16846119099)) (node (node (lf 120407194837147) (lf 105564660129856) (lf 120407194837147) (lf 120407194837147)) (node (lf 35738222026805) (lf 837768498280611892) (lf 35738222026805) (lf 35738222026805)) (node (lf 141302345490593) (lf 120956614574106) (lf 141302345490593) (lf 141302345490593)) (lf 70926621089857)) (node (node (lf 88521357615255) (lf 1117015865977405536) (lf 88521357615255) (lf 88521357615255)) (node (lf 96718788228421268288176160) (lf 78074452492296) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 132506789404901) (lf 1540156) (lf 132506789404901) (lf 132506789404901)) (lf 3227941))) (node (node (node (lf 2751668233) (lf 3441009) (lf 2751668233) (lf 2751668233)) (node (lf 128104447402121) (lf 98967723868206) (lf 128104447402121) (lf 128104447402121)) (node (lf 131956429430988) (lf 8117504218126684389388) (lf 131956429430988) (lf 131956429430988)) (lf 137455329886418)) (node (node (lf 7822230220957885309074) (lf 1008913529116033048) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 134702859493557) (lf 1080958479038808092) (lf 134702859493557) (lf 134702859493557)) (node (lf 139103322218653) (lf 103364025614356) (lf 139103322218653) (lf 139103322218653)) (lf 139105067180221)) (node (node (lf 33537051025421) (lf 1116999921649516590) (lf 33537051025421) (lf 33537051025421)) (node (lf 139100906021045) (lf 1144030865128407124) (lf 139100906021045) (lf 139100906021045)) (node (lf 15504007331) (lf 8117414157129253093408) (lf 15504007331) (lf 15504007331)) (lf 141304224686305)) (node (node (lf 8191210140627843104918) (lf 1144046259834699888) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 141300197695665) (lf 96766150443016) (lf 141300197695665) (lf 141300197695665)) (node (lf 893035) (lf 1622086) (lf 893035) (lf 893035)) (lf 3375413))) (node (node (node (lf 17985404941) (lf 3391869) (lf 17985404941) (lf 17985404941)) (node (lf 130304007577741) (lf 123157785346106) (lf 130304007577741) (lf 130304007577741)) (node (lf 7852433429) (lf 81373390077966) (lf 7852433429) (lf 7852433429)) (lf 16980549845)) (node (node (lf 14429642887) (lf 1008892087766876188) (lf 14429642887) (lf 14429642887)) (node (lf 104465954029718) (lf 9298167905236374257692) (lf 104465954029718) (lf 104465954029718)) (node (lf 105785658228184424664121374) (lf 120956211920916) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 9335178535360133824700)) (node (node (lf 103914654638235) (lf 1135014320964337722) (lf 103914654638235) (lf 103914654638235)) (node (lf 9298023808194401632412) (lf 8412670162993851039802) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 134156258181349) (lf 140748226822176) (lf 134156258181349) (lf 134156258181349)) (lf 3547567)) (node (node (lf 10625756967207516225564) (lf 11544002588) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 6912794631) (lf 120955406614536) (lf 6912794631) (lf 6912794631)) (node (lf 139104127639725) (lf 140751448047696) (lf 139104127639725) (lf 139104127639725)) (lf 3408193)))) (node (node (node (node (lf 1335431) (lf 3293521) (lf 1335431) (lf 1335431)) (node (lf 15167963299) (lf 125354929586206) (lf 15167963299) (lf 15167963299)) (node (lf 181426532859982) (lf 5903651734897633214476) (lf 181426532859982) (lf 181426532859982)) (node (lf 70926084153393) (lf 140753327095916) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 1812111379) (lf 12080734260) (lf 1812111379) (lf 1812111379)) (node (lf 104465350049934) (lf 139652339056726) (lf 104465350049934) (lf 104465350049934)) (node (lf 6376104027) (lf 9445669792535699652622) (lf 6376104027) (lf 6376104027)) (lf 8523849851)) (node (node (lf 828750302635278472) (lf 94569275416616) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 9150449853405299277976) (lf 1008900885806055464) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 70925010313297) (lf 96767358402586) (lf 70925010313297) (lf 70925010313297)) (lf 70927023808609)) (node (node (lf 8117414157133615939732) (lf 1135023663659057236) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 17114325167) (lf 9372026976508780085344) (lf 17114325167) (lf 17114325167)) (node (lf 66527500754985) (lf 120958090969136) (lf 66527500754985) (lf 66527500754985)) (lf 3195163))) (node (node (node (lf 1543626759) (lf 3490145) (lf 1543626759) (lf 1543626759)) (node (lf 11745419399) (lf 139649252048936) (lf 11745419399) (lf 11745419399)) (node (lf 15906480269) (lf 96766418878476) (lf 15906480269) (lf 15906480269)) (lf 1153054011597586608)) (node (node (lf 10182981059645553180693) (lf 16107724912) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 132503030833321) (lf 7822284261949826400280) (lf 132503030833321) (lf 132503030833321)) (node (lf 68725718605909) (lf 8117261028144852451348) (lf 68725718605909) (lf 68725718605909)) (lf 70926889492573)) (node (node (lf 8043492070650799079562) (lf 125357413204068) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 68723570860061) (lf 954865387127341114) (lf 68723570860061) (lf 68723570860061)) (node (lf 141302345375905) (lf 1261594) (lf 141302345375905) (lf 141302345375905)) (lf 141304359002353)) (node (node (lf 88521357582479) (lf 1080989267981631588) (lf 88521357582479) (lf 88521357582479)) (node (lf 106115691421857) (lf 8117233999950018412552) (lf 106115691421857) (lf 106115691421857)) (node (lf 132506789404841) (lf 120958896275516) (lf 132506789404841) (lf 132506789404841)) (lf 3424553))) (node (node (node (lf 756688309476966532) (lf 3424627) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 128105521160329) (lf 123156980039726) (lf 128105521160329) (lf 128105521160329)) (node (lf 16107962577) (lf 9445669791436188024844) (lf 16107962577) (lf 16107962577)) (lf 8121131093)) (node (node (lf 1237015) (lf 1144021517937393688) (lf 1237015) (lf 1237015)) (node (lf 1098981675520925844) (lf 7822230220953321111580) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 8265136760400524181660) (lf 108861583835156) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 141304224719037)) (node (node (lf 33537319477269) (lf 954870335466537012) (lf 33537319477269) (lf 33537319477269)) (node (lf 106115557138605) (lf 1135030262943416416) (lf 106115557138605) (lf 106115557138605)) (node (lf 7315726437) (lf 108862389141536) (lf 7315726437) (lf 7315726437)) (lf 141303956250817)) (node (node (lf 1318945) (lf 1144050657881211000) (lf 1318945) (lf 1318945)) (node (lf 9445602264933595545776) (lf 103363220307976) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1941613) (lf 9445723866517553774662) (lf 1941613) (lf 1941613)) (lf 3424567))) (node (node (node (lf 918828891447050372) (lf 3359103) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 129754184654988) (lf 136351925076026) (lf 129754184654988) (lf 129754184654988)) (node (lf 134155184283858) (lf 84671925010446) (lf 134155184283858) (lf 134155184283858)) (lf 16443416757)) (node (node (lf 18143619751945) (lf 1116978478823964700) (lf 18143619751945) (lf 18143619751945)) (node (lf 8120639541) (lf 9298185919634883772444) (lf 8120639541) (lf 8120639541)) (node (lf 123710025162911) (lf 140747421515796) (lf 123710025162911) (lf 123710025162911)) (lf 14093889002893577273406)) (node (node (lf 121506572230805) (lf 1026927930309902400) (lf 121506572230805) (lf 121506572230805)) (node (lf 4362592315) (lf 9298113881832055013440) (lf 4362592315) (lf 4362592315)) (node (lf 128108608643271) (lf 120957017227296) (lf 128108608643271) (lf 128108608643271)) (lf 3195149)) (node (node (lf 106113677910173) (lf 105563585773596) (lf 106113677910173) (lf 106113677910173)) (node (lf 126457193447558) (lf 1114120) (lf 126457193447558) (lf 126457193447558)) (node (lf 139104396091565) (lf 127557308317776) (lf 139104396091565) (lf 139104396091565)) (lf 3178821)))) (node (node (node (node (lf 1597579) (lf 3408215) (lf 1597579) (lf 1597579)) (node (lf 19596607540) (lf 139648580960286) (lf 19596607540) (lf 19596607540)) (node (lf 1679499) (lf 8117261023746805940236) (lf 1679499) (lf 1679499)) (node (lf 13577380161132188991536) (lf 9445777921807710224476) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 10403094675) (lf 12886040640) (lf 10403094675) (lf 10403094675)) (node (lf 62126769446959) (lf 138553498501216) (lf 62126769446959) (lf 62126769446959)) (node (lf 6376087579) (lf 1163278) (lf 6376087579) (lf 6376087579)) (lf 17114833147)) (node (node (lf 32437539397651) (lf 1026927928699289640) (lf 32437539397651) (lf 32437539397651)) (node (lf 105016045559963) (lf 8265006128515753967656) (lf 105016045559963) (lf 105016045559963)) (node (lf 12987084341976450695248) (lf 8560136011600552755226) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 70927023611969)) (node (node (lf 1302559) (lf 1026938375871692886) (lf 1302559) (lf 1302559)) (node (lf 35738222010401) (lf 9150666049822886068324) (lf 35738222010401) (lf 35738222010401)) (node (lf 62129454227497) (lf 108864268189756) (lf 62129454227497) (lf 62129454227497)) (lf 3490077))) (node (node (node (lf 10134560903) (lf 3539303) (lf 10134560903) (lf 10134560903)) (node (lf 1384489) (lf 12886310976) (lf 1384489) (lf 1384489)) (node (lf 5436465167) (lf 8560136003903971360780) (lf 5436465167) (lf 5436465167)) (lf 1007715)) (node (node (lf 99516339658901) (lf 16913031292) (lf 99516339658901) (lf 99516339658901)) (node (lf 8855301943827497320616) (lf 774711505353768988) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 68725718556701) (lf 87970862596116) (lf 68725718556701) (lf 68725718556701)) (lf 114852675792889672658419804)) (node (node (lf 1286173) (lf 138551552737404) (lf 1286173) (lf 1286173)) (node (lf 68723570810909) (lf 1116998272247857216) (lf 68723570810909) (lf 68723570810909)) (node (lf 9445746397716005126304) (lf 8707854079378573721626) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 141304358969569)) (node (node (lf 122608365609119) (lf 1080990367493259366) (lf 122608365609119) (lf 122608365609119)) (node (lf 141300197744801) (lf 84671522357256) (lf 141300197744801) (lf 141300197744801)) (node (lf 136904835899561) (lf 8560226107782356140102) (lf 136904835899561) (lf 136904835899561)) (lf 3195179))) (node (node (node (lf 92369178402950) (lf 3424633) (lf 92369178402950) (lf 92369178402950)) (node (lf 1044936279962468488) (lf 102266661453876) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 14295916691) (lf 129751768203276) (lf 14295916691) (lf 14295916691)) (lf 8389566517)) (node (node (lf 10268893331) (lf 107213927710748) (lf 10268893331) (lf 10268893331)) (node (lf 466967) (lf 9297996768450533867548) (lf 466967) (lf 466967)) (node (lf 9298167940976408625308) (lf 108861583835156) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 139104664527069)) (node (node (lf 51131384602653) (lf 1035935128759353396) (lf 51131384602653) (lf 51131384602653)) (node (lf 139101174472877) (lf 1117018063457157220) (lf 139101174472877) (lf 139101174472877)) (node (lf 893029) (lf 8707800039481580060704) (lf 893029) (lf 893029)) (lf 9482770506747171700928)) (node (node (lf 53328528793625) (lf 11543969816) (lf 53328528793625) (lf 53328528793625)) (node (lf 9445602263833815416992) (lf 108860778528776) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1639371844329750628) (lf 9445777909713082318918) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3440955))) (node (node (node (lf 25840603750407) (lf 10201686040) (lf 25840603750407) (lf 25840603750407)) (node (lf 1433647) (lf 117660629778496) (lf 1433647) (lf 1433647)) (node (lf 134155184283796) (lf 7674566188674247294990) (lf 134155184283796) (lf 134155184283796)) (lf 13872528070710125199416)) (node (node (lf 10330428900450345582600) (lf 94568604327966) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 8120639529) (lf 9150666010240467468316) (lf 8120639529) (lf 8120639529)) (node (lf 1144037465621479638) (lf 9445723839029763080212) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 141304358756543)) (node (node (lf 88521223348365) (lf 1116998270033264704) (lf 88521223348365) (lf 88521223348365)) (node (lf 4228341791) (lf 9298167925027583557696) (lf 4228341791) (lf 4228341791)) (node (lf 1044962122311188646) (lf 103365904662576) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3326221)) (node (node (lf 123708011454623) (lf 131951865233436) (lf 123708011454623) (lf 123708011454623)) (node (lf 581641) (lf 8707908112678497615880) (lf 581641) (lf 581641)) (node (lf 8855504637150434525356) (lf 127558113624156) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3293509))))) (node (node (node (node (node (lf 17314234374) (lf 3244363) (lf 17314234374) (lf 17314234374)) (node (lf 864779649745649816) (lf 11544018974) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 663561) (lf 5682263784414951669772) (lf 663561) (lf 663561)) (node (lf 70926084186217) (lf 129757271130206) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1216014783430770703) (lf 13087522846) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 97318524477583) (lf 139650862661696) (lf 97318524477583) (lf 97318524477583)) (node (lf 122609976631495) (lf 103363622961166) (lf 122609976631495) (lf 122609976631495)) (lf 141303956185273)) (node (node (lf 101715631349909) (lf 1026927928028200990) (lf 101715631349909) (lf 101715631349909)) (node (lf 16711622837) (lf 7822176178857304195102) (lf 16711622837) (lf 16711622837)) (node (lf 1843297) (lf 140747421515796) (lf 1843297) (lf 1843297)) (lf 140204511576254)) (node (node (lf 121508719763613) (lf 963886881576763476) (lf 121508719763613) (lf 121508719763613)) (node (lf 12953575599) (lf 9298276011418640646208) (lf 12953575599) (lf 12953575599)) (node (lf 66527500755045) (lf 120958090969136) (lf 66527500755045) (lf 66527500755045)) (lf 3293455))) (node (node (node (lf 9463472261) (lf 3244381) (lf 9463472261) (lf 9463472261)) (node (lf 6912598055) (lf 116559507521576) (lf 6912598055) (lf 6912598055)) (node (lf 1925259) (lf 7674566187574735667212) (lf 1925259) (lf 1925259)) (node (lf 141303419347153) (lf 9445795942803289505896) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 29139004497941) (lf 14362894422) (lf 29139004497941) (lf 29139004497941)) (node (lf 1369155863667154984) (lf 139654083887216) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 14967070931) (lf 8560289127390813863950) (lf 14967070931) (lf 14967070931)) (lf 17114816731)) (node (node (lf 10404369013426366930962) (lf 95669055479854) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 137451571470490) (lf 8855473075661373751336) (lf 137451571470490) (lf 137451571470490)) (node (lf 123710025212065) (lf 114359544709146) (lf 123710025212065) (lf 123710025212065)) (lf 70926889525313)) (node (node (lf 52228882915343) (lf 1026943873429831776) (lf 52228882915343) (lf 52228882915343)) (node (lf 96716463925156082222497824) (lf 7674476113383164837896) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 66528037642281) (lf 122058407919676) (lf 66528037642281) (lf 66528037642281)) (lf 3277089))) (node (node (node (lf 13355835527) (lf 3342701) (lf 13355835527) (lf 13355835527)) (node (lf 89464347826477860678582280) (lf 16644407416) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 7584096337) (lf 8560181039900245147660) (lf 7584096337) (lf 7584096337)) (lf 2056419)) (node (node (lf 117110136348821) (lf 878300893584719896) (lf 117110136348821) (lf 117110136348821)) (node (lf 4094074901) (lf 837764099160358940) (lf 4094074901) (lf 4094074901)) (node (lf 12839492374438441811996) (lf 96766955749396) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 141304224768221)) (node (node (lf 15944730714125) (lf 1008913530592428078) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115557187741) (lf 1080980470345105492) (lf 106115557187741) (lf 106115557187741)) (node (lf 15772459235) (lf 8560081971703559094304) (lf 15772459235) (lf 15772459235)) (lf 141304224751857)) (node (node (lf 122608365592719) (lf 1135039056821846128) (lf 122608365592719) (lf 122608365592719)) (node (lf 141300197728433) (lf 87970057289736) (lf 141300197728433) (lf 141300197728433)) (node (lf 1925227) (lf 122059079008326) (lf 1925227) (lf 1925227)) (lf 3178801))) (node (node (node (lf 1155085) (lf 3187075) (lf 1155085) (lf 1155085)) (node (lf 19999309882) (lf 138550545711156) (lf 19999309882) (lf 19999309882)) (node (lf 1744981) (lf 120955675049996) (lf 1744981) (lf 1744981)) (lf 16712114389)) (node (node (lf 14429642899) (lf 954848892238331932) (lf 14429642899) (lf 14429642899)) (node (lf 1564839) (lf 8412724189696705167388) (lf 1564839) (lf 1564839)) (node (lf 69825364418591) (lf 8707800032884510294036) (lf 69825364418591) (lf 69825364418591)) (lf 9445872513900345131196)) (node (node (lf 85837127663781805736280084) (lf 954870335869190202) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 7084401006900703232156) (lf 1135043457082949752) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 129757943210210) (lf 127554087092256) (lf 129757943210210) (lf 129757943210210)) (lf 3162371)) (node (node (lf 53330676293657) (lf 138548666662936) (lf 53330676293657) (lf 53330676293657)) (node (lf 21744091220) (lf 8707800026287440527368) (lf 21744091220) (lf 21744091220)) (node (lf 139104396091627) (lf 127557308317776) (lf 139104396091627) (lf 139104396091627)) (lf 3326269)))) (node (node (node (node (lf 1597573) (lf 3178833) (lf 1597573) (lf 1597573)) (node (lf 1008911880453079192) (lf 116558836432926) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 745551) (lf 81373255860236) (lf 745551) (lf 745551)) (node (lf 70926084186161) (lf 1900648) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 95668115988618) (lf 1597612) (lf 95668115988618) (lf 95668115988618)) (node (lf 96768768655502) (lf 138552693194836) (lf 96768768655502) (lf 96768768655502)) (node (lf 118211594469526) (lf 114358739402766) (lf 118211594469526) (lf 118211594469526)) (lf 136905574121656)) (node (node (lf 720660063086346376) (lf 1134993976845107230) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12416524441) (lf 1144008873956327454) (lf 12416524441) (lf 12416524441)) (node (lf 70925010329681) (lf 8117288053041151606810) (lf 70925010329681) (lf 70925010329681)) (lf 70927023841377)) (node (node (lf 121508719730829) (lf 1080980471888609364) (lf 121508719730829) (lf 121508719730829)) (node (lf 12819325087) (lf 9372081013107238862932) (lf 12819325087) (lf 12819325087)) (node (lf 7584161895) (lf 1441840) (lf 7584161895) (lf 7584161895)) (lf 3408153))) (node (node (node (lf 1105927) (lf 3318163) (lf 1105927) (lf 1105927)) (node (lf 15503532199) (lf 131952670539816) (lf 15503532199) (lf 15503532199)) (node (lf 14027432077) (lf 87970325725196) (lf 14027432077) (lf 14027432077)) (lf 141303419314353)) (node (node (lf 10182836931263069331474) (lf 15302418532) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 132503030849705) (lf 7822122132363240767512) (lf 132503030849705) (lf 132503030849705)) (node (lf 16846119067) (lf 7305604288900155785236) (lf 16846119067) (lf 16846119067)) (lf 9372081034554964132026)) (node (node (lf 120409073885339) (lf 116561320181844) (lf 120409073885339) (lf 120409073885339)) (node (lf 35738222026781) (lf 864790096044884020) (lf 35738222026781) (lf 35738222026781)) (node (lf 141302345474257) (lf 122056126218266) (lf 141302345474257) (lf 141302345474257)) (lf 70926620958785)) (node (node (lf 88521357615247) (lf 1135030264486920288) (lf 88521357615247) (lf 88521357615247)) (node (lf 96718788228421268019740704) (lf 9445372551661757775880) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 136904835916005) (lf 140750105870396) (lf 136904835916005) (lf 136904835916005)) (lf 3309861))) (node (node (node (lf 1188972293469052934) (lf 3457393) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 101716705222793) (lf 102266258800686) (lf 101716705222793) (lf 101716705222793)) (node (lf 15034097868) (lf 8560226075896518934540) (lf 15034097868) (lf 15034097868)) (lf 2007157)) (node (node (lf 7822230218758660702340) (lf 1026927927625547800) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 134702859460757) (lf 1116987276057837596) (lf 134702859460757) (lf 134702859460757)) (node (lf 139103053717661) (lf 8117414150532183326740) (lf 139103053717661) (lf 139103053717661)) (lf 139105067049149)) (node (node (lf 51129237069837) (lf 1135014320159031342) (lf 51129237069837) (lf 51129237069837)) (node (lf 103916399599773) (lf 1008923975818674262) (lf 103916399599773) (lf 103916399599773)) (node (lf 15772442787) (lf 8191201133424225517600) (lf 15772442787) (lf 15772442787)) (lf 141304224686273)) (node (node (lf 8191210140627843104910) (lf 1135043454868357240) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 141300197695649) (lf 8560081958509419560968) (lf 141300197695649) (lf 141300197695649)) (node (lf 15906726115) (lf 140750776959046) (lf 15906726115) (lf 15906726115)) (lf 3391797))) (node (node (node (lf 17985404941) (lf 3416479) (lf 17985404941) (lf 17985404941)) (node (lf 130304812884109) (lf 125356808634426) (lf 130304812884109) (lf 130304812884109)) (node (lf 12544308438262509879316) (lf 8559955861018387841038) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 16980549813)) (node (node (lf 7895918115861830975622) (lf 1008913529384468508) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362543157) (lf 9371954881531346681884) (lf 4362543157) (lf 4362543157)) (node (lf 140202833862875) (lf 127553281785876) (lf 140202833862875) (lf 140202833862875)) (lf 9445872510601273245884)) (node (node (lf 121506840682651) (lf 1144021520219095098) (lf 121506840682651) (lf 121506840682651)) (node (lf 9298010295745849426076) (lf 8486457139288823463994) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1892455) (lf 8191345248612301635616) (lf 1892455) (lf 1892455)) (lf 3383707)) (node (node (lf 10625756967207516225560) (lf 95667980976156) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 127008023044231) (lf 122054918258696) (lf 127008023044231) (lf 127008023044231)) (node (lf 139104396091621) (lf 120960238452816) (lf 139104396091621) (lf 139104396091621)) (lf 3440961)))) (node (node (node (node (lf 1597575) (lf 3342673) (lf 1597575) (lf 1597575)) (node (lf 6778429481) (lf 131951999451166) (lf 6778429481) (lf 6778429481)) (node (lf 1679555) (lf 6936669403027247153164) (lf 1679555) (lf 1679555)) (node (lf 62129454063665) (lf 2097280) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1812127763) (lf 13087703092) (lf 1812127763) (lf 1812127763)) (node (lf 1450033) (lf 125359358771296) (lf 1450033) (lf 1450033)) (node (lf 6241869907) (lf 120955809267726) (lf 6241869907) (lf 6241869907)) (lf 8389615675)) (node (node (lf 828750302635262088) (lf 878307491728326696) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1531963) (lf 1026915284315570216) (lf 1531963) (lf 1531963)) (node (lf 53332555735073) (lf 96767358402586) (lf 53332555735073) (lf 53332555735073)) (lf 70927023808577)) (node (node (lf 8117414157133615939724) (lf 1135023667417153620) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 17114325151) (lf 9372063005305799114848) (lf 17114325151) (lf 17114325151)) (node (lf 7047274537) (lf 8560289146082511536176) (lf 7047274537) (lf 7047274537)) (lf 3277083))) (node (node (node (lf 2617368583) (lf 3514795) (lf 2617368583) (lf 2617368583)) (node (lf 15503581351) (lf 11678351406) (lf 15503581351) (lf 15503581351)) (node (lf 1062970472298815628) (lf 96766418878476) (lf 1062970472298815628) (lf 1062970472298815628)) (lf 1085497268139327664)) (node (node (lf 86321931657363) (lf 16644137080) (lf 86321931657363) (lf 86321931657363)) (node (lf 132504104607917) (lf 8265096191712208519192) (lf 132504104607917) (lf 132504104607917)) (node (lf 68725987057749) (lf 8559982885914686996500) (lf 68725987057749) (lf 68725987057749)) (lf 70926889492541)) (node (node (lf 8043618172539944263818) (lf 131952939196528) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 35738221977629) (lf 1116994973712973882) (lf 35738221977629) (lf 35738221977629)) (node (lf 1153045214564942032) (lf 140747824168986) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 141304359002337)) (node (node (lf 122606352326807) (lf 1117018065000661092) (lf 122606352326807) (lf 122606352326807)) (node (lf 141300197744829) (lf 8559955857719852957704) (lf 141300197744829) (lf 141300197744829)) (node (lf 136904835915945) (lf 8707908141265799938108) (lf 136904835915945) (lf 136904835915945)) (lf 3457321))) (node (node (node (lf 83572078723204) (lf 3252619) (lf 83572078723204) (lf 83572078723204)) (node (lf 828759099802173576) (lf 125356003328046) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 5839167571) (lf 120955675049996) (lf 5839167571) (lf 5839167571)) (lf 8121131061)) (node (node (lf 2080579607) (lf 711654512359882780) (lf 2080579607) (lf 2080579607)) (node (lf 134152768102548) (lf 8264979100320919928860) (lf 134152768102548) (lf 134152768102548)) (node (lf 9298167940976811344028) (lf 8117459186528457113620) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 141304224653533)) (node (node (lf 51129505521685) (lf 963877534721294388) (lf 51129505521685) (lf 51129505521685)) (node (lf 106115557138589) (lf 1144037462198173792) (lf 106115557138589) (lf 106115557138589)) (node (lf 7315726437) (lf 108862389141536) (lf 7315726437) (lf 7315726437)) (lf 141303956119745)) (node (node (lf 35736342749213) (lf 1144052856904466556) (lf 35736342749213) (lf 35736342749213)) (node (lf 9445602264933595545760) (lf 8560136001704948105224) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 68727060930667) (lf 8560289158177139441734) (lf 68727060930667) (lf 68727060930667)) (lf 3506487))) (node (node (node (lf 918828892453707914) (lf 3383707) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1062952877965025420) (lf 138550948364346) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 120960574963860) (lf 84671925010446) (lf 120960574963860) (lf 120960574963860)) (lf 9298276040562678857908)) (node (node (lf 31338296188949) (lf 1116999920441557020) (lf 31338296188949) (lf 31338296188949)) (node (lf 4362543145) (lf 9371972895929856196636) (lf 4362543145) (lf 4362543145)) (node (lf 140202833862815) (lf 8560280123490093989908) (lf 140202833862815) (lf 140202833862815)) (lf 1720445434923302974)) (node (node (lf 103914386186381) (lf 1035935129564659776) (lf 103914386186381) (lf 103914386186381)) (node (lf 4362592303) (lf 9371900858127027437632) (lf 4362592303) (lf 4362592303)) (node (lf 128108608413863) (lf 9445777888822361391136) (lf 128108608413863) (lf 128108608413863)) (lf 3244301)) (node (node (lf 123705863954589) (lf 116558702215196) (lf 123705863954589) (lf 123705863954589)) (node (lf 1035945575395639430) (lf 140746616209416) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 130307497500845) (lf 9445777915210640457808) (lf 130307497500845) (lf 130307497500845)) (lf 3195205)))) (node (node (node (node (lf 1335443) (lf 3424599) (lf 1335443) (lf 1335443)) (node (lf 160535408967720) (lf 11544100904) (lf 160535408967720) (lf 160535408967720)) (node (lf 1794243) (lf 8191048000041778364428) (lf 1794243) (lf 1794243)) (node (lf 13577380161131920359472) (lf 9445795936206219739228) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 10403111059) (lf 13087801408) (lf 10403111059) (lf 10403111059)) (node (lf 62126769446953) (lf 139653010145376) (lf 62126769446953) (lf 62126769446953)) (node (lf 14967087323) (lf 140747018862606) (lf 14967087323) (lf 14967087323)) (lf 16980599019)) (node (node (lf 32437673615379) (lf 1080971124227833896) (lf 32437673615379) (lf 32437673615379)) (node (lf 138001394393243) (lf 8412670153098246389800) (lf 138001394393243) (lf 138001394393243)) (node (lf 12987084341976450695200) (lf 103364428267546) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 70926889590897)) (node (node (lf 18144022454287) (lf 1080981571400237142) (lf 18144022454287) (lf 18144022454287)) (node (lf 35738221944865) (lf 9150666050922397696102) (lf 35738221944865) (lf 35738221944865)) (node (lf 8121032805) (lf 8560181066288524214332) (lf 8121032805) (lf 8121032805)) (lf 3359007))) (node (node (node (lf 11208302727) (lf 3178861) (lf 11208302727) (lf 11208302727)) (node (lf 3288670217) (lf 14228488276) (lf 3288670217) (lf 3288670217)) (node (lf 6375989319) (lf 103363488743436) (lf 6375989319) (lf 6375989319)) (lf 1666398940121808978)) (node (node (lf 117108525703317) (lf 17046790270) (lf 117108525703317) (lf 117108525703317)) (node (lf 1080969475564880044) (lf 8486258964412544385052) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 12839492374438441861204) (lf 8117288049742616723476) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 114852675792889672658419772)) (node (node (lf 18143888236565) (lf 139649520590974) (lf 18143888236565) (lf 18143888236565)) (node (lf 11658900736126696767516) (lf 1135012670757371968) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 1153045214564843680) (lf 9445723842328297963546) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 141304358969537)) (node (node (lf 87421577519247) (lf 1117019164512288870) (lf 87421577519247) (lf 87421577519247)) (node (lf 106115557171377) (lf 84671522357256) (lf 106115557171377) (lf 106115557171377)) (node (lf 136905372803241) (lf 8707800060372300988486) (lf 136905372803241) (lf 136905372803241)) (lf 3244331))) (node (node (node (lf 92369178402948) (lf 3449251) (lf 92369178402948) (lf 92369178402948)) (node (lf 1044936280432255112) (lf 105565196386356) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 14698602707) (lf 1146892) (lf 14698602707) (lf 14698602707)) (lf 7852564565)) (node (node (lf 10671562903) (lf 878297595318222876) (lf 10671562903) (lf 10671562903)) (node (lf 1396149973103722518) (lf 9371783744745506291740) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 1826911) (lf 9445624759837960749076) (lf 1826911) (lf 1826911)) (lf 139104664527037)) (node (node (lf 33537050976269) (lf 1080971125033140276) (lf 33537050976269) (lf 33537050976269)) (node (lf 103915996946589) (lf 1144039661221429348) (lf 103915996946589) (lf 103915996946589)) (node (lf 130307766132963) (lf 114359947362336) (lf 130307766132963) (lf 130307766132963)) (lf 9482770506747171569856)) (node (node (lf 53330676293663) (lf 98966247473176) (lf 53330676293663) (lf 53330676293663)) (node (lf 1630403) (lf 8560181037701221892104) (lf 1630403) (lf 1630403)) (node (lf 1639378441600868458) (lf 129755660517446) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3506491))) (node (node (node (lf 43433863536647) (lf 13087473688) (lf 43433863536647) (lf 43433863536647)) (node (lf 3288719375) (lf 123158187999296) (lf 3288719375) (lf 3288719375)) (node (lf 1761367) (lf 87970459942926) (lf 1761367) (lf 1761367)) (lf 1693423836756607032)) (node (node (lf 88520954929301) (lf 878300893987373086) (lf 88520954929301) (lf 88520954929301)) (node (lf 8120639513) (lf 9372026939125384740892) (lf 8120639513) (lf 8120639513)) (node (lf 1008928926708973726) (lf 8560289130689348747284) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 140754603163870)) (node (node (lf 103914654638229) (lf 1116999922857476160) (lf 103914654638229) (lf 103914654638229)) (node (lf 8523341883) (lf 9371954901322555981888) (lf 8523341883) (lf 8523341883)) (node (lf 127558852591782) (lf 108863462883376) (lf 127558852591782) (lf 127558852591782)) (lf 3162383)) (node (node (lf 106113677893785) (lf 136349911810076) (lf 106113677893785) (lf 106113677893785)) (node (lf 7047094343) (lf 9445777875628221857800) (lf 7047094343) (lf 7047094343)) (node (lf 9298240007368015970476) (lf 129757136912476) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3342661))))) (node (node (node (node (node (lf 1106053) (lf 3260747) (lf 1106053) (lf 1106053)) (node (lf 1008894837821505688) (lf 98966650126366) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 860169) (lf 5903624713299868942348) (lf 860169) (lf 860169)) (node (lf 62129722695761) (lf 1818718) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 96217938911367) (lf 11275427880) (lf 96217938911367) (lf 96217938911367)) (node (lf 105015240155279) (lf 123159530176596) (lf 105015240155279) (lf 105015240155279)) (node (lf 122609976533143) (lf 8560136005003482988558) (lf 122609976533143) (lf 122609976533143)) (lf 140754200461544)) (node (node (lf 101715094446217) (lf 1080971123556745246) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953526441) (lf 954857689606422558) (lf 12953526441) (lf 12953526441)) (node (lf 53332690051153) (lf 6936696432321592819738) (lf 53332690051153) (lf 53332690051153)) (lf 2105473)) (node (node (lf 103914386137229) (lf 1008922877850550356) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953575583) (lf 9372062987713613070400) (lf 12953575583) (lf 12953575583)) (node (lf 7047274597) (lf 122057602613296) (lf 7047274597) (lf 7047274597)) (lf 3326223))) (node (node (node (lf 10000343173) (lf 3277149) (lf 10000343173) (lf 10000343173)) (node (lf 11342766243) (lf 123156577386536) (lf 11342766243) (lf 11342766243)) (node (lf 1053962173263921290) (lf 87970325725196) (lf 1053962173263921290) (lf 1053962173263921290)) (node (lf 141303419347121) (lf 140753327095916) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 46731190542357) (lf 15033524320) (lf 46731190542357) (lf 46731190542357)) (node (lf 97318524526761) (lf 138555109113976) (lf 97318524526761) (lf 97318524526761)) (node (lf 16846151899) (lf 9445777878926756741134) (lf 16846151899) (lf 16846151899)) (lf 17114816699)) (node (node (lf 87421711769747) (lf 107214062059566) (lf 87421711769747) (lf 87421711769747)) (node (lf 137451705688218) (lf 9150620980841263448104) (lf 137451705688218) (lf 137451705688218)) (node (lf 141302345490641) (lf 114359544709146) (lf 141302345490641) (lf 141302345490641)) (lf 70926889394241)) (node (node (lf 86441664369572614550798358) (lf 1035951072684589152) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 96718788228421268288241712) (lf 76974940848136) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7584161833) (lf 127555966140476) (lf 7584161833) (lf 7584161833)) (lf 3326241))) (node (node (node (lf 13356032135) (lf 3285391) (lf 13356032135) (lf 13356032135)) (node (lf 97318121824393) (lf 16912842876) (lf 97318121824393) (lf 97318121824393)) (node (lf 1513271053890756686) (lf 9445624755439914237964) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 2056403)) (node (node (lf 6641530511650192507012) (lf 878307490654584856) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11363716799950966136852) (lf 954857689472204828) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 139103322218709) (lf 8117360107336654782484) (lf 139103322218709) (lf 139103322218709)) (lf 141304224768189)) (node (node (lf 33537051025429) (lf 1035935128356700206) (lf 33537051025429) (lf 33537051025429)) (node (lf 139101174472891) (lf 1117009267364134996) (lf 139101174472891) (lf 139101174472891)) (node (lf 15369789603) (lf 96767761055776) (lf 15369789603) (lf 15369789603)) (lf 141304224751841)) (node (node (lf 7010483411371519295630) (lf 1135039060579942512) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 141300197728417) (lf 9445453616455050592264) (lf 141300197728417) (lf 141300197728417)) (node (lf 7315742819) (lf 127556637229126) (lf 7315742819) (lf 7315742819)) (lf 3211569))) (node (node (node (lf 17985404941) (lf 3219847) (lf 17985404941) (lf 17985404941)) (node (lf 103915728511117) (lf 105565599039546) (lf 103915728511117) (lf 103915728511117)) (node (lf 5704933397) (lf 127552744914956) (lf 5704933397) (lf 5704933397)) (lf 16712114357)) (node (node (lf 10671546503) (lf 954870333855924252) (lf 10671546503) (lf 10671546503)) (node (lf 1564823) (lf 8855446047466539712540) (lf 1564823) (lf 1564823)) (node (lf 105785658228184424664186958) (lf 114359142055956) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 9445872513900345000124)) (node (node (lf 88521223397525) (lf 1080971125435793466) (lf 88521223397525) (lf 88521223397525)) (node (lf 9298023808194401697964) (lf 1144050656337707128) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 134155989721314) (lf 129753110380576) (lf 134155989721314) (lf 134155989721314)) (lf 3252619)) (node (node (lf 10625612834976808796184) (lf 86871887822876) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 1630279) (lf 114358336749576) (lf 1630279) (lf 1630279)) (node (lf 139104127639781) (lf 129756331606096) (lf 139104127639781) (lf 139104127639781)) (lf 3350935)))) (node (node (node (node (lf 1138823) (lf 3211601) (lf 1138823) (lf 1138823)) (node (lf 1008911880453062808) (lf 117658348077086) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 876623) (lf 8117234002149041668108) (lf 876623) (lf 876623)) (node (lf 62129722499121) (lf 140753058660456) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 783713206178758790) (lf 11678081070) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 104465417232526) (lf 139652204838996) (lf 104465417232526) (lf 104465417232526)) (node (lf 122060220711062) (lf 8117504219226196017166) (lf 122060220711062) (lf 122060220711062)) (lf 140754200363192)) (node (node (lf 828750302635278484) (lf 1135014319085289502) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 16711622825) (lf 9150539910550412492830) (lf 16711622825) (lf 16711622825)) (node (lf 53332689952801) (lf 8560009910810986151962) (lf 53332689952801) (lf 53332689952801)) (lf 70927023841345)) (node (node (lf 6936696433977169445004) (lf 1117009265149542484) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 17114325179) (lf 9150666047623862812768) (lf 17114325179) (lf 17114325179)) (node (lf 62129454243881) (lf 140749300564016) (lf 62129454243881) (lf 62129454243881)) (lf 3424537))) (node (node (node (lf 1006706695) (lf 3342687) (lf 1006706695) (lf 1006706695)) (node (lf 11745419427) (lf 136350717116456) (lf 11745419427) (lf 11745419427)) (node (lf 15906611405) (lf 9445453618654073847820) (lf 15906611405) (lf 15906611405)) (lf 132506789224625)) (node (node (lf 10182981046451145187346) (lf 15436636262) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 132504104607919) (lf 7822131139562495524888) (lf 132504104607919) (lf 132504104607919)) (node (lf 9224371956933029675162) (lf 7674539170375017906196) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2072701)) (node (node (lf 120409073901723) (lf 123156846174304) (lf 120409073901723) (lf 120409073901723)) (node (lf 68723839311931) (lf 1135006073687605300) (lf 68723839311931) (lf 68723839311931)) (node (lf 123709890896033) (lf 127553684439066) (lf 123709890896033) (lf 123709890896033)) (lf 70926084087873)) (node (node (lf 105014166282395) (lf 1144037463741677664) (lf 105014166282395) (lf 105014166282395)) (node (lf 96718788228420168508112928) (lf 7305577260705321746440) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 128108608659625) (lf 8191345264005464424508) (lf 128108608659625) (lf 128108608659625)) (lf 3326245))) (node (node (node (lf 92919001325703) (lf 3482023) (lf 92919001325703) (lf 92919001325703)) (node (lf 128105521225897) (lf 105564793733166) (lf 128105521225897) (lf 128105521225897)) (node (lf 16107839692) (lf 8707800028486463782924) (lf 16107839692) (lf 16107839692)) (lf 8389599349)) (node (node (lf 7822230220957683957892) (lf 1080971123154092056) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 103366442524820) (lf 1135001674567352348) (lf 103366442524820) (lf 103366442524820)) (node (lf 139103053652125) (lf 8560136008302017871892) (lf 139103053652125) (lf 139103053652125)) (lf 141304224719085)) (node (node (lf 51131384569883) (lf 1144021519413788718) (lf 51131384569883) (lf 51131384569883)) (node (lf 139100906021037) (lf 1144031964640034902) (lf 139100906021037) (lf 139100906021037)) (node (lf 1876069) (lf 8560136014899087638560) (lf 1876069) (lf 1876069)) (lf 141304224555201)) (node (node (lf 8191210140627843072142) (lf 1135043458626453624) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 141300197630113) (lf 96766150443016) (lf 141300197630113) (lf 141300197630113)) (node (lf 16846266603) (lf 8707854103567829532742) (lf 16846266603) (lf 16846266603)) (lf 3359031))) (node (node (node (lf 774704907278172292) (lf 3441021) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 103365905588364) (lf 126456320278586) (lf 103365905588364) (lf 103365905588364)) (node (lf 121510330785941) (lf 9445399576558056931342) (lf 121510330785941) (lf 121510330785941)) (lf 16443547861)) (node (node (lf 1253401) (lf 1026927927893983260) (lf 1253401) (lf 1253401)) (node (lf 3825639465) (lf 8855464061865049227292) (lf 3825639465) (lf 3825639465)) (node (lf 123710025195679) (lf 129752305074196) (lf 123710025195679) (lf 123710025195679)) (lf 2089087)) (node (node (lf 86322065875085) (lf 954870336271843392) (lf 86322065875085) (lf 86322065875085)) (node (lf 9298023808193998979228) (lf 9150539925943575281722) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1612345848116297766) (lf 8560280130087163756576) (lf 1612345848116297766) (lf 1612345848116297766)) (lf 3227913)) (node (node (lf 10625756967207516209176) (lf 98966515908636) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 126458200121538) (lf 127552476479496) (lf 126458200121538) (lf 126458200121538)) (node (lf 132507057823917) (lf 122059750096976) (lf 132507057823917) (lf 132507057823917)) (lf 3522881)))) (node (node (node (node (lf 1204363) (lf 3391829) (lf 1204363) (lf 1204363)) (node (lf 19596214312) (lf 136350046027806) (lf 19596214312) (lf 19596214312)) (node (lf 1794253) (lf 7674539165976971395084) (lf 1794253) (lf 1794253)) (node (lf 70926083956785) (lf 8560289170271767347292) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 5570256915) (lf 12483387450) (lf 5570256915) (lf 5570256915)) (node (lf 35737416622121) (lf 131956428636256) (lf 35737416622121) (lf 35737416622121)) (node (lf 8255152219) (lf 122055320911886) (lf 8255152219) (lf 8255152219)) (lf 8523833403)) (node (node (lf 1269787) (lf 954870334661230632) (lf 1269787) (lf 1269787)) (node (lf 4094124059) (lf 1035922483570327592) (lf 4094124059) (lf 4094124059)) (node (lf 70925010313249) (lf 103364428267546) (lf 70925010313249) (lf 70925010313249)) (lf 70927023743073)) (node (node (lf 8117414155484147122316) (lf 1144030866671910996) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 9371810785588751483038) (lf 8855473108646722584676) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 66528037642341) (lf 122057602613296) (lf 66528037642341) (lf 66528037642341)) (lf 3293467))) (node (node (node (lf 4764852231) (lf 3359079) (lf 4764852231) (lf 4764852231)) (node (lf 15503515783) (lf 12081004596) (lf 15503515783) (lf 15503515783)) (node (lf 5436465223) (lf 103363488743436) (lf 5436465223) (lf 5436465223)) (lf 1153054011597390000)) (node (node (lf 99516071190675) (lf 16644595832) (lf 99516071190675) (lf 99516071190675)) (node (lf 132504104607913) (lf 8412426952121298173980) (lf 132504104607913) (lf 132504104607913)) (node (lf 53332555767837) (lf 6493974571253223391252) (lf 53332555767837) (lf 53332555767837)) (lf 70926889361469)) (node (node (lf 8043618171440365453450) (lf 131954482970736) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723839311925) (lf 1135009372222488634) (lf 68723839311925) (lf 68723839311925)) (node (lf 1013431976714698912) (lf 8191345245313766752282) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 141304359002305)) (node (node (lf 105014166282383) (lf 1135032463510175844) (lf 105014166282383) (lf 105014166282383)) (node (lf 106115691323553) (lf 81372987424776) (lf 106115691323553) (lf 106115691323553)) (node (lf 136905372803301) (lf 127555966140476) (lf 136905372803301) (lf 136905372803301)) (lf 3522857))) (node (node (node (lf 92368171745412) (lf 3375481) (lf 92368171745412) (lf 92368171745412)) (node (lf 1044936280432255142) (lf 131953073193006) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 14430150867) (lf 122055186694156) (lf 14430150867) (lf 14430150867)) (lf 8389566565)) (node (node (lf 5838675991) (lf 878288799225069596) (lf 5838675991) (lf 5838675991)) (node (lf 134153036538004) (lf 8412553052910864777244) (lf 134153036538004) (lf 134153036538004)) (node (lf 9298167940976811278492) (lf 8560181044298291658772) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 141304224653501)) (node (node (lf 33537319477261) (lf 1008913530995081268) (lf 33537319477261) (lf 33537319477261)) (node (lf 139101174472885) (lf 1035953270164340836) (lf 139101174472885) (lf 139101174472885)) (node (lf 860261) (lf 9445624766435030515744) (lf 860261) (lf 860261)) (lf 141303419248833)) (node (node (lf 53328528793629) (lf 85772107743256) (lf 53328528793629) (lf 53328528793629)) (node (lf 9445602264933595480224) (lf 103363220307976) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 68726792478821) (lf 9445732873716808532038) (lf 68726792478821) (lf 68726792478821)) (lf 3359035))) (node (node (node (lf 7527046286980775231620) (lf 3408255) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 129754989961356) (lf 139650460008506) (lf 129754989961356) (lf 129754989961356)) (node (lf 134154714497172) (lf 9445426598155821203470) (lf 134154714497172) (lf 134154714497172)) (lf 2039929)) (node (node (lf 10330320810210796666888) (lf 1134992877333479452) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 4362543129) (lf 8855473069064303984668) (lf 4362543129) (lf 4362543129)) (node (lf 122610245099679) (lf 8707854076080038838292) (lf 122610245099679) (lf 122610245099679)) (lf 141304358985951)) (node (node (lf 121506572230797) (lf 1080969473014235200) (lf 121506572230797) (lf 121506572230797)) (node (lf 4362592287) (lf 8855446067257749012544) (lf 4362592287) (lf 4362592287)) (node (lf 127558852821190) (lf 9445795903220870905888) (lf 127558852821190) (lf 127558852821190)) (lf 3260685)) (node (node (lf 106113677910169) (lf 123155772080156) (lf 106113677910169) (lf 106113677910169)) (node (lf 663623) (lf 8560280116893024223240) (lf 663623) (lf 663623)) (node (lf 9298240007368016167116) (lf 9445795929609149972560) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3227973)))) (node (node (node (node (lf 1597587) (lf 3490135) (lf 1597587) (lf 1597587)) (node (lf 1368103) (lf 95668786282536) (lf 1368103) (lf 1368103)) (node (lf 1925315) (lf 8559982881516640485388) (lf 1925315) (lf 1925315)) (node (lf 141303419347177) (lf 140752253354076) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 14161240211) (lf 14228217940) (lf 14161240211) (lf 14161240211)) (node (lf 1369129474381430824) (lf 138553766936676) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 14832853203) (lf 8560280120191559106574) (lf 14832853203) (lf 14832853203)) (lf 16980599003)) (node (node (lf 10404224882845128286226) (lf 1116999921246863400) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 104466222637210) (lf 8486529186987256873000) (lf 104466222637210) (lf 104466222637210)) (node (lf 12987084341976316379168) (lf 108861986488346) (lf 12987084341976316379168) (lf 12987084341976316379168)) (lf 70926889590881)) (node (node (lf 52229017165851) (lf 1117010368419266646) (lf 52229017165851) (lf 52229017165851)) (node (lf 70922862567473) (lf 9298276037806919712880) (lf 70922862567473) (lf 70922862567473)) (node (lf 66527500738601) (lf 108864268189756) (lf 66527500738601) (lf 66527500738601)) (lf 3490079))) (node (node (node (lf 13355786375) (lf 3195245) (lf 13355786375) (lf 13355786375)) (node (lf 7046832169) (lf 15033794656) (lf 7046832169) (lf 7046832169)) (node (lf 5302181903) (lf 7674737324360576057356) (lf 5302181903) (lf 5302181903)) (lf 2056437)) (node (node (lf 99516071190661) (lf 17047249022) (lf 99516071190661) (lf 99516071190661)) (node (lf 1080969475564880040) (lf 8855193845887406506012) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 12839366271999406669852) (lf 8560009907512451268628) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 114852675792889672658288700)) (node (node (lf 18143888236557) (lf 139651064365182) (lf 18143888236557) (lf 18143888236557)) (node (lf 11658900736126696718364) (lf 963886880033259604) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 1153045214430625952) (lf 8707908122574102265882) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 141304358904033)) (node (node (lf 105014032031887) (lf 1135033563021803622) (lf 105014032031887) (lf 105014032031887)) (node (lf 106115557171361) (lf 6936696422425988169736) (lf 106115557171361) (lf 106115557171361)) (node (lf 1117020816129425576) (lf 114362497499206) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3260715))) (node (node (node (lf 1155211) (lf 3473785) (lf 1155211) (lf 1155211)) (node (lf 19998916654) (lf 116560312827956) (lf 19998916654) (lf 19998916654)) (node (lf 14430134419) (lf 140746884644876) (lf 14430134419) (lf 14430134419)) (lf 7852433461)) (node (node (lf 10268893319) (lf 878300893853155356) (lf 10268893319) (lf 10268893319)) (node (lf 1564857) (lf 8412670146501176623132) (lf 1564857) (lf 1564857)) (node (lf 69825498701911) (lf 114359142055956) (lf 69825498701911) (lf 69825498701911)) (lf 139104664395965)) (node (node (lf 51129237020685) (lf 1116999922052169780) (lf 51129237020685) (lf 51129237020685)) (node (lf 139100905971885) (lf 1117019162968784998) (lf 139100905971885) (lf 139100905971885)) (node (lf 134706081112293) (lf 9445669802431304302624) (lf 134706081112293) (lf 134706081112293)) (lf 9482770506746634698944)) (node (node (lf 35736342732825) (lf 105563317338136) (lf 35736342732825) (lf 35736342732825)) (node (lf 1728707) (lf 9445624753240890982408) (lf 1728707) (lf 1728707)) (node (lf 1639378441399517284) (lf 9445795924111591833670) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3522875))) (node (node (node (lf 1215997190170861574) (lf 10470121500) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 26941189316623) (lf 131954281152576) (lf 26941189316623) (lf 26941189316623)) (node (lf 1540282755446358038) (lf 8560009904213916385294) (lf 1540282755446358038) (lf 1540282755446358038)) (lf 1693419988130267192)) (node (node (lf 84122774184073) (lf 864777999202385950) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953526453) (lf 9298275991627431346204) (lf 12953526453) (lf 12953526453)) (node (lf 1144037465621479582) (lf 8707908119275567382548) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 140754603163838)) (node (node (lf 121506840682645) (lf 1135012668542779456) (lf 121506840682645) (lf 121506840682645)) (node (lf 8523341871) (lf 9150666030031676768320) (lf 8523341871) (lf 8523341871)) (node (lf 127008761233574) (lf 8560181059691454447664) (lf 127008761233574) (lf 127008761233574)) (lf 3211535)) (node (node (lf 123705863938201) (lf 138548935098396) (lf 123705863938201) (lf 123705863938201)) (node (lf 5436399625) (lf 140746616209416) (lf 5436399625) (lf 5436399625)) (node (lf 9298226494919463764140) (lf 1802332) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3490121))))) (node (node (node (node (node (lf 1138821) (lf 3293515) (lf 1138821) (lf 1138821)) (node (lf 8265006124671624773784) (lf 102265185058846) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 7047094281) (lf 6936642381429482881036) (lf 7047094281) (lf 7047094281)) (node (lf 62129722695729) (lf 140752387571806) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 86871016292486) (lf 13087604776) (lf 86871016292486) (lf 86871016292486)) (node (lf 855780697969049742) (lf 126458065109076) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 122060220809414) (lf 108861181181966) (lf 122060220809414) (lf 122060220809414)) (lf 1153058410180968632)) (node (node (lf 101715631349897) (lf 1116979578335592478) (lf 101715631349897) (lf 101715631349897)) (node (lf 12953526425) (lf 963864888861179934) (lf 12953526425) (lf 12953526425)) (node (lf 70925010329693) (lf 7674566195271317061658) (lf 70925010329693) (lf 70925010329693)) (lf 70927023841401)) (node (node (lf 121506572181645) (lf 1026937276360065108) (lf 121506572181645) (lf 121506572181645)) (node (lf 17114341567) (lf 9298239993616737894484) (lf 17114341567) (lf 17114341567)) (node (lf 57731273498665) (lf 127555160834096) (lf 57731273498665) (lf 57731273498665)) (lf 3227925))) (node (node (node (lf 10000375941) (lf 3342685) (lf 10000375941) (lf 10000375941)) (node (lf 11745435815) (lf 125355600674856) (lf 11745435815) (lf 11745435815)) (node (lf 14832771277) (lf 8117288045344570212364) (lf 14832771277) (lf 14832771277)) (lf 132507057660081)) (node (node (lf 46732801155093) (lf 15033983072) (lf 46732801155093) (lf 46732801155093)) (node (lf 132503030849709) (lf 139654620758136) (lf 132503030849709) (lf 132503030849709)) (node (lf 14967070875) (lf 5903651739295679725588) (lf 14967070875) (lf 14967070875)) (lf 16846250171)) (node (node (lf 102815008792731) (lf 102266125246522) (lf 102815008792731) (lf 102815008792731)) (node (lf 1548349) (lf 9150666016837537234984) (lf 1548349) (lf 1548349)) (node (lf 123710025113761) (lf 9445669799132769419290) (lf 123710025113761) (lf 123710025113761)) (lf 70926621089889)) (node (node (lf 86441664369572614550765582) (lf 1080987068958376032) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 96718788228421268288241696) (lf 76974940848136) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 8121032745) (lf 129754989428796) (lf 8121032745) (lf 8121032745)) (lf 3195173))) (node (node (node (lf 1122313) (lf 3375473) (lf 1122313) (lf 1122313)) (node (lf 128104984289447) (lf 17047060606) (lf 128104984289447) (lf 128104984289447)) (node (lf 132506252353741) (lf 114358605185036) (lf 132506252353741) (lf 132506252353741)) (lf 1859795)) (node (node (lf 7822122132367603810436) (lf 954870333587488792) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 103916265447573) (lf 1008900885000749084) (lf 103916265447573) (lf 103916265447573)) (node (lf 123709890928797) (lf 96766955749396) (lf 123709890928797) (lf 123709890928797)) (lf 139105067180253)) (node (node (lf 51129237069845) (lf 1080971124630487086) (lf 51129237069845) (lf 51129237069845)) (node (lf 103916399665325) (lf 1135023665873649748) (lf 103916399665325) (lf 103916399665325)) (node (lf 15772475619) (lf 103364830920736) (lf 15772475619) (lf 15772475619)) (lf 141304224751809)) (node (node (lf 8191075032088930599054) (lf 1144046256076603504) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 106115288670369) (lf 7674638242969750470664) (lf 106115288670369) (lf 106115288670369)) (node (lf 8255283307) (lf 129755660517446) (lf 8255283307) (lf 8255283307)) (lf 3309873))) (node (node (node (lf 2195469) (lf 3375485) (lf 2195469) (lf 2195469)) (node (lf 130304812916909) (lf 116560715481146) (lf 130304812916909) (lf 130304812916909)) (node (lf 6241820693) (lf 9445777877827245113356) (lf 6241820693) (lf 6241820693)) (lf 16980549861)) (node (node (lf 14429708439) (lf 963877533110681628) (lf 14429708439) (lf 14429708439)) (node (lf 1368215) (lf 9150593952646429409308) (lf 1368215) (lf 1368215)) (node (lf 105784551419033653416149022) (lf 9445669795834234535956) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 9445872513899808129212)) (node (node (lf 88521223397517) (lf 1116999922454822970) (lf 88521223397517) (lf 88521223397517)) (node (lf 9298023808194401697948) (lf 1144052855360962684) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 134156258156770) (lf 1310752) (lf 134156258156770) (lf 134156258156770)) (lf 3318163)) (node (node (lf 10625756950164884652056) (lf 92369446043676) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 6912925767) (lf 9445669789237164769288) (lf 6912925767) (lf 6912925767)) (node (lf 130307900350637) (lf 1704016) (lf 130307900350637) (lf 130307900350637)) (lf 3375425)))) (node (node (node (node (lf 1204359) (lf 3260753) (lf 1204359) (lf 1204359)) (node (lf 15235080355) (lf 123155906297886) (lf 15235080355) (lf 15235080355)) (node (lf 876635) (lf 8559955859918876213260) (lf 876635) (lf 876635)) (node (lf 70926084153425) (lf 1933420) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 1204243) (lf 13087653934) (lf 1204243) (lf 1204243)) (node (lf 855780697969049742) (lf 123159664394326) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 999917328870719638) (lf 114358739402766) (lf 999917328870719638) (lf 999917328870719638)) (lf 2056315)) (node (node (lf 828746454143238280) (lf 1144021518340046878) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 16711622809) (lf 954857690277511208) (lf 16711622809) (lf 16711622809)) (node (lf 70925010329633) (lf 8707583863400931000346) (lf 70925010329633) (lf 70925010329633)) (lf 70927023808625)) (node (node (lf 8117288054694580748428) (lf 1117009268907638868) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12819226783) (lf 9298240000213807661152) (lf 12819226783) (lf 12819226783)) (node (lf 8121032807) (lf 8707854091473201627184) (lf 8121032807) (lf 8121032807)) (lf 3162395))) (node (node (node (lf 1543577607) (lf 3408225) (lf 1543577607) (lf 1543577607)) (node (lf 15503515811) (lf 138549740404776) (lf 15503515811) (lf 15503515811)) (node (lf 14832738445) (lf 7674638245168773726220) (lf 14832738445) (lf 14832738445)) (lf 141303419117745)) (node (node (lf 10182981059645553156114) (lf 16107266160) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 106114751766697) (lf 1144008873553674264) (lf 106114751766697) (lf 106114751766697)) (node (lf 1810525) (lf 84672327663636) (lf 1810525) (lf 1810525)) (lf 70926889558109)) (node (node (lf 6862900449933387776138) (lf 123158389948512) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 68723570860085) (lf 864793394579767354) (lf 68723570860085) (lf 68723570860085)) (node (lf 141302345474209) (lf 129752707727386) (lf 141302345474209) (lf 141302345474209)) (lf 141304359002361)) (node (node (lf 122606352326811) (lf 1035953271707844708) (lf 122606352326811) (lf 122606352326811)) (node (lf 106115691421873) (lf 81372987424776) (lf 106115691421873) (lf 106115691421873)) (node (lf 136905372803303) (lf 8560280145480326545468) (lf 136905372803303) (lf 136905372803303)) (lf 3375401))) (node (node (node (lf 92919001325701) (lf 3391859) (lf 92919001325701) (lf 92919001325701)) (node (lf 128104984289417) (lf 116559910174766) (lf 128104984289417) (lf 128104984289417)) (node (lf 131956429430988) (lf 114358605185036) (lf 131956429430988) (lf 131956429430988)) (lf 8121131109)) (node (node (lf 7822230220957885309060) (lf 1116999920173121560) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 134153036562613) (lf 1144008873822109724) (lf 134153036562613) (lf 134153036562613)) (node (lf 9298167940976811344076) (lf 7674737328758622568468) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 141304224719069)) (node (node (lf 18143888187405) (lf 878307492533633076) (lf 18143888187405) (lf 18143888187405)) (node (lf 139100906021021) (lf 1117015864433901664) (lf 139100906021021) (lf 139100906021021)) (node (lf 7315693667) (lf 103364830920736) (lf 7315693667) (lf 7315693667)) (lf 141303956250849)) (node (node (lf 8191210140077751713934) (lf 1144050654123114616) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 7121298999747529801888) (lf 7305757404690416893960) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 137454793089250) (lf 120959567364166) (lf 137454793089250) (lf 137454793089250)) (lf 3408183))) (node (node (node (lf 918820095354028164) (lf 3539325) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 129754989985965) (lf 131953878499386) (lf 129754989985965) (lf 129754989985965)) (node (lf 134705007206549) (lf 7674539167076483022862) (lf 134705007206549) (lf 134705007206549)) (lf 16443547829)) (node (node (lf 18143619768329) (lf 1080971123422527516) (lf 18143619768329) (lf 18143619768329)) (node (lf 3825639449) (lf 9150611967044938924060) (lf 3825639449) (lf 3825639449)) (node (lf 140202833862871) (lf 1212436) (lf 140202833862871) (lf 140202833862871)) (lf 1720445434923532350)) (node (node (lf 103914386186389) (lf 1008913531800387648) (lf 103914386186389) (lf 103914386186389)) (node (lf 1564735) (lf 8855392024062220468288) (lf 1564735) (lf 1564735)) (node (lf 13208337187768711561254) (lf 8707854082677108604960) (lf 13208337187768711561254) (lf 13208337187768711561254)) (lf 3178765)) (node (node (lf 88521357631641) (lf 102265050841116) (lf 88521357631641) (lf 88521357631641)) (node (lf 117661100425350) (lf 129751499767816) (lf 117661100425350) (lf 117661100425350)) (node (lf 139104396091597) (lf 8707908152260916215888) (lf 139104396091597) (lf 139104396091597)) (lf 3547567)))) (node (node (node (node (lf 1335435) (lf 3359063) (lf 1335435) (lf 1335435)) (node (lf 19596607528) (lf 138549069316126) (lf 19596607528) (lf 19596607528)) (node (lf 1925325) (lf 84671790792716) (lf 1925325) (lf 1925325)) (node (lf 13577380161132188991568) (lf 8707908158857985982556) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 10134659219) (lf 13087752250) (lf 10134659219) (lf 10134659219)) (node (lf 62125695688745) (lf 136354475212896) (lf 62125695688745) (lf 62125695688745)) (node (lf 6241869851) (lf 127552879132686) (lf 6241869851) (lf 6241869851)) (lf 8255266875)) (node (node (lf 32437673631771) (lf 1008913530189774888) (lf 32437673631771) (lf 32437673631771)) (node (lf 11585104751533025091610) (lf 7822257249148155150376) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 70925010214945) (lf 8117414153830718210074) (lf 70925010214945) (lf 70925010214945)) (lf 70927023743041)) (node (node (lf 8117414157133615890572) (lf 1008923977362178134) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1581121) (lf 9150621013826612281444) (lf 1581121) (lf 1581121)) (node (lf 7584161893) (lf 127555160834096) (lf 7584161893) (lf 7584161893)) (lf 3326235))) (node (node (node (lf 9597689991) (lf 3424615) (lf 9597689991) (lf 9597689991)) (node (lf 8486285992611741450374) (lf 12483657786) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6376005711) (lf 8117414146134136815628) (lf 6376005711) (lf 6376005711)) (lf 1153054011328954544)) (node (node (lf 86321931657349) (lf 16912572540) (lf 86321931657349) (lf 86321931657349)) (node (lf 864788446912544936) (lf 9297870667660967264284) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 68725987057693) (lf 7674566191972782178324) (lf 68725987057693) (lf 68725987057693)) (lf 68726792364093)) (node (node (lf 8043618172539877081226) (lf 136350985707640) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 68723839311901) (lf 1008911881190768704) (lf 68723839311901) (lf 68723839311901)) (node (lf 1153045214564941984) (lf 8560280126788628873242) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 141304358969585)) (node (node (lf 122606352326799) (lf 1144039662764933220) (lf 122606352326799) (lf 122606352326799)) (node (lf 141300197744817) (lf 7674539163777948139528) (lf 141300197744817) (lf 141300197744817)) (node (lf 132506789388457) (lf 114362497499206) (lf 132506789388457) (lf 132506789388457)) (lf 3162411))) (node (node (node (lf 756688309476966532) (lf 3408249) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1044931881915957384) (lf 138550143057966) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 14698586323) (lf 127552744914956) (lf 14698586323) (lf 14698586323)) (lf 8389566549)) (node (node (lf 5838725143) (lf 94568470110236) (lf 5838725143) (lf 5838725143)) (node (lf 516153) (lf 9150422815860589019164) (lf 516153) (lf 516153)) (node (lf 9298154428528259072156) (lf 8707754996888236507156) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 141304224522429)) (node (node (lf 51129505521677) (lf 1026927929504596020) (lf 51129505521677) (lf 51129505521677)) (node (lf 106115557073053) (lf 1080989266438127716) (lf 106115557073053) (lf 106115557073053)) (node (lf 7852630117) (lf 114359947362336) (lf 7852630117) (lf 7852630117)) (lf 9482770506747171700960)) (node (node (lf 35736342749209) (lf 86871619387416) (lf 35736342749209) (lf 35736342749209)) (node (lf 9445602264933327044768) (lf 7674737322161552801800) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 68727060930661) (lf 8707908146763358076998) (lf 68727060930661) (lf 68727060930661)) (lf 3391803))) (node (node (node (lf 1171471) (lf 3441023) (lf 1171471) (lf 1171471)) (node (lf 1062952877965025420) (lf 116561118134336) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1098999269653364884) (lf 6936696425724523053070) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 1693423836756607080)) (node (node (lf 10330428900450345598996) (lf 1135014318951071772) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 8120705081) (lf 9150620974244193681436) (lf 8120705081) (lf 8120705081)) (node (lf 140202699579551) (lf 120956211920916) (lf 140202699579551) (lf 140202699579551)) (lf 141304358985919)) (node (node (lf 121508719730843) (lf 1080971125838446656) (lf 121508719730843) (lf 121508719730843)) (node (lf 8523358271) (lf 9150593972437638709312) (lf 8523358271) (lf 8523358271)) (node (lf 127558852821158) (lf 140748226822176) (lf 127558852821158) (lf 127558852821158)) (lf 3293453)) (node (node (lf 123705863954585) (lf 125354795368476) (lf 123705863954585) (lf 123705863954585)) (node (lf 860231) (lf 120955406614536) (lf 860231) (lf 860231)) (node (lf 9298240007368016167084) (lf 122060555403356) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3260741)))) (node (node (node (node (lf 1597603) (lf 3178845) (lf 1597603) (lf 1597603)) (node (lf 3154452519) (lf 102265856147496) (lf 3154452519) (lf 3154452519)) (node (lf 1925339) (lf 84671790792716) (lf 1925339) (lf 1925339)) (node (lf 132507057856721) (lf 8707908159957497610334) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 945840594210685075) (lf 14228676692) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 1369155862660497448) (lf 136355548954736) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 16846135515) (lf 120955809267726) (lf 16846135515) (lf 16846135515)) (lf 16980598971)) (node (node (lf 10404368998033204142098) (lf 1135014319756378152) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 137451705696443) (lf 8855464068462118993960) (lf 137451705696443) (lf 137451705696443)) (node (lf 123710025212113) (lf 8707755000186771390490) (lf 123710025212113) (lf 123710025212113)) (lf 70926889590849)) (node (node (lf 18144022421519) (lf 1135024766928781398) (lf 18144022421519) (lf 18144022421519)) (node (lf 70922862567457) (lf 9372063014101892137072) (lf 70922862567457) (lf 70922862567457)) (node (lf 7047258153) (lf 114361826410556) (lf 7047258153) (lf 7047258153)) (lf 3178785))) (node (node (node (lf 10134610055) (lf 3244397) (lf 10134610055) (lf 10134610055)) (node (lf 7046766601) (lf 15302230116) (lf 7046766601) (lf 7046766601)) (node (lf 6375989263) (lf 108861046964236) (lf 6375989263) (lf 6375989263)) (lf 2007267)) (node (node (lf 117110136316053) (lf 878287699444989976) (lf 117110136316053) (lf 117110136316053)) (node (lf 1080969475564863656) (lf 9150341751067296202780) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 12839492374438441861148) (lf 8707583860102396117012) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 114852565098911132447113276)) (node (node (lf 33537319477275) (lf 878300895061114926) (lf 33537319477275) (lf 33537319477275)) (node (lf 106115557187765) (lf 1008922876307046484) (lf 106115557187765) (lf 106115557187765)) (node (lf 6913040483) (lf 9445777885523826507802) (lf 6913040483) (lf 6913040483)) (lf 141304358904001)) (node (node (lf 122606218076303) (lf 1117024658312331376) (lf 122606218076303) (lf 122606218076303)) (node (lf 141300197728441) (lf 7674566185375712411656) (lf 141300197728441) (lf 141300197728441)) (node (lf 1117024664621465768) (lf 9445669823322025230406) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3309867))) (node (node (node (lf 1171595) (lf 3506553) (lf 1171595) (lf 1171595)) (node (lf 19999309870) (lf 123157382692916) (lf 19999309870) (lf 19999309870)) (node (lf 14698569875) (lf 8191345237617185357836) (lf 14698569875) (lf 14698569875)) (lf 16980582645)) (node (node (lf 14429659287) (lf 837755301926486044) (lf 14429659287) (lf 14429659287)) (node (lf 1515687) (lf 8855392004271011168284) (lf 1515687) (lf 1515687)) (node (lf 53332690001951) (lf 8117504222524730900500) (lf 53332690001951) (lf 53332690001951)) (lf 139104127525053)) (node (node (lf 51131384569877) (lf 1144021519816441908) (lf 51131384569877) (lf 51131384569877)) (node (lf 139100905971869) (lf 1135039059036438640) (lf 139100905971869) (lf 139100905971869)) (node (lf 1099008067021611234) (lf 120957017227296) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 9482770504547611443392)) (node (node (lf 53328528777241) (lf 116558433779736) (lf 53328528777241) (lf 53328528777241)) (node (lf 1859779) (lf 114358336749576) (lf 1859779) (lf 1859779)) (node (lf 1639378441600868452) (lf 120960238452816) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3178813))) (node (node (node (lf 1216014782356905990) (lf 13087506460) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 3154436111) (lf 136352327729216) (lf 3154436111) (lf 3154436111)) (node (lf 1540278906820018198) (lf 87970459942926) (lf 1540278906820018198) (lf 1540278906820018198)) (lf 141303956283625)) (node (node (lf 88520954929289) (lf 954870333990141982) (lf 88520954929289) (lf 88520954929289)) (node (lf 12416622761) (lf 9372062967922403770396) (lf 12416622761) (lf 12416622761)) (node (lf 1144037465621446814) (lf 9445777882225291624468) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 1153061709118423230)) (node (node (lf 103914654638221) (lf 1135014321366990912) (lf 103914654638221) (lf 103914654638221)) (node (lf 8523341855) (lf 9298239982621621616704) (lf 8523341855) (lf 8523341855)) (node (lf 1908841) (lf 114361021104176) (lf 1908841) (lf 1908841)) (lf 3244303)) (node (node (lf 123708011454621) (lf 139648446742556) (lf 123708011454621) (lf 123708011454621)) (node (lf 7047012361) (lf 78074720927756) (lf 7047012361) (lf 7047012361)) (node (lf 9298240007367613317292) (lf 140752253354076) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3162443))))))
set_option maxRecDepth 524288 in
private def p24734 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1f7a7bbc0db1e453dd67a7880c907b20f4432880c8f6f20ec43187b704bd3dce17283ce90a71dd43d181ec8f0f214c3c3478f8f1e218c3f84f718a3e109c225481b90b6206a77cc22705111f1e03487c70eed1e7e0788ef903ca1e3c431879e9e2b126c78a47a58fca1e92045c05f01153dbe1cd81e89e933d2418a87bd0f2604827b6c3cb05d21a0c3b04f6b84e628e27b4c5590bb13d9e213852d08953d9634f831e9ec70f7c32447c5804601ba3dcc7c510ca1ee412f4f61860e0f3a7afc507097d086e160821a9e9310347a44f5d9ce620ea77cc40b1df13d6e298844e9eb304040294f5784e62902081c10305d13d5613c825e9ea700dc0444f518d4e0c7a3bcc7e50ef11e8e42287a28f8f20ac3e38f4a9e9f21944104f4d906e216c43b4f4b84760a8a7a4c31504c13d1e24d84fc9e8b19a43714f3f80ba3cfa7a1c06101321baa7a0c05f1e7f00dc0434f3d8132129c0984f3b9e5a204279cc13d1e4a024477b4793908a1e4a79bc5131bf91b1636286d10c913cd635b81611e67176c798ce4500d10f2e1dc83cb05d10efe1df82e89e5f10dc6e14f2d90561f1a795c3f51b953ca600a8009086201d2793c251020a015a792c14f00c93c8e02a805306160432790c1b1036a0ba278fc06b1e3b39142ec48419056210278dc41f09f513ae351873d09d61bea78cc0e309111f361c687cc9e2f0d1c1674ed78d221c2437749cb817226fe18082d092f30184788497592ea25e44e58723137d158e13f8562921718a422741cf85c20b740e749079dae22ca47ec8fd12161c7c4834f158a461352404c80908213c4e3bc87e510253c461c5831c8edb214c3b64f0b834622024bec42109fa3c2c27c487192fa21c2787c86510793c361878e609e17018402f838501ce0712780c5bb1e013c261c3873f07ad3c1e2598d82938f1c1c38d89c6939f273c38489be9e0b045c18b4f0390e621c2780c30d0d0d3bfe24c81a3023d3bf617283d69df707fc1ea4ef98122047a3f9c8650fe53bde08f8e490edd3bd622a848a9de71de43f287fa9de3001c00a820d06aa03123f6c7ed0fde21ba777c88103ae21e249dc0a705891f5643987d4925324a449d4edb90fa3b6c4404e9f8b623baa1a4c06106923a7a776c89911661c4c45d492992521c4c49b4eeb845615e2774c55b0c91072e0e582c49dcf0c3475a478b8f160b12772c5b90d0d3b8e1c283d69dc30c3432f85bb0d0d205e3288e390cfa25f440b4edf82be3062769c38d1da53b7634c86fa9db7074c44c481590d6205276cc06100ba07fc1a9818c93870d5417e866b05a125f6439885492eb25f438f871b12e925f64e1872912f91ece17c87b29daf22dc38f88989dab018402f84f3038d3b4e0308ed18d4a0c92767c5f10dcd3b3605484b5022e32c275fc7eb10b3216c42c484d80c23afa3d9c2430cfa1ecc426885c9d970bf4168492d86aa0d74494872b1259072e3e58856838f071c17281ca9d93051c6084ec783ce3b163b88ec390ca1e82654cca90296332a760c66b0dc91da63b487ec98c334dc630813d1ad91e3642d878c9d7f0e0418e4ebd8cc23ae416f86869d77199418186868f1703dc3e5878a9d7315042bc47cb90d61f2a3e6c6a50dfd1dae3b587cd05b51ec642d87b0906b21cc41a4eb7846615ea75ac65f0d0d212e426884a994f055c6534eb38cde0b4a758c7e707453abe1c887009d5b052c09e8cba9d571a943244ea98b92176a753c873102d0a3634c86fc85170a2c171828c9d4b05f41064ea3815a1fdc3c4c8450f113a8622a84748dd7128409846e78dd618f43734e9f8d3e0c8a74ec0df1d3711542444e998cc23a0a72bc6430ac115a633486e88ac70dcc1d582db1cae1f9a1ecc22f0a9215da089c5630c7e15a2085c11305c2042a1eac3d905ba0f5274bcb7b17221ca45c94b9d96fa2e743868b9e966f2cdc3898b529d2b1d04749c3870dfd3a460bc8e8f80ba009c03743c987920edc1744e8d907e1fd642987f49d1710bc013818700dd3a26184868c87e30f6c1f84e87861a1a3212dc25b05ca1c0223cc3050616082a239c4730c8211e2742c63d0c8a11c212dc4890c8a1bea12bc25705be096a741c30d0d153a0605f84749cff0c3c346408980be022273ec6610d0939ee07384f70726122432286fe853f0a7c73cc77110ca1f1273bc05f010e022402a805301ce0e3c1858e369ceb181c71e4e4380ba390a739c8630f6d39c603484bf1cdf1dd4736c845104939ae01a843d00fd1efe33386488ecf1d9c3df47658eca1fd2734c627089d1eae41587aa9ccf391c12f4e6590ca1ee2723ce470f71398e30f85f89cc3197c3444e5f847a155410b4e5d849e01523d4c2170f521d963b2877300cd396e2e485d89cb30b6c3e48e5790e61f3272ac3f91b95394e3db88630edd39462a88e0c9c9f00d404040b787261a6405b4e4d881a097a725c76f0ef7218c3bd40ff81fe0ba2724c8630f1d391e432877c9c8b210441587769c8710ac0384e418ee638fe42987a89c7b154c2ec4e3b8966195c35e4831906620c271cc45308f902de27987330dfd02ce05980b7004138de11582e89c6b0e3435283209c670c1c0fd810c9c630dd40ed83aa9c5f08cc2be45999c5e2e6c2cc8b249c5f16042c38b269c5b08ac2bb4e2b81be1222123c24d048e0ba2714c2eb06520e92713c53f0ad9) (q (ReplayFast.packedGroup 6 0x210a722ce4500cd3fa60488fe8a1131dec3e150878a421352842c43f0342020a841c57305d14206180810ca0ff003c02b507d894e0732404c785101121160df8844a0f719bc16750798f7638fc10b503984f240e2190c69f064141de07680ca8383070404350758002012a839c55907c541c62e487d0a0df17243ff506d83863cfa835c4e708f60fba834c5c904bd419e09a90270261419601e83f110a20fba831c42f02ea01ba830c6b10a2a130a82fc2f10cf11ec63d88242a0bb0b9c144503fa07e1baa82dc09110314166352838d871a1bf282bc38b026941560df8f3ea0a7201435d43ed84d201c2022c0450aee0fb27a8c1bf094e021c0458425001e0a147a881369eef3ddc02950518336040a2a4c22f0a920842827c1991d594136073848c84a30924128504b8b9239d27d9c0871f660222824c389063d11b6236900aa08f07040e182e89f670e3c7d9504588ba122a7f3c5091fcd410e0b89041813204d281fc1bd207b10947a88134a077126c2675039833202327d3c2dd039120660ce88158932047a23ec1bd1f4d11ae229847d08d6205440c5037820a3ec281ac08f01591ebe3b587af04853fde2e48ff704c540ce3d18780a06303f4174502d887e40b2817c091015940b60d0807ea05700d421e819b027a3ebe7d7807ea05310b436c846f09ad409e1c58f64a04b0c040885023804601ba810c43104d201ca80fcef31f694076032901b8f121dd2067c665019d40668068e4ea02f10fc0d18082a02b031433880c69f171a7c7c55013836e3d02808c52f09a9403e17f82cea01b1df43b88066a0171734804c5cb0c91401e06280c70ce20b3a802c66f05a9400e04881431dfd086e23183e104360322800c49f0c92173421240cf86061a22064c0cf001203227cdc6d90d8e127c7cd86489fff06ac7e24ffd87123d927fdc86500a13fe636686489f5f3ebc3be4ff79ce63efa7fac7610ebe1a643814ff3871a1a943814ee98aba3ba273bc27b1c9d39367268e769fe3394c12f4fef810e00fc1744fed9c7e1dcc0354feb8a9a17e27f4c49910121e5c08f4fe7892212f207fc10701fd1fee3fd87798ef201927f2c07902391e3e3c788008f6f15643db85dc9fc700f402948018122051c08f44118ab202442e48411101220043c987ad0fea047c10c80a907c53f863548f8a9fbf038407280209fbb1dec03f4fdb8f261e0403f4fd9863e3d94322863d08ea135a7ebc6b10c16177a2eac5d509811e3e3c78fb49fab003c02945db8d62182c2ed4fd39cca17247e8c27b04bd3f3e3378fcd86020b3a7e3cfc704bd3f2e2ec8e8d1f693f262ac825f1eba17627e3c7c110113f160b28eac9f87093c15e4fc1874e1f5c3f44fbf8ede01a27dec285063d3eee24b81209f7305740354fb7881e12fa7dac46707c53cbe3e788769e4f12443e84ef1892e1f42756c09902613a0624c8ef6820700b403f40fb81f6040a73bc02d010109862e482609c531fb435e49cf808602324e3c5c904f60982439c6a5071a0c7a435c1a31dfe21a6000807e90cb091412582e890c7010c043485b805a1dbc3bd808090a300dc73b479f82761e7a427c17b1de120ce0128f269057271c4e7482982863ab23f7c6711d011f961b88e28886b10d479747dd8fde1f723dac7ef0f6918ee42d863a8f9f216c3e747e38fca1f8a3e0c7e50f811eb63f287ac8f2f1f943cb47858fca1e123ffc8650ffd1e9e43287a6903b20cc40e47fd90661ff23ccc8330f31201e435884e900b21ac43447d790d61f5a3cdc8730f351f8641587e08fa3218c3e8400390c6000a401c863105118ee428863a882320142084801900610423ffc80108211f4e40384108fa31ffc20842db8fa60b6a3e7c7d105b51d8e3e782da80071d8c0014fa580c2017c0e34f1982ce01bc20a81309c9f10f47274ed786fa3b5a772c45d1e313af61868ee48b5716ac75e46eb80c21baa099c061026504be030812e826b018409a413780c204da1f6c3db07d9023602f808c82630184098446187ba1182039c05d00e501d602e807480db017403643f387b60fca1f7c3db07dd021e02f808680e30174038406f80ba01ba770c7431dc13a662dc8e989d1701747454ef78286024477b806a893f127c7d24fb385060ba278fc5c91e3d3ec601c803b05d11f1602e842f03021f127d7c77100c9016e127805980b2001402d4fad8cce1b8a7d5c6b7097d3d262058f489f530bfc0624fa783760ba27d2c49d0c913e8e0c989e884a309441744ec38ece1e523c8c8650f21208676188209f4317042df85410af93e7e33f87609ef3017c25381bf1ef130866a48c211826050461b4d499a9204f40ab8d169a9335240a58d048ee321943b84f9d87421ac45404f9b87ba109279ec3a11b5521160308f3c904b209442287f69f33126c2684f799ef204c260dcf9918be053460d4f998292058469a4f978d461bfa7cac6b70bb5090612080671cf20a8a7c9c46719dd3e4673c82a09f1f00dc01280509f1b3d9426a4f7f870a3dfc0e64f73860e3dcc0844f8b87160c82608cc1102aa04fc0ac8c1898233e2c0b0814d18213e2e61381491a153e2635a8dfa9f0f10ac2274f85950629ec3888a7e9f0709bc7214f818a2a12fa7bfc2e1079d3df63d181e49ef70e6c150483790b620da427c84f0c753de600780868f3b20cc3ce47df9c92) (ReplayFast.packedGroup 6 0x305c47e8d091e1602e48d08d1502aa21f28d0c06100ba305c47e8d091e1602e48d091ab9a52055c43e51a180c23c2c47e8d0900be31c405c80bf0842106428f84d71a560d740d088f891fb3c2c05c80bf00c201748d488fd182e34a443e889d02c212e468a91ab116d23f678580bf017246a402e91a118a646b40a68c3511fa22041048117067e225247ecf0b00ba468405f80b92352314c8d6814d186a0b2c02f8bff060214c4293820118ba1a2462a81a311fa46be1ae88f8a35b3c2c05c887ca3433c2c05f80b923523c2c05c91a0a353108420c91a78a5a13428d0c87d111222040a4814b022e36841a38894a03b050c0a58ce89ac304f40cd88d2992b358463d819d192935860d1819b1ac13c2e180806100ba407460b8f0b05a230d431e831506462252785d1a700ba018480e8c1718160b0407691a1084210648d48139028e314c8d58f1509aa31540fb8f0aa3570d7444451a991120d6c43e51a780ba018480e8c17058203b48d08301021a309406d819b11014076030901d1a61469636f85faa347119c694493780c2108420c84d50cd60d7436b8d33125b1a244968936a03b0b04076901d19dd4686030805d00be31a45ff8c71203b02440a1901d015544861809120a33f3afc33d49918ab23c7a471c8e3096a12dc4c848e391c612cc47a519d87b60f7489e519b914e22940104f1983563c648ccc00f010d03961c7805300aa03947bb8105044e0ba28cbc05501ca09428cac6f9037213f28c9ce7f1d0e01623c2c78509cd46461ab83d4a31f05d403a46dd8dba19228c5c49b2315463602183f0a317147c27e518982da3a3a3cfc14503360e6c078879ea26f10fc89b479f8f3e07948198102a30f10ac74851858a2611127c6cf8d0269460e3618648a303149c225517f86020b328bec211004145ee01e8054a2f303b40f64f759eea12fa8bbc41d0041067e018819f00fd45d604c8fc509521bac8b9d01508e2031a1ecc01107b20fc28b8c03d07e11e16416878500fd45be0118e42853f0a7c034516d82fe09940364123862a0534091516b885e05d4811516985fe0b328b3c1591edd45960b78844810309ec0405163a1ca3ee28b0c50522bf10dc222509f882a427a2b7c301017e043a29fc53f0add457630f84290899456e2e483150fa61d9c8705159886209ac039506b892e050408f4fab82b214242488faa907b18342e48445107a1762015c49110061dec284902d034200ac83544bb904a12ea8abc0e70911455631f8476a2a710ac225515180a60fbc06f8f228ef31de4413514f894e120c04e8460889310a429286230891441e0db88629c731b542fb42d9a20e01a207cc0d71c7103d607c82d901e94536178867aa29710ac811509d82ea42728a4c86b0edd451e0a4886aa28b138c235514387b610928a0c04307dd44fe18383d2a27b037c245513b85ca0b740884e739ce6097289cc9d513da029c4f94eff81223bfa89bc1a3020544d64f983e113ed44ce54283e1152544c6328867aa25f131433486e0a25b13cc1c987009f3f10bc0c5807496770fc42454b2f9b8e0fd46f24b2d8d9e3e7a595c18306d12ca65948b3b165a0ca459a4b2996522cbc1978b2a96530cb419a8b289b6f0fe42018db697df371c1fc8beea257137c2355121817e448206cc0dd01b20082894c183224f1b5c269486b9c921dec21f886aa24b156c24f51238f261dd403551218ce20b4a88fc6cf0cda134a03ec02d00f9447621c8082a0bf194c82f4af58b222bd288dc7d510cd44662c585a10b4a2c921fdc3fb080f101c1ff8bde880f36dc1fdc3fb080e2f6288bc2a12112393a88ac77b1c9d444e88991150b4a165c5905115a2262c9c2cf8b98a22716842d3859b163d44463068444a21f00b47eecfdd0edd44360df8f40a06b03b481a510b8046014a884c15d1f72441e73784bc89b300f41f744d389a6105426c5105871e0a22881c42b00dd440609e8068a1ff10ac22640e581ca036c0294f51837e3d440098086a1fb008c1f650fb8316099403950f98616096287bc3c1057543d625381af09f5200624b8800a1e7209426050f18fc6209a877c797104d43b60808025076a0f041e390071f62025c7fd50eb8356021a874c1ab1e81439e2188e8ea1cb3c4c22250e3858e0312870c5c904c5437e0a58064a1bb119c0ae80650ede1dcc3ba87d10fea39b486dc5d507c50fb621883eca1b318f434445ff8c9e19da2fbc5f7082e17fa86bc3f507f22f7a86ac2330aed434e02485a70f65434625381329d2b13bc74a86451c551a76010822d05d11a6e34d869d0849433e1be86eea19b06d404550cb8ebe1d7432f8e82a193109c296844ea18f194c33e50c58d2a0c5a861c65709721af2860c043011142fe34886eea17b1cc41c8828ca1771c3485cc377074d42de31e864109de122417286fea16b0dd41d349cb86be272a859c37521631c7c17b867b1d7e0e9a857c61f215b10a42244f5f89223d7a404c1a30932202403f50ab893610923d8c7b110d942a61c98702a14f118480450a58b861ab42fd50a388c2402a850cf1b09f20e4c37e5057a0ae3ab284fc41f0bf1427625084d0a13719e475f83a4a133009c0c38074a12f055c032509583024082849c4a1026940262ff85f90d364022848c6d30a5e1354847c41f0be942361e682bea117066c03f47ad8f5a))) (q (ReplayFast.packedGroup 6 0xb6423180a7019633ba427c0611a62017c64c805d18b600bc003801503363ce40f3907719dd20ae78186ee805f01740178c5a8f9f019c77990728f1b390410c468b8c9a42c22b1c6d709a911ae173829087571a5437843a7834234aa1a4d19f07550d1e17f8eb285eb1a5427086f081ef199407b4031806200cc3e741cf8ede1dec3bb87671c99046603081191b520c546984119a1c2383a07bc3030d1502de1818665059d00be017887d11120d6c05b806101ee0c5444a831d06460b7431e82ce81ef00bc43e888906b636a207ac279057902de030805f18e200bc1a48017000e003400a887910fa22241ad8d15016e03d444c80f7116e19ac264919b03c634240be82d481ef21e417a8061065a22547698979063a0e2445d8eef1102223438680d304f6158a07ac0b700c200bc43e888906b63454160839701ee227403487770eea1f843d180f5067903de33880c31d9503d635682fd072e12bc43e835b069221e402f806118e2108420c84630cae133c2818ed903fe028468481e901a60684695846b0a42228477d8d3309de0acc41586650d1102de030802f10fa22241ad8d150582017400b8007001a00540ca8d290326030c44e80690eee1f8405b839703fe0cf4259919a816f00bc43e806100ba0d6c0ca80c3113a064c6948d15113202dc45b84b30d6a0cb44528d33112a07cc2948ed3063a0c8c4408d2b11760b9432284e30912228205bc34910f2226417a802f10fa018402e835b032a030c44e8007001a02dc17f830300a22214459827504da2ee411f86510cfa17442f8829310ba22bc42587290c3102de335802f10fa0d6c167402f869201840038015027202dc0e7802f1a5205740b08caf1a2a4054163887911120d741a88347116e213c44c88950d120bd41b886930e0a3f0418b402f816e052c80e81491b420b1c0038349002a04e480a814300c2073c43c888906ba0d441a3884f1132225434482f506e2046438283a70fd6019c3c6876f01ee03d4017800291a7073c684814b1abd073e09e81571a5102de05b8061039e235c47140b791a601840e788e3058e02dc33881390842106446f893709aa04f41ae86d7125a35a246fc8d300c2073c47182c711c202dc338805f098a237c68488e91f4a325444048e98a421a2442748df839e04e4030805f1db604f40e3851f11bd238e4708d15027a351a470c149109b055468441cf816e19c409c834900c2017c0e8884d041a080c262852d0a4614bc46f81cf0d1205244838dab109f226445b8889116619341a390b106e22252426c8d302720d242108419000e005417e884d09aa213c803484d909a14b40fc88e111bd213619f884c91bf0d240308007001a348c20180531771234e05b86710692234c76588d786a22222469c0610d5e04e402f820d04061314291852f039e1a244698143120e34ca469c90719e102de09c8349084210640308007002a031c26b866b138602dc357c6af027a050c65c46af995e053c68440b78272106421084d709a2005400380c700c2017c10185230a5e02dc0e786890d5e050c7768d328d5f3bb467843498d5e46b402e8061182e3c2c05c80bf084210644698c35062a053444a8c530692135a469cf0b111202fc44e86af235a01740308c1706ba235c45b84b918a51abe78580b90d5e237c43e46af91a61abc78580611a46342408084031771237e0a588d30d5e3c2c46b88de91c3225408b888091bf377c6af810108062fa246bc8d31e1602e405f83010842106426884d70cd60d2416786d706aa0d743448927022e23e405b81f7125235a2469d1ad03a21abc78580b9017e108420c806100ba003446b8c47182e04fc0a083f5186a314c61f84d109ae0fbc36b8f0d06aa0d7429d88d318b9235e78580bf083246b40e886af01720c042108061001a04f40aa81571a46345469483f5126e135c68e86d71e1a0d541ae83ef0a7634cc469c4ef12511abe78580b9017e018402e805f0d5e235c60b88df038e342446991aa91bf018446b86af1e1602e405f8017000e003400a91a903ee46b44708d2891af1abc78580b9017e017400b8007001a005446b91ad11be30948d481f718a6238644e84b52335237e8d688d70d5e3c2c05c80bf0832052c46f81f70895237e030805f038e234c6af48d79e1602e446b813d10f9235e02e8c5a91a7108420c851f09a11abe78580b9017e108420c805d00be468435788d717fe066c469813f028230d462991af09ad235e35788fd2342238c78580b90602017c09e8d6111a6325428f85251926326c46f88f50d6a320c165868911e21c7c46b48df9e1602e402f834911be0c548d98c828d5f23f48d088e31e1602e405f84210832017402f8c250d5e05240a58d471abe147c26b8c95235d1abe47e91a111c63c2c05c830100be234c64a851f0a4a357c6b488e911ea1ad43578d4705961a2447890b311af235c1a888e091d33c2c05c91b491c73c2c05c80bf0842106402e84d1236230946af814b11d2238c8dac34911be0c546a391b386ba235a8d8c4210832134402e805f23622ffc629819b0282234a8d8c4210832134402f813d1ac223a44698c9303b614544718c9511c246c464d51a191fa3c2c05c80bf08421064030805d182e34248d084d11a52055c47488d30a12076c28a88e31a56238469991b18e6a13f28d0c06100ba) (q (ReplayFast.packedGroup 6 0x14ea8adc49922b5476e5e387f8a3b315645e3505d85ca41723dbc5c90f6d475e17f835b059947560c2806ca3a70b8c0e451d182de04d28e7c0db05d13dbe0a88f6ea39b1fe43b39068a333125c8ad4f5d9eba41a2841c83321060fc28c7c38905112f1e42085c9178e396a626c1bf233204da5ebcee500412f1e3b387ab042e0a5c12f485190a231345e38db721ae2f5a8a6c7ad0bb944164208fd68fc71f8c421409b81b6026c3754fe7885e463a5e3cbc7189a311a7e4c5c91f9139d61d0850f03d1378e1fa8c3e989b0fd42018851189a2f626dcc4a109ad31365e383f510a230fa625c8410bb9139e0ce849909cd1f0e1cd8315054239cc3e147638fae1d8a621c15308ce3f9a099c4a1026530f6253914c90a3214402183f10ae630be431910521812f8e2008be187ea3712428c85117c630bc5e38407880e36e41fc8be0985f312c1fb8c3c97c7100c20083f517b6310c5e3c03700463cfc0728f5290a3010c1f783f1239a30bc4288de3080a2f8c73a8bc6985f31346258c2f1ceb172473a87ad1cbd4736201840117da010c1f883ef10a2315a8e5c173039147260b688f885470e8415151a9a352100c2008bec97f3100462b4be397c610045fc50438942410a8e3c5151a170e7c0f44ca782aa056c65b48299052329c0a7815d1a15329e4148ca7196135260318c111a91064e0cb914d032547160a587792389070601f81c0a38b125c0a584bea3870f041b651c1882a107c2fd4dad80823eca665c2850115211609c8155029e35246d68845199546fe6a781611ae146f614281b5011946ee1258058a37343041428283049646de07f8058849b0f1c12682bea36b099c8d9c6df0bed092e860828510c600dc12583f107de039c71b51b184ce3f92800c42d200146be21685f5083e133a8d6c437235712643e851a99bc610145ef51a58932067409051a1806e009472e421584ba0a5c10a519f837e021a7f6cfed1cbd465619283890111413e0b7904ea30b00dc765515f8a1a457a8bac40d04c545468728064a29b026409b4fef8c7a190c2b24f219e423fba894c53b09a9443e07382e8a1f70d94093836c9e2b10b436f81831e29431e3338564a18b036c08650b38a9a1ab42fb50b182ca45d2404c43f10112146011885091e33b74478489d85362272848c42d212142762158f5a8247125c091509b8a524652446c71b11193b6e2188eda924f0e1449350998b02235a03cc37700f10eae1bd83aaa0ef14bc894505b885e43ea81fc42b00e540be17890c6a03f0dec862501d83860e44046501b885e4262440c35511013ff63a28f0c939719ac4e54ef581be3bd275ec6611d793fee5538a830e3e2aa27f2c42d23493f861e082be9f83036c0e64fbd8a4e35827d2c4a102d613527bbc6df1de13d8e24884e69eb300f47654f438ede200c274411980b618b4127811908a138b62a085ad1c593c4e80f8fb89e1714442224efb88ce41ca779c1711e8502ae80d80aa9de312840bb84d69ddf05a418c81ad025d3bb60d784a702d204c276dc26b00e13b6624891089dab147c2274ed38852189c2264ecb804a3d62734cf41220a3d4a729c30f0d1139368c28f13212d3906011803d22a1389e7e9880c9ac310a47344d05816a0082641c02d205930d624884be984b1094610c3dd1ec5305e0ba84a1085601748818009001640fa5ffc13b20b52ee6078813b205d270e3318684937f124421d87d092fb12ac0458fbd11f125e6217909c825b04b47f04785834210fc28484910f0901fe21f807e926f009c03a492d8c5a1142494c1f700a5249e0fa913e920f0d347fe48fd886201d247cc099025d23d606f810c91e31c043e6838706d123a668281a31a95238e34986bc8d77195434985d70d7523866088c2081f3137c07c48df8ce202fc4df48d78446389a45dc42112fa07d427e48b785f219e2459c2fb22610bd61bd82f4915f017c14548a59ca641a2450c86d10b219ea44ec2f30b46194c394909a8487012412148999e063b5a44ac389050d223632685a30cf10b1632c82c4911316ec743488185fa21f633582ce90f31d1c1848e60909f02e408641b38172063208dc6532299046610082be80f71a4c18b40798e1a005634886f0801b0d9c003c3890649000e02e8c5b00c234c4001813d1ace050c67780150272001c01780c502022fc40a58dfd1ace100c7b38de680070184698805f1932017462d8003000201ac3b78e49001a222444682671b520c547f28e72801b017462d8e0f00c234c4001806b0ede172402f8c990eee1d9c834807900f63bc46fe811910f22fc4003800d10fa22040c181891eed000e43c8bf1109e140c0308d3100be326402e8c5b083201ac3b7877b10d6381444680031ace066c03f84391131000e003800d10fa000c44081ef036606e47fd40038842066427e8ed3112a046c00148998896379a446c05f1932362c145827b111921e6427850310f222462018de690f31064225484f80c234c402f8c9910f2359c0cd805d18b6229443e88811f4a3b5445d8069109e1dd46fe87a3099214840f488b70e1a384a442d10f00c9213e02e8c5b00c234c424b88791ace425c16c877508c61e8c427487990f2229443e81f3110121e600b8007001a00548cd805f1932018469881a31c0a017462d802f000e00542918dfd092e224443e81fd10f2) (ReplayFast.packedGroup 6 0xafa266cb2f04f2180415382ad114a355c2f384cd00d61dcc3fa9230914b0fd46688d51029e26422f3cb2f1aae026c691813d0be5026e0bb809b0dd6043418090fb0d5a1eda266c14f02ae337a0c6d2171e3e3562096c037049e0154005800900b2468466b806300be179c45288632182450413a838f01b60434183830f06020afc31591dd031a065c21986e70259063666b88a510c6450401b80632342093c02c85e704ea036c0868307057e18ac8ee8e7b06020c3c02a800b00be35240c68127025213340df8b369a93477406d8d49037e1abc4f44d4989123a7432086450dc6134a266c4cd0d361094371863f0b9d329e8728066914b179c12780592342335c0318037114a023470f862b124e0ade13a82b6914b179c59791a119ae09e49248ca70be72294035412d825a3d442f9412d84ea0724380903d025a2cde5948dab1b3e352c59b8b4e8be735244f445e7806e093c02a800b00b2468466b805f1c2e218c8a080db0c420434183830f057e17042f385f3084a116c27a84889c3f00dc70f4e178c42093c02c91a119ae00dc70b8e1f811a0af406d83070219385e8d08cd7049e188401b8059050637367d0830f1a3f043406d808699fb37042338cd099af335c6e68cd701ea00dc67e8d1f00b618847e1803719ae347c02d91bd24a937362bf840124ad347e8dc8be099fb46e45974cd7806e3b2c80980f51e823b4c874922303323d9c8dc8cfd07ee335c6e68d1f0aaa1e3a67ece1f19fa34f470b84911ded0486090840f04c541f683e8134a4f3119c6fd506b8a4e0822434c19b10d241aa72bc63d1cad49de1c78208a4e30b9c16f810c813b027423a42318d3a08c417442b985720b7c9385275829621aa939c5171c0d49c616e82909a9736ac28b850b1a9549be127862104ce3f823bcc1610ef249b635a8f5e9ecb10b48218ef307163d92637c19d18dd3d968da831f1eca17342fa4e3984ce38e2935c41f09ad3e6628f8f98a14f02640b280c4a13f427c85352698d8219228d9c621236540de0128055206e0162933c30f02194996361875c994f329c6cf52638a4a1142930c3c3057d497e316844c847f08fc10b525d884e1132813cef32086409c6dc4ed5884e3b52865c6b3073e0cf25fdc6ed1f0a1c4c38c8a9697b710041fa840317b52f765ee8dbf07f22f9a5eec3f508062f725f9cbf317f60fdc5ee4bf3880a2fca83cc55920f241a27fac16904053a0e7fa90cb1d0618f4381525b895a109292ccf1319b1495e8dc8dbca4ab0a0c07f46038c0637c2929cbe924a30fe46e0524b9bce49261fa8dc89b8737841fa8dc2a1af379c6dbc40317e12f6686b8db717b12fae2018bea9f873f0c0fa808ca44718b47a0805b03ee11425f9c3f91bb1224672a8bf281eb224407a8e129f9737e41fb8dc08fef1fdc7e583f717b13f2e5f687f7880a0fe46e240f581ea1fdc3018e0a8fef1fdc7e584510a5a37f4358924a9c8b39142ef4fcba49203d4300925117e2488c6e4803d1d9615647e58ceea4a31fdc927cf671bf949369118dc8a4973914754524981ea3c762028e0a897712ec83940f58fee18b407a4c35887e1f4207ac7f708a2149c296850300ce1dd473680f51b521acc6fe8e0502c230d207ac3c100ce1ddc3b387ab0ab203d23fbcde71122156470985c900ce182478e47898fee1e2405852478ace16f2922ce6d0981490e32286e0a48314b421384d4a47f1054226523d86ce09d207ad06901ea085a91dc10100b5093613a824c9123224470584012472379a5f0cbe11b7948e63179228a46f100464b5231a0e633766ef846719b922461e688910c5648c47e1489191222fc27f8cff100cd48d6645923387ea321a918c279245d3c9e21f8f26a45f22940334ea582023a92915d22d0cce1702448d22b112148b62e085bf0a82159a739c315029239cc7df40f5847203d2915c62b245314c422850db8826113a7e5c15d08ce3f2c86d8fb8a44f055c7c050db881e1dd473687730fea436a7c0c6b11f014896250817709a9488e1fb8e0aa4430e5c0f6521f804a487601b8f5301cb03947a0521b884e14ac4854db982e236e281dc4270a3e40ea428c8511b15485e2ac8d5890a3214490b92131bc948661fc8dc6a42f214470780670eee210430692158ab2396a909c06723b21dda908c5551c11483e2008e08a24f0624893413382d604ca103c3c502d2081a8efc09723bd0d161a28f64a24705f42694f3382ba1ac47994dbd9b7a37c240cc13d22462062670c3a103d907ae28783a103d532b60a7813d19c206fc6564dbd87ee36f240cc13d1031483643886eea4170bf417452098b6218ca428c8511bcd481e2ac878f892e1e3a902c04307e248068608233185d47fe23190729e3347fc78c4851a4022142832c02320c9480620192012407008c5f8520188060fd45f890651b9143be8fe90ef10013d8e23d81991ec547fe00290eaa3fb125c2338147097947ee32291f989161402428c851080610041fa8ba518ae30fc0dac03707e2218c2b981b5036246de12891b6a3ef1cd414651f591be0b4433584d2a3e7089c12a51f187060a22746ce8d0bb947be35684d2a3db03c466e51eb8eaa0f528f4c3870e0141be837880ca3cf1a9c19151e5827e0c548d251e388ce357a8f0cd5f0d6e351a8efc0990391421e24d9086a08305b482051dd89e2)))) (q (q (ReplayFast.packedGroup 6 0x1c7c5d04409871e443a1f2c11923e645c4119803d07de3d6421484270856041c1f284090a62149c47a80ff1c560e24320864505a61b8491e440984661144153828f070649da1f2c1fd08a20a9c14542919bfe119c678425b9b06119c6614119a3e600f41f79171082a0a4412d82e505ba0e0c1c7839107120f940fe84fd1c56191c86a811905150f9601e83ef1eb210a4213842b082a014c10580090a62149c09b8489032a190432282d321f5096e14891f322e208cc12d81f303de114402c82ab051d096e14891f3084e3d64239803d07de45c41f284290882011c59c805908f214c40ff8527088e2abc08991930ffa096c2044aaf8466093c14747fd8ffa2d141f08b588ffb1ff45a183e116ad1ff63fe85a11c1910265a48b61155e2d6c5b282fb0cb6102223cc45108f216c48f14b39a2e208cc07f47fd8e1e1c5c59c44098b42102433e87fd10bd0a468f99171007a0fbc145811904660a442bb82e507060e3c323906b091147ce8b88233007a0fbc8098f41226606c4244864701fe016412890d48ff71fec1f14b5596aa163c5ac51e3855647ca8eec431211142c601290b09f8709ec7e180808a8f08cc2a3431b89560c6a763c14f1d8e3c92808c6d32021203e0d08505092212f440f88271cda1dec3d2880f010607a414c9160a3ab00f42a083f0a3a309ec91750d1826e0d2c0cb4193832643428a1c4a700c2450a8dec26b1f3d46ee3c8877b10d146e624b87d10ede437a8d5c1731ef13ede0c28e8e986f467c0df8c4d0082463c0454b93837e13f25c2d0970eee1dd44208e6d0bb6103c9134b7b90c6112c278914080d301a43bb8775108239b47db85dc95f70c2433087530d1123d6100830711e92b9657d8af90e222b925bbcb7b170a2ddc38b8b92970b1c543968b8496f71ca4393870f16f5304e2838c5281bb036c06e8086980f30dc6038147182545f68be8dff0a0a37a28d2c707150146865fd8a9aa2fb141c2858dde9bc3381c6f085111bed44ce044838f010d44960bc902288bb1174071809e80ff00b403f4a2b8cc61a2250eca2b14420a6450e47c18f82098a886c38707021aaa87dc6e106c9047e3c8811ea1ef10c474850e582fe4562862c09b10a142260b39022a013099c87b4ed98a0a3b627fbc48922813fd61388a409fb309ec52a4fc9809e01340104fc3a1120a727d9c02d01012996011807094b7008c76d481b8736226a40cc27b1f911a5e11d8a1a89cf08ec51043fd9c8e41a20ceca5b14ca0cbc5404095881e1302049c499033a143421b8819027a025404980650ede1dd43b88e49100646ac3d1880d234a139c274869703d2457c1b887170dde0ff443b881b08fd31362538c4c9ea319644714f2f84d623f277bc42d20121b642fb4ecb80860f6c02f914107e23b942b9917c9d3b15748004bd780860f6c02f914107b22f5a1e4c62b090a120c2b8857307910c6e04c831b23a13a6e3628e7b8ec21d7434186f905d10f261e48521165a192437a92649c3f3a6c26b45478a8e15da70bc55d2249338e0138ce29bdf10bc0ba906309420024098813507163f626ebc30123e937360df808c9b7b129c0df84fa84c310b413047e382a20b0c35987e29b770c4c7fb4db3833a3a026acc4a7037e04c261ec1bf1879355e04c91d09a971adc6d547e3a1961f8c2ef4d3d8c5a43fa416cd3d062a36ca1ccc3991e5d1e5e5ff84e70f2e20b26a4c5170889348e02882df2189085e2cb85a5042d037e06f848c9a3f03fc02d4d07858608623c6c15b05861e340354ce384ca475266bc7ab042d092e761811c8137026c011803700aa092c8b782a51ea5092e04d8023006e0154127824b195932e665c8def07ee36ea65cc3f50802375a04dc09b18b532de61f83f718ad32b66de840117c132a68bf8058966f30e409f8c28932317ec2fb85cb0ac922960a18d16908b43ec0c747b783563fd236ecca902920584658432584ce0c92357d1e3197118860ab88448be7036c0e444cd826e04c40b4831e8777191c2bb43258c4a4982130c6df2449026e66b921f01363b4c66b826102263d4c1418f4100c600dc19283f71b92092c8dd914122e2036c2bb8fb30c8e0c3c2449113221a13c415386af0896109c0c789e8864b335c04d82611ea609e47698d631c1233ac0a785f284c33d4c1418ed31e824684127862d00b2114406d92671f4248b48a08641031b13c4244409b813610046f3409b8136382a096c6d72449026e66b80372342093c02c812d0136099c31082bf0776347a04dc12d049e016407691a119ae3d4c13c8285099a218c8a0819901b604341dd830f0602026c916922b0c8218f424481bf09e213dc192875b06ce04e403587770eea1d9c3d18de70dba359a04dc24f00b2468466b84cd10c6036c086812d077600dc1f88571033245047a9828504f2015400480ed0c0218ac15385a923ba026c0c686af04c201943bb87750ece1e8c36ec1e70a2e41a47084261932235920c6c1bf1d3a359c899850d24e5026e43180db021a0c04031809b0392136c241818d195a01ac4f487770ece37940c782610d960c4c1b246cb8d961b720c6ccb71a0e050c0c6409b81b6043418081bf21f6122435686410c8a1b840bb87b7013627a40a78ce28f6f1edc6ac44cd9ea60a0c127812d006e015400480592342335c2668dcc8bcf04dc09883430696) (q (ReplayFast.packedGroup 6 0x51476f43fb82b61b7212cc02f07f609622c5c7071b5516162c585850b3e166c592458b8b16163c2c98b208b172c742d38b968af315e42c58b950b422e5a2c5c58f0b162e622bcc5850b2e166c5cd425986020b3c31f80b720f645fc2bf8599055e09645aa85850b362d7212cc30104b201342bc83db1101166618080b720f6166488948818a9234122ccc2b30b322d642d38b128b33167c50d43fba2fe02f405c830120f602dc05a88df163e2204167863f07f63b0c608859905660b8c83e8ad715b6160c2ce8b1495b72d8c565833116652b5e1598ad70402448c1e68dab0aa6369c3138d9f15b614446d04adb962216745a74ad7a27e18947ea4ad395a62b5c3888adaa0fb16641598a3e98ef41f40974c11845e45221fdc2e30826106c20e84d7026a31dc15a82af10ca17d474783fb12623f54608887e87f70f6c10090db07f531de00f801318ee08dc156859898ef0f6c2bf8574963f0c041c09101059d166658f8599173231dc5cb5193897212dc4c25149846a341288dc4b9096e2a12034c6b700d13ab6682841b1d5a34a2141c0410506023288ac0b5017a237c682919b113e21fc888c4b51b41440631e831ea1f743a44fa84b313e543a64fe8a8b096a2a62563cac7159a12cc56250df97a2100c6cf4d05817a3412761c2291d85437634a8f03219d42c62488505155d3ea608090b096df01645ab8fa916dd3c6e20f85011e360e4429286fca17b310c0a988270f4a079a841c6b11ebd41ae725902ca0af40348165053a17a40ea429d09702ae214a713c4391c4e4442822c3f51b3140f66cf840107ea366a761c2250041389626284728de71c3c1be867910e21bca64ac6a10df531c62ac87fa8bf318742fc428f844e0a3a246c863010e00fc24643a7992a34241d38c709c3b194c82f905310ad17e62fc900b0d9a15742fb45f98bf217ec2ae855b24d1295e013903d14ae389435b8e8b20ae461c1f68ce3208a1acc761862f1c393b0e8358ec31bed41ae49b8dfe9d870c548f28ec321c1415e81e8a571c4a1adc745842b231234a2712c02707da3a2c52b903d1c4a37ea723ce4704b9389621586b5089a18bc7125045a3c2359281ec02707da338c6d38a5708563a2c6d086b11b564046317844c9fab154c6d34fbf8a8a08427c4c4f120993df6323864309593d4631789368f8317243e085dc9d8b14542878df687d718f41f5454b803e084432386430a96496a75fc0db09e6072263bc58d16412c7e63b8ebf163e160c5914ebf8b3a16445ca4c778b4616242ca8b1c91d323a463b4a5794ae3a2c671802707da1b9c31790fe87d7190c2b340e99dca00841f580e909193a76023811098d336ac18a8d3e94af31a4552842b14ae1132634c0270856390c67183ed016e298c69e8c69145e3096158844c94af009c72182a714ae10ac03782b1145e087c31683ed052630945318c698426044c54e4c25818602e454589e30ca2434a49bc5251f0d210e0c289368fdb0b8c16e82528f831f0442147ad8f5a396a363d1871ad1178e36385e30db230920dbc527036e070404587ed18d2122a015c43f02ae00aa740c13d10d61dbc8804e518856460271cc491087e4372711c45908ae04d249bc43104d624da65bd0df02964522634c64509460b6427e47ed89f613fc25282d88d771c8c19683a50fda1aea5a9d11b062d2d3617f887c969739447114409844e1022585c2ff05d10eb61c281f903990ea61d682d707512c265848da70d623682584c6b31f1124ce32981cb20bd248e1d28ebf20bd24464998911052e248a583cb0716962c242718b52960f2d3458384dd16152d3626f84e116992f4e11d823d17a53166216901098ab0cbc7a846038c12180a5edc2672365101e5ed84069827026482b4ba18c4a38e2446c2f91119038e0719044973b018481e4b8b8d4210925c4c23b0f512e1e8b8842b004611342d8917a97073b14032402b80563efa5bfc1ab10c52dce13d8ff096e3137c6d14b6f96ae401a5b2c03d2105202e40691bb10152d862ad8e9c8f033df43c04b5b8c5248a25abc0091fa92ce659c8b5716e61c8c5c54b578e121c5c5b84b39970e2dbc3868b88955f119c88449298536286a25dcf41006e24a2155c0cf01890a7e2338a888417321c1fb8c968233082c08381190852105414f82ab097618a459c8689155e38bc9234aaf8c8e190c5574b398c8218f4557d13d05b213e225dc20b02020464214842708562aba16cc3910df90aae213820b02020464214842b09760b648748f41033207bc59c8429084e10ac1558b571bee33a47408d2896af10ac2138429055611cc677815d08ce27ca25dc427085210ac3169239055612ec7e542d9884e10a4215827905b22ce63148aaf9f9632dc25dc47909760fdc92c44bb9e2633aa16cc2ab05b2370480c8c9285b30b6425d8e0285b3124425d8e1119da141c0ae927905b112ee2ac8f1319a233c46618c691fae445441d42ab98aa31746298c0b18b2124460986b108ce12ea14fc20b0c0210ac13c8239009a089c15588f5051e0e0c1c782090272362c14f8c5a91eb44cc14447fd8ab23c4a23cc5592421082e105805905563be21f2c46719d5082e1c1838f04150a967fd82a5173a11e43fe42a58e1e1c5c3848b8282330464215842907ca0164152827088f31ca438984788ffb1c3c3838b7e88f3) (ReplayFast.packedGroup 6 0xe1456b8b1f13ea1b7636e884d13dd196e100874d07a90b060a686030b2e06cc4fd40ab91be2c7c56b920b070a0534301859703660c0483d8753016e02ac56a8ab515e62b745778ae309c221c42cf40ab816e1d4c301859703660534905838515ae2c7c46f865b01562b4c160892793ce249c573465b8c9e196c570484f93de1b744fd884d8b3e27fa055c0b715ae165c528875304b22134055810104ee0f543ab861d1c150b064278b008157180c2cb81b311be1d4c269814d24160c0407682c1021a0ee4055484f93ca2ba42cf8afc815734cc62e8cf11bfe02440558fb8909b180c2cb81b311be134c0a6920b060204441dc90fb1bfd1d4e3018597036605349058ae515ae096458f8201109a0f54382875313d60c0446f836f20f629ac5498af315ba2bb45778ed710e2213a549ca9313f12a7645b88551e0642fa549c30106de41ec53589ff1dae21dc42c85ff13f529ae56c8b0115e22bf434a86ef10ee21642ff459f8e22167a528c14d0c06165c0d989e8943327f44ff870713f528365668ac5159e2b0c5608acb1572195c38390dd10aa22da438c6510cae2bf2427c8710ced06ce0fd81b28b2f165c4278a0d04023a2c6eb4a0d909e3a2c8404a0b85f244c2427c30110fa053456b8259109e0f540fd88df13e60f540fd820113fa033c4fa84b31bfe279e38e870b15fd213e30183cb0172213c8738259017a09bc03649e595d22adc2708b008b372b6c2cd48bb93ee27ec2ce89e6909f0c041e5810c817302e40c846038602180c0fd884e909b08048f546dd93ea279427089fe8c072c7c90583850c05167e33b84e390e20eaa0a6d20b070a2c7c180813909c608040a688f90219053627182010272053420b859f10990536180825909c608041ea87550e9a213409c920b0dba41ec47488bb029923a621885f48dbb138c100884d0dba09642e8826e917710bc811913a89c704e49058385163e138c45d88f911d221365058a0d109a307a506c13f029230aa505cd1b1a9e04f461d48e9963e482c1c288bb09c62b9456b88df06020edc50589cf20f623a20a6ca191b4e05640a68d0e91d304e426988f90b163a3c8738a0d143215644748a929433369c6b7813f1a7123a65358a11153a0cc40ea88e89417282c905838515ae0c041678641227a13fc26f8dc2941704e427183012296044245dc4e321011f0e13d87c289c7138c8bf45bd84f629422c5c139223643a2271cb1f15ae482c1c283b90b7a033c09c88f911be282c45d84ff233a28342c584e314322bac34d8ec095d704e453990e9022e34a250cc4b714320cc45388a918e3a37fa50cc4b71b56345c38e811714e1162e0678a69152e2a6c27e84a51d822a64198858a941b105427e4a0b827223e45058da31522439c8c386e7151e29a41988a989417137c71586410c8a1b945058a69150a283c54c811709720cc468b4a0b89c6138453a8aa9022e0cc468a44e39416285450c84b50e2237fa26fc4e309be286426e8a0c9523306c6d145bd8272237c18085bc89bf137c2708a9095cb09648f84abf810e0a1a55ec1f5070a0722547d17d1bc122060fa8880924f1c1c57548a5805e0082432c0b922fd1b7609c806d017a45fa1fdc3fb10ca1b740ae88a490cb0fec603460391f245fa2dec87d09a5167e747917e876f0c0443e425986020b3c1db82b3163e2a3c8bf80bd017201b412c88650b3e27a212cc3b70cde2a3c8bf80bd056602e403688df016a0ab412c8b1f0b7a180c61c8daf157a249c0fa88810c5e430481e4abd91f234640a591348c0716f41db862d21bd16f61db86650cde2a3c8bf80bd056602e403680b50c7a190415a8b1f060227a42cf920b157a2384301820103ea0f342de85730dfa44f427f8b0718352af647c81f51b5a2202301c3b7151e45fc12c80b90566180c4f44a8fa2fe19bc46f86650cd618fc1db82b50566096458f8301017a02e48218e8b09a608043aa913f05c627a455e85bd0afa45ec0884853882e49aa1dbc259163e237c1808fcd0cd61994337917f01720edc8218e8b226a134c1008abd0b82093c08843b79f9a19bc8bf80b90cca2a3c22883b7076a43b48d482470b81180e6fc8d2d029a36921dbca8f22fe02e405e8fcd0cde19943358259163e237c1808603076e20b643281108c071144493913f11f20e1c55f82af0b82214c134882d1576180c5a58ad490a744fc1c3839701da167c55d8852951f3f3433788df22fe02f405c8665163e2a3c2e082af048e2afe036859f22692a3e100917f06022a3c52b8111040221941db853c951f09641008fcd0cde237c8bf80b9016a2c7c18081110136220447c8abd22692196432903689c72a6c54784e3141d2af655e8b3718392af655e8d1902aa343255ec149027a353255dcae515761c843848aea95772bf43938ae8905b20b46a68d19028236ba416cabb1a1a05346b6460398d22b94301882c90a735cc70c8c6710a6140c28984511be52aee0ac813f1a6d164e2c991190b1e169c591458d8b1a2afc55d858915792afe2d18af48b1b2afc57c858d15ed2c462fd91c1214522061c2888095b7163c2d38aba88c31184355864895af0e1c9054233870608cc9054593a2322e6c2c98b26910331dc0e2459f870a0ed447c88e08b372afc2c98af68b3308040884597817238ca1fdc3fb0b2e300c0a68c0c8b2f))) (q (ReplayFast.packedGroup 6 0x10a429e4753a45a044a32dc7071461180e20985fb0acd16664298fe48ac3210c08943ad905a043206fc0ab06a20d4c06f89e8828f0e0c15683d681bf02ac1a88355148a03dc0558351148602ac1a8833f146e051c055835114361a4c32b80ab064e037c2ce87d910b20be42d3867c81bf02ac1a8832701be0eb452340df80ea02ac1a8830101be280a1d6c6930cae1c1c861886d10b215820a3c07504020edc07b80ab06a20cfc1938301161e2d1459882f90d2616645a48707075a12bc301859d203e2c140a0814b028e0e146168cc119c60f5a301c7d710ea0eac26d85368b3308041db80ab067e0d445988075064e0c0456b8e9501be087459e8b0506f2167406b8762875b08041db80ab067e0d44598869301ee2d14326807506a60c9c180860310ce1f542ce810d02222c1405a83ad038a4594440414d8cde159a06fc387040213cc1d686ff157a0c6c0844075829a037c2cc80750972196c3a080ab0e0a08041db80f706a20cfc5878b49168a2cc4446869106f648320a6c2010602044418080ab076638dc06f859900ea12e410083b7150e02ac1a98351109a11f41a380b5017a0c041d980df0b3201d425c865b095e1d5410083b701ee19bc19f83552416094442782331d860b042c4898c80eb02ac1a8833f06aa2cd43a080ab06a20d545b3859901be02ac1d98705040211f41a88353064e0dec34a86ef10ea1f5c80f81410296482c3a98347017a02d40a6807518551d4e05583510eaa0f0c3a982010602043408880ab016a02f41d9820108fa19bc180820f10e230aa32dc59901be1d540558201076e0d441aa8b4309722d7a2ccc75501560d441a98ac901560d5419f835306a203dc382874115862b2c5668acf0c9a1a4c1bd920d1596168433b45618b4e22da06fc2010602043405583b308fa19bc18080bd016a037c02e8871041e166206fc87d01561d043aa83b304020edc1a8835306aa0c04429852102223f94055835506a6196c42980b5017a11f43378301041e127c06f8560909f4674427487d815602d405e835106a60cfc180820118a608cc46989e890e3210c2b3486f89b63a4c583484f87be104c588856690530e1c39d83d68f133ed423387888d1320a44278c19181a04ec613447da2421a22119c8f91aae220423e841b0465213e4278ec91809213e0a9814118052136011806c8d1302ac1a88a3f07c228ea07bc66501560c0407b8689078a0ecc08681112416092481b44b5958e213425a8b50909b12e425b8b3e8fbb29145218259152228f20eacd5f147a27a40ea8a02896b12d45a347539b1622bc48846dd9222362a35cc42322ed11865228a43148e286c3268707153907161c286b90389037e05582cb016a02f419f83550602083c5b280df08c10eb61c283ad0d73026c1eb420f87be482c7d8820f0041196e20c842109ad147628e858b8402409228ec0ab06a60d5489084d289bf084468243b7860202fc08642d7834643ba168c50921790b066308d2d0282052c6144233808208ca12cc58b21f508ce1718232827b35ac62f813d1a6908ce02f869d0111089654784df044a27d2114c041010d08962c58df6829b10642098ec28157096418080ab05c60f3c10081f503f605341db917f11be134c1128229014202f405a80b70466162c45284131d1e00646298ead02924452119c02f1d86467447288d511ee23ac47388710966035c895414d860221f405b830104b202ac17183cf03f6080446f84d3163e0b041688a73163e29c40a68b1f143e0c0412c80ab05c60f3c1008b1f14d22c7c12c830101560b8c1e883cf03a207d425c8a070cae1c14505885510ae217c41a88051062147428d84e11b060c0412c80ab05c60f44382821d163e29d439f8a6f0b46183414b86b9149618e4119856d14d90b46160830104b202ac17183cf029a0f4438281f505a212e432b83310d26180c436886710b21f542ce82d704b20c0405582e3079e07d450a459d86f23c1216bca0b22620b5c18b811714010b46180825901560b8c1e781f5142e053458f8259060202ac17183cf03ea07ec10088df09a645fc47c8aea8583237c545830104b202ac17183cf03f6080446f84d3150a0534180825901560b8c1e88705079e07ec0fa8b1f11be12dc1608b0d16da0de408b83310d260c5c68b87dd11f221bc168864b0c050b060a684b70602096405582e307a21c141e781f5163e237c32682c105f2196c2ce85910dba228430146dd91be0c044b1896116d22dac3378c1105a10dfe270837f0029196e38284b70c9a22dc42b880514ce180e19888e285832c0c58b8379022e0cc43498b5311c50536180825901560b8c1e781fb11be27cc180825901560b8c1e781fb0402237c16086ad09a602dc0a683d10e0a07d40e88b1f10e2180c39f89f513f612cc33b885710be2014418851d13de27e434986b90c1a360a301c9f513f61ab443886dc858302dc0a6825901562c7c16045978ca2167a160c30105c60f3c0fa83d103f6080446f89fd0e6a27d43a9884e829b15fc07b8fcf0602096405582e3079e07ec45d40ab815615fc07b80ab04b205342bf830104a906ce47688a90041053605586030b2e06cc0a68fcf117502ae18080ab0cd6196c16086030b2e06cc0a688df0ea727cc32889fa8cb71d1c34442c184b202ac32d82c10c06165c0d9814d2416) (q (ReplayFast.packedGroup 6 0xb0c2aa8956932326446d549eb8826002c038835700dd279e44988ab0426221a4c8c29302920c9c4c8480b8a26202a4f2c14907b60fd46aa499187aa206a4c6c8930652225a4bec81b1b551ae620e841304ce1ae24b1c67108e905260a48de912c30f6c795493387b6101a494c01f0016004c00e919a912324544a88213130d13460bf910282930f6c0a4889086ab0f6c448414986aa0524209800b00263174268806e852311cc14841498292002c009835509a307f402943558826112a0a4c41b001600740a48dab1266490429684d11252040406283551d4924ce43f8933129333c40ae8dfe85230a4444f493380160f7400e810122e524a620d83dd08e611d4334924089a3106c20991a6829321fc193841b003a0f6c0ad814902c224cc4948d33026206642688dd1006a10f47ee806689a3007420d81491a6604d420992410a5a1a7c2688669184124ce0b08149002643ac7b38d3a9253106c209801d194231b463a852d18263e32488c2e11df923b600e8131069604da473c4290c463d6a471c4892286122a46fc60f1b1922ee5d983f919a922de4948a40915f290450d829714650abe1578058915341ac79247438be21d0c37347dd86161f72371c6990cbe1cbc37148a5814e214a450c305056a3c22446c7070d22430a440c3970c020a6c50e487d8d3e1ba2438c94b0e3e2522437c4a7172521b622b84708f170e141c1808a8ad3034c1ba876a85530e0c15483d686730bbc051865906721e2a28ec2a90a3913263a88f00831b039c0c6438b89921d24767410f899615a206cc30b01b23f240874321824e0e2c19047db86ba2d321d7c34b075d1e660128b6e879f07ec7b0435185fa0d441e741638936135203dc07b02c61e643ed448185b62074240485b9962050c60c476582861d920d2c1170349214e17782c4909f12e465846538152029446141cb8ca6028c0e5902e905b0bf41a883d0901710e440584448f5f0dcc10f82f30f5d208e7a982271cd11ffe28382d68fbb089c1fe47d98872329a2b1c52f0ac51f4662c861d1c2e42420a1c1431a610d4e23183528f3b142c65341198232114211ac57b1d6e08d4044476599d2052c65747638852398a3a9c2e105ba073235cc6b90bf50bc617889328dbb1b043668c208d731b2436d8c208b7f1a6c7a244f589ea455a0d2c379062e06943ce87da8b5b0e140e6459d873a0a822cdc467097a207c41187d10fea170c7f58fb4897f3d3c3ff90a5097d166635889e28b27001415380888b1710046d2456f9ee2368a2b0c27b2031157601e80568a8b3ffc0d5816512f9150639d86fc8a7b1a4c2ce451d860a089c129411f823e1df2251c4a3084912d6214861f0aba12d42fd44ff80ba008c07444dfa2660722262c5c91f2912d6364864888fb0bdc0e990b488c30774345442186121a1a20cc1e1096e38a485d43fd871e473a1dbc6631ca500be017835105ce45fc07d8f60875f049c78843ad8cca0c0c1694321869e0c821b7c24f22f500ee0c5915880730dbc01d8039236d0dbe0298055049203fa1a9c54d01bd0d1e262847085c702ec08442c189221414738407f9c9601fa122c589116108de42d806684670a2404541199ea60464225422f89da112a112c5c91e6907562ac8a26838b1c4c45a413d945a28a42c18a26822308f458d40f794c60ca453940b584f60ff473b40ab8eee037c420846323de177a026c4f70726039c37f8645091d00be0178301009a044203aca9715321c1c54d404d81560f14026802f00ea03dc1a8835306aa15bc3ee404d8a3a00be23e8301005e0404759402f815601341d9847d0cde0d441aa8301017a00bc7d880b4817b0f7c20e85650ace187430140b5860211f475980b5017a00842a2912100ea02ac026912706a20d4c19f835509be08b4044888104b2075206fc76507c5013e1ee841309aa11da026c47d0cde037c2b280ab067e0d4423e8301009e051c06f83531d66158405a80bd2242013403a80f706aa191c1ef86430a82151411981c5044a0e1c452803d227a13fc09e859b141908969058fb1046d037e18080ab009e03dc02680df07ae0dbc784857f06aa0d44230413d89a612d4437813c841f1aac61040df875e0eb2027c30108fa3acc05a80bd2242013403a80f70cde02ac1a88353067e0d5402783af01be16fc905884f1f6208bc01086b9083217ec3a940df81560cfc1a9830108fa3acc05a835506a219bc07b8075009a448405e804f0cde15941d7802f041d013e26983d705c60e141c3838311f21b74027856101be00f475c859305822aec12c8e1881bf0b8c2cc404f85c645ec7d0404d88fa19bc055835106aa0c041a3804f009a091489087d9016a037c1db85ad049e0f5c11285670bf63efc35c4225870a02ac1a9835500ea44842698ad708a2191c59d84ff04490ede4c8811281bf1f64122804d009e1d8a03ac47d0cde02ac1a8835306aa0c0410083b700ea037c1a380bd016a1f64210858b009a091429e8763883216664278fbf004114f626b853c848b0b8c12283d68843166423e80df068e02d405e866f0156108420d8ec30ace15149058fc9075e1fb22ccc0ab06aa0d4c1a88201076e0c0423e807501be1f642cc876301560d541a9835104020edc180847d00ea037c3ec85990a7b113429e47d9856a16dc1eb82e304a91f5e2538d568ec7) (ReplayFast.packedGroup 6 0x1ec896890880f70f7408b807b095e11c205fc13901020aac4be89bb13a60e5c05083370e3e0f6c086890903a60ce41ba80bf1dea25740fb899d05d60b144b380d70f921f2c35287cd0ed61e6c3f482d909b6069c1d1827d10e10ce60e980a1066e04e4005801d019a263c16584b912ce0dc408b807a855704e4005801d05560edc06780cc855704e4005801d055507de05083370272002c00e895d018a0bac16287c90faa14f4484810d872607dc75f40d18272020438f841b08260f6c086865901a2135c4c783eb0972254a068c0810e3e11cc068838d12b90346040897d13760e5c1aa83370e3e0f7c1ee83db05d60b143e48339118a3bd44ce84750c7a19b416c89b310e20dcc10989131d3e0c2c48e80d104461daa19cc0810e3e25f44dd83dd03ba11d485b899d01aa0ce21f5c139010225f44dd89d30e3e106c20984d7131e12e45318689181a0f6c6698081072e0d5438f83eb19ea187c35fc3f519bd0fae04089bb072e174407a8559198a26cc4c8829507d60b644384659821a1afc43380cf02722a1c23980810e46258c32c85bb0b6a2244209800b00de303232cc3db131612e432c8cd292c704e4543847301021c8c005801312c60152548c081149626142da83e11345258e75e85bb117726c41f0898a90cf1afc0868139150e0cdc040800b07b6219c6798ccd181e22ec3588f2f229632e2433c3f7080a10046048bad2296333a35fc10d02722a1c23983db0d7e219c4a9ccd307ee33ca433c13907b6464c25c814b132a274c65583f719651afe0868139150e11cc040872307b61afc8c984b90296262c4ca85af13a625644c48cab07ce260a35fc139150e33a232cc3f91761043608680cf12f50e3609c841b08260f744b1410d866e04e4040871f072e106c20983df07ba0f6c4a984af09aa135c54383551376257417586590146231477a899d08ea18f433682d9136621c41b9821312263a7c185891d044603443b588670ab21afc349838d12cd034606880d7021a07dc484495381021c943918a9108e626043298e5312a61984444889189722242054c955015226124a9c65307b6394c73f8661111216bc44880a912a63702549c21312292a4638f895d015211cc4c746538ca6254405188c69303262c054895a92df27944c0897f0e1625ba545c0cd076e0312543c41b08260f7426b866308e9292e52589c50e5a26aa525c7230e4a269a165c3df07ba38d41658eaa93a7106c00e8135149604c24ddc9bb0e3e1c4c4e9496392c6135a53ac66914e70f742384a719dda1f32537c3df0cc216d42af4a6d842625524c8c355122626444da871f136526462db811292f72644040495987ba0f6c4bd495387ba0f6c4aa895f12b20f9c4bd895294d70d844454a698cc611c247bc3df0cc2159a34cc65f0d321b82479c0810836104c00583dd003a23dc26b871f11e60edc0678663140d013e20d8663009d1c9e040800b003a03140668201076e1c9a533c5d71261298e209800b00dd29460378272949713cc3e64a3f8566222a514c3df07b615d2506c2731115282e2c888ac940f031423a49ef87be0f6c71747b384421eca4f2c9e513a61c644d549e58e4a1c344d6497d92fa273439589aa868f19a41a349bb93a21c344e6428d87260a324d4c41d082616ec2dc85f493231c7c45a497d8e3e1c944d448c5919e1c7c462497b89de121a2cac9bb0b2a26ba4a0c6991841247e38388b490e321c44a049139226247a2c8c591110d21961ef886492e710742098eb50d0e19842fa491d92e626f2203c055080d244e489871f123925ce4dd871f12e5258620e841b061244341e9435586aa27144e0871f12ed1c9e39389a913561c6c4d3472792c2271439389cc92c31c8438e89c091db23b438b872313a523b64e4870d1389206e38b88bc86ab0d544bf871b12f50d56394872313990a460d08fae810302044454149890e228a05ac66d113d020605a8c5d06aa02040a4800b243902061ed8dcb0016004c47683f707f202046528e5d1755020604080670ede1dec148902b1cd6066440d8d3291db36342b08c9a9037106c476408180ce1dbc40d814918f60f6c6aa877b07ee35cc0a483db1aaa00d421e800b00260fe45e28e5d0102363240dc14907b6355400583f9243a2f122c8c59111690a4640d86010522253e209844c90cb19842b2481b90ca36344588291056218b4005801307b6206a432c14905260f546d5889b073635a240dc05517e515f6115857c852337a44f283db052226446c6800b00262f742008e5d1bb10a461fa8de8816b0a444b083db1b7e002c00980b517ba0fdc02a824f1be502d61488961103637d41ed8dbf1b1a214405a8c909037258414881491aba002c1f68edb103625f46c6481b8826002c038806f07da4642363c413001601c2148c3550d8e36ac2098fb72296062c14846c7a2de452c0a48a071b1a464440d916f10ca45748a58149140e36341ef86c71ae60b0c4f785650cde224a432d14b029245bc50391911b1a219440d86c68177131c05d84728d8f1b1c6604865a29605248b78a07232236345058865022635cc5a5839b12e121968a5916f140e36340a4919105860c9c005801321fe014c02a88650b6e253c4ab839b0ab235d2505c57f022627be050823d0aaa27bc8eb8918940f45bc2098c251403004c005805493df))))) (q (q (q (ReplayFast.packedGroup 6 0x87c0758f0907aa0bf443d867d10ae1f2c19388931116214c1ab80a310fd03ae14990d310f5034e32680d305260ab446089450442434a069c5a705f2193478483d505fa0c9c069893f118219f442b89250f960d5c42980a311b5034e78482df070e0a22054c07b009a013c08680a913a2090c4db89210c9a034c0a3894d043e084c4af867105560b4c46883d70526434a069c9b712420bf407540a9809a002c00983db00aa03345ec838723d21bf47b88e8480f702a403d827d015201ec0268309009e0434069896107a60e1c6108661048503ae109895e81a702a403d804d021a034c57d824281a7013c02680a9061220a403d86b911ee033645583e1113d02a6040801f0016004c00e80cd009a0c2405480d305960134027810d083a106c121895f0cc60b6410740d3809a013c51f8f0881530134184804f05960434069846307c202a412140d381a60b2c33181f7130d034e0268309009e0b2c08684c9110e084c4db80a99e120acc49840a583463422027c04d034a106c209804f00f607fc26b80a9014a032e08688bc814b0ec419381ff003a01ec100841b03f204c4184801312b203ac174821d1da2225c067801d0016031c20d8131019623ec46188dd12a2045c052884e8197007400580c7082601bc20d81310196194c0a184b9118e23fc17780d310a60de472c414390b6045c44140cb91ca235445f837905de034c72c88a4815307fc00e800b0402031c209806f083607e4098850307f60ce2027c1a5021a106c1ee83db009e0b941c3838507020b4c1d889ad12d6243c27e8665091e257c4d0832f16e1013e06581a506120f44102800b003a02a40fa8357105a2a2c4f58357034a013c00e8341083604d41658205003e002c0098929028606cc1f088e48287104c1ed84b708960bac0a18c4907ea3102175c6bf19a5081620d8413030613520fac1a5059607d40bd893103f60f8449541fb87ba198c23b41f5821a06940fa80cf06d507d600e893d14e20baa054c0a9010224bc39089348153032c0d2830907a2020420d841306820d5c41684d50e4e013c0548205066207ec22781f483f7007420d8135134e256c4b281fb11dd0cc60058013232d02a61848081084225cc33080a90e4223bc4c089b1232633cc2a88cf48153269c47580a91346464c2eb8cf4840b104c22781f083f7262c766890483eb1c8447580a92326337c30a8cc483e30f6c5ec40cd91621c848cd40cb8102043406580cd076a069418490d90a8103364e487211359032e1e081a50612043420d84130016007415986c7016e03340fa81f1127a21cc09b8a2b0196133c0ca41f58836104c005801d09aa401c0fa8873127907d620d801d026a0cc2066c1a507820acc05b86c703ea07ec0d2841b0826002c00e8131040a13541db80cd06630fec46c404d809a226a0d2c04d1136020445a871d021a007c0058013003a466c040871d067204e40e8841b003a07e41008131110622f443d81a505d6225a0d2c0d30d260cc40d284db23d1088e111888e867324a40ff887e85d70e1c76842db89e20722086c10d1172247c04042d985fa0e0419f83d285a7107420d8381041d0aae1ee87ee834f002c00983db00aa1fda086c081034e0aac169807b05b20b6c57d810c85b7020415582d300f61c240d38afb11750b664c9870913150b4e16987090e16269a169c9c50e2a26aa155c2cb055626d40d3830907c228ac4c942ab8596069c04083db0e160aac4d180cf05a639fc8ce85af133226bc1f38dc885a70b2c4ab807b130e002c009801d1196032c0538e890b76015c48c8049175d0aae040870b034e0c241f082ab14562612155c0cf00f625440fbc8891525069e376804d010225fc4b7870900f625dc4b682cb07c225c2026c081072e0134376870d12de26ec476807b0596264c086c3e11369013602688b881ab16a4514407b80160f7400e83b70cc628ac0d38303140d0136040872500f625ec02680d511d6279452582d9059618f44d18f01122e0aac548821312aa0c0c06182d281ab013403d897b05d607dc16d89ef048625641c882d9225a1c0431e84db1ca63c040868375067224544c488c701aa260a19cc3e1123226bc465899901ab0bcc11080d507ce120216dc1f701021c8c45d41f781021c8c1ef83dd07b63af433085ab1ca60b2c476898b123623344dc89591d560bcc110899b12ca114c06a837105b620741f3847e809b01ec4bd808103ee0134175912d11da0b2c121c9b707c22652026c0810e4a0f6c4f28a4b128601344cb88890102292c48b82ab05e6087c14a857f0b5e16d44d289a315220f9c1db853f119220e43da824283ef25ec040872503ee292c4a189011112245c19c82ab85560b2c4d14339852a15fc54883b71192034c02487ae8557245c75d8a6c83ef01ec0fb82aa85d70f7433181a711e611c2165c5b510c90aae4bd80810e460f7c1ee88ef11da251c48281a706e6262c1f089b11d7a198448d8e531d560bcc10f8295119a25940eb832d0ad23ac20fbc07b12f6007c00583dd0026007415588f311b207dc0d983e114d22392155c97b034e09f6445889f07c222ac0fbc5ed14dd069e1ee84c714d1043648183e111fd03461a58872817f021c145407b81021c7c005801d02720cdc06880a1055625f44dd89d3017e03144679015018e0b2c0ee896706e2) (q (ReplayFast.packedGroup 6 0x4c00e873f0eaa22f48cd81171106035c1d588971116104c00581a6802b1c1400f800b0026007414a889b0e7e1d543a888bd233622d41be82f90c9a19ec42a8f03022e00540e9c0d71105039608c83df07b615fc07285751159069e1a083af14a1046605a807b0c3a188c499404f816a08141ef83db1172013c0f886290c4615d445680e51afa0fe45e540e5805e221c05a85870b2229bc45540d789b6137415488a28173138444140b588261134017800b002601540f8404d80260882017c04d005e17441028a0d009a00bc2e882050826002c1378070809b02d4026820507063be205ac02f1172046405c80b5034d02e607288b9009e04643b080d7009a1d641c880b9044e0814009836703e62afa06bc0d705c2039405c8365009a046445c804f0eb20e443b0802f0ba2089c1028013050e021c279820a81cb00bc2e8820503ee222a06bc04d044e081412988b9009e046402687590722089c1028287009a002c00980e48173046401780d701720d6c2e882050826002c0e9414d87be053206bc41d07be0874337860281730bfc01785d1009a089c10284130016004c8b4825304ee4494745918900de02e4029402f809a046445c804f005e107420980d70bea02d43ac8391040a3be206bc02f1172013c02682270232081400980d704020b8416e830d05fe1d643b08abf09e6222c105c20503ee09c41b3817302fe0722100c88b009a089c102825301ae104c005801304e201bc0c2817f1e460b9477c41f78826002c1a581d380de09c206bc20504de222a017c04d044e081418282550afe14741c188b9009e1c1408c841d0826002c00980d70bf626a445a8053005e224c0e9832706823874349889683a70e0c005801300a6090c13640d78a3a0e0c005801301ae090c02940d784e2222a05ec0bd01ae27020d3c8ab0bae22c206bc0bd1372160c4d840bd8b2a16042c489b28177483482f404d823201340d18205117222f444788b1115a013c3848ed710ee20dc42c9099115602d43ac8757116a19342c4867920be0bec449887b0cde080405e81a706a102d62dc8864809b046405a8387009a1be405d87391172035c44d40bb816a0f7c1ee8387009a1bdc32488b90416223a05ac1191172013c05d87410e76013c3828013003e002c00e888f1162466c45a864d0346074c45684db0dea162433b885510be20d441890991156110c027870507be0f7428c8649096602d20e9c64d009e1c141ef87030c7a068c45685890cee215442e88351096426445585670ba2110c30b41a387be0f6c2be40bb9172013c08c8205003e002c009801d1136223c4588299034602ec06b873921b6466c6c0850d1b29035e44788b105320dcc45a82f70c9a013c3828ff3112e0cb435d83a511561fac7168859115a162433c40bb91360464458804f07be002c1ee801309b61bd40fb864904161ce427984ef116a220c45181f105ee074c06b805310fe02ec2d08817113d068e102888f1136046445882991172013c1ef83dd03461bd4324820b0a523502105c89b023222c414c804f040a106c209801f0016004c00e87612336198c2678f07113d068e447889b023222c414c8373009e004c102841b0826007c005801d0416084c147919b1fe6225c6c08d95065a14146bc81a31b210a3e02787050e7222d432682f70691082e1028d4083ef149486d4119917207dc1ef83db1d3e013c14782ab0e9e14ac2988525116a22b400583db0b1e38046e28df91ac61fdc1f383e90f0a046410542ab8826112c14742a987ba0f6c073848e851f07dc1ed8cac8487104c005806f13d60f3a10fc01f0016004c00e889b2336078c43d41f783ee22e410f804f0e7e22f210fc1f71172013c3828243070216dc2bf83df07b63a7c1028691043e0a3c45688ab111e235c7a690ce843f081410f424383ee0c142db85bb0afe0f7c1ed8e9f00f61c143aa873f117a090c4de89cd136a25a44d585ff10aa20d478188d707560bd44a584dd121a10244cf42438afe16ec2db81f7060a01ec3aa873f117a1c1434883df07b63a7c00f800b0026007445688b51156225c8cd837b0bfe215441a8f0311ae1bc408b888f09ba220c20488a2843f004c10f422191ea0a2a0fbc205002607dc10fc08922663be20fbc89b009a187438285b70b7615fc1ef83db1d3e081445c88ad116a22ac0fb82f70cf2215441a828b11ae223a10ec93914ce24d2109c53121b508161028213049e07c4107894e84270f6c1ef82051dd622b410788b1082608742268212843b16242c088b510ca22aa109c3db17c1083e158888a840b22e40278413040a18ac500844d03e10816005801307b6101c209901083f319d4443829307be0f6c3178575126622b450580470f6507de1ef864b0caa19342b389b283eb107c8504119823248720d9c1d10c41069e1c382d2834b026c41141a38306158a0a3c3dd0945050e177893a823312ec08c41178e160dfa086c361071503ae2138f9881ab116c27a40d3870e47da027c6ad009d032e24e9128815305648e3407b9172013e027807b1169013e040804f0e3622c2027c04d009e043420d83dd002600741ed80a9060a0ad445082a912220f5c1c28381121e023409b91f9074d02a603d804d009e02a406588870016004c06983071e1201541ed81a70c5a2f62069c0d5116a193417c85a701a6) (ReplayFast.packedGroup 6 0x1d4c06d90151e2e031205bc70d0e262a9205ac42d204e1b7c6dc408180160e44118407b80163e5c5c586fe80f3181c120404f86ae09b2026c1570521007e6b280f119d9007617781ca803305cc797401585be0bfc7d040138d260dc418b400b8032002c13e80130017035c0054013819a03440098081038a0054333807a8033004c0408019002a226c458801d0e5222d432f8940803b004c04080191136206c4584013801600541ef83dd0e0a1ccc0688013003a0bdc00f866b117a0ddc36e86490d1e1bbc43b885900f2053200fc00b002a1ccc45e801d0026034400580150e921c141bb801f1116030c34a88b11126162405d401f803a004c00a800b0e921c1400f8893009a21dc42c824520bd01360688377003a004c00580150e921c1445888970b121bbc82f863910aa20d4445856d120e088a00fc0d106ee0074009856b001600543a287490e0a224c17b83df0652248c2bf90c70179007600580150e8a22d2009c00b002a1d1445a8013002a002c3a488b08027004c456801d0346034400580150e660f7c1ee88bd1126221c1bb889d131a1a7c324866713cd007600580150e6619ac1ef83dd0c921a3c38283db003a215478188bd219e38bc447401d802a19ac1ef83dd0c921b0c06882f70e0a19e43288e85113d004e2bf8a291159002e00c889b003e002c009801d2336013400a80bf0e5602d2026c081002a013436186cf1841013600a800b08260134038806f06c2106c00f83dd002600741ed919b016e03942f8874301a622d438287310172224c027811b0d3e0c8442a810f110613f4753889f01f2052205cc04d016e039400a8413001601bc03880d30e6222f400c889b06c21d0c45a87050be2007c00e8013233619ac4e580b90dd221ec44f868f022e22ca072c01f003a002c009919b082601c4037801521b6039444989cb0fb601440f840e58032226c458872d01020054005841300e201bc1b0811903a6197c0724119802a002c209807100de0d8406183290232367a072c019113600541ef83dd1af21924194869f112d02de00c889b002a002c209804d00e201bc1b0829307da078405b86e70dc6197c4498705117a21f43748377112e1a3c0d3404d803200541ef83dd009a0a4c44d81e10cbe0394040872f117a0ddc32486c50d1e1a7c44b81a711260c0c167414d829a22aa0f0c01f003a002c009919b0032226c149801507be22d4395808103a6224c33589410ebe1894315855f1156083c32781f883a7006444d88b505ee1cac00a811b10c21da471887e51106225c190887f03c20ccc1d441a78fca20ac3f341198c1a1b746d340c3802a225c45889070532223a027c01f0016004c00e919b116a22f444b804f1126138c08d40b9818602e208bc37710aa3c0c02786f081a70d84767404d81a60134072c0bf114d0136026801514d6222c04080150dba09ca069c0150cbe034c45a88a701020064395889a81a7005436686d11419034600c889a80f3193c2c18678809b013400f801d0016004c8cd8079017e020400a83df07ba1b1205fc0191136005438c807b928222f203cc01911360054368865f01021cac45a404d802a106c00e9067009a006400a801f0016004c00e82091f16225c44d887f23360cac53a9111113d0136470887e803301e400a804d113e19a405f807b0826002c037841d07be00645398f9b141901e603c801480f7104c00580bf00de013400a83df07ba01ec1e683c3113e21fc33486490836007434f86c3026a238203dc01501a219a44a088bd01a60054040871100f5034e06988a681af00541ee834681a700541ee834701a3013444f40bf802a01341ee889f0cd2132c23840b987ba132c23b404d802a034c02640b58cbe22d203cc359111501360268081002a22f403c88b10e1e01ee43c88b480f300541ef80d10cce17ac2b3404d809a005400f800b002600743a587350e9a1d1c45888bd233622d42d182f90ca2013c379859f111e225c1c18344809f035c05c404d88c6005444380d3117a0134458804f0e9a436c00a801f003a002c009874d2336110c6f3404f802a020438788b51dce16e4066404d802a0ad43a580cd0b6e17ac318402f8ab2362200ac02f0016004c02a807b0232013c05a802f040a007c0058013003a1c1444388b9002a223c026874f0e6e1d44537919b117a226c45582f30caa222c03c8337065a02fc43f407980f221d440287cb0d221064072887e80f3045c0e9807881cb1af471d84af113e07ec05080c3058a224a026c0b5009e00bc44388b9002a223c07287050232007c0058013003a22d417c864d0cf2215c42f8861100a20c43b481a71136013443f833708fa220c1c781f723361d6c0f084b70d7a146c34784db0e0507de19b87050c9a19e4430876910ae20141ee873d117a1a441bb888d21721af4230889f02a621ec17887ef1125013601788870232039405a88b9034e226c45a804d03ed02fe44b83af017d07de453873d117a1c1432682f90cf22154781869106ee1bba068c463019901360178887009e046407280b51172005444781a71136222c38288b50c9a0be433c8857100a0814281875b03ee0344281889b116a225c34983711c761a2c026905d113e074410f82df05c507de193832d10e6225a0d3c705116a22e4326802f110e0be433c88551e0602d4102801f0016))) (q (ReplayFast.packedGroup 6 0x39b414782cf193e0e146d842cf856236a2147cd710562353a0b3c82124d905160a28d91051e35140ab816f13e9051692484031bfa0b4c0158d668127024c6898c811d023512049c50b0e0a14e40e3809311a6011c032876f05a621ac6984093941e029463f8c7301262ea208cce051bce059c08c8615065e0b3c1778f1921ee06043e2840317aa2eec0a28bb4859f142c30a8705059d0cbe0b390e505df10dc30a850b194e316a0b3cde71b16046403b813388060b4a08cc1191bda04cc08c81671b02323c21f82ef0f8a43945f28d9f005a08ec1ce8fc285df323c21f84311bd643946cf839d041633948928be5005a08ec7e1425d8586024419c80ae826704640b38d81191e313c21f80670ede1dec19782ef1b3e019c3b7877b0eee1d9c13d8e7304ba020c0998d2485df09ec7f890170b860bbc692432f80ce1dbc3bd87770ece37ac1f58491155e339421f827b04ba405c0418313065e349208cce0506b604643e290d682330d6c0b38c990a160fa430a843721ca36a413d811887d310c46c88c81057247748928d1305ae331a1adc35b1c090f9e7c8806687a70f843c6435b82ce0d6a1d8c4370f390d6e21b850b06b6142c6c586150fb2316a1adcc811802185465342b988062f32147cd9106b6331a0b3c2b9086242548108e9102ce0a3c6f68deb07d6323c69282d719c90a3e15c90fd17d610c481081391d224254285843704d243f421885d108062fdc14783038922166a15cc2b918b501fe03f80668573379c15c83a71c0a0c0c28590d7049e48ec0a48da919de0b0c0ad8a5f07a627b21d7c4011c410e9e2008e0a86071c1436f91b10306099c1e091c3192a033c15242b998b60ae47028dfd0ef236a215cd0d70e0a49bc18182b907823b741f442b98782099c15c830387ce0c0c1d591e906a20ec2181ce8907ce0d4418183a70a660eba1d3c3a707d50f9e13383c10bee3fbc37d8e7d05490e8e5bb83a307ce1cac38c8b9e87cf0e8c5bb8b810e222df21a8c35107ce37c215ccee705723ad21f5cdeb0a0e37b21f4ca8f0a660e8a14bca1d07d2220414b43e994fa0a5452a43e78c2236021a8c61506a2365a1efc38d063a01840a643038e021bec16e863d0d0d03960a080e4802b0c0c00a42f785ee46fa0a1c65d02850f762ad84b487b70b9c6d641b7a20e06da1e9c1fd00b10a5e14b8a4c87a337446228f1319b50f3e8588cd4878702946378c7887570eac1e187230e522a921e1ca7f0e362a021dbcf8517f646843958aa687632a7c551870715410ebe5c88b8f0e1a2dd20cec19d075e1ca438b8aa6875f2a7c3898aa287572a8454f871f14f90ea622e8020874f144428584011c2902de7fd80b7234a29fa1d2ca2f0cb628b219ac92713f90ad615a8ff90eb1067653e8a7f0e1e2a0a07bc19d01ee0cb419a8a5887472ddc74b8b8d0e262dd21c9c15306d50e36354831e8717009c0b688fc839f09ec0e74385834205541a34381a01a44da1bfc4df010d0cde2898615066d0dee161878886f300941bc4017802e152a192c3251d321d621bcc54906510dde2008d6286eb1dec13d911c86e70684763434988ce0d2478943718046006214fc153101d048e091829e86d73ed441280f886b712445574355880237e21a8c61311bd084e063821b0472084a0f8c1f104a9082e0af839d0d6a3d7c878820a869342cc26143478a1e342a072c43d006a03921a2c4bf0f4104ce0cc831302650cfe1ea8a08814b068405242ef885a1b7c17783530be90cf60d580be86731194234880681cb066c072433782ae425c3bb87751e5a1e8c198c3a1054240e40f4432b9fde0caa197c199017d0cae7be84ad0c821592194c06101320082191cbd31af10c8622f809e862f314c17dc46718150aee104820d0fba0aea17cc157029e33da17bc15702aa36c217ac6131c150bce47a808885df10b47bb42eb88de11b2139c5cd04e50b8e22d848685b32e9c04d8c0085a72fc404d8c98823f047c73542cf8a662a52165c00920cd0b162858e04856b1b043ac40958d6e025479a429b8c12352202bc239053645e402b42b38c2a3c2a158c16124d90ab630a85110fb10aae2028bf0855305d4250842f04c213542f48f2920cd027604e9066853311045974291892214147ba9160851f340487e8bb4842b20347878e5a8237172408d4145828a27e2091c091062a048c16187950f561d9c10a406f804610c476d819100dd0a1e64e809b17e909f683887f084e712940a64245846229ea090c7911cca0482121c5171c2509062868e048463083c6c6839f1af1088611084152311088e2898e26844305b404c906713f9087e1328173109908760b681a38132304c0d14213801241fa107c39b1e79082e16186b5067903660a28d088017002c06c4205801616fa100c00b1fbd07ee005823083f3002c27f41f780163f220f8c00b1d8503a600580e883c3002c5b041d3801640020e5c00b0d35071600590aa834f002c34e41a380162e720a6c00b084902ce00580b28043002c0104149a2d232a208dc6051c79034e2e480d2822f09ec08b41198a16167479d8444822f0c547239016821f0fd46a840f988ce12f2072cfdb1f75035e354832281a7453468340d184ca36a2066c2651f3d030e3608ff8817f059447c40bd892e3ce205dd1630816442205cc099004e41040988c13039a) (q (ReplayFast.packedGroup 6 0xf9a091cc9323a2314a061cd8b1c1e030c01c90c51932185440c40ff82ba1ac47dc8f330eea103c92240c39afe379401c860b01861f1407f847319ba2a2207fd0c50072182c06187c5004605e407f86b11032323207fc1010c1615642ef883f16ae1fd48ff80c68187379406190c51915030e623803901861ac435680ff1bbe00e430580670eee3cb43b3827b138e0a84189839704e22caa083c0670ee61fd43bb87ab004a41cc23182128187030c01c40ff8072367c35980c38c16091201ccde7018600e407f8d8d1e5600f4011805d020e477426c917b22e2442c22e854903ed041e3e284731bfe3844306834881ff3d647954039824614a40618023249600e4061924b007a008c8b8910b00aa041c11582548187384c92580ff1bce048c01e852922e20fbc242848301860e9a07fcd8b1bce048c07f81af1c220a64294803d1bf6126c200909b1c1213641f88485090606a20d7cc5b035e048a0d4c5730ae206a20d7d1d1202632620d4c3cb1eda2cb48c140ff9c1e384c09185291bce03fc1e281a91bc610041288c5683530f1409185291bce404c0d481af04a313648b88485090615cc2b88e9a835f10048e88c9683530fd48e88c8681ff048c29484af035211cc6f3860d0866492404a82fb17f2129c0d79143229e43d484d84fd0d4212148b882510ae615c41e580ff05d23db432486830cd60c4217dc4af032a0fec17d8ade812b183403387751cda33bc6d4815d08ce0252103c1af040d06a66c5812306e2384c29481a886e3383c6f3860d1ead0d461fa8d20868b0fbc1ec83a885a7119c1ad4039a2f600e48b886f9077216cc3af40c38ae215cc1e580c31cf506a61e2810105a5048e0e681a90862477481191250f8a05fc6fe84730246362a13bc03d0516218c61781ef044e0142091ccef1b52048c69841ad87ea373a0d4cc5b1bce06a40d683f5036a37220d6c341035306a40d68e05039a384c216852f0da61f447d2813902fa01943b78e49049333bc64c90031a6106b66f381a9075e07340d68139030605ac032876f080209dc64b41ad835a100470641ad8a5e3164848911f093e475465641a99c0a379c1a38345020200941fa8c991b9237f42ae806704921dbc93a8d311f52429c0d681a916150d1e1d38de6868b33bc8588dfc86834814656432f80d639e414e419f8fe241ca019c43f0a1206842488fab02b2207c413877b100630d43d2902d033e020c27485c703d200cc867837d07310bbe0bc81010f310b4e0bd820c857335045e480f1198507360e68d8a815702ac033409d82ea1284217897909aa1b3c04e428f8a1a0dca0e6c1cd1c1d09862818e26839b07346db82b9039a09841478e05086e2144169850d0ab220f2169c7c518f50ae6702828f10a20734130860d0f8a45ac19742779a5a451c6d24261839a18347fa41cd9bca0d1c130885105de0a3c70282771aba2f9c641877d0ee21e440338c511d16339c5ff81cd1a4d09de13082ef051e38144288277039a071c1e18a131ab63a2c16986d7142e175c21f82b885a7367c1cd8a091ee60b4c4eb41cd885e418c0ba800900e6424c3758753039a0b9c129826f0682225414b427790a20d140e383c31406284c13b86d7142e174c1a883711d0220240168ba286e3305403f8bb686a32efc03f8c22868b21441a281a106e20e143a981cd05ce03841298271115e05dc44a9092839b07342d687ed06a10e161388a0286e3367c13b839b14723dfc5014345a3a2308a177ce05051e098417742b984f62f1c15c42ef868e2144177916b078610fc1a2435b8ab2476c8394351871e0a5a130d0d7051e214413087c5188d0a3e7078dfd051e38143068491086e41bc8b043499f262a22147c28f1bbd0d1e4288c8a851f21446458e05087e124414741f989b245c42a481f8868b3f4c13d877d01050b662ac82d88673057478984670ba90cbe05281c714250c0e8a08f63139d0bde826848c85df474462342d98b922f1c3e942d3a3da2f7a147c5c9051d0ae63c18082851f09ec7e34261a3a2322a122cea904f63d720b3c157212e39bc1a440939c0a024c6f341458342320c8198346819710fc0d08f4300c902a664a86fb0d460532049c1190126185405440938232024c054c7050a760512049c0a90126142c08c870502ce0d44619870501960f546a2853b0e0a0912065c05d085a1b7c0c5826b019607842fb416798b643f46db40a982321c1429c80930a1602a402f81671b2230cc6a2843104c235e41ea82310d6a2de476e83a30cbe072c3724261886209ac53282b882cf142c03b840305b209a451e40a98a16059c6c88c33190235140d08403179a09840548d7884c3210c1b88cc721de344a0b3c2610a160a3c20182d321fa318c6008c3b034202a60ac816701510b4e21b850b17aa2e9c5fb8ba9073e05642188269092206841a281e8851f10dc1338403051e0b3e87e8c5a851f2e9c5fb843110862ed40a9830284c330ac87e826081270a3c049426188062f0a049c3b10126046438282d3190235147408d1304c20b3c6bc42618a760982169c0930232359c1698c99059e36a2169c60f085a046438286df236246d421185c31c160784065813902ee01943b791ad1a610b3e1c281551705024e049828f9b16026c86b41458a162a52049c1190e0a14e42858093028a0bdc03287750f46) (ReplayFast.packedGroup 6 0x364c40c8ca2806710040698db7088243140898559075e033401980c3023601b4671822b190a071c0d08a1080db36dc08d8c6b00da333208dcd4d19c632f2061c0c30a1a046c2488392823736dc02382871b5e01b60d0806c818736dc6b68d4d18fa141416b821f1a1100ce6db8441218a034c2008113075e03340238159006608ac0e381830186046c14340c38342030a0c1c11b1ad900ce65e8cf3006631aa0acc0bb06a9033621b8db7004603348b58e8b02b233348ad8cb282b310dc0ac8c851a32029424c841082b315646db82c302922982069c0d3080210dc6db802322da1f142ac81591b5e12440c182ef1999060e13e8fb482b336dc011916d05de056405d8cea82b336dc3e283548177119c0af80ba81a710046db802322da368c3e28e150d6e156406982ef19f501b6508821f038d0006036844110a205640c1800104463262000c0011bf9060e0368d8a82b301b42208db70072359a036cc5b00da36dc083c02306de4922068c467020d01b608985591b6e316c011800103060d5408d80d100da056420081b91b6e3694675821f08ce041c69641599b6e008c0368159037306146d4415988e61abc5a0411b82361adc1938db701360ddc0ac8401246e10e48cc82211a59046e08d8159017610041f2411b8d5e41cc05d87f902be210408d8cbc830736dc62d802322da060c6d481b91b6e008c8b682ee837315646db8be3007a36dc200910b19d603b40af837a83070d54000c00118b61104428842f1b6e008c02e849b1b16060c01e814d19320e9c26c91710ae215242e7802103960944137818b04c213520c1c60d07ea206464440019b6e000462d8023019900066db8001007a316c02e802322d63a2c1b783448003060c0878db70136378c8b5842f204604e41fa85c91912348421c8001062a36720c1cdb7088200e412e85230f8a0a6412791710ae6347c1da81b904123d1c0c18391056d0a666db87c517f10a46172846a84331ea4870821905da1ec462a425d87ea097213bc037010e070c0448ef91a460a2212ecdb70f8a30fa12ac5470299092e1258cee84a3406c7f3845c849703c46b3412383c22f6a05fc123017d073613381cd0daa18941928ba0834715643f14171894205c40d14121862a00060cd81210efa422c000824b04c50926218805d04e606fc8d58c4d2092022a122d05d06fd08ae013816d231201b420a80b8844b10bc250817520c60b2c26a421d850a4332109c31522e9081e17391d283ef126c24184f103a61b6426741d982f609d20e6cff311e21b541b441a9871206a20dac0d524020fca0c9c4410c0218240e6403382b2064c01941af833602f208cc6a7023106b6108802083530c7c35383de83271ac4304829082fb129c10e417984d210c41f68073004e06420b5d059026d048e18c80fa82331aa40a641078122125c0a0836b1f6a1e3c0ec8ea2818715640898a1081771adc2ac907301761fe42078c4a817743cc83940aba2e200f41bc406f806e017c218905520da3d4c811806f05123be47c7822d0165025625381928073362c9258095007202ac3e28c5a807300f401c901310a243040da8863085a417431b92010a5e1b4c1f9848901aa115426740ab9932379c01c83470156187404a87c50c021f6405d8f150186384a055c3471bce492c04a87c5007218041388635015614bc0c19077078a1b5c26c917108aa2cac1b685af0ae219c4755875a81770b1470940ab8a5e1c1464c80670ee61e1c3b78e490eee21043ec84af03a2383c6d485591ed202ac2e285c7027205ac0be8d31049233bc12e882f0a35025604a80bb0046379c4288431204606a492440bb8072379c04a80bb020e008c218912500e217b408c8179246d0466145847304f6294c1f08a4e820f025405d8023007205e43198038817702546f380bb08620a2c89281ad246609ec2398cef08ce293a05dd2350072379c30088190531025604a81071bce06b404a81071bce378c04a80bb020f06d41a040bb9bce00e430083f5012a214480984350176461430e8cd107ea119c8b18ed90a22375205dc0951bce4614809840107ea0f3c6e940959bfa316c1a38039012a18743008de7020e384c2888cef08ce02ea04acc991bce10e41a380390c02041c08c8635012a0f1467791631e26140c282854d08e6381426c9171090612142d785730ae21b143ad86f50df2192417482c90ce5025604a8e0e823310e430083f5055a019c3ec87730eea140c28287871cda0464091815d08ce370c0d7904503ee0d4410390351dd907de24b91b90672376a0d7c3f5044a376a091c3f519b104661e885591bb9041e6f383f5020e00e4109810706aa379a083cde70072041c6f181f71bce2fe4083cde707ea00e408383a70c3a07dc64382ad1b95041e091817b1bce00e40808107023248248b84107820e0a62091cdfd1bce00e41a3812303ee378a091c123068e379c64c80390c3a0ab470941239bce00e41fa8123035e084e0fb8dc0835f048c01c81af03ef04642d89170835f379c1fa80390c02366414c82251bc5048e0d781231bf506be01c8de70c02483c0d786b70b1506be2ac8e4517f1031e80a886d018d06a613b90c082f300f48bd85b107e1046601281010ab900e601c8d8a8187316c0bc8da8807300e46f380c30232404c30a8c9905163f620bcc39d04f6)))) (q (q (ReplayFast.packedGroup 6 0x134c88f845708e905561498a0f0a56083c19f40c3884e030a0a4c2931ed504c62158fb681cb154c11f40c7862a039201ec42702e100ce8a5802700ba2e1c01e803281730e2c0b68e8b108610c48a58149013205b401380b9018e44ec7e081308293210c0be413182da0264098838d239104fe3149262826b468c658413382fe099481f412d8ab23a34839406fa1fa01ba05cc16d017103ce73f80f282470b7c1ed412187ba1d8a08dc5ef0bc5043e0e586e081a714c431780d2820f066477980a481e73aec4e180c881d3109c92f40dfa0b6295c6f740cd9f5a032e1528b291b55030e295812c816b04fc09040b38a3e058a058c4d922e20f647b880e8815f147c075820502c5006607581630cd23a8400c40ab9782024e1fc8d5080db2e941fc8c3e8033006427d40018002367a02dc0010c35015e0008de6809f00045ef403380a60f640594031880a2e9200cc28d09f100062208db70062026c01c806d00660e9c02d8f37003249248c691410ae611ec049805702ae425c3b787711006203400085351c0a10dc24882c122c20c0c15984e50d5a180470986ed0eae1d742d98383015d0006036805b00ae0e9c6db8031006e49240498833231a15cc2b89141003200040198f37090a120c8238b65139e40741c48383066e30f47098d310c3a0ad402791c4812736dc018806d00b600cc79b803705f201943bb87750ece39b402b8cef18862abc8fe8e05081e34c47aa8dcc80af00cc6fe404f8cfe1ab4324900b009d00ce0188db7074e49248c685710066015c0128eca80af00c41d39249228200cc772805b048211ec8c6857300da00641498001085a33bc7028067029e10dc3ba879722a21e8c69886150942384c3698093033206ec7b78e1f02ee36a2019c3a7249236dc018918d0ae615c48a0806d0002006401b805f00b6126c24181d30066090c0558025106640a482381390312273c032820f04f21ddc3ba832f1e5a1e8c02b82a08157016c9248033048600c46db806d006e00646778067029e1ddc3ba8f2d0f46384c30a8330806700c400c806d074e46348a08483090a15cc03182930065024e4e7918f026d01b60188db72492419462d40199b160064099404f894a1aaa019c001085a0e9c30e86d30a4217e473d804f210d00c664c80198066016c03681570a2612bc01881d10882006430084391b16492484b876f0eea1dec72487a310d234c40558e050a6a068404989f522ce33bc0b78da8815700040ab8db7007a144c257806303a2129c05584d908e633bc242816708ce3c8c54289f3001213c4868406d8066006402d806d0c2a384c05881a100ce0dd43b740b180da006403b80311bfa3814290828b088616f2049c4390161023e0a48a48806749240198c5b03f236da036c0311b1500ce01880190c02016c0008db71b1618540369249007a13641f884830ae2316c001843104e63ba4324827b1c26000421885f904d61b3433f80331b5101b600c803105ea362a019c5c111d20e6c11c85c30f720a72018c0cd05260064300805b0872110400085d10062144c0ab9097249210043b7877b1c9221a469880330126381430c81a109220b04423911d1132032a019d0970ee61e1c0008513095e36dc87e81d1094e02ac2398cef02ce119c1338da9032e023a018c0cd0526110400080190c02016c2e88dfd0066024c2008e050c323a040d088491a62019c82b876f0ef64474140803100da02d41a98f6480db016c03680f319dd00ce06680190c02016c0008db7085a126c22183a72492000c127803d0066053426c83f11c26170c2e58485090615cc7f881d300ce078409182790db21ddc3ba85c11dee36a43b387a30d02198c0aa839f04c60ba48d781f703da0c4c27780ed055e0e5200cc019020e016c21c8f37194d006608380df00b610e40008db71b16316c0118f37088a20447968dfd101634c400c80c31b51041e087810700b610e41208ca6821f041c06f805b087200046db8d8b18b6008c8de8241088a204c3d28e051b5206847b78e8b19dd041e087807701be016c083800105161f641d382430c3a3f62087c0df1b15041e02d80df1b16126c000842d0872316c02e814d0b86041c222880d1cca3f42083c0011b6e008c8de8503055236a43e18d3081bf033421c805b1c9a37f4066805b1b6e0e9c924803d0fb2143412180331c0903366db82cf000102be6db803d004a20cc818855c80b7359c0668441000236dc01c83a724de36a402d923b01da019c3b9878719de056c05740d3879a0aec84640cd9ace36dc0008441059e00e2061c27b1ef502c6233829e8003000470740af85860f4c058408f8586057c0578ad1011e0b3416a813505ba4402019c3f107920fba000cdb7088200048628c98800300048e8803280db38141478cee8067362c000806d1b6e011c21c84010ab2019c3b8880d006501b600080f51acd00ce14d80670eee1d9c3d588410ede037c2e48ff104fe41c42ee84b1043100060008033032611046db803918b60334069806d0185034e6db810f20ca31ea066c0c3000200cc0c9806d1b6e00040198193088200e440c8d448187000470240339b6e316c083803280db457c4068f0f242900ce0008bf90066064c2208db7218a15640368401018608548af40c3888236dc01c8d43103231f2036c033032611046db90c50802) (q (ReplayFast.packedGroup 6 0x43f40ac90af1b16372401a8e0a815b383c015807d007636a47458cef058600640e8805702162fc4034824b04d2189c07189da811f00ac03e8e8b1c1e00ec00c81d100ae452c0ad822500d1006603e8e0f0056015c01d8e8b1ace36a484a852d0302362c11280191a62045c702407d806637f2034cd6717e236a46778d310f3e362a02dc0f1015901360fa80b109f100ce0268057005610ac047805b17e200cc8c48fb71b9234c40638da880b7016c70780570056023c52b80691b15016e0158057011e016c698804d03a201dc05c405b80ae00ac0478a571b1608ec016804d0282066c03e805b1b5101f6026819b00ae00ac0478a571b16210c70785c904f601f202dc39b00b5023e026808f17e233bc07881d1021612bc239846713bd023e0158057229603e407f808f1b5243f467780bb1c1d023e0158057229603e407f80771b1633bc6d482c3051609ec04740ff82e634c207cc02b00ae05b4026849719de047c6e440e98a6e1142071d169059a0bf415f40b1894a1a840a6407f8c8e173c0a3405b84f607da026c04d1c16015c02d915d1c1d016e0268d671c1600ac02b918719de016c6c58133017636a202dc05b17e201a611d827b20f1016e0158057230e33bc215908916b634c47098e510ffe3812026c3f70056015c6e48d6702ce0aaa01cc5250c5e1142015c02b18b500d613d8035087a0e6c7e185a5222d00ae02b807f009a02c407180e9084e10a46fe8e0f080a382c0158d8b170a04fc709402b81c6015c07484291c1e02c42138dfd212e1dd43d1876f0ef61ddc4208157005634c40cd9051081a00e2015c05b1b52015c07484291c1e02c42138dfd02ae00ac677807f03d6013202dc05701d210a4034829301c6383c05884271bfa425c20287751cda1ddc420815700b501a605880e300ae03a42138dfd212e1dd473681570852383c20a802b19de14540fc90611f0234c41f0840b00d222148278da881d3015c07c8d8b24be03a470540f98162015c03f804d01d2382c8ae844d1c1e18a47b88e13170a37f2074c40501c701fc5f840b180fe2fc403f804d00ae359c29380b11ac203d470740b180fe01346b380570a4e02c470790af1e3902c66c580838ab22e2203fc07f00ae3b4c03f8057005633bc01280031c1e172403387770ede21040418dfd01d202c4926408380ae3c9c70285590bb2177430086b108a21494709407f80ae362c071807f0852019c2b0827b0eee1dbc6e487670ef63d6426c8d67210a381412f8485090610342e188e30106066c69840e3805633ba03fcd8b23a2383a026cbf11c0a01341c08d30809b2fc40268e05005633bc779819900fd0136702843f005633bc02b802d00ee37f40268cb71ace34c404c816501fe36a4777831b0e06038c6c580f50782383c0e6862704ce03e47098fe1052206741238e8681ff32dc6988d67087e00ac677805702c201944428775080a06647368e0b1f8a0ac420a8e130a62242a071c27b046d00e62ac8c710f52177402484b303cd00ae0c1814f007210fc0d0888500562fc201cc02b17e2015c0c180f100723dc47024039807200ac050810b08e6277c2338dfc805703fc02b802b084e038c92f921b1b16060c79287750f46053c702817f1c2503fe02b802b01c6060c28f8ed5215e180479287771082000c707815f0b863da2071c0e30306053c23c8f250eee1eac705817d1c1d038e0c1814f00ae3b4c6c58fed1c1500ae0c180ff1bfa015c071818309b200ac70284850906425c3b987f508ce41cc70784291da6238c6c585c316e5011602283ee830700e46b340e38072038c6b3416b884e133a026cdfd009a381207fcdfd035e34c2071c0ff037235ec0dc80ff006a22a46ca80571e4a1dbc07f818303720fdc3bd8e6b033240ac24d851f231613ec6888d8701c6486c0b541b98306372401a88a907ee015c7b8805701d238020c1cf250eea1e8c3b7877b00ae073c10183f91c9e09e4107814f0142060c0dc8fcb08f23c4a0dcc62d049e114428181b88307060c5f7420f81fe362a101c1cf1b9e119c3e78dda839f03fc02b8ed31b1503fe13d8f250ede1dec7278dc88073015c7b38dfd1f7203fc6c581cf007103fe07a8f671bfa080c8c080ff1c09080e2148e0e81ff00e47dc876f0ef6124407f8e0f0c4e11442818aae81ff10fc7d98d8a81f3189c80440398072362c07a8e0f009f3b4c02b4039852600e4927815d1f721dd4736804f00ae10a48c088e71c0a384c248850701f1013e7898467052600e47078e3901fe15447028e13027e382a01cc039009d02fe0d582830a8a05941e080bf040508261a58c4d031d08162e88b091a9637fa0fec1c702a907e624b81570a2a1ac473841f79e923f0a076d07301da086a0f6c23b047a2fb20f5cdbb0fad016e35b85c9098a177402d854f0aae0f8442484c10926125431d407d9cce01f20f0c2132331071618a87c0827703c40d08c83206607aa08fc0910276066c08f41b980b20af4076922083270e6c35b833a83072ebc3fe8be882ff068473a417d842e3c7a0b6c1671c8103660a880d881ff182c07f41118aaa04420b3c02322963f8c0fe915281af479c06b814c82c71904921415f884e07120acd14b030e3902030c0610942053200cc4290936056428f801882b3188c21486d30a5613540ac908e82b709a481f415989aa) (ReplayFast.packedGroup 6 0x16646c440238032037c011827680fb10ac03e40d1803210ac881914b000a2fc4043808922660bcc0cc8ef905be01bc03ec525089501be01680df023e0f5c6b3807d0742139a016c003003210ac06f844900020344193819100de0f5406b910301ee00140164125803210ac5bd412187fe2fc2039c0190856440c2c98072823f37fc6788e11240e34ca016c02d059902b601c80ac81a3006421480df049200041938191220601cc00285e90be2021c02f84ed1f0d01f600c8d831986096c6c4802f02a631c40688c3100fa344208dc07d0031041e5568ab303b62ac2056cc37003102760e0848a8073015c00c8103007e003c25381bf013a01f401c862d048e041c2f3915d04e900e600c81bf094e040c0078137007e010c01c905923f60064081803f008606fc045811f0916191c76986410abe003c6ac84a7026e027418f8343069e046c75b80ad0dfa1a142238579054a383208fc019094e06fc6de85010a4a002208dc019000606fc253800f026e00fc021805f023201fc2458f1a822f31141ff8c66820f00640818041007e02741748043048e015c31682bf06123e82081d19f003103fe1d983be81f702ec228407f8006191403f40f98aa61eb4072407b854a25d403d40ed82261784195814c81d744cc0d3808881cf182c15140e383961efa02fc05f0299037e00c8057036e015c8839013245218a43fb40d9884e031e295844a81871fdc05dc04310c6450489980e705b502d602f811b02d500361de817b01f60034298820c801b0ef40bd80fb058e1edc10680c9006a3a14044912f001902ce173803f05e502b6626905910dd02760e18cca80fb10ac0df8c4d235606a4045405d88563edc0138a571f05002637e81c3001100ee023810a805b0b7c1794007a0ba02141bf82f3024a08b401040018862017400385cd0076027400081cb029a02b4474861f005a01f2056c007013a00048ae8fee813b1734322843104d61b242fe805702423fba01dc0070c8618f4322805d03a5001e02b8ed30032001c01d8c171d16027401180370f8a09dc052409da2ba027400c40a5848a022204ed2050fed01f66d2840517a101be00c82491f7a05e2003c0071b5101a68ae8056808b42a438180098722022a003c01900ae43948ac8edb02e60014044800706fe3b4c82e4007808a006402b8edb000a021c8ac81730112001c8998a5b108643942e5843109b600248ae90d508e60fcc27884f71ac2113c6178ef900d2188c16f8ee30d1a01bc1db8d8c80df07b450f8a31027a288c51685971449002602b80191db60014044804522b205cc0038ed314b601a4004861f0fed002600c8edb000a021c004884304d610c47c385f709e21b6c712909e80d3006476d800505e60b7c043884321ca09ac2f085e51d6624dc7718364808b015c218805d029a01a40a384a900fa01bc226845b0c8e190400c86230c3e00b412b85651b6a011411a86850b09023e179803f039208ca03ec01921ca3b6c002837f05ce01f431382f280fb439413584311f0e17ec36a853680df10c402e814d0c4e48fa034c43100ba053403780691b4101be8ae843100ba0534016807d1da60064034802d00de010c0da886280df2f3c2028d9a805b006479f914b21fa00dc7a9802d00de04a4122407d886201740a680691da6095c191807d089e188c6d5808f07aa02741fc8bbc813b08c428a8b18811f006478c81b7095901f600c843100ba05340348ed300fa3c6429384ac80fb10c402e8019029a48fc3118dab09d60c8c12b853709da021c0458229000a0a248818e4305ba043434683a480d3006421891591db605cc00284ad045e021a02dc23b01e241d402d404d8c8e455200cc0191931012e79885de806b003c00280c4806718bc021913310c6048c8a080e70912443c12386410d0648b2016cf41006e452c01181ef034a0142015c04d029900660198dfd005610bc02e802d0032174402b8e050a3e00d46c58a571f0e416c7a88cef0c0218b46d480af1c26382c0c085530fc6359a01ac29300ae00b4702802b085e017424d814d0b8600d40c3818102ea062c6b38d311b5201a40b68dc9087a02d201ac01900ae00b4702802b085e017424d814d0b8602cc07586ad08c604b2016c019087e00d4047802d013a00ac02b918700fa061c08381030efa1dfc3d387f30eda08ec076804a813b015c015803514ae362a047c057006a00ac0198bf12296061c6fe4035805601f402b80350a56023c061809c811f00d403e8057005634c40478dc902da486c78e8bf0811f126403e802b19de047c6b387c500ef0fe45f840358056015c03e803501be01dc82d8cef003236a40a88d311c260b0c77f87df219501de00c85c901760294015807d006a416c677843f011e351a01acd8b018e068405d807d00ae00ac67784db003201dc06c83d5046202b401a813b0c16452c0d18bd081b3031c03e8057005633bc0c5914b1c2604ec5f840c7817600646a28d770c162062056c1a1017601f402b802b19de136c03b8dab02a200d4056914b17f902ee03e80b99ece015a056c1a101e21e04641408f9a1203647f4403582ea071c50440198032074403e8e0f0056015c03b803b1d1600d4281852b0a3e36a46778e051c2605440d0814517e243f48b581fd1b1500d6015807d011e05d4707803b0032074402b8da9015a))) (q (q (ReplayFast.packedGroup 6 0x2c60768123028e03b2004c0b10011008e08d802281db0fe406040e793f60bc44f64097801e025c0a2408f89360b8a00cc0671cf2039a001c00301d9002e005808f003102ee05d8018800f002c00c8003000d029600580a500310026004801882b7002c179801880bf017c00c40b5816a0062058c0030161056617b801882a7082400c40af800602ba0a8c00b23e10536001800b03e1051e0059201003105161bf80188283002c118408180060202017c00b005d04f60058ef88277002c41641378f160062099c003040104be00181fa825b43ac00c412b80163632094c00b04b5037606e80188247463400c4121a266006208fc00b231d04760e0801882333b2c00c4117a2ca0062087c00b240a0062085c0190016214207dc1b3003103e678c801881ef002c8c840f58006072a079c863003103ae7bc8018811b023400c404180820062074c00b1b1d03960058d8881c7002c6c240d7801632d206ac00b1985034e005828881a3002c6884085810a0062066c00b07a9032e00583d6818b002c13640c3801609ba060c00b1af502fe0058252806f00dc00c402180060082045c08b0031021e04380188113022400c40bd837e0062059c1ab003102a60d880188087010c00c409d829e338204dc00b1b0502468298ed480fb27740248a2080f7006404e82f680e7019c3bb8e13220a37f2037cd331ad237fc05e8c5c80db006401a80c523be021a027c30f07f9013600c800301d5011600c800b016500e600c8041044e0222019c003015100c60058256805b002c13840118c461132005c04f0015003600c800322824634860886301aa0952005c0571c1e003407a8019001600b4317801108a202ec6e4402d9c1e00b400c809b17e2101401880911c1500c600c800d013600440058d511b9634740fc9252805b0064005809b084e1134225862d018500ae001851f093600aa00ac9f500662752006c0571da6383c02b8031002a0034016842b00e600e40f9844a805b015c0188015001a18b40168c64802b087400c400d80ae113400c803102463c8402b842b001a0064021807a801b003402b842b002a00640058057063a0114043808900620f1c86485d101be01b40f98195018209d415f830d1d060132036c0190016015c18e8045011200c41e390c90ba2037c04d827500520afc06980f305fe01363738eaf0195011601885d1049900560068057085600c42e8824d0032015c215803101be026c5eb806c801b00640018031078e0b8402b842b2192174406f81230016026c5f8800d005201bc04380bf008a465403e80210422191c31f804d0156006421590c90ba214c40f9818d062e1b8400a407d803201bc02b800b02460b8401885d12192003404d842b005202fc8ca80df008a021c1e38bf108ba027c22c80ab0a6207cc18b8163002b45041b38b39002a01f205fc0030c8a190c04f81ac8157114402b406f8032010c02b809b00dd01f62028c6680df10ac036403180de00c403e40918032002c05d892c80fb006402b800b013603ec036407b813601b203bd141003100c603780570c5a315c00c806f013600c2037c05721fe015c00c809b17e2101400580771a1201bc82d862d0c5e180452b8d191966068c69f4077803201bc82d8039033201cc09c862d0c5e180404d8bf114ae03e403d879500ee33fc66685590d66071203bc09100ee047418a856e80f7210490a4077812220543ca876721c20c546da406f803200e40cc8073027218b43178a570016026c5f88023032209947218005011209e483487bb0f7a38fc3fa87931cda0394037807719e635b45ff8e1480ef3884400908319fd01be6598efb1a6d00fe1708fa68017002c02b40118022006201cc019010e022c00282a71c8500ce0f189f0801700640058011813601da005ced3002200e40058dc90032048c8a0918d091200cc1dd400b8032002c31680390022048c037803f1fed01be005862d1c16372400c809b024100fe00c86470aee4632016c02d0031002e005857f00723b4c92e806f03a203a2008c019007e06ec043400ba4ba006400580ab0246218c2bd844d003200e404384510a6e0744007807d082a133431e86850af2035a005c0190156021c228800f00723b4c03e800b082a109c29b8e570999002e00c8ed30156021c00780d11cfa114403e80390e02017c03084ab0a6e3c64005812f067a05a40ff900504ea0332005c019000600e4055808708a23b4c00780d100c214dc78c81d110c6026c02f8e7d024615ec03e8bf102560e341e087b7001618fc05f810f21f201ea005c0191da602ac043800f01a200e422880610a6e02fc00c8003007202ac04384511da6003c06880610a6e017c03e838d07821edc0958f1903a212a473e8011000a048c431857b01362fc400580e300f701ec08b80d71292163206bced300dd03460018417083e150c09b81190b9d02ae00c81ab00724974074407d80320a140de808a80df006404d806f1aca2dfc5f7406f80de00e46b180190c5a026c0558451006614da037c01916fe3c6404d80f500d900b604d82aa8047008c69e80190046026c2158b7b0fed008e00c802d1bfa037c068819100462fc403e80d71c860014043808922660bcc0cc8ef905be01ba06bc0df0046042c5f8836106ae035c709824b13c627741d086b11ac9035e08582b91b1a) (ReplayFast.packedGroup 6 0x27c04d807b031606240bb8c5b00ca1dcc3c3800d19e234cc72a8bb91b66118c703802b011240ec24186ca801b0074030808f001601ec0c58c5b001a08ec00c400d811e00741d08061001604e403d818b18b601943ba87a30ee61e1c0bb8189013e015c05c800d003e02146768d2f07f207942878bb91b8e0664701846300860234048918a80f70034047807b013e02e4066801d0282052204dcf1d00c1023e0588060811315c4091408599da359404e8e10803b02e46b3400b80ae109c05c8061003a00ec06e8e9d05be0b740428f7102e2002a042c085003a018405c80dd1d3a0c2c18082df02d60d8c03080b11472286c14a811f1465021600e8061017200ec7458084803b02244ec801d0172026c51a89e9011e027c0668a390666351a04fc0d900ad026e02b8427018e02e402b8427001a27a404780cd015e033c51c80331486291c3898d68803b007403080b10476286c01c80e0803b01844ec80b113d20c9c51a823b143600e405f8031061a15fc00e8a42811f01840588057017207740ef8a39147a14ac0258696811301ec042c00d005901ee006804080c302e401b812102ce056c09e805902c649c202eca3d13b2078c51c400d80ba015c30f8f1d001a014600b8056807b0094028400d885a017401e80570c3e003201ec03700ba10b401e86df00ae188c0b3812102b601ec09e80611de20bac0b6403d810a00dc0ad803d007202ca042c03700ba015c311807b810e0294015805d1f12023c03d8455016901fe11d83a480bf03c4677405d80ae10b422640078112021c90180072205014e09b80ca809704dc0a340179ece000e00b8e0f00ba012c0298c5b08524574006816701be00dc09688e71d6e39f47058087024204f402f80250eca000c22781f30b19017e01b812d22ba239c214800d02ce048409e81691d6e021c0548e7d1c1604bc028810103de1d94190858d0bc2017a029c037010e04840b3920302f6440a025cdfd00a601fc06f8017009600dc0968087033202148ae8e0b0aaa10a4006809b07ee334204dc78f1a6102167018dfb19da34bc28390ee80ff012c0298473002e37f403f805d19d901fe05880df08ce01fc28185071c0610a4227861f1c1600c4088407f88ce02c406f807f010e04b40cc90ef1a5e34ac248820b2212000462d407f808601fc0b2921880ff101401b40538096005c029855500fe03946fd8ced047a3ed466b87f880ff014c2bf842911ce00341fb8dca80a7005c705915d16b63842025c04b00ba014a025ce0f002f174400b807f010a012c2ac812d006e019c3bb8841008601fc7eb8f1d16b63952025c55900fe012c7898cee8097012c03f814b1a61012e03f808500d61ddc3b988410fea15641f18fd7009614c4709404b88c6018c2e884510c02012c35684b304b2076451e40858ba202c401b8087025a034401781990f1e014c06a4017802e316a03fc07f00a602140b38279239a41ca029c0250202014a042c16704f21744020922f062d01c606f8d6680bb457478e405594ba028c4ef404798b60106085801780ba030400b862921fd005e02a80b10136005c002808902d2048409e80cb00820e84709404189ce02c200bc0c100aa02c402e8047011606640448041085601c4881809b002e027c04280d3026205cc1ab8361004600fc7ce80bf052e18a47038d0301e20b42069c42b0265027e745921b031600ec066814104962772042c05500ff043c928405d80ba0fe402a405d8136043c6a9404780aa043c04d8093085601c488190ff08960434060862900ba0104069839102a202140b4804500aa043c04d8017008e14dc0118185028208145404047816210ac225850321fe18a42578e8b1ee2062c2638155008e05640a08a7713ba2a045418a790cae03c4077914480bb05a4881842b008a026c0438007023601fc026805d013d015601b81672406048409e80548183030407192032206062c06d40e3802e044c01880b104760752060c09b00ba044c06d8023018202c411d803108f2289a06dc0c31c86480c0ba80b0818300dc90180870242440c06d91ca8137043c00b8f670136037c6fb842b1d22037c07182d319dd026e00b85c91ece030409a809b137e067a04dc43b01f2026c0be8d28826b10ec2158e9101f204a40bc813502fb126416c417988563a4409485c908ce26fc41d904b0bb6382c0bc8cf081833d9c2158e9119fa03020bdc13d03de01420bcc6292139030600b835b018105d611d80311435005e0ba80170856480c099c0c300e1005e215813102ea00dc9018087220613440c581730046081c0a28017026505d60879218820b00dc082804c829b0c3c74e40e185fe02fa06dc2e101c2036c0a68050816700dc04380b302db49c402c416b860e3a7204ac0bd012905a616f82dd01a5059e01b808882cb45747054163806e0094084c087011201543ee8052808f011c0844029808e00a205fc047017d00c6023803080a7014c5f8405580aa2fc2028c05117e1016602c8bf081fb03f45f84105820a2fc2080c10117e100960128bf0806f00dc5f8415583a205520a9c153032d02be21380ae812b037c04a40978132025a004c009006500ae213802a80bb017402b41618e5e1a62009c32d002500f601e805680a700dc0294055806e0152028c03700a104c6098805682bf0e1c0a3c3050195)) (q (ReplayFast.packedGroup 6 0x560cc800e801709e40054013800a0482007c005010d002e0008166800b00dc000c04b0ba2010462d800101da020c0254001816200146b38001007e003c002c04b000a1e843b880670ba2011a002c0010016001403387771e5a00c2002c1d118b600840248015000a00ca000c04b0ba20004023400b801a002c0ab86010076316a005c6010076316c00e800d001638142848023033203ca005c04b0006019c3bb87e10ece048c2b980770c0200ec00680131b52064c189800b03c234c200ec01d0095000602580011c15005600a8008802f08e400b404b9c1e01a478e4001800201e2005c00b0129012609280568087002c357403f96b6015a01dd0ff00ad00e609f8056806b002c09440338896015a018c0011e9500b600588d28057188c02b40298852015a013c00b031d008e00081e8804310ac02b401b801603a2001c0031c25006600082a0802f000414e40158c52015a007c057002e003a009c057090a03fc00a40018002015a008c01b00da40548074007804a03f40824001802600440038001003200dc043802502ce009c0e880410186008c04b80208047002c0e884db18b602f407d8fa2803b181c7054019800e009c058839b021e0fe46cc400780323c74003915d0039001e001857f004e00641938013000202840e88039017e1a0c163830b00520bc44ed81e303ba075c00380e700462812014c019007202fc1858001058e009c1938013014207444f081e303ba075c00389fb142a008e292816f007d007600c80130c5202c40008131005a22da00cc16300010056091857300ee022424186c50031004e0018001004e05040988c5d0006002c0958163080a382c8ae8e110ab201ca003ca9714be000c178857f006100060058001000e007401381d1072e11cc01d80150a4a33bc02f8c5b029e004c0838aab017a063a009c00b004e00540038cef07f2007429280130c520e5c0948467073636846e0808900ee048c24184850ae63a6a00ac00118b6004c0008007004e008c01583f900520054668402b806a02c2011c0130002001c00583f91b8200a400ac0890231004e7058405000d0006013800701620e6c0004007804e074401b8015000e0074009801188520042009c037004e0744015800b004e0744009818f0d1200b44f440138006002c0118473006e021c01381d1022a00b451d89d9148604a40ee88b3073627a442a8857032e049c3ea87cb146e004c0a18a4506be28d2011c037010e059c00e802703a2008c00583ad08e6009c0e88397005a28d451d81290736276402e81dd014e1d144f488451991008e938804e802b002c01b801d004e07441cb80230a4a040c0c78689002a00ae938815a803b000c013812b0736007400180270056381c0318033006e021c081819919de002c00181d100dd00ce013803319de000c0958035a12e1dcc3c3876d02ae119c02d40338016000c6ff402b8016000c01380330056386c0019213025500ce01380330057425c3ba8e6d005500ce001800b0256009c67c8f250eee1eac8ae8e5f1c3100ae0018c431a05009e0288d66803b000462d40198c5214942428e7a801f000c6b4400d801637f2000c0010081001600585368007002c02b8003000900262268056800b002c00e80570e0a00ac0028061085600240068ecf01ea1b9432f819c801b002c02b800f00461c142158009001a009c08d811d009602dc0a690ff016e02c4382888900320e8403e40198176024a006c05700c21c14006400f8016015c21580610e0a14dc019800d801a0122002c01d000a0312006c00b1d9e42b43734005801600ac00e800d0086045c0b18019000a01c462d88d301620e843e34005816200141d08070800b18041d5811d15021c243908a8314f613cc043808b001e0014040830f061a01f200cc00d0e0a0d841ae80191e1a398401a82df02b500663828057003206742f8802c809700dc0844043801a010c00587050a6e0edc024865f1e1a033c7308361069a0b840648035028a388c2384021804208b40ad404380ae1c14029400d80ae010c382804b001a014a025c04300ae1c140258053806610a4016404b801603ac344800b08e627c44f9812907421aba021c00b08e61c14021836106ba012c29b80eb19de1a2489c89f113fe3ff438989fa8097002c382804b02521abc1d083b713e229ec78681df13b9012e0058473151a29dc38c8a848087002c38280430a6e01260248a8315021c2c53d404980922aa43928a9a80931c3438c8a988087002c00680eb0d1227fc4f8870d13f900ae00e80570e0a03dc09b80cd00a6012c09d835906120c1c015804900860152030c26b0081015600584730e0a14dc19a807504b23b14357805519750126005870500ae00740158053061203341ac80f701d6286402480230d110126382801d00ae012c066835900a60c24183802b008700f403f80b0805700242158019803200b200fc00b02c61a2200ec02b148e007c51c87170e1a1c643898a41148a28f45218ee11ffa007200fc0510e0a014c025801e80571c1400480510e0a010c0158a388087002c02b80431482111c51e84290e561c9402440438016015c214804314721ca4391804994860584522404380a21c14015c15f00a6007e183801d93b2286c0248058803310a4004400d8016037c0a9400b80c2015c0058139003a) (ReplayFast.packedGroup 3 0x2c09c800100420024028800b001a05740ab804301ae0d6c65f400180060114002800100a2004c007802506520264003804d007a438c008400b80160054010801700ca1dd43d187771e5a006c00c80230c02140c055401b801201448ec8d64802f0084004800b00d61ddc3b3801720d2006a00bc0090042000403587730fea039477d816301a9003e05680038006000400e80090042009c01f801f02c6003c01a802f0ff5003e009800f0006002c00e80010042009c01f8039003e01943bb8f2d0be6005c02c40278012382c08985550042000400e8051005a058c01389f68043316c00ec0410013000c014802b0011))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24734 : (runProg 6 (evenMask 217) (s24734,get4 s24734 0) p24734).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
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
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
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
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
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
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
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
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6647 := (m.poolC false [43, 54] [58] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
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
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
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
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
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
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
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
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h18 h21 h22 h34 h36 h38 h44 h55 h72 h82 h85 h98 h103 h108 h119
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u34 (R u18 (R u1 Z45 1) 18) 34)
  have u17 := (R u21 (R u18 (R u1 Z836 1) 18) 21)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6645 u44 44) u55 55) u108 108) u119 119)
  have u89 := (R (R (R (R Z6646 u44 44) u55 55) u108 108) u119 119)
  have u59 := (R (R (R (R Z6647 u44 44) u55 55) u108 108) u119 119)
  have u123 := (R (R (R (R Z6648 u44 44) u55 55) u108 108) u119 119)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s24734 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3663,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z822,(R (R Z4768 u8 8) u72 72),Z822,Z822⟩,⟨(R u36 (R u34 Z1830 34) 36),(R (R Z6899 u55 55) u119 119),(R u36 (R u34 Z1830 34) 36),(R u36 (R u34 Z1830 34) 36)⟩,⟨Z2859,(R (R Z7823 u44 44) u108 108),Z2859,Z2859⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),(R (R Z3982 u8 8) u72 72),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u21 Z1162 21),(R (R Z4857 u8 8) u72 72),(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R (R Z2195 u44 44) u59 59),(R (R Z7116 u55 55) u119 119),(R (R Z2195 u44 44) u59 59),(R (R Z2195 u44 44) u59 59)⟩,Z3093⟩,⟨⟨Z602,Z4228,Z602,Z602⟩,⟨(R u91 Z1423 91),Z5192,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2434 u103 103),(R (R Z7290 u55 55) u119 119),(R Z2434 u103 103),(R Z2434 u103 103)⟩,(R (R Z3262 u119 119) u123 123)⟩,⟨⟨Z712,Z4552,Z712,Z712⟩,⟨(R u91 Z1580 91),Z5749,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2648,(R (R Z7665 u55 55) u119 119),Z2648,Z2648⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3743,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u27 Z945 27),(R (R Z4788 u8 8) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1902 101),Z6935,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2898,(R (R Z7844 u55 55) u119 119),Z2898,Z2898⟩⟩,⟨⟨Z459,(R (R Z4018 u8 8) u72 72),Z459,Z459⟩,⟨(R (R Z1225 u8 8) u22 22),(R (R Z4899 u8 8) u72 72),(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,⟨(R u101 Z2311 101),Z7162,(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u121 Z3142 121)⟩,⟨⟨(R Z642 u5 5),Z4312,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R Z1496 u89 89),Z5405,(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨Z2464,(R (R Z7368 u55 55) u119 119),Z2464,Z2464⟩,Z3278⟩,⟨⟨Z733,Z4648,Z733,Z733⟩,⟨Z1626,Z5871,Z1626,Z1626⟩,⟨(R u36 Z2664 36),(R (R Z7712 u44 44) u108 108),(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3816,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1008,(R (R (R Z4809 u8 8) u22 22) u72 72),Z1008,Z1008⟩,⟨Z2011,Z7003,Z2011,Z2011⟩,(R u121 Z2933 121)⟩,⟨⟨Z502,Z4068,Z502,Z502⟩,⟨Z1307,(R Z5088 u22 22),Z1307,Z1307⟩,⟨(R Z2354 u38 38),Z7201,(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3186⟩,⟨⟨Z675,Z4380,Z675,Z675⟩,⟨Z1528,(R Z5475 u22 22),Z1528,Z1528⟩,⟨(R u121 Z2516 121),(R (R Z7427 u44 44) u108 108),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3300⟩,⟨⟨Z768,Z4712,Z768,Z768⟩,⟨Z1646,(R (R Z6786 u44 44) u108 108),Z1646,Z1646⟩,⟨(R Z2699 u100 100),(R (R Z7776 u44 44) u108 108),(R Z2699 u100 100),(R Z2699 u100 100)⟩,Z3525⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3864,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R Z4832 u8 8) u72 72),(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨Z2112,Z7023,Z2112,Z2112⟩,(R u121 Z2974 121)⟩,⟨⟨(R u91 Z550 91),Z4146,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1381 91),Z5162,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2392,Z7267,Z2392,Z2392⟩,Z3205⟩,⟨⟨Z691,Z4478,Z691,Z691⟩,⟨Z1546,(R Z5505 u22 22),Z1546,Z1546⟩,⟨(R Z2589 u82 82),(R (R Z7469 u44 44) u108 108),(R Z2589 u82 82),(R Z2589 u82 82)⟩,Z3316⟩,⟨⟨Z793,(R (R Z4748 u8 8) u72 72),Z793,Z793⟩,⟨(R u36 (R u34 Z1726 34) 36),Z6859,(R u36 (R u34 Z1726 34) 36),(R u36 (R u34 Z1726 34) 36)⟩,⟨Z2780,(R (R Z7798 u44 44) u108 108),Z2780,Z2780⟩,Z3603⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3670,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z827 u72 72),(R (R Z4773 u8 8) u72 72),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R (R u36 Z1843 36) u44 44),Z6908,(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩,⟨Z2873,(R (R Z7827 u44 44) u108 108),Z2873,Z2873⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R (R Z3990 u8 8) u22 22) u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R (R Z1196 u85 85) u119 119),(R (R Z4872 u8 8) u72 72),(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨(R (R Z2219 u108 108) u123 123),(R (R Z7143 u55 55) u119 119),(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,(R (R Z3101 u108 108) u123 123)⟩,⟨⟨Z612,Z4244,Z612,Z612⟩,⟨(R u91 Z1427 91),(R Z5215 u22 22),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2439,(R (R Z7300 u44 44) u108 108),Z2439,Z2439⟩,Z3266⟩,⟨⟨Z716,Z4604,Z716,Z716⟩,⟨(R u91 Z1590 91),Z5813,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2652,(R (R Z7670 u44 44) u108 108),Z2652,Z2652⟩,Z3417⟩⟩,⟨⟨⟨(R (R Z87 u82 82) u98 98),Z3750,(R (R Z87 u82 82) u98 98),(R (R Z87 u82 82) u98 98)⟩,⟨(R u91 Z970 91),(R (R Z4794 u8 8) u72 72),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1934 101),Z6942,(R u101 Z1934 101),(R u101 Z1934 101)⟩,Z2902⟩,⟨⟨Z478,(R (R Z4026 u8 8) u72 72),Z478,Z478⟩,⟨Z1232,(R (R Z4903 u8 8) u72 72),Z1232,Z1232⟩,⟨(R u101 Z2320 101),Z7177,(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u121 Z3150 121)⟩,⟨⟨Z648,(R Z4326 u22 22),Z648,Z648⟩,⟨Z1501,(R Z5431 u22 22),Z1501,Z1501⟩,⟨Z2471,(R (R Z7377 u44 44) u108 108),Z2471,Z2471⟩,Z3282⟩,⟨⟨Z751,Z4664,Z751,Z751⟩,⟨Z1630,(R (R Z6746 u55 55) u119 119),Z1630,Z1630⟩,⟨Z2674,(R (R (R (R Z7716 u44 44) u55 55) u108 108) u119 119),Z2674,Z2674⟩,Z3491⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3828,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z1025,(R (R Z4813 u8 8) u72 72),Z1025,Z1025⟩,⟨(R (R Z2058 u100 100) u103 103),Z7010,(R (R Z2058 u100 100) u103 103),(R (R Z2058 u100 100) u103 103)⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩,⟨⟨Z508,Z4096,Z508,Z508⟩,⟨Z1346,(R Z5098 u22 22),Z1346,Z1346⟩,⟨Z2371,(R (R Z7241 u44 44) u108 108),Z2371,Z2371⟩,Z3193⟩,⟨⟨Z679,Z4412,Z679,Z679⟩,⟨Z1533,(R Z5480 u22 22),Z1533,Z1533⟩,⟨(R u121 Z2529 121),Z7438,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3304⟩,⟨⟨Z773,Z4720,Z773,Z773⟩,⟨Z1650,(R (R Z6822 u44 44) u108 108),Z1650,Z1650⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R (R (R Z7780 u44 44) u55 55) u108 108) u119 119),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3563⟩⟩,⟨⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),Z3874,(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨Z1137,(R (R Z4842 u8 8) u72 72),Z1137,Z1137⟩,⟨(R u34 Z2137 34),(R (R Z7046 u44 44) u108 108),(R u34 Z2137 34),(R u34 Z2137 34)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u91 Z558 91),Z4162,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z5176,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨Z2406,(R (R Z7272 u44 44) u108 108),Z2406,Z2406⟩,Z3209⟩,⟨⟨Z700,Z4508,Z700,Z700⟩,⟨Z1550,Z5674,Z1550,Z1550⟩,⟨(R (R Z2593 u82 82) u98 98),(R (R Z7473 u44 44) u108 108),(R (R Z2593 u82 82) u98 98),(R (R Z2593 u82 82) u98 98)⟩,Z3339⟩,⟨⟨(R Z801 u8 8),(R (R (R Z4753 u8 8) u22 22) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u36 Z1775 36),(R (R Z6863 u44 44) u108 108),(R u36 Z1775 36),(R u36 Z1775 36)⟩,⟨Z2788,(R (R Z7802 u44 44) u108 108),Z2788,Z2788⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3694,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R (R Z878 u82 82) u85 85) u89 89),(R (R Z4778 u8 8) u72 72),(R (R (R Z878 u82 82) u85 85) u89 89),(R (R (R Z878 u82 82) u85 85) u89 89)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),Z6917,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38)⟩,⟨Z2877,(R (R Z7831 u44 44) u108 108),Z2877,Z2877⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z3998 u8 8) u72 72),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R (R Z1200 u85 85) u119 119),(R (R Z4882 u8 8) u72 72),(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨(R u37 Z2278 37),Z7151,(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u57 Z3106 57)⟩,⟨⟨(R Z616 u108 108),(R Z4254 u22 22),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1446,(R Z5320 u22 22),Z1446,Z1446⟩,⟨Z2449,(R (R Z7336 u44 44) u108 108),Z2449,Z2449⟩,Z3270⟩,⟨⟨Z720,Z4614,Z720,Z720⟩,⟨(R u91 Z1597 91),Z5849,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2656,(R (R Z7676 u55 55) u119 119),Z2656,Z2656⟩,Z3443⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3762,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u91 Z979 91),(R (R Z4798 u8 8) u72 72),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1941 101),(R (R Z6975 u44 44) u108 108),(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R Z2907 u119 119)⟩,⟨⟨(R Z485 u2 2),(R (R Z4036 u8 8) u72 72),(R Z485 u2 2),(R Z485 u2 2)⟩,⟨Z1240,Z5003,Z1240,Z1240⟩,⟨Z2335,Z7182,Z2335,Z2335⟩,Z3172⟩,⟨⟨Z666,(R Z4348 u22 22),Z666,Z666⟩,⟨Z1510,(R Z5445 u22 22),Z1510,Z1510⟩,⟨Z2481,(R (R (R (R Z7381 u44 44) u55 55) u108 108) u119 119),Z2481,Z2481⟩,Z3292⟩,⟨⟨Z755,Z4680,Z755,Z755⟩,⟨Z1635,Z6758,Z1635,Z1635⟩,⟨Z2680,(R (R Z7721 u55 55) u119 119),Z2680,Z2680⟩,Z3510⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3837,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1035,(R (R Z4819 u8 8) u72 72),Z1035,Z1035⟩,⟨(R (R (R Z2062 u72 72) u100 100) u103 103),Z7015,(R (R (R Z2062 u72 72) u100 100) u103 103),(R (R (R Z2062 u72 72) u100 100) u103 103)⟩,(R u57 Z2949 57)⟩,⟨⟨Z512,Z4120,Z512,Z512⟩,⟨(R Z1356 u89 89),Z5118,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨Z2377,(R (R Z7258 u44 44) u108 108),Z2377,Z2377⟩,Z3197⟩,⟨⟨Z683,Z4436,Z683,Z683⟩,⟨Z1537,(R Z5492 u22 22),Z1537,Z1537⟩,⟨(R u34 Z2553 34),(R (R Z7454 u44 44) u108 108),(R u34 Z2553 34),(R u34 Z2553 34)⟩,Z3308⟩,⟨⟨Z777,Z4728,Z777,Z777⟩,⟨Z1654,(R (R Z6832 u44 44) u108 108),Z1654,Z1654⟩,⟨Z2753,Z7786,Z2753,Z2753⟩,Z3575⟩⟩,⟨⟨⟨(R Z296 u72 72),Z3880,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R (R Z1144 u82 82) u85 85),(R (R Z4846 u8 8) u72 72),(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨(R (R Z2164 u98 98) u108 108),(R (R Z7061 u44 44) u108 108),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,(R u121 Z2982 121)⟩,⟨⟨Z576,Z4178,Z576,Z576⟩,⟨(R u27 Z1398 27),Z5181,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2415,(R (R Z7277 u44 44) u108 108),Z2415,Z2415⟩,(R Z3234 u59 59)⟩,⟨⟨Z704,Z4532,Z704,Z704⟩,⟨(R u27 Z1554 27),Z5723,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2623,(R (R Z7477 u55 55) u119 119),Z2623,Z2623⟩,Z3373⟩,⟨⟨Z806,(R (R Z4757 u8 8) u72 72),Z806,Z806⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R (R (R Z6867 u44 44) u55 55) u108 108) u119 119),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2794,(R (R Z7813 u55 55) u119 119),Z2794,Z2794⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3718,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R u18 (R (R Z908 u2 2) u17 17) 18) u22 22),(R (R Z4783 u8 8) u72 72),(R (R u18 (R (R Z908 u2 2) u17 17) 18) u22 22),(R (R u18 (R (R Z908 u2 2) u17 17) 18) u22 22)⟩,⟨(R u101 Z1893 101),Z6926,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R Z2881 u55 55),Z7839,(R Z2881 u55 55),(R Z2881 u55 55)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4006 u8 8) u72 72),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1210,(R (R Z4887 u8 8) u72 72),Z1210,Z1210⟩,⟨(R u37 Z2291 37),(R (R (R (R Z7156 u44 44) u55 55) u108 108) u119 119),(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u121 Z3132 121)⟩,⟨⟨Z624,Z4292,Z624,Z624⟩,⟨Z1476,Z5366,Z1476,Z1476⟩,⟨(R Z2456 u44 44),Z7349,(R Z2456 u44 44),(R Z2456 u44 44)⟩,Z3274⟩,⟨⟨Z724,Z4628,Z724,Z724⟩,⟨Z1618,Z5857,Z1618,Z1618⟩,⟨Z2660,(R (R Z7698 u44 44) u108 108),Z2660,Z2660⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3792,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z989,(R (R (R Z4802 u8 8) u22 22) u72 72),Z989,Z989⟩,⟨(R u37 Z1962 37),Z6988,(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u57 Z2923 57)⟩,⟨⟨Z497,(R (R Z4044 u8 8) u72 72),Z497,Z497⟩,⟨Z1249,(R Z5073 u22 22),Z1249,Z1249⟩,⟨Z2348,(R (R Z7195 u44 44) u108 108),Z2348,Z2348⟩,Z3179⟩,⟨⟨Z671,(R Z4364 u22 22),Z671,Z671⟩,⟨Z1519,(R Z5461 u22 22),Z1519,Z1519⟩,⟨Z2485,Z7385,Z2485,Z2485⟩,Z3296⟩,⟨⟨Z760,Z4696,Z760,Z760⟩,⟨Z1642,(R (R Z6772 u44 44) u108 108),Z1642,Z1642⟩,⟨Z2688,Z7772,Z2688,Z2688⟩,Z3519⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u100 100),Z3860,(R (R Z192 u72 72) u100 100),(R (R Z192 u72 72) u100 100)⟩,⟨(R Z1039 u82 82),(R (R Z4826 u8 8) u72 72),(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨(R u121 Z2100 121),(R (R Z7019 u44 44) u108 108),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u91 Z541 91),(R Z4132 u22 22),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1365 27),Z5136,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2381,(R (R Z7263 u55 55) u119 119),Z2381,Z2381⟩,Z3201⟩,⟨⟨Z687,Z4452,Z687,Z687⟩,⟨Z1541,(R Z5496 u22 22),Z1541,Z1541⟩,⟨(R u34 (R u18 Z2560 18) 34),Z7465,(R u34 (R u18 Z2560 18) 34),(R u34 (R u18 Z2560 18) 34)⟩,Z3312⟩,⟨⟨Z784,(R (R (R Z4736 u8 8) u22 22) u72 72),Z784,Z784⟩,⟨Z1658,(R (R Z6849 u44 44) u108 108),Z1658,Z1658⟩,⟨(R (R Z2776 u22 22) u38 38),Z7793,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3593⟩⟩,⟨⟨⟨Z317,(R (R Z3974 u8 8) u72 72),Z317,Z317⟩,⟨Z1148,(R (R Z4851 u8 8) u72 72),Z1148,Z1148⟩,⟨(R (R Z2169 u98 98) u108 108),Z7074,(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,(R Z3074 u59 59)⟩,⟨⟨(R Z591 u44 44),(R Z4194 u22 22),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u27 Z1403 27),Z5187,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2429 u103 103),Z7282,(R Z2429 u103 103),(R Z2429 u103 103)⟩,Z3247⟩,⟨⟨Z708,Z4542,Z708,Z708⟩,⟨(R u27 Z1565 27),Z5736,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2644 u123 123),(R (R Z7636 u44 44) u108 108),(R Z2644 u123 123),(R Z2644 u123 123)⟩,Z3380⟩,⟨⟨Z813,(R (R Z4764 u8 8) u72 72),Z813,Z813⟩,⟨(R u36 (R u34 Z1822 34) 36),Z6878,(R u36 (R u34 Z1822 34) 36),(R u36 (R u34 Z1822 34) 36)⟩,⟨Z2802,(R (R Z7819 u44 44) u108 108),Z2802,Z2802⟩,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33),Z3665,(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33)⟩,⟨(R Z824 u72 72),(R (R (R Z4769 u8 8) u22 22) u72 72),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u36 (R u34 Z1831 34) 36),Z6901,(R u36 (R u34 Z1831 34) 36),(R u36 (R u34 Z1831 34) 36)⟩,⟨Z2870,(R (R Z7824 u44 44) u108 108),Z2870,Z2870⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R (R Z3984 u8 8) u72 72),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1180,(R (R Z4858 u8 8) u72 72),Z1180,Z1180⟩,⟨Z2207,(R (R Z7121 u44 44) u108 108),Z2207,Z2207⟩,Z3096⟩,⟨⟨Z603,Z4232,Z603,Z603⟩,⟨(R u91 Z1424 91),Z5199,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2435,(R (R Z7292 u55 55) u119 119),Z2435,Z2435⟩,(R (R Z3263 u119 119) u123 123)⟩,⟨⟨Z713,Z4592,Z713,Z713⟩,⟨(R u91 Z1584 91),Z5750,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2649,(R (R Z7667 u44 44) u108 108),Z2649,Z2649⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3745,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u27 Z954 27),(R (R Z4790 u8 8) u72 72),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1903 101),Z6938,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2899,Z7850,Z2899,Z2899⟩⟩,⟨⟨Z471,(R (R Z4020 u8 8) u72 72),Z471,Z471⟩,⟨(R (R Z1227 u8 8) u22 22),(R (R Z4900 u8 8) u72 72),(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨(R u101 Z2313 101),Z7163,(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u121 Z3143 121)⟩,⟨⟨(R Z643 u5 5),(R Z4314 u22 22),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R (R Z1498 u85 85) u89 89),Z5408,(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,⟨Z2465,(R (R Z7370 u44 44) u108 108),Z2465,Z2465⟩,Z3279⟩,⟨⟨Z739,Z4652,Z739,Z739⟩,⟨Z1627,Z6723,Z1627,Z1627⟩,⟨Z2665,(R (R Z7713 u44 44) u108 108),Z2665,Z2665⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3817,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1014,(R (R (R Z4810 u8 8) u22 22) u72 72),Z1014,Z1014⟩,⟨(R u36 Z2028 36),Z7005,(R u36 Z2028 36),(R u36 Z2028 36)⟩,(R u121 Z2939 121)⟩,⟨⟨Z504,Z4072,Z504,Z504⟩,⟨(R u18 Z1324 18),(R Z5090 u22 22),(R u18 Z1324 18),(R u18 Z1324 18)⟩,⟨(R Z2355 u38 38),(R (R Z7231 u44 44) u108 108),(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3187⟩,⟨⟨Z676,Z4396,Z676,Z676⟩,⟨Z1529,(R Z5477 u22 22),Z1529,Z1529⟩,⟨(R u121 Z2519 121),Z7430,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3301⟩,⟨⟨Z770,Z4714,Z770,Z770⟩,⟨Z1647,(R (R Z6791 u55 55) u119 119),Z1647,Z1647⟩,⟨Z2700,(R (R Z7777 u44 44) u108 108),Z2700,Z2700⟩,Z3545⟩⟩,⟨⟨⟨Z247,Z3866,Z247,Z247⟩,⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u22 22),(R (R Z4836 u8 8) u72 72),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u22 22),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u22 22)⟩,⟨Z2117,(R (R Z7025 u55 55) u119 119),Z2117,Z2117⟩,(R u121 Z2975 121)⟩,⟨⟨(R u91 Z554 91),Z4154,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1387 91),Z5172,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2401,Z7269,Z2401,Z2401⟩,Z3206⟩,⟨⟨Z694,Z4480,Z694,Z694⟩,⟨Z1547,(R Z5506 u22 22),Z1547,Z1547⟩,⟨(R (R Z2590 u82 82) u98 98),(R (R Z7470 u44 44) u108 108),(R (R Z2590 u82 82) u98 98),(R (R Z2590 u82 82) u98 98)⟩,Z3317⟩,⟨⟨Z796,(R (R Z4749 u8 8) u72 72),Z796,Z796⟩,⟨(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38),Z6860,(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38)⟩,⟨Z2781,(R (R Z7799 u44 44) u108 108),Z2781,Z2781⟩,Z3604⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3689,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z828 u72 72),(R (R Z4775 u8 8) u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u37 Z1879 37),(R (R Z6910 u44 44) u108 108),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2874,(R (R (R (R Z7828 u44 44) u55 55) u108 108) u119 119),Z2874,Z2874⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R (R Z3992 u8 8) u22 22) u72 72),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R (R Z1197 u85 85) u119 119),(R (R Z4874 u8 8) u72 72),(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨(R (R Z2220 u108 108) u123 123),(R (R Z7145 u44 44) u108 108),(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,(R (R Z3102 u108 108) u123 123)⟩,⟨⟨(R Z613 u108 108),Z4246,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u91 Z1428 91),(R Z5221 u22 22),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2443,Z7301,Z2443,Z2443⟩,Z3267⟩,⟨⟨Z717,Z4608,Z717,Z717⟩,⟨(R u91 Z1591 91),Z5816,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u36 Z2653 36),(R (R (R (R Z7671 u44 44) u55 55) u108 108) u119 119),(R u36 Z2653 36),(R u36 Z2653 36)⟩,Z3433⟩⟩,⟨⟨⟨Z88,Z3756,Z88,Z88⟩,⟨(R u91 Z971 91),(R (R Z4795 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1935 101),(R (R Z6944 u55 55) u119 119),(R u101 Z1935 101),(R u101 Z1935 101)⟩,Z2903⟩,⟨⟨(R Z480 u2 2),(R (R Z4028 u8 8) u72 72),(R Z480 u2 2),(R Z480 u2 2)⟩,⟨Z1234,Z4912,Z1234,Z1234⟩,⟨(R u101 Z2322 101),Z7179,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3155⟩,⟨⟨Z654,(R Z4336 u22 22),Z654,Z654⟩,⟨Z1503,(R Z5432 u22 22),Z1503,Z1503⟩,⟨Z2475,(R (R Z7378 u44 44) u108 108),Z2475,Z2475⟩,Z3283⟩,⟨⟨Z752,Z4668,Z752,Z752⟩,⟨Z1631,Z6747,Z1631,Z1631⟩,⟨Z2675,(R (R Z7717 u44 44) u108 108),Z2675,Z2675⟩,Z3495⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u8 8),Z3829,(R (R Z162 u2 2) u8 8),(R (R Z162 u2 2) u8 8)⟩,⟨Z1032,(R (R Z4814 u8 8) u72 72),Z1032,Z1032⟩,⟨(R (R (R Z2059 u72 72) u100 100) u103 103),Z7012,(R (R (R Z2059 u72 72) u100 100) u103 103),(R (R (R Z2059 u72 72) u100 100) u103 103)⟩,Z2946⟩,⟨⟨Z509,Z4100,Z509,Z509⟩,⟨Z1352,(R Z5099 u22 22),Z1352,Z1352⟩,⟨Z2374,Z7242,Z2374,Z2374⟩,Z3194⟩,⟨⟨Z680,Z4416,Z680,Z680⟩,⟨Z1534,(R Z5481 u22 22),Z1534,Z1534⟩,⟨(R u121 Z2532 121),Z7439,(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3305⟩,⟨⟨Z774,Z4722,Z774,Z774⟩,⟨Z1651,Z6825,Z1651,Z1651⟩,⟨(R u101 Z2732 101),(R (R Z7781 u44 44) u108 108),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3564⟩⟩,⟨⟨⟨(R (R (R (R Z272 u2 2) u5 5) u22 22) u38 38),Z3875,(R (R (R (R Z272 u2 2) u5 5) u22 22) u38 38),(R (R (R (R Z272 u2 2) u5 5) u22 22) u38 38)⟩,⟨Z1141,(R (R Z4843 u8 8) u72 72),Z1141,Z1141⟩,⟨(R Z2140 u44 44),Z7049,(R Z2140 u44 44),(R Z2140 u44 44)⟩,(R u121 Z2979 121)⟩,⟨⟨Z560,Z4164,Z560,Z560⟩,⟨(R u27 Z1395 27),Z5177,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2411,(R (R Z7274 u44 44) u108 108),Z2411,Z2411⟩,Z3210⟩,⟨⟨Z701,Z4512,Z701,Z701⟩,⟨Z1551,Z5675,Z1551,Z1551⟩,⟨Z2594,Z7474,Z2594,Z2594⟩,Z3341⟩,⟨⟨(R Z802 u8 8),(R (R Z4754 u8 8) u72 72),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1811,(R (R Z6864 u44 44) u108 108),Z1811,Z1811⟩,⟨Z2790,(R (R Z7806 u55 55) u119 119),Z2790,Z2790⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3696,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u18 Z898 18),(R (R Z4780 u8 8) u72 72),(R u18 Z898 18),(R u18 Z898 18)⟩,⟨(R u101 Z1890 101),Z6921,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2878,(R (R (R (R Z7832 u44 44) u55 55) u108 108) u119 119),Z2878,Z2878⟩⟩,⟨⟨(R u1 Z417 1),(R (R Z4000 u8 8) u72 72),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1201,(R (R Z4883 u8 8) u72 72),Z1201,Z1201⟩,⟨(R u37 Z2281 37),(R (R Z7152 u44 44) u108 108),(R u37 Z2281 37),(R u37 Z2281 37)⟩,(R u57 Z3112 57)⟩,⟨⟨(R Z617 u108 108),Z4272,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1447,(R Z5321 u22 22),Z1447,Z1447⟩,⟨Z2450,(R (R Z7341 u55 55) u119 119),Z2450,Z2450⟩,Z3271⟩,⟨⟨Z721,Z4616,Z721,Z721⟩,⟨(R u91 Z1598 91),Z5851,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u36 Z2657 36),Z7678,(R u36 Z2657 36),(R u36 Z2657 36)⟩,Z3446⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3763,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u91 Z980 91),(R (R (R Z4799 u8 8) u22 22) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1957 u98 98),(R (R Z6980 u55 55) u119 119),(R Z1957 u98 98),(R Z1957 u98 98)⟩,(R Z2908 u119 119)⟩,⟨⟨Z486,(R (R Z4038 u8 8) u72 72),Z486,Z486⟩,⟨Z1242,Z5022,Z1242,Z1242⟩,⟨Z2341,Z7184,Z2341,Z2341⟩,Z3173⟩,⟨⟨Z668,(R Z4354 u22 22),Z668,Z668⟩,⟨Z1512,(R Z5451 u22 22),Z1512,Z1512⟩,⟨(R Z2482 u108 108),(R (R Z7382 u44 44) u108 108),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3293⟩,⟨⟨Z757,Z4684,Z757,Z757⟩,⟨Z1636,Z6760,Z1636,Z1636⟩,⟨Z2682,Z7727,Z2682,Z2682⟩,Z3512⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),Z3854,(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,⟨(R Z1036 u82 82),(R (R Z4820 u8 8) u72 72),(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R u57 Z2067 57),(R (R Z7016 u44 44) u108 108),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u27 Z518 27),Z4122,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R (R Z1357 u82 82) u89 89),Z5131,(R (R Z1357 u82 82) u89 89),(R (R Z1357 u82 82) u89 89)⟩,⟨Z2378,Z7259,Z2378,Z2378⟩,Z3198⟩,⟨⟨Z684,Z4440,Z684,Z684⟩,⟨Z1538,(R Z5493 u22 22),Z1538,Z1538⟩,⟨(R u18 Z2554 18),(R (R Z7459 u55 55) u119 119),(R u18 Z2554 18),(R u18 Z2554 18)⟩,Z3309⟩,⟨⟨Z780,Z4732,Z780,Z780⟩,⟨Z1655,Z6835,Z1655,Z1655⟩,⟨Z2755,Z7787,Z2755,Z2755⟩,Z3578⟩⟩,⟨⟨⟨(R Z297 u72 72),Z3881,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R Z1145 u85 85),(R (R Z4847 u8 8) u72 72),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R (R Z2165 u98 98) u108 108),(R (R Z7066 u55 55) u119 119),(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,Z2998⟩,⟨⟨Z577,Z4180,Z577,Z577⟩,⟨(R u27 Z1399 27),Z5182,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2418,Z7279,Z2418,Z2418⟩,(R (R Z3236 u55 55) u59 59)⟩,⟨⟨Z705,Z4536,Z705,Z705⟩,⟨(R u27 Z1558 27),Z5724,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2630,Z7485,Z2630,Z2630⟩,Z3375⟩,⟨⟨Z807,(R (R Z4759 u8 8) u72 72),Z807,Z807⟩,⟨(R Z1815 u100 100),(R (R Z6868 u44 44) u108 108),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2798,Z7814,Z2798,Z2798⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3719,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R u18 (R Z909 u2 2) 18) u22 22),(R (R (R Z4784 u8 8) u22 22) u72 72),(R (R u18 (R Z909 u2 2) 18) u22 22),(R (R u18 (R Z909 u2 2) 18) u22 22)⟩,⟨(R u101 Z1898 101),Z6927,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R Z2884 u55 55),Z7841,(R Z2884 u55 55),(R Z2884 u55 55)⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z4008 u8 8) u72 72),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1219,(R (R Z4888 u8 8) u72 72),Z1219,Z1219⟩,⟨(R u101 Z2304 101),(R (R Z7157 u44 44) u108 108),(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u121 Z3136 121)⟩,⟨⟨Z630,Z4300,Z630,Z630⟩,⟨Z1483,Z5384,Z1483,Z1483⟩,⟨(R Z2458 u44 44),(R (R Z7351 u55 55) u119 119),(R Z2458 u44 44),(R Z2458 u44 44)⟩,Z3275⟩,⟨⟨Z726,Z4636,Z726,Z726⟩,⟨Z1620,Z5863,Z1620,Z1620⟩,⟨(R u36 Z2661 36),Z7701,(R u36 Z2661 36),(R u36 Z2661 36)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3810,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u18 Z1001 18),(R (R (R Z4804 u8 8) u22 22) u72 72),(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨(R u37 Z1969 37),(R (R Z6990 u55 55) u119 119),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩,⟨⟨Z498,(R (R Z4046 u8 8) u72 72),Z498,Z498⟩,⟨(R Z1251 u72 72),Z5083,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R Z2350 u38 38),Z7196,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3180⟩,⟨⟨Z672,(R Z4366 u22 22),Z672,Z672⟩,⟨(R Z1524 u22 22),(R Z5462 u22 22),(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R Z2486 u108 108),Z7387,(R Z2486 u108 108),(R Z2486 u108 108)⟩,Z3297⟩,⟨⟨Z761,Z4700,Z761,Z761⟩,⟨Z1643,(R (R Z6777 u55 55) u119 119),Z1643,Z1643⟩,⟨Z2691,Z7773,Z2691,Z2691⟩,Z3521⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u100 100),Z3861,(R (R Z193 u72 72) u100 100),(R (R Z193 u72 72) u100 100)⟩,⟨(R Z1041 u82 82),(R (R Z4827 u8 8) u72 72),(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨(R u121 Z2102 121),(R (R (R (R Z7020 u44 44) u55 55) u108 108) u119 119),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u57 Z2954 57)⟩,⟨⟨(R u91 Z544 91),Z4136,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z5137,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨Z2382,Z7264,Z2382,Z2382⟩,Z3202⟩,⟨⟨Z688,Z4456,Z688,Z688⟩,⟨Z1543,(R Z5498 u22 22),Z1543,Z1543⟩,⟨Z2568,(R (R Z7466 u55 55) u119 119),Z2568,Z2568⟩,Z3313⟩,⟨⟨Z787,(R (R Z4738 u8 8) u72 72),Z787,Z787⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6852,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R (R Z2777 u22 22) u38 38),(R (R Z7794 u55 55) u119 119),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3595⟩⟩,⟨⟨⟨Z319,(R (R Z3976 u8 8) u72 72),Z319,Z319⟩,⟨(R u21 Z1151 21),(R (R Z4852 u8 8) u72 72),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z2170,(R (R Z7075 u44 44) u108 108),Z2170,Z2170⟩,(R (R Z3075 u44 44) u59 59)⟩,⟨⟨Z592,Z4204,Z592,Z592⟩,⟨(R u27 Z1404 27),Z5189,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2430 u103 103),Z7283,(R Z2430 u103 103),(R Z2430 u103 103)⟩,(R (R Z3258 u119 119) u123 123)⟩,⟨⟨Z709,Z4544,Z709,Z709⟩,⟨(R u27 Z1566 27),Z5737,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R (R Z2645 u119 119) u123 123),(R (R Z7653 u44 44) u108 108),(R (R Z2645 u119 119) u123 123),(R (R Z2645 u119 119) u123 123)⟩,Z3382⟩,⟨⟨Z815,(R (R Z4765 u8 8) u72 72),Z815,Z815⟩,⟨(R u36 Z1824 36),Z6880,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2803,(R (R Z7820 u44 44) u108 108),Z2803,Z2803⟩,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3666,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z825 u72 72),(R (R Z4771 u8 8) u72 72),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u36 (R u34 Z1834 34) 36),Z6902,(R u36 (R u34 Z1834 34) 36),(R u36 (R u34 Z1834 34) 36)⟩,⟨Z2871,(R (R (R (R Z7825 u44 44) u55 55) u108 108) u119 119),Z2871,Z2871⟩⟩,⟨⟨Z343,(R (R Z3986 u8 8) u72 72),Z343,Z343⟩,⟨Z1182,(R (R Z4869 u8 8) u72 72),Z1182,Z1182⟩,⟨Z2214,Z7124,Z2214,Z2214⟩,(R (R Z3099 u108 108) u123 123)⟩,⟨⟨Z605,Z4240,Z605,Z605⟩,⟨(R u91 Z1425 91),(R Z5213 u22 22),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2437,Z7296,Z2437,Z2437⟩,Z3264⟩,⟨⟨Z714,Z4596,Z714,Z714⟩,⟨(R u91 Z1585 91),Z5751,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u36 Z2650 36),(R (R Z7668 u44 44) u108 108),(R u36 Z2650 36),(R u36 Z2650 36)⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3746,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u91 Z964 91),(R (R Z4792 u8 8) u72 72),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R (R u101 Z1904 101) u103 103),(R (R Z6939 u44 44) u108 108),(R (R u101 Z1904 101) u103 103),(R (R u101 Z1904 101) u103 103)⟩,⟨Z2900,(R (R Z7852 u55 55) u119 119),Z2900,Z2900⟩⟩,⟨⟨Z472,(R (R Z4022 u8 8) u72 72),Z472,Z472⟩,⟨Z1228,(R (R Z4901 u8 8) u72 72),Z1228,Z1228⟩,⟨(R u101 Z2316 101),Z7169,(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u121 Z3144 121)⟩,⟨⟨Z645,(R Z4316 u22 22),Z645,Z645⟩,⟨(R (R Z1499 u85 85) u89 89),Z5409,(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,⟨Z2469,(R (R Z7375 u55 55) u119 119),Z2469,Z2469⟩,Z3280⟩,⟨⟨Z747,Z4656,Z747,Z747⟩,⟨Z1628,(R (R Z6724 u44 44) u108 108),Z1628,Z1628⟩,⟨(R u36 Z2666 36),(R (R Z7714 u44 44) u108 108),(R u36 Z2666 36),(R u36 Z2666 36)⟩,Z3475⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3823,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1021,(R (R (R Z4811 u8 8) u22 22) u72 72),Z1021,Z1021⟩,⟨(R (R Z2035 u8 8) u38 38),Z7008,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,(R u121 Z2940 121)⟩,⟨⟨Z506,Z4080,Z506,Z506⟩,⟨(R Z1330 u25 25),(R Z5093 u22 22),(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨Z2367,Z7232,Z2367,Z2367⟩,Z3188⟩,⟨⟨Z677,Z4404,Z677,Z677⟩,⟨Z1530,(R Z5478 u22 22),Z1530,Z1530⟩,⟨(R u121 Z2523 121),(R (R Z7432 u55 55) u119 119),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3302⟩,⟨⟨Z771,Z4716,Z771,Z771⟩,⟨Z1648,Z6792,Z1648,Z1648⟩,⟨(R u37 Z2706 37),(R (R Z7778 u44 44) u108 108),(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3546⟩⟩,⟨⟨⟨(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38),Z3868,(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38),(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38)⟩,⟨Z1135,(R (R Z4838 u8 8) u72 72),Z1135,Z1135⟩,⟨(R u34 Z2126 34),(R (R Z7032 u55 55) u119 119),(R u34 Z2126 34),(R u34 Z2126 34)⟩,(R u121 Z2976 121)⟩,⟨⟨(R u91 Z555 91),Z4156,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1388 91),Z5174,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2403,(R (R Z7270 u55 55) u119 119),Z2403,Z2403⟩,Z3207⟩,⟨⟨Z698,Z4500,Z698,Z698⟩,⟨Z1548,(R Z5507 u22 22),Z1548,Z1548⟩,⟨(R (R Z2591 u82 82) u98 98),(R (R Z7471 u44 44) u108 108),(R (R Z2591 u82 82) u98 98),(R (R Z2591 u82 82) u98 98)⟩,Z3322⟩,⟨⟨(R Z798 u8 8),(R (R Z4751 u8 8) u72 72),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1765,(R (R Z6861 u55 55) u119 119),Z1765,Z1765⟩,⟨Z2784,(R (R Z7800 u44 44) u108 108),Z2784,Z2784⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3690,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z829 u72 72),(R (R Z4776 u8 8) u72 72),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u37 Z1880 37),Z6911,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2875,(R (R Z7829 u44 44) u108 108),Z2875,Z2875⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z3994 u8 8) u72 72),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R (R Z1198 u85 85) u119 119),(R (R Z4875 u8 8) u72 72),(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R (R Z2221 u108 108) u123 123),Z7146,(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩,(R (R Z3103 u108 108) u123 123)⟩,⟨⟨(R Z614 u108 108),Z4248,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u91 Z1429 91),Z5282,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2444,Z7303,Z2444,Z2444⟩,Z3268⟩,⟨⟨Z718,Z4610,Z718,Z718⟩,⟨(R u91 Z1592 91),Z5847,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2654,(R (R Z7672 u44 44) u108 108),Z2654,Z2654⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3757,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u91 Z973 91),(R (R Z4796 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1939 101),Z6945,(R u101 Z1939 101),(R u101 Z1939 101)⟩,Z2904⟩,⟨⟨(R Z481 u2 2),(R (R Z4032 u8 8) u72 72),(R Z481 u2 2),(R Z481 u2 2)⟩,⟨Z1236,Z4928,Z1236,Z1236⟩,⟨Z2325,Z7180,Z2325,Z2325⟩,Z3158⟩,⟨⟨Z660,(R Z4342 u22 22),Z660,Z660⟩,⟨Z1504,(R Z5441 u22 22),Z1504,Z1504⟩,⟨Z2476,(R (R Z7379 u44 44) u108 108),Z2476,Z2476⟩,Z3284⟩,⟨⟨Z753,Z4672,Z753,Z753⟩,⟨Z1632,Z6755,Z1632,Z1632⟩,⟨Z2677,Z7718,Z2677,Z2677⟩,Z3496⟩⟩,⟨⟨⟨Z175,Z3830,Z175,Z175⟩,⟨Z1033,(R (R Z4815 u8 8) u72 72),Z1033,Z1033⟩,⟨(R (R (R Z2060 u72 72) u100 100) u103 103),Z7013,(R (R (R Z2060 u72 72) u100 100) u103 103),(R (R (R Z2060 u72 72) u100 100) u103 103)⟩,(R u57 Z2947 57)⟩,⟨⟨Z510,Z4108,Z510,Z510⟩,⟨(R (R Z1354 u82 82) u89 89),(R Z5100 u22 22),(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,⟨Z2375,Z7244,Z2375,Z2375⟩,Z3195⟩,⟨⟨Z681,Z4420,Z681,Z681⟩,⟨Z1535,(R Z5487 u22 22),Z1535,Z1535⟩,⟨Z2541,Z7440,Z2541,Z2541⟩,Z3306⟩,⟨⟨Z775,Z4724,Z775,Z775⟩,⟨Z1652,(R (R Z6827 u55 55) u119 119),Z1652,Z1652⟩,⟨(R u101 Z2734 101),Z7784,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3572⟩⟩,⟨⟨⟨(R Z294 u72 72),Z3876,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R (R Z1142 u82 82) u85 85),(R (R Z4844 u8 8) u72 72),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z2150,Z7052,Z2150,Z2150⟩,(R u121 Z2980 121)⟩,⟨⟨Z565,Z4168,Z565,Z565⟩,⟨(R u27 Z1396 27),Z5179,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2412,(R (R Z7275 u44 44) u108 108),Z2412,Z2412⟩,Z3211⟩,⟨⟨Z702,Z4520,Z702,Z702⟩,⟨Z1552,Z5677,Z1552,Z1552⟩,⟨(R (R Z2616 u55 55) u59 59),Z7475,(R (R Z2616 u55 55) u59 59),(R (R Z2616 u55 55) u59 59)⟩,Z3353⟩,⟨⟨(R Z803 u8 8),(R (R Z4755 u8 8) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R (R Z1812 u100 100) u103 103),(R (R Z6865 u44 44) u108 108),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨Z2792,(R (R Z7810 u55 55) u119 119),Z2792,Z2792⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3708,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R u18 (R (R Z904 u2 2) u17 17) 18) u22 22),(R (R Z4781 u8 8) u72 72),(R (R u18 (R (R Z904 u2 2) u17 17) 18) u22 22),(R (R u18 (R (R Z904 u2 2) u17 17) 18) u22 22)⟩,⟨(R u101 Z1891 101),Z6924,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2879,Z7833,Z2879,Z2879⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4002 u8 8) u72 72),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1206,(R (R Z4885 u8 8) u72 72),Z1206,Z1206⟩,⟨(R u37 Z2284 37),(R (R Z7153 u44 44) u108 108),(R u37 Z2284 37),(R u37 Z2284 37)⟩,(R u57 Z3118 57)⟩,⟨⟨Z618,Z4280,Z618,Z618⟩,⟨(R u21 Z1455 21),(R Z5322 u22 22),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2451,(R (R Z7346 u44 44) u108 108),Z2451,Z2451⟩,Z3272⟩,⟨⟨Z722,Z4620,Z722,Z722⟩,⟨Z1603,Z5853,Z1603,Z1603⟩,⟨Z2658,(R (R Z7680 u55 55) u119 119),Z2658,Z2658⟩,Z3447⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3784,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u91 Z982 91),(R (R (R Z4800 u8 8) u22 22) u72 72),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1959 37),(R (R Z6985 u44 44) u108 108),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R Z2909 u119 119)⟩,⟨⟨Z488,(R (R Z4040 u8 8) u72 72),Z488,Z488⟩,⟨Z1245,Z5067,Z1245,Z1245⟩,⟨Z2342,Z7190,Z2342,Z2342⟩,Z3174⟩,⟨⟨Z669,(R Z4356 u22 22),Z669,Z669⟩,⟨Z1513,(R Z5452 u22 22),Z1513,Z1513⟩,⟨(R Z2483 u108 108),Z7383,(R Z2483 u108 108),(R Z2483 u108 108)⟩,Z3294⟩,⟨⟨Z758,Z4688,Z758,Z758⟩,⟨Z1640,(R (R Z6762 u55 55) u119 119),Z1640,Z1640⟩,⟨Z2684,(R (R Z7728 u55 55) u119 119),Z2684,Z2684⟩,Z3515⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),Z3858,(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨(R Z1037 u82 82),(R (R Z4822 u8 8) u72 72),(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨(R u121 Z2093 121),(R (R Z7017 u44 44) u108 108),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u27 Z522 27),Z4124,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R (R Z1358 u82 82) u89 89),Z5132,(R (R Z1358 u82 82) u89 89),(R (R Z1358 u82 82) u89 89)⟩,⟨Z2379,Z7261,Z2379,Z2379⟩,Z3199⟩,⟨⟨Z685,Z4444,Z685,Z685⟩,⟨Z1539,(R Z5494 u22 22),Z1539,Z1539⟩,⟨(R u34 (R u18 Z2557 18) 34),Z7460,(R u34 (R u18 Z2557 18) 34),(R u34 (R u18 Z2557 18) 34)⟩,Z3310⟩,⟨⟨Z781,(R (R Z4733 u8 8) u72 72),Z781,Z781⟩,⟨Z1656,(R (R Z6837 u55 55) u119 119),Z1656,Z1656⟩,⟨Z2758,Z7790,Z2758,Z2758⟩,Z3589⟩⟩,⟨⟨⟨Z298,Z3882,Z298,Z298⟩,⟨(R (R Z1146 u82 82) u85 85),(R (R Z4848 u8 8) u72 72),(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨(R (R Z2167 u98 98) u108 108),Z7067,(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,Z3052⟩,⟨⟨(R Z587 u44 44),Z4182,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u27 Z1400 27),Z5183,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2421,Z7280,Z2421,Z2421⟩,Z3240⟩,⟨⟨Z706,Z4538,Z706,Z706⟩,⟨(R u27 Z1559 27),Z5734,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R (R Z2641 u119 119) u123 123),Z7487,(R (R Z2641 u119 119) u123 123),(R (R Z2641 u119 119) u123 123)⟩,Z3376⟩,⟨⟨Z809,(R (R Z4761 u8 8) u72 72),Z809,Z809⟩,⟨(R u36 (R u34 Z1819 34) 36),Z6870,(R u36 (R u34 Z1819 34) 36),(R u36 (R u34 Z1819 34) 36)⟩,⟨Z2800,Z7816,Z2800,Z2800⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3722,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z936,(R (R Z4785 u8 8) u72 72),Z936,Z936⟩,⟨(R u101 Z1899 101),Z6928,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2896,(R (R Z7842 u55 55) u119 119),Z2896,Z2896⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4014 u8 8) u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1222 u8 8) u22 22),(R (R Z4892 u8 8) u72 72),(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨(R u101 Z2307 101),Z7159,(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u121 Z3137 121)⟩,⟨⟨(R Z639 u5 5),Z4304,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R (R Z1494 u85 85) u89 89),Z5403,(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,⟨(R Z2461 u44 44),(R (R Z7363 u44 44) u108 108),(R Z2461 u44 44),(R Z2461 u44 44)⟩,Z3276⟩,⟨⟨Z728,Z4640,Z728,Z728⟩,⟨Z1621,Z5869,Z1621,Z1621⟩,⟨Z2662,(R (R Z7703 u55 55) u119 119),Z2662,Z2662⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3811,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u18 Z1002 18),(R (R (R Z4806 u8 8) u22 22) u72 72),(R u18 Z1002 18),(R u18 Z1002 18)⟩,⟨(R u37 Z1971 37),Z7001,(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u121 Z2931 121)⟩,⟨⟨Z499,(R (R Z4048 u8 8) u72 72),Z499,Z499⟩,⟨(R Z1252 u72 72),Z5084,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R Z2351 u38 38),Z7198,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3181⟩,⟨⟨Z673,(R Z4368 u22 22),Z673,Z673⟩,⟨(R Z1526 u22 22),(R Z5473 u22 22),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R Z2487 u108 108),Z7392,(R Z2487 u108 108),(R Z2487 u108 108)⟩,Z3298⟩,⟨⟨Z764,Z4704,Z764,Z764⟩,⟨Z1644,Z6782,Z1644,Z1644⟩,⟨(R Z2697 u100 100),(R (R Z7774 u55 55) u119 119),(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3522⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3862,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u22 22),(R (R Z4829 u8 8) u72 72),(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u22 22),(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u22 22)⟩,⟨(R u121 Z2106 121),(R (R Z7021 u44 44) u108 108),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u57 Z2956 57)⟩,⟨⟨(R u91 Z546 91),Z4140,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1379 91),Z5159,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2388,(R (R Z7265 u44 44) u108 108),Z2388,Z2388⟩,Z3203⟩,⟨⟨Z689,Z4460,Z689,Z689⟩,⟨Z1544,(R Z5500 u22 22),Z1544,Z1544⟩,⟨Z2578,Z7467,Z2578,Z2578⟩,Z3314⟩,⟨⟨Z789,(R (R Z4740 u8 8) u72 72),Z789,Z789⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6855,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R (R Z2778 u22 22) u38 38),Z7795,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3596⟩⟩,⟨⟨⟨(R (R Z321 u5 5) u8 8),(R (R Z3978 u8 8) u72 72),(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z1154,(R (R Z4855 u8 8) u72 72),Z1154,Z1154⟩,⟨(R (R Z2193 u44 44) u59 59),Z7078,(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,(R (R Z3076 u44 44) u59 59)⟩,⟨⟨Z593,Z4210,Z593,Z593⟩,⟨(R u91 Z1421 91),Z5190,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2432 u103 103),Z7287,(R Z2432 u103 103),(R Z2432 u103 103)⟩,(R (R Z3259 u119 119) u123 123)⟩,⟨⟨Z710,Z4546,Z710,Z710⟩,⟨(R u27 Z1571 27),Z5747,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R (R Z2646 u119 119) u123 123),Z7656,(R (R Z2646 u119 119) u123 123),(R (R Z2646 u119 119) u123 123)⟩,Z3384⟩,⟨⟨Z816,(R (R Z4766 u8 8) u72 72),Z816,Z816⟩,⟨(R u36 Z1825 36),(R (R Z6883 u55 55) u119 119),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2804,(R (R (R (R Z7821 u44 44) u55 55) u108 108) u119 119),Z2804,Z2804⟩,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3668,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z826,(R (R Z4772 u8 8) u72 72),Z826,Z826⟩,⟨(R u36 Z1837 36),Z6906,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2872,(R (R Z7826 u44 44) u108 108),Z2872,Z2872⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z3988 u8 8) u72 72),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R Z1195 u85 85),(R (R Z4871 u8 8) u72 72),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R (R Z2217 u108 108) u123 123),(R (R Z7138 u44 44) u108 108),(R (R Z2217 u108 108) u123 123),(R (R Z2217 u108 108) u123 123)⟩,(R Z3100 u123 123)⟩,⟨⟨Z608,Z4242,Z608,Z608⟩,⟨(R u91 Z1426 91),(R Z5214 u22 22),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2438,Z7299,Z2438,Z2438⟩,Z3265⟩,⟨⟨Z715,Z4600,Z715,Z715⟩,⟨(R u91 Z1586 91),Z5812,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2651,(R (R Z7669 u44 44) u108 108),Z2651,Z2651⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3749,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u91 Z967 91),(R (R Z4793 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1933 101),Z6940,(R u101 Z1933 101),(R u101 Z1933 101)⟩,Z2901⟩,⟨⟨Z475,(R (R Z4024 u8 8) u72 72),Z475,Z475⟩,⟨Z1231,(R (R Z4902 u8 8) u72 72),Z1231,Z1231⟩,⟨(R u101 Z2317 101),Z7173,(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u121 Z3149 121)⟩,⟨⟨Z647,(R Z4322 u22 22),Z647,Z647⟩,⟨Z1500,Z5412,Z1500,Z1500⟩,⟨Z2470,Z7376,Z2470,Z2470⟩,Z3281⟩,⟨⟨Z749,Z4660,Z749,Z749⟩,⟨Z1629,(R (R Z6729 u55 55) u119 119),Z1629,Z1629⟩,⟨(R u36 Z2667 36),(R (R Z7715 u44 44) u108 108),(R u36 Z2667 36),(R u36 Z2667 36)⟩,Z3489⟩⟩,⟨⟨⟨Z141,Z3826,Z141,Z141⟩,⟨Z1022,(R (R (R Z4812 u8 8) u22 22) u72 72),Z1022,Z1022⟩,⟨Z2051,(R (R Z7009 u44 44) u108 108),Z2051,Z2051⟩,(R u121 Z2942 121)⟩,⟨⟨Z507,Z4088,Z507,Z507⟩,⟨Z1345,(R Z5095 u22 22),Z1345,Z1345⟩,⟨Z2368,(R (R Z7236 u55 55) u119 119),Z2368,Z2368⟩,Z3192⟩,⟨⟨Z678,Z4408,Z678,Z678⟩,⟨Z1531,(R Z5479 u22 22),Z1531,Z1531⟩,⟨(R u121 Z2525 121),(R (R Z7437 u44 44) u108 108),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3303⟩,⟨⟨Z772,Z4718,Z772,Z772⟩,⟨Z1649,Z6821,Z1649,Z1649⟩,⟨(R u37 Z2708 37),(R (R Z7779 u44 44) u108 108),(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3550⟩⟩,⟨⟨⟨(R (R (R (R (R Z270 u2 2) u5 5) u8 8) u22 22) u38 38),Z3873,(R (R (R (R (R Z270 u2 2) u5 5) u8 8) u22 22) u38 38),(R (R (R (R (R Z270 u2 2) u5 5) u8 8) u22 22) u38 38)⟩,⟨Z1136,(R (R Z4840 u8 8) u72 72),Z1136,Z1136⟩,⟨(R u34 Z2135 34),Z7033,(R u34 Z2135 34),(R u34 Z2135 34)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u91 Z557 91),Z4160,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1390 91),Z5175,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2404,Z7271,Z2404,Z2404⟩,Z3208⟩,⟨⟨Z699,Z4504,Z699,Z699⟩,⟨Z1549,(R Z5508 u22 22),Z1549,Z1549⟩,⟨(R (R Z2592 u82 82) u98 98),(R (R (R (R Z7472 u44 44) u55 55) u108 108) u119 119),(R (R Z2592 u82 82) u98 98),(R (R Z2592 u82 82) u98 98)⟩,Z3326⟩,⟨⟨(R Z799 u8 8),(R (R Z4752 u8 8) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u36 Z1773 36),Z6862,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2786,(R (R (R (R Z7801 u44 44) u55 55) u108 108) u119 119),Z2786,Z2786⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3692,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z872 65),(R (R Z4777 u8 8) u72 72),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u37 Z1885 37),Z6913,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2876,(R (R (R (R Z7830 u44 44) u55 55) u108 108) u119 119),Z2876,Z2876⟩⟩,⟨⟨Z406,(R (R Z3996 u8 8) u72 72),Z406,Z406⟩,⟨(R Z1199 u119 119),(R (R Z4876 u8 8) u72 72),(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R Z2222 u123 123),(R (R Z7150 u55 55) u119 119),(R Z2222 u123 123),(R Z2222 u123 123)⟩,Z3105⟩,⟨⟨(R Z615 u108 108),Z4252,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u91 Z1430 91),(R Z5318 u22 22),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2445,Z7304,Z2445,Z2445⟩,Z3269⟩,⟨⟨Z719,Z4612,Z719,Z719⟩,⟨(R u91 Z1596 91),Z5848,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u36 Z2655 36),Z7675,(R u36 Z2655 36),(R u36 Z2655 36)⟩,Z3441⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3759,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u91 Z977 91),(R (R Z4797 u8 8) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1940 101),Z6974,(R u101 Z1940 101),(R u101 Z1940 101)⟩,Z2905⟩,⟨⟨(R Z484 u2 2),(R (R Z4034 u8 8) u72 72),(R Z484 u2 2),(R Z484 u2 2)⟩,⟨Z1238,(R Z4965 u22 22),Z1238,Z1238⟩,⟨Z2329,(R (R Z7181 u44 44) u108 108),Z2329,Z2329⟩,Z3170⟩,⟨⟨Z665,(R Z4344 u22 22),Z665,Z665⟩,⟨Z1507,(R Z5443 u22 22),Z1507,Z1507⟩,⟨Z2477,(R (R Z7380 u44 44) u108 108),Z2477,Z2477⟩,Z3291⟩,⟨⟨Z754,Z4676,Z754,Z754⟩,⟨Z1634,(R (R Z6757 u44 44) u108 108),Z1634,Z1634⟩,⟨Z2678,Z7719,Z2678,Z2678⟩,Z3508⟩⟩,⟨⟨⟨Z181,Z3835,Z181,Z181⟩,⟨Z1034,(R (R Z4817 u8 8) u72 72),Z1034,Z1034⟩,⟨(R (R Z2061 u72 72) u103 103),(R (R Z7014 u55 55) u119 119),(R (R Z2061 u72 72) u103 103),(R (R Z2061 u72 72) u103 103)⟩,(R u57 Z2948 57)⟩,⟨⟨Z511,Z4112,Z511,Z511⟩,⟨(R (R Z1355 u82 82) u89 89),(R Z5101 u22 22),(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨Z2376,Z7257,Z2376,Z2376⟩,Z3196⟩,⟨⟨Z682,Z4428,Z682,Z682⟩,⟨Z1536,(R Z5491 u22 22),Z1536,Z1536⟩,⟨(R u34 Z2547 34),(R (R Z7442 u55 55) u119 119),(R u34 Z2547 34),(R u34 Z2547 34)⟩,Z3307⟩,⟨⟨Z776,Z4726,Z776,Z776⟩,⟨Z1653,Z6830,Z1653,Z1653⟩,⟨(R (R Z2748 u85 85) u119 119),(R (R Z7785 u55 55) u119 119),(R (R Z2748 u85 85) u119 119),(R (R Z2748 u85 85) u119 119)⟩,Z3574⟩⟩,⟨⟨⟨(R Z295 u72 72),Z3879,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R (R Z1143 u82 82) u85 85),(R (R Z4845 u8 8) u72 72),(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨Z2162,Z7060,Z2162,Z2162⟩,(R u121 Z2981 121)⟩,⟨⟨Z570,Z4176,Z570,Z570⟩,⟨(R u27 Z1397 27),Z5180,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2414,(R (R (R (R Z7276 u44 44) u55 55) u108 108) u119 119),Z2414,Z2414⟩,(R (R Z3233 u55 55) u59 59)⟩,⟨⟨Z703,Z4528,Z703,Z703⟩,⟨Z1553,Z5721,Z1553,Z1553⟩,⟨(R Z2618 u59 59),Z7476,(R Z2618 u59 59),(R Z2618 u59 59)⟩,Z3372⟩,⟨⟨Z804,(R (R Z4756 u8 8) u72 72),Z804,Z804⟩,⟨(R (R Z1813 u100 100) u103 103),(R (R Z6866 u44 44) u108 108),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨Z2793,Z7812,Z2793,Z2793⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3716,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R u18 (R (R Z906 u2 2) u17 17) 18) u22 22),(R (R Z4782 u8 8) u72 72),(R (R u18 (R (R Z906 u2 2) u17 17) 18) u22 22),(R (R u18 (R (R Z906 u2 2) u17 17) 18) u22 22)⟩,⟨(R u101 Z1892 101),(R (R Z6925 u44 44) u108 108),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R Z2880 u55 55),Z7837,(R Z2880 u55 55),(R Z2880 u55 55)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4004 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1208,(R (R Z4886 u8 8) u72 72),Z1208,Z1208⟩,⟨(R u37 Z2285 37),(R (R Z7154 u44 44) u108 108),(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u57 Z3123 57)⟩,⟨⟨Z621,Z4288,Z621,Z621⟩,⟨(R Z1470 u25 25),Z5354,(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨Z2455,Z7347,Z2455,Z2455⟩,Z3273⟩,⟨⟨Z723,Z4624,Z723,Z723⟩,⟨Z1606,Z5854,Z1606,Z1606⟩,⟨(R u36 Z2659 36),(R (R Z7683 u55 55) u119 119),(R u36 Z2659 36),(R u36 Z2659 36)⟩,Z3449⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3787,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z985,(R (R (R Z4801 u8 8) u22 22) u72 72),Z985,Z985⟩,⟨(R u37 Z1960 37),Z6986,(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R Z2910 u119 119)⟩,⟨⟨Z496,(R (R Z4042 u8 8) u72 72),Z496,Z496⟩,⟨(R Z1248 u72 72),Z5071,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2345,Z7194,Z2345,Z2345⟩,Z3178⟩,⟨⟨Z670,(R Z4358 u22 22),Z670,Z670⟩,⟨Z1516,(R Z5457 u22 22),Z1516,Z1516⟩,⟨(R Z2484 u108 108),Z7384,(R Z2484 u108 108),(R Z2484 u108 108)⟩,Z3295⟩,⟨⟨Z759,Z4692,Z759,Z759⟩,⟨Z1641,Z6771,Z1641,Z1641⟩,⟨Z2686,(R (R Z7769 u44 44) u108 108),Z2686,Z2686⟩,Z3517⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3859,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R Z1038 u82 82),(R (R Z4824 u8 8) u72 72),(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨(R u121 Z2096 121),(R (R Z7018 u44 44) u108 108),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u57 Z2952 57)⟩,⟨⟨(R u27 Z531 27),(R Z4130 u22 22),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1363 27),Z5135,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2380,Z7262,Z2380,Z2380⟩,Z3200⟩,⟨⟨Z686,Z4448,Z686,Z686⟩,⟨Z1540,(R Z5495 u22 22),Z1540,Z1540⟩,⟨(R u34 Z2558 34),(R (R Z7461 u44 44) u108 108),(R u34 Z2558 34),(R u34 Z2558 34)⟩,Z3311⟩,⟨⟨Z783,(R (R Z4734 u8 8) u72 72),Z783,Z783⟩,⟨Z1657,Z6848,Z1657,Z1657⟩,⟨Z2764,Z7791,Z2764,Z2764⟩,Z3591⟩⟩,⟨⟨⟨Z300,Z3883,Z300,Z300⟩,⟨(R Z1147 u82 82),(R (R Z4850 u8 8) u72 72),(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R Z2168 u98 98),Z7071,(R Z2168 u98 98),(R Z2168 u98 98)⟩,(R (R Z3073 u44 44) u59 59)⟩,⟨⟨(R Z588 u44 44),Z4184,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u27 Z1401 27),Z5184,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2427,(R (R Z7281 u55 55) u119 119),Z2427,Z2427⟩,Z3241⟩,⟨⟨Z707,Z4540,Z707,Z707⟩,⟨(R u27 Z1560 27),Z5735,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R (R Z2642 u119 119) u123 123),(R (R Z7488 u55 55) u119 119),(R (R Z2642 u119 119) u123 123),(R (R Z2642 u119 119) u123 123)⟩,Z3378⟩,⟨⟨Z810,(R (R Z4762 u8 8) u72 72),Z810,Z810⟩,⟨(R u36 (R u34 Z1821 34) 36),(R (R Z6872 u55 55) u119 119),(R u36 (R u34 Z1821 34) 36),(R u36 (R u34 Z1821 34) 36)⟩,⟨Z2801,(R (R Z7818 u44 44) u108 108),Z2801,Z2801⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3742,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u27 Z941 27),(R (R Z4787 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1901 101),(R (R Z6930 u55 55) u119 119),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2897,Z7843,Z2897,Z2897⟩⟩,⟨⟨(R Z455 u89 89),(R (R Z4016 u8 8) u72 72),(R Z455 u89 89),(R Z455 u89 89)⟩,⟨(R (R Z1224 u8 8) u22 22),(R (R Z4898 u8 8) u72 72),(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨(R u101 Z2310 101),(R (R Z7161 u55 55) u119 119),(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u121 Z3138 121)⟩,⟨⟨(R Z640 u5 5),Z4308,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R (R Z1495 u85 85) u89 89),Z5404,(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨Z2463,Z7367,Z2463,Z2463⟩,Z3277⟩,⟨⟨Z729,Z4644,Z729,Z729⟩,⟨Z1622,Z5870,Z1622,Z1622⟩,⟨(R u36 Z2663 36),(R (R Z7705 u44 44) u108 108),(R u36 Z2663 36),(R u36 Z2663 36)⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3813,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u18 Z1005 18),(R (R (R Z4807 u8 8) u22 22) u72 72),(R u18 Z1005 18),(R u18 Z1005 18)⟩,⟨(R u37 Z1973 37),(R (R Z7002 u44 44) u108 108),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u121 Z2932 121)⟩,⟨⟨Z501,Z4052,Z501,Z501⟩,⟨(R Z1253 u72 72),Z5085,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R Z2353 u38 38),Z7199,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3183⟩,⟨⟨Z674,Z4372,Z674,Z674⟩,⟨Z1527,(R Z5474 u22 22),Z1527,Z1527⟩,⟨(R u57 Z2490 57),Z7394,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3299⟩,⟨⟨Z765,Z4710,Z765,Z765⟩,⟨Z1645,Z6785,Z1645,Z1645⟩,⟨(R Z2698 u100 100),Z7775,(R Z2698 u100 100),(R Z2698 u100 100)⟩,Z3524⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3863,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u22 22),(R (R Z4831 u8 8) u72 72),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u22 22),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u22 22)⟩,⟨(R u121 Z2109 121),Z7022,(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u121 Z2973 121)⟩,⟨⟨(R u91 Z548 91),Z4142,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1380 91),Z5161,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2389,Z7266,Z2389,Z2389⟩,Z3204⟩,⟨⟨Z690,Z4468,Z690,Z690⟩,⟨Z1545,(R Z5504 u22 22),Z1545,Z1545⟩,⟨(R Z2588 u98 98),(R (R Z7468 u44 44) u108 108),(R Z2588 u98 98),(R Z2588 u98 98)⟩,Z3315⟩,⟨⟨Z790,(R (R Z4742 u8 8) u72 72),Z790,Z790⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6856 u44 44) u108 108),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R (R Z2779 u22 22) u38 38),(R (R Z7797 u44 44) u108 108),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3598⟩⟩,⟨⟨⟨(R (R Z322 u5 5) u8 8),(R (R Z3980 u8 8) u72 72),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u21 Z1160 21),(R (R Z4856 u8 8) u72 72),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R (R Z2194 u44 44) u59 59),(R (R Z7080 u55 55) u119 119),(R (R Z2194 u44 44) u59 59),(R (R Z2194 u44 44) u59 59)⟩,Z3089⟩,⟨⟨Z596,Z4220,Z596,Z596⟩,⟨(R u91 Z1422 91),Z5191,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2433 u103 103),Z7289,(R Z2433 u103 103),(R Z2433 u103 103)⟩,(R Z3260 u123 123)⟩,⟨⟨Z711,Z4548,Z711,Z711⟩,⟨(R u27 Z1572 27),Z5748,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2647,(R (R Z7660 u44 44) u108 108),Z2647,Z2647⟩,Z3385⟩,⟨⟨Z819,(R (R Z4767 u8 8) u72 72),Z819,Z819⟩,⟨(R u36 Z1828 36),(R (R Z6894 u44 44) u108 108),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2805,(R (R Z7822 u44 44) u108 108),Z2805,Z2805⟩,Z3661⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24734 ok24734)
