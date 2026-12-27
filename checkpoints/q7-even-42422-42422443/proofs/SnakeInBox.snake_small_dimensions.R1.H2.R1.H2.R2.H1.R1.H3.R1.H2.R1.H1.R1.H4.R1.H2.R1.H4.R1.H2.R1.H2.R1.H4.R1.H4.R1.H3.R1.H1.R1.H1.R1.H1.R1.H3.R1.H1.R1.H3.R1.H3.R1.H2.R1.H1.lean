import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s38779 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 9445881521099734106302) (lf 114359947362336) (lf 90119)) (node (lf 22542605918217) (lf 109962438205480) (lf 22542605918217) (lf 22542605918217)) (node (lf 1044945627757707400) (lf 1117002670428586030) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 128108474179749) (lf 130851011411976) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 9961448981879698046982) (lf 3490073) (lf 130856782774366) (lf 9961448981879698046982)) (node (lf 11363716799950966136882) (lf 123158725222496) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 6107619411) (lf 136352864600176) (lf 6107619411) (lf 6107619411)) (node (lf 7449960491) (lf 936826797214531598) (lf 7449960491) (lf 7449960491))) (node (node (lf 102815008792731) (lf 3244369) (lf 8191345248612301635616) (lf 102815008792731)) (node (lf 1548349) (lf 900806797093486616) (lf 1548349) (lf 1548349)) (node (lf 16846151899) (lf 135805256433768) (lf 16846151899) (lf 16846151899)) (node (lf 958563) (lf 130851279847466) (lf 958563) (lf 958563))) (node (node (lf 53328528793629) (lf 3309953) (lf 8191291225207982391364) (lf 53328528793629)) (node (lf 11806492703664705601568) (lf 9150449837458353291292) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 53332690051153) (lf 891816085010481203) (lf 53332690051153) (lf 53332690051153)) (node (lf 8389615675) (lf 7231844330904412749838) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 1204363) (lf 70926889590881) (lf 130852890460196) (lf 1204363)) (node (lf 11342749833) (lf 1035935128356700206) (lf 11342749833) (lf 11342749833)) (node (lf 1794243) (lf 1116991671688364084) (lf 1794243) (lf 1794243)) (node (lf 108203214755541699262988326) (lf 8781370829800298774536) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1712269) (lf 3522857) (lf 7305757414586021543962) (lf 1712269)) (node (lf 1515687) (lf 1008922877850550356) (lf 1515687) (lf 1515687)) (node (lf 121510330785989) (lf 9298276029010826690656) (lf 121510330785989) (lf 121510330785989)) (node (lf 139104127639781) (lf 14899314782) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 121506840682651) (lf 3211615) (lf 882795691481841700) (lf 121506840682651)) (node (lf 68723839311901) (lf 963880281621315608) (lf 68723839311901) (lf 68723839311901)) (node (lf 12839492372788973043740) (lf 1044933529370951694) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 1859763) (lf 999907978323411014) (lf 1859763) (lf 1859763))) (node (node (lf 12953329823) (lf 1008889888743620632) (lf 8191291226307494019142) (lf 12953329823)) (node (lf 9445602264933595545760) (lf 9150611967044938924060) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 6510223393) (lf 1112503470458011718) (lf 6510223393) (lf 6510223393)) (node (lf 70926889558125) (lf 1062927584633110542) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 1543577607) (lf 141304358969537) (lf 122058407919676) (lf 1543577607)) (node (lf 1433647) (lf 1135014320561684532) (lf 1433647) (lf 1433647)) (node (lf 6376005711) (lf 8486511185782886891584) (lf 6376005711) (lf 6376005711)) (node (lf 57731273498665) (lf 1062924286098227208) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 10268893331) (lf 3424567) (lf 7231862355198526914592) (lf 10268893331)) (node (lf 3825639449) (lf 123152819290123) (lf 3825639449) (lf 3825639449)) (node (lf 1108007568553951430) (lf 1112516660436992008) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 69826438291503) (lf 1153006176398475290) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 18144022454287) (lf 3195245) (lf 8707854084876131860516) (lf 18144022454287)) (node (lf 1135012671898730676) (lf 9298167903037351002136) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 9298154428528259072156) (lf 16577790056) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 16712114389) (lf 1044957168736731230) (lf 16712114389) (lf 16712114389))) (node (node (lf 1017911383462019235) (lf 109964250284060) (lf 8781713137456840015942) (lf 1017911383462019235)) (node (lf 8412670172896167502018) (lf 8486511167091189219358) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1153045214430625952) (lf 76974941093896) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 139105067049149) (lf 9445669792535699652622) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 1122313) (lf 3514795) (lf 129755660517446) (lf 1122313)) (node (lf 1071961176664227982) (lf 109964250579008) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16040845519) (lf 117661166862422) (lf 16040845519) (lf 16040845519)) (node (lf 136904835915945) (lf 8707854069482969071624) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 87971199107208) (lf 3227973) (lf 8117414157129253093408) (lf 87971199107208)) (node (lf 16711622809) (lf 1117019164512288870) (lf 16711622809) (lf 16711622809)) (node (lf 1549304248956272664) (lf 107761535320115) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 62129856946281) (lf 891802895568650276) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 122606352326807) (lf 3408249) (lf 1153035862406725674) (lf 122606352326807)) (node (lf 12953575611) (lf 756690506821730332) (lf 12953575611) (lf 12953575611)) (node (lf 140202833862871) (lf 1112510064977739808) (lf 140202833862871) (lf 140202833862871)) (node (lf 2039929) (lf 108861181181966) (lf 2039929) (lf 2039929))) (node (node (lf 1026913085091496068) (lf 878294296917508126) (lf 8781695135152958406748) (lf 1026913085091496068)) (node (lf 8486430125394151096454) (lf 8265096200508301541416) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 57731139018789) (lf 8190993954647226564616) (lf 57731139018789) (lf 57731139018789)) (node (lf 9445872510601273245884) (lf 10335109146) (lf 9445872510601273245884) (lf 9445872510601273245884))))) (node (node (node (node (lf 286739) (lf 2105473) (lf 129753110380576) (lf 286739)) (node (lf 57727112224777) (lf 1008913530189774888) (lf 57727112224777) (lf 57727112224777)) (node (lf 876623) (lf 837768494254080052) (lf 876623) (lf 876623)) (node (lf 134705543946405) (lf 7231817306008113594376) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 10671480967) (lf 3490077) (lf 140753058660456) (lf 10671480967)) (node (lf 134702859460773) (lf 126457260105830) (lf 134702859460773) (lf 134702859460773)) (node (lf 14698602707) (lf 1144052857240010876) (lf 14698602707) (lf 14698602707)) (node (lf 16846266603) (lf 1062927586781134862) (lf 16846266603) (lf 16846266603))) (node (node (lf 8043492070650799079562) (lf 3424599) (lf 9445723845626832846880) (lf 8043492070650799079562)) (node (lf 68723839311931) (lf 8264898033328603856920) (lf 68723839311931) (lf 68723839311931)) (node (lf 9224371956933029675162) (lf 130851279847475) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056437) (lf 990895281510514748) (lf 2056437) (lf 2056437))) (node (node (lf 35736342732825) (lf 878288798956634136) (lf 9445669822222513602628) (lf 35736342732825)) (node (lf 12953575585) (lf 1117002669220626460) (lf 12953575585) (lf 12953575585)) (node (lf 8657838175) (lf 891820490371940420) (lf 8657838175) (lf 8657838175)) (node (lf 16980599019) (lf 8560009904213916385294) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1597587) (lf 70926889394241) (lf 13288128554) (lf 1597587)) (node (lf 128104447385737) (lf 1144021519413788718) (lf 128104447385737) (lf 128104447385737)) (node (lf 1925259) (lf 1008916280176803898) (lf 1925259) (lf 1925259)) (node (lf 131407277777063) (lf 7231862342004387381256) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1712289) (lf 3359023) (lf 8781532969282489057306) (lf 1712289)) (node (lf 1466535) (lf 1117009268907638868) (lf 1466535) (lf 1466535)) (node (lf 134155184283858) (lf 9150621013826612281444) (lf 134155184283858) (lf 134155184283858)) (node (lf 130307833233612) (lf 17181016192) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 103914654638221) (lf 3342687) (lf 1071946878649974820) (lf 103914654638221)) (node (lf 8389107741) (lf 1117002668952191000) (lf 8389107741) (lf 8389107741)) (node (lf 139103053766869) (lf 12013797408) (lf 139103053766869) (lf 139103053766869)) (node (lf 8389599349) (lf 1153030365654286406) (lf 8389599349) (lf 8389599349))) (node (node (lf 123705863938201) (lf 1035935126880305176) (lf 9445669823322025230406) (lf 123705863938201)) (node (lf 811075) (lf 1134992876326748188) (lf 811075) (lf 811075)) (node (lf 141302345490653) (lf 1062963873282097232) (lf 141302345490653) (lf 141302345490653)) (node (lf 68727329366109) (lf 7305793436785970806798) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 2617368583) (lf 141304224555201) (lf 140750105870396) (lf 2617368583)) (node (lf 61026049777679) (lf 109964250529850) (lf 61026049777679) (lf 61026049777679)) (node (lf 7449731143) (lf 9371954901322555981888) (lf 7449731143) (lf 7449731143)) (node (lf 66528037642341) (lf 7674728314962298044424) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 10671546515) (lf 3440955) (lf 8707601881097975398432) (lf 10671546515)) (node (lf 8120705081) (lf 1117015862219309152) (lf 8120705081) (lf 8120705081)) (node (lf 9076798001593970114710) (lf 1146999) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140203773485287) (lf 882793497290637344) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 34636831121423) (lf 3375473) (lf 882808885621522474) (lf 34636831121423)) (node (lf 1135012671898681500) (lf 1134990677303492632) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 53332690001951) (lf 16577839214) (lf 53332690001951) (lf 53332690001951)) (node (lf 16980549813) (lf 1062977064804384872) (lf 16980549813) (lf 16980549813))) (node (node (lf 3557105701) (lf 963877533110681628) (lf 8560289163674697580624) (lf 3557105701)) (node (lf 8412670172895966150788) (lf 900818892795314216) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15504023779) (lf 990868892963012616) (lf 15504023779) (lf 15504023779)) (node (lf 141304224653533) (lf 8781641049076476379150) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 11342651529) (lf 3211529) (lf 122059750096976) (lf 11342651529)) (node (lf 1581225) (lf 1008913531800387648) (lf 1581225) (lf 1581225)) (node (lf 1513271053890756686) (lf 1035951073020133472) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 128108474212521) (lf 8781650052977196253192) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 101165808427144) (lf 3162439) (lf 7305793446681575456800) (lf 101165808427144)) (node (lf 94902964506261946789871642) (lf 136352529055856) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 8255152219) (lf 108861046964275) (lf 8255152219) (lf 8255152219)) (node (lf 62129856913489) (lf 1044925282899525668) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 105014032031887) (lf 3539321) (lf 8560172059089269456956) (lf 105014032031887)) (node (lf 12819325103) (lf 7084360458003596869660) (lf 12819325103) (lf 12819325103)) (node (lf 140202833862815) (lf 1071944680231256096) (lf 140202833862815) (lf 140202833862815)) (node (lf 113643749955258445950943288) (lf 127552879132686) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1368103) (lf 878307491057238046) (lf 9445777922907221852254) (lf 1368103)) (node (lf 128106595147973) (lf 1008898683024703528) (lf 128106595147973) (lf 128106595147973)) (node (lf 107598678076773038304280612) (lf 84671522357256) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 115457138711704186634747966) (lf 114359544709146) (lf 115457138711704186634747966) (lf 115457138711704186634747966))))) (node (node (node (node (lf 1138821) (lf 70927023841345) (lf 103365099356196) (lf 1138821)) (node (lf 10920940896786378440712) (lf 1116999921246863400) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1679555) (lf 9371810779537410097204) (lf 1679555) (lf 1679555)) (node (lf 9003056068993060733092) (lf 8707556831907562078216) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1171597) (lf 3211553) (lf 7231862351899992031258) (lf 1171597)) (node (lf 1098979476296319140) (lf 13423370352) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1744981) (lf 9150593983432754987092) (lf 1744981) (lf 1744981)) (node (lf 1941613) (lf 10738565152) (lf 1941613) (lf 1941613))) (node (node (lf 1286173) (lf 3440987) (lf 9445732852826087604256) (lf 1286173)) (node (lf 4094124061) (lf 810731503327019032) (lf 4094124061) (lf 4094124061)) (node (lf 68725718605853) (lf 140746884644983) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056439) (lf 936856484028481604) (lf 2056439) (lf 2056439))) (node (node (lf 10625756967207516225564) (lf 864774700667502616) (lf 8781641078763290329156) (lf 10625756967207516225564)) (node (lf 141300197728441) (lf 8265105201110486532124) (lf 141300197728441) (lf 141300197728441)) (node (lf 70925010329633) (lf 999906881429028932) (lf 70925010329633) (lf 70925010329633)) (node (lf 17114816731) (lf 7231862345302922264590) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 11074084997) (lf 70926084087873) (lf 15570108458) (lf 11074084997)) (node (lf 3959808043) (lf 954870335466537012) (lf 3959808043) (lf 3959808043)) (node (lf 15906513101) (lf 1008908578629353530) (lf 15906513101) (lf 15906513101)) (node (lf 9076870068535266394310) (lf 8707601867903835865096) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 10403111059) (lf 3375413) (lf 8191291202118238208026) (lf 10403111059)) (node (lf 2023615) (lf 1026938375871692886) (lf 2023615) (lf 2023615)) (node (lf 1761367) (lf 1135043453861691504) (lf 1761367) (lf 1761367)) (node (lf 1957999) (lf 846761401736724506) (lf 1957999) (lf 1957999))) (node (node (lf 846764701413228684) (lf 3424613) (lf 7674728330355460833316) (lf 846764701413228684)) (node (lf 103916399665309) (lf 8265096191712208519192) (lf 103916399665309) (lf 103916399665309)) (node (lf 123709890928797) (lf 12617932860) (lf 123709890928797) (lf 123709890928797)) (node (lf 8389566565) (lf 1062963870664851536) (lf 8389566565) (lf 8389566565))) (node (node (lf 12953329817) (lf 1144021517937393688) (lf 8781641079862801956934) (lf 12953329817)) (node (lf 1859779) (lf 8264898036627138740254) (lf 1859779) (lf 1859779)) (node (lf 141302345474257) (lf 1112516666208354398) (lf 141302345474257) (lf 141302345474257)) (node (lf 114852675792889672658288700) (lf 8707745986390446866446) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 11208302727) (lf 9482770506747171569856) (lf 127556503011396) (lf 11208302727)) (node (lf 11142328850567594819598) (lf 1008913531397734458) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 7449731087) (lf 9298276011418640646208) (lf 7449731087) (lf 7449731087)) (node (lf 13282196226605860044900) (lf 8707745983091911983112) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 14429642887) (lf 3350935) (lf 882793492458586144) (lf 14429642887)) (node (lf 12953526453) (lf 1144037459983581280) (lf 12953526453) (lf 12953526453)) (node (lf 8120967255) (lf 87970325880864) (lf 8120967255) (lf 8120967255)) (node (lf 140203773452463) (lf 999887087602483232) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 52228882915343) (lf 3539313) (lf 990899676335603754) (lf 52228882915343)) (node (lf 4362592287) (lf 7895918118056491204636) (lf 4362592287) (lf 4362592287)) (node (lf 69825364418591) (lf 1071955127940530202) (lf 69825364418591) (lf 69825364418591)) (node (lf 991351) (lf 1153051256375214188) (lf 991351) (lf 991351))) (node (node (lf 125905424130211) (lf 1008913529384468508) (lf 9445777915210640457808) (lf 125905424130211)) (node (lf 12027736546106338197510) (lf 954873083440300072) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15504007331) (lf 1071933686255829000) (lf 15504007331) (lf 15504007331)) (node (lf 139104664527037) (lf 9445732842930482954254) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 122891) (lf 3162383) (lf 140751448047696) (lf 122891)) (node (lf 417827) (lf 107215269527616) (lf 417827) (lf 417827)) (node (lf 1513271053890756686) (lf 1144037464077221984) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 1049465172316979368) (lf 9530605582) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 50029859659795) (lf 3293511) (lf 8560172043696106668064) (lf 50029859659795)) (node (lf 138001528627387) (lf 1135043458626453624) (lf 138001528627387) (lf 138001528627387)) (node (lf 6376087579) (lf 120955675050035) (lf 6376087579) (lf 6376087579)) (node (lf 70926084186193) (lf 103363488743466) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 7010483411371519295630) (lf 3416479) (lf 8781541995173441486908) (lf 7010483411371519295630)) (node (lf 17114325167) (lf 7084387479601361141788) (lf 17114325167) (lf 17114325167)) (node (lf 9371954918371161194702) (lf 1112496871106445348) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 1153058410315284712) (lf 5903651735997144842254) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 15503532199) (lf 1008913529518686238) (lf 15503532199) (lf 15503532199)) (node (lf 128106595147913) (lf 1026913081534218280) (lf 128106595147913) (lf 128106595147913)) (node (lf 130307497681093) (lf 103363220307976) (lf 130307497681093) (lf 130307497681093)) (node (lf 141304358985951) (lf 129752707727386) (lf 141304358985951) (lf 141304358985951))))) (node (node (node (node (lf 1138823) (lf 70927023743073) (lf 120957285662756) (lf 1138823)) (node (lf 128104447402149) (lf 109964250431534) (lf 128104447402149) (lf 128104447402149)) (node (lf 1695939) (lf 109963243290676) (lf 1695939) (lf 1695939)) (node (lf 57731273482311) (lf 8117288043145546956808) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 1155209) (lf 3375401) (lf 1044919782924959770) (lf 1155209)) (node (lf 516135) (lf 138551888470140) (lf 516135) (lf 516135)) (node (lf 6241820741) (lf 9298194964217533874272) (lf 6241820741) (lf 6241820741)) (node (lf 7584194661) (lf 13154484292) (lf 7584194661) (lf 7584194661))) (node (node (lf 51131384602653) (lf 3244381) (lf 8781713116566119088160) (lf 51131384602653)) (node (lf 35738221977629) (lf 8265006119719660945432) (lf 35738221977629) (lf 35738221977629)) (node (lf 68725718556701) (lf 806234502782550030) (lf 68725718556701) (lf 68725718556701)) (node (lf 2056419) (lf 1062957273595084868) (lf 2056419) (lf 2056419))) (node (node (lf 106113677910173) (lf 109964250251288) (lf 8707908145663846449220) (lf 106113677910173)) (node (lf 12953526433) (lf 9150593952646429409308) (lf 12953526433) (lf 12953526433)) (node (lf 70925010313297) (lf 1062957276212330564) (lf 70925010313297) (lf 70925010313297)) (node (lf 9372081034554964132026) (lf 8191093037137563779086) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 13221798021) (lf 141304359002361) (lf 107764756545596) (lf 13221798021)) (node (lf 7315218469) (lf 1035935128759353396) (lf 7315218469) (lf 7315218469)) (node (lf 15906611405) (lf 1008916280579457088) (lf 15906611405) (lf 15906611405)) (node (lf 9076870067985174806694) (lf 936823494652805128) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 2080579607) (lf 3506485) (lf 8781650062872800903194) (lf 2080579607)) (node (lf 9076653869361316282518) (lf 1135024766928781398) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 103367511432038389123694614) (lf 135799082385416) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 62129856897071) (lf 990876589812842522) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 990895282651873420) (lf 3424615) (lf 8781532974780047196196) (lf 990895282651873420)) (node (lf 139101174472885) (lf 8412724187497681911832) (lf 139101174472885) (lf 139101174472885)) (node (lf 9298167940976811344076) (lf 16577593424) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 7852564533) (lf 1044956069225103452) (lf 7852564533) (lf 7852564533))) (node (node (lf 1335331) (lf 878300893853155356) (lf 8781650087062056714310) (lf 1335331)) (node (lf 178127595151426) (lf 8265006123018195828766) (lf 178127595151426) (lf 178127595151426)) (node (lf 1013431976714698912) (lf 9396355080) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 141304224768221) (lf 8707754993589701623822) (lf 141304224768221) (lf 141304224768221)))) (node (node (node (lf 13355835527) (lf 3162371) (lf 114362497499206) (lf 13355835527)) (node (lf 16040583343) (lf 1116999922454822970) (lf 16040583343) (lf 16040583343)) (node (lf 14027448463) (lf 116561655234644) (lf 14027448463) (lf 14027448463)) (node (lf 136904835916005) (lf 8707800026287440527368) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 31338296188937) (lf 3522881) (lf 1062937480237760544) (lf 31338296188937)) (node (lf 12953526425) (lf 1117018065000661092) (lf 12953526425) (lf 12953526425)) (node (lf 6510256153) (lf 90169349693476) (lf 6510256153) (lf 6510256153)) (node (lf 1076488969238724782) (lf 1153009474933358624) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 86441664369572614550798358) (lf 3473779) (lf 1071964470836232234) (lf 86441664369572614550798358)) (node (lf 8523341883) (lf 900812294920142876) (lf 8523341883) (lf 8523341883)) (node (lf 105785658228184424395685918) (lf 882793492458659872) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 2040055) (lf 90169483231246) (lf 2040055) (lf 2040055))) (node (node (lf 125905424130181) (lf 1116978478823964700) (lf 8707863122861712195676) (lf 125905424130181)) (node (lf 127008023109831) (lf 109962437984296) (lf 127008023109831) (lf 127008023109831)) (node (lf 59930162520133) (lf 5903597689503081414664) (lf 59930162520133) (lf 59930162520133)) (node (lf 9445872513900345131196) (lf 8781713106670514438158) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1171595) (lf 3293455) (lf 130856648556636) (lf 1171595)) (node (lf 1466531) (lf 1144019867797536832) (lf 1466531) (lf 1466531)) (node (lf 15101206735) (lf 1144039663100477540) (lf 15101206735) (lf 15101206735)) (node (lf 7449976939) (lf 78074721157134) (lf 7449976939) (lf 7449976939))) (node (node (lf 85232590957989897477251082) (lf 3260747) (lf 8560181050895361425440) (lf 85232590957989897477251082)) (node (lf 1126004373065261234) (lf 5829873772398985314328) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 14832853203) (lf 122057804316766) (lf 14832853203) (lf 14832853203)) (node (lf 13577380161132323242064) (lf 120955675050026) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 8191210140627843072142) (lf 3383707) (lf 8707755023276515573828) (lf 8191210140627843072142)) (node (lf 70922862567457) (lf 9297996768450533867548) (lf 70922862567457) (lf 70922862567457)) (node (lf 9371954918370892693662) (lf 107764152565802) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 1153058410315186360) (lf 8559982882616152113166) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 15503581351) (lf 878297596123529256) (lf 15503581351) (lf 15503581351)) (node (lf 128107132035209) (lf 1116985074618597416) (lf 128107132035209) (lf 128107132035209)) (node (lf 130307766132933) (lf 120955406614536) (lf 130307766132933) (lf 130307766132933)) (node (lf 140204578824415) (lf 10737762336) (lf 140204578824415) (lf 140204578824415)))))) (node (node (node (node (node (lf 155655) (lf 9445881521099733975230) (lf 120957017227296) (lf 155655)) (node (lf 57727112241161) (lf 109964250382376) (lf 57727112241161) (lf 57727112241161)) (node (lf 1044949476249747592) (lf 1144024268192858158) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 134706081079493) (lf 140746616209416) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 9961593097067773902854) (lf 3162395) (lf 140752387571806) (lf 9961593097067773902854)) (node (lf 11363716797751741530148) (lf 123158724870211) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 14430150867) (lf 138551887888496) (lf 14430150867) (lf 14430150867)) (node (lf 8255266859) (lf 990869992743075854) (lf 8255266859) (lf 8255266859))) (node (node (lf 102814874558611) (lf 3260753) (lf 8560280130087163756576) (lf 102814874558611)) (node (lf 35738222026805) (lf 8264852997332330070040) (lf 35738222026805) (lf 35738222026805)) (node (lf 14967070875) (lf 129751768203315) (lf 14967070875) (lf 14967070875)) (node (lf 1007715) (lf 140746884644906) (lf 1007715) (lf 1007715))) (node (node (lf 35736342749209) (lf 702645114081869848) (lf 8560226106682844512324) (lf 35736342749209)) (node (lf 11806492703664705568800) (lf 9371810766343270563868) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 70925010329693) (lf 891816088298897468) (lf 70925010329693) (lf 70925010329693)) (node (lf 8523833435) (lf 7674566188674247294990) (lf 8523833435) (lf 8523833435)))) (node (node (node (lf 1335435) (lf 70926889590849) (lf 140748495257636) (lf 1335435)) (node (lf 15637749925) (lf 107214061568046) (lf 15637749925) (lf 15637749925)) (node (lf 1925315) (lf 1144013269855240244) (lf 1925315) (lf 1925315)) (node (lf 131407277777123) (lf 9445453616455050592264) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1319049) (lf 3195179) (lf 8191237158922709663770) (lf 1319049)) (node (lf 1515671) (lf 1026937276360065108) (lf 1515671) (lf 1515671)) (node (lf 134705007206597) (lf 9372063005305799114848) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104127590605) (lf 15570403432) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 103914386186381) (lf 3244383) (lf 936838887815594020) (lf 103914386186381)) (node (lf 4094074909) (lf 1008916277895102488) (lf 4094074909) (lf 4094074909)) (node (lf 12839492374438441811996) (lf 1071955127135223822) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 1728691) (lf 1044943974597197894) (lf 1728691) (lf 1728691))) (node (node (lf 15100813471) (lf 1008889885857701912) (lf 8560226107782356140102) (lf 15100813471)) (node (lf 565315) (lf 1035913683719208988) (lf 565315) (lf 565315)) (node (lf 8657838113) (lf 1112510067527876678) (lf 8657838113) (lf 8657838113)) (node (lf 70926889492573) (lf 7305757407988951777294) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 2617319431) (lf 141304358772929) (lf 127555966140476) (lf 2617319431)) (node (lf 25841409253391) (lf 1144021519816441908) (lf 25841409253391) (lf 25841409253391)) (node (lf 7449747535) (lf 1008911877164236864) (lf 7449747535) (lf 7449747535)) (node (lf 66528037642343) (lf 1071931485487185928) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 10671562903) (lf 3522871) (lf 8117306070738196004896) (lf 10671562903)) (node (lf 8120639541) (lf 123154631360608) (lf 8120639541) (lf 8120639541)) (node (lf 1108007568553951382) (lf 135799216635918) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 110621361578709332567834702) (lf 738678309214519328) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 34636831121435) (lf 3309933) (lf 8781641061171104284708) (lf 34636831121435)) (node (lf 9298023808194401697948) (lf 1026904285441196056) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 9298167940976408625308) (lf 15839158380) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 16712114357) (lf 1062971567246245982) (lf 16712114357) (lf 16712114357))) (node (node (lf 1351717) (lf 954848892238331932) (lf 8191345275000580702288) (lf 1351717)) (node (lf 7822338331541218279556) (lf 1008893185466564638) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6913040483) (lf 882782501905924104) (lf 6913040483) (lf 6913040483)) (node (lf 141304224719085) (lf 8191345238716696985614) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 145137145552902) (lf 3547567) (lf 130855172161606) (lf 145137145552902)) (node (lf 12953444521) (lf 954870336271843392) (lf 12953444521) (lf 12953444521)) (node (lf 14966972559) (lf 1117010368754810966) (lf 14966972559) (lf 14966972559)) (node (lf 128108608430249) (lf 9445723832432693313544) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 101165808427158) (lf 3260741) (lf 8191201133424225517600) (lf 101165808427158)) (node (lf 9150449853405299277976) (lf 1135033563021803622) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1549304248956256280) (lf 107764153155652) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 70926084202605) (lf 936838891842437156) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 122606352326799) (lf 3424633) (lf 1062970465587003434) (lf 122606352326799)) (node (lf 12953575599) (lf 9150341751067296202780) (lf 12953575599) (lf 12953575599)) (node (lf 123710025162911) (lf 1044923081459916832) (lf 123710025162911) (lf 123710025162911)) (node (lf 8121131113) (lf 114358739402766) (lf 8121131113) (lf 8121131113))) (node (node (lf 8412526037914533249156) (lf 878300893987373086) (lf 8781713149551467921500) (lf 8412526037914533249156)) (node (lf 8486466154191170060422) (lf 9150539916047970631720) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 64328745918533) (lf 8559928836122088685576) (lf 64328745918533) (lf 64328745918533)) (node (lf 2089087) (lf 103364428267546) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 548883) (lf 70927023841401) (lf 130852622024736) (lf 548883)) (node (lf 57728185999369) (lf 1026927928699289640) (lf 57728185999369) (lf 57728185999369)) (node (lf 876635) (lf 9297996781644673400884) (lf 876635) (lf 876635)) (node (lf 9003074085041039229124) (lf 8117261021547782684680) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 11745353871) (lf 3359007) (lf 130857722298476) (lf 11745353871)) (node (lf 846777897163571364) (lf 126457260564582) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 14430134419) (lf 8265105231896812109908) (lf 14430134419) (lf 14430134419)) (node (lf 16040943843) (lf 1071934786035892238) (lf 16040943843) (lf 16040943843))) (node (node (lf 8043618172539944263818) (lf 3211609) (lf 8560289137286418513952) (lf 8043618172539944263818)) (node (lf 4094124085) (lf 756688307798474776) (lf 4094124085) (lf 4094124085)) (node (lf 1810525) (lf 130851279921262) (lf 1810525) (lf 1810525)) (node (lf 2007267) (lf 1044938477039059004) (lf 2007267) (lf 2007267))) (node (node (lf 53330676293661) (lf 878294296514854936) (lf 8191345268403510935620) (lf 53330676293661)) (node (lf 17248559295) (lf 1135017067730141212) (lf 17248559295) (lf 17248559295)) (node (lf 6510338081) (lf 1112497972765573188) (lf 6510338081) (lf 6510338081)) (node (lf 16980599003) (lf 8707583856803861233678) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 1597603) (lf 70926621089889) (lf 13959299114) (lf 1597603)) (node (lf 12416524425) (lf 878304193998700596) (lf 12416524425) (lf 12416524425)) (node (lf 8634058124478226382986) (lf 1035937877941076026) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 128108608413863) (lf 7305649318299359805448) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 936836692953890952) (lf 3440943) (lf 9445615755937240875034) (lf 936836692953890952)) (node (lf 1466519) (lf 1135023667417153620) (lf 1466519) (lf 1466519)) (node (lf 134154714497220) (lf 1117018059967430756) (lf 134154714497220) (lf 134154714497220)) (node (lf 138554371817676) (lf 720660612170121242) (lf 138554371817676) (lf 138554371817676))) (node (node (lf 121506840682637) (lf 3514795) (lf 7231970443788607258660) (lf 121506840682637)) (node (lf 106115557187765) (lf 1135017067461705752) (lf 106115557187765) (lf 106115557187765)) (node (lf 121510733455517) (lf 10738393120) (lf 121510733455517) (lf 121510733455517)) (node (lf 8121131109) (lf 990906276626792528) (lf 8121131109) (lf 8121131109))) (node (node (lf 12953329821) (lf 107212585173016) (lf 8191345269503022563398) (lf 12953329821)) (node (lf 1614019) (lf 1144000075715706908) (lf 1614019) (lf 1614019)) (node (lf 123710025212065) (lf 999920075568562268) (lf 123710025212065) (lf 123710025212065)) (node (lf 68726792364093) (lf 8117450176030667472910) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 4764852231) (lf 141303956119745) (lf 114362363281476) (lf 4764852231)) (node (lf 61027123585039) (lf 954870335869190202) (lf 61027123585039) (lf 61027123585039)) (node (lf 5302181903) (lf 1116998268758130752) (lf 5302181903) (lf 5302181903)) (node (lf 62129454227497) (lf 8117450172732132589576) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 14429642899) (lf 3473723) (lf 8781388857392947822624) (lf 14429642899)) (node (lf 3825541145) (lf 1117015865977405536) (lf 3825541145) (lf 3825541145)) (node (lf 6510272597) (lf 2023564) (lf 6510272597) (lf 6510272597)) (node (lf 131407411994799) (lf 891800696545394720) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 52229017165839) (lf 3408241) (lf 891816085010481194) (lf 52229017165839)) (node (lf 1564735) (lf 1143997876692451352) (lf 1564735) (lf 1564735)) (node (lf 69825498701855) (lf 98416625795098) (lf 69825498701855) (lf 69825498701855)) (node (lf 16443547861) (lf 1071984264059142248) (lf 16443547861) (lf 16443547861))) (node (node (lf 6778331173) (lf 1008892084880637963) (lf 8707863116264642429008) (lf 6778331173)) (node (lf 1630279) (lf 8264952085320225423400) (lf 1630279) (lf 1630279)) (node (lf 15772459235) (lf 999876092217769992) (lf 15772459235) (lf 15772459235)) (node (lf 141304224653501) (lf 8560289127390813863950) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 13490135177) (lf 3227913) (lf 127557308317776) (lf 13490135177)) (node (lf 12886327464) (lf 1026927930309902400) (lf 12886327464) (lf 12886327464)) (node (lf 184724396580942) (lf 123158725001312) (lf 184724396580942) (lf 184724396580942)) (node (lf 136904835670185) (lf 9445732839631948070920) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 1269787) (lf 3211591) (lf 7674728328156437577760) (lf 1269787)) (node (lf 94905178124558541550665770) (lf 138551552344176) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6241869851) (lf 108861047365702) (lf 6241869851) (lf 6241869851)) (node (lf 70926084202577) (lf 1062939681409040420) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 122606218076303) (lf 3187075) (lf 8781532987974186729532) (lf 122606218076303)) (node (lf 12819325087) (lf 900818891990007836) (lf 12819325087) (lf 12819325087)) (node (lf 140202699612375) (lf 1153009474127421472) (lf 140202699612375) (lf 140202699612375)) (node (lf 141303956283625) (lf 129751902421006) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 3154452519) (lf 109961767116830) (lf 8781713150650979549278) (lf 3154452519)) (node (lf 110514274869385) (lf 9150593959243499175976) (lf 110514274869385) (lf 110514274869385)) (node (lf 130307766132963) (lf 87970057289736) (lf 130307766132963) (lf 130307766132963)) (node (lf 115457138711704186634616894) (lf 120956614574106) (lf 115457138711704186634616894) (lf 115457138711704186634616894))))) (node (node (node (node (lf 1204357) (lf 70927023808625) (lf 107763145932836) (lf 1204357)) (node (lf 10920940896786378424328) (lf 1135014319756378152) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1794253) (lf 954873084245606452) (lf 1794253) (lf 1794253)) (node (lf 9003074083391570215076) (lf 6051252706886319079432) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1171593) (lf 3244321) (lf 8117306067439661121562) (lf 1171593)) (node (lf 1098981675319574692) (lf 136352864755832) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 6241820755) (lf 1144030862041284692) (lf 6241820755) (lf 6241820755)) (node (lf 62129722712165) (lf 11007000612) (lf 62129722712165) (lf 62129722712165))) (node (node (lf 33537319477275) (lf 3539291) (lf 8707908125872637149216) (lf 33537319477275)) (node (lf 8389107771) (lf 9150395792063801491480) (lf 8389107771) (lf 8389107771)) (node (lf 68725987057749) (lf 140754065391744) (lf 68725987057749) (lf 68725987057749)) (node (lf 2023651) (lf 990899679557025860) (lf 2023651) (lf 2023651))) (node (node (lf 10625756967207516225560) (lf 878307490654584856) (lf 8560289157077627813956) (lf 10625756967207516225560)) (node (lf 12953559201) (lf 9371909845535072895004) (lf 12953559201) (lf 12953559201)) (node (lf 6510321745) (lf 1112511166905303108) (lf 6510321745) (lf 6510321745)) (node (lf 17114816699) (lf 7305649321597894688782) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 13221568645) (lf 116061638510497148659695712) (lf 15838576682) (lf 13221568645)) (node (lf 7181033515) (lf 963877534721294388) (lf 7181033515) (lf 7181033515)) (node (lf 14832738501) (lf 1035930176393625658) (lf 14832738501) (lf 14832738501)) (node (lf 9076870068535266394278) (lf 846751500763217928) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 14161207443) (lf 3391797) (lf 8191345245313766752282) (lf 14161207443)) (node (lf 1368215) (lf 1035945575126450262) (lf 1368215) (lf 1368215)) (node (lf 5839151175) (lf 1144050653250650224) (lf 5839151175) (lf 5839151175)) (node (lf 69826572574827) (lf 882790198755754010) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 990879889489084556) (lf 3457381) (lf 8117450188125295378468) (lf 990879889489084556)) (node (lf 139100906021045) (lf 9150539907251877609496) (lf 139100906021045) (lf 139100906021045)) (node (lf 139103322218701) (lf 13154803780) (lf 139103322218701) (lf 139103322218701)) (node (lf 8389566549) (lf 1071971069919608912) (lf 8389566549) (lf 8389566549))) (node (node (lf 15100813465) (lf 878288799225069596) (lf 9445723866517553774662) (lf 15100813465)) (node (lf 1613893) (lf 6862999530218191224862) (lf 1613893) (lf 1613893)) (node (lf 123709890896033) (lf 1062971565098647603) (lf 123709890896033) (lf 123709890896033)) (node (lf 114852675792889672121417788) (lf 8117459183229922230286) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 13355786375) (lf 1157564759124213952) (lf 129755526299716) (lf 13355786375)) (node (lf 11745419407) (lf 1035935129162006586) (lf 11745419407) (lf 11745419407)) (node (lf 14027448519) (lf 9372062987713613070400) (lf 14027448519) (lf 14027448519)) (node (lf 13282160193960349040680) (lf 8781532959386884407304) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 7895918115861830975622) (lf 3375425) (lf 990879885126090784) (lf 7895918115861830975622)) (node (lf 12416622761) (lf 1144037463741677664) (lf 12416622761) (lf 12416622761)) (node (lf 6510272537) (lf 87970326437920) (lf 6510272537) (lf 6510272537)) (node (lf 140203773255855) (lf 1044923083876270112) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 52231030431771) (lf 3359091) (lf 999906875724562474) (lf 52231030431771)) (node (lf 8523358271) (lf 8264852999531353325596) (lf 8523358271) (lf 8523358271)) (node (lf 105785658228184424664186958) (lf 87964353118240) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 1040503) (lf 1153052355886841966) (lf 1040503) (lf 1040503))) (node (node (lf 125906229436579) (lf 1026927927893983260) (lf 8781713142954398154832) (lf 125906229436579)) (node (lf 127008023060679) (lf 1008916278968844328) (lf 127008023060679) (lf 127008023060679)) (node (lf 15772442787) (lf 1152998479548645384) (lf 15772442787) (lf 15772442787)) (node (lf 139104664395965) (lf 8707908115977032499214) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 221195) (lf 3211535) (lf 122060555403356) (lf 221195)) (node (lf 417811) (lf 1116998270033264704) (lf 417811) (lf 417811)) (node (lf 184725470445649) (lf 1035953272043389028) (lf 184725470445649) (lf 184725470445649)) (node (lf 1117020816129196200) (lf 693632417336082446) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 50031738740763) (lf 3342663) (lf 8707745996286051516448) (lf 50031738740763)) (node (lf 138001394393243) (lf 1144050654123114616) (lf 138001394393243) (lf 138001394393243)) (node (lf 8255135771) (lf 120958292688988) (lf 8255135771) (lf 8255135771)) (node (lf 70926084153425) (lf 107761535320106) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 8191075032088930599054) (lf 3441021) (lf 8781641074365243818044) (lf 8191075032088930599054)) (node (lf 17114325151) (lf 900822190524940316) (lf 17114325151) (lf 17114325151)) (node (lf 8265145767599913156766) (lf 936847139790258212) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 9445854497302812360888) (lf 693632410759413774) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 11745419427) (lf 107212987826206) (lf 11745419427) (lf 11745419427)) (node (lf 128107132035269) (lf 9150611973642008690728) (lf 128107132035269) (lf 128107132035269)) (node (lf 130307497681061) (lf 107761266884616) (lf 130307497681061) (lf 130307497681061)) (node (lf 141304358887647) (lf 130852219371546) (lf 141304358887647) (lf 141304358887647))))) (node (node (node (node (lf 1204359) (lf 70927023743041) (lf 122056797306916) (lf 1204359)) (node (lf 11342766217) (lf 1008901980485607470) (lf 11342766217) (lf 11342766217)) (node (lf 1794255) (lf 1144024268595511348) (lf 1794255) (lf 1794255)) (node (lf 61029942616135) (lf 8191075019440519381000) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 14026907785) (lf 3408169) (lf 1071941381091835930) (lf 14026907785)) (node (lf 93696104730989123072213014) (lf 139651399639166) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 7852499029) (lf 1117015860944175200) (lf 7852499029) (lf 7852499029)) (node (lf 8389533805) (lf 13288702022) (lf 8389533805) (lf 8389533805))) (node (node (lf 10478164998020239958042) (lf 3277149) (lf 9445795903220870905888) (lf 10478164998020239958042)) (node (lf 68723839311925) (lf 864774698855563288) (lf 68723839311925) (lf 68723839311925)) (node (lf 12839492374438441861204) (lf 990890333842407438) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2056403) (lf 1071964472849842244) (lf 2056403) (lf 2056403))) (node (node (lf 10805829785) (lf 954870333587488792) (lf 8781695121958818873412) (lf 10805829785)) (node (lf 17248559289) (lf 9298167905236374257692) (lf 17248559289) (lf 17248559289)) (node (lf 53332555735073) (lf 1112518863486812228) (lf 53332555735073) (lf 53332555735073)) (node (lf 2072701) (lf 8707601871202370748430) (lf 2072701) (lf 2072701)))) (node (node (node (lf 882795696314450053) (lf 141304359002337) (lf 108864268189756) (lf 882795696314450053)) (node (lf 7315365931) (lf 107214464221236) (lf 7315365931) (lf 7315365931)) (node (lf 14832738445) (lf 109964048597056) (lf 14832738445) (lf 14832738445)) (node (lf 1908841) (lf 990866690986557448) (lf 1908841) (lf 1908841))) (node (node (lf 5838675991) (lf 3522869) (lf 8781695098869074690074) (lf 5838675991)) (node (lf 1515577) (lf 1144031966183538774) (lf 1515577) (lf 1515577)) (node (lf 122609976631495) (lf 806222407751811080) (lf 122609976631495) (lf 122609976631495)) (node (lf 69826572574767) (lf 999883789067599898) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 990895282853224588) (lf 3457383) (lf 8117504231320823922724) (lf 990895282853224588)) (node (lf 139101174472861) (lf 8486511163792654336024) (lf 139101174472861) (lf 139101174472861)) (node (lf 8265136760400524181660) (lf 14765416540) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 7852433461) (lf 1062970467734618204) (lf 7852433461) (lf 7852433461))) (node (node (lf 2885984291) (lf 878304192388087836) (lf 9445732873716808532038) (lf 2885984291)) (node (lf 125908377215173) (lf 1008916278297755678) (lf 125908377215173) (lf 125908377215173)) (node (lf 1153045214564941984) (lf 693631317556019208) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 141304224768189) (lf 8191291195521168441358) (lf 141304224768189) (lf 141304224768189)))) (node (node (node (lf 13355901063) (lf 3195139) (lf 120959567364166) (lf 13355901063)) (node (lf 16040452239) (lf 1135014320964337722) (lf 16040452239) (lf 16040452239)) (node (lf 14966972615) (lf 1117009269243183188) (lf 14966972615) (lf 14966972615)) (node (lf 128108608659657) (lf 9445669789237164769288) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 2214797321) (lf 3547567) (lf 1071944679626719264) (lf 2214797321)) (node (lf 16711688377) (lf 1135032463510175844) (lf 16711688377) (lf 16711688377)) (node (lf 8120868889) (lf 9395658794) (lf 8120868889) (lf 8120868889)) (node (lf 1144045712696787118) (lf 90169349062692) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 88521357615255) (lf 3539315) (lf 990906273405468714) (lf 88521357615255)) (node (lf 4228243487) (lf 8264898035527627112476) (lf 4228243487) (lf 4228243487)) (node (lf 105785658223678075989245982) (lf 882793495881351200) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 2089207) (lf 9529802766) (lf 2089207) (lf 2089207))) (node (node (lf 125906229436549) (lf 1116999920441557020) (lf 8781650099156684619868) (lf 125906229436549)) (node (lf 127008023044231) (lf 1117002670025932840) (lf 127008023044231) (lf 127008023044231)) (node (lf 64328745951333) (lf 6936615357632695353352) (lf 64328745951333) (lf 64328745951333)) (node (lf 9445872513900345000124) (lf 9445795893325266255886) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1269899) (lf 3326223) (lf 140752253354076) (lf 1269899)) (node (lf 1466515) (lf 1144021520621748288) (lf 1466515) (lf 1466515)) (node (lf 15101206729) (lf 126457259884646) (lf 15101206729) (lf 15101206729)) (node (lf 7315742763) (lf 846754804666957838) (lf 7315742763) (lf 7315742763))) (node (node (lf 85232590957988797898440714) (lf 3342667) (lf 9445624766435030515744) (lf 85232590957988797898440714)) (node (lf 9224227824150620029082) (lf 7084252369413516525592) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16846135515) (lf 135804585345118) (lf 16846135515) (lf 16846135515)) (node (lf 13577380161132323209296) (lf 122055186694186) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 1318945) (lf 3408255) (lf 8781541999571487998020) (lf 1318945)) (node (lf 11806208975238779568160) (lf 900825489059872796) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 9371950412022486253726) (lf 135802839924778) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 2056315) (lf 6051252710184853962766) (lf 2056315) (lf 2056315))) (node (node (lf 15503515783) (lf 878300894658461736) (lf 15503515783) (lf 15503515783)) (node (lf 1044949476249747652) (lf 900825490267832366) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 130307766132901) (lf 122054918258696) (lf 130307766132901) (lf 130307766132901)) (node (lf 140204578824383) (lf 103364830920736) (lf 140204578824383) (lf 140204578824383)))))) (node (node (node (node (node (lf 286727) (lf 9445881518900173848766) (lf 122056528871456) (lf 286727)) (node (lf 31338833158153) (lf 954870334661230632) (lf 31338833158153) (lf 31338833158153)) (node (lf 1044949476249731208) (lf 1008901981559586862) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 134706081079461) (lf 693629112224530440) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 9961593105863866925062) (lf 3195163) (lf 129757942218856) (lf 9961593105863866925062)) (node (lf 103916265447589) (lf 123158725681248) (lf 103916265447589) (lf 103916265447589)) (node (lf 14698586323) (lf 139651399532656) (lf 14698586323) (lf 14698586323)) (node (lf 16040960235) (lf 999877191997833230) (lf 16040960235) (lf 16040960235))) (node (node (lf 102815008776339) (lf 3293521) (lf 8707854082677108604960) (lf 102815008776339)) (node (lf 4362575931) (lf 711652311524687896) (lf 4362575931) (lf 4362575931)) (node (lf 14698569883) (lf 129751768293484) (lf 14698569883) (lf 14698569883)) (node (lf 111830139851395718072385586) (lf 882808890453426236) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 53328528793625) (lf 878287699444989976) (lf 8707800059272789360708) (lf 53328528793625)) (node (lf 11806492703664571351072) (lf 1008916278163537948) (lf 11806492703664571351072) (lf 11806492703664571351072)) (node (lf 53332690051105) (lf 990895284127760444) (lf 53332690051105) (lf 53332690051105)) (node (lf 8523833403) (lf 8117288046444081840142) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 1597579) (lf 70926889525345) (lf 12616957994) (lf 1597579)) (node (lf 101716168319113) (lf 1116999921649516590) (lf 101716168319113) (lf 101716168319113)) (node (lf 1925339) (lf 864793390553235514) (lf 1925339) (lf 1925339)) (node (lf 128108608643271) (lf 738665108498317320) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 14027071625) (lf 3309867) (lf 8560172040397571784730) (lf 14027071625)) (node (lf 2023609) (lf 1035944475614822484) (lf 2023609) (lf 2023609)) (node (lf 1098999269653364932) (lf 9372081019704308629600) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1135037413930598604) (lf 15838838892) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 121506572230797) (lf 3277151) (lf 990882084149346340) (lf 121506572230797)) (node (lf 8389107765) (lf 1026930676404617240) (lf 8389107765) (lf 8389107765)) (node (lf 123709890978005) (lf 12013748250) (lf 123709890978005) (lf 123709890978005)) (node (lf 9224480056518695862450) (lf 1062958373106712646) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 123708011454623) (lf 1008913529116033048) (lf 8707800060372300988486) (lf 123708011454623)) (node (lf 581699) (lf 9150620974244193681436) (lf 581699) (lf 581699)) (node (lf 70925010214945) (lf 1112511167039520838) (lf 70925010214945) (lf 70925010214945)) (node (lf 70926889492541) (lf 8117414147233648443406) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 4764803079) (lf 141304224751841) (lf 129754989428796) (lf 4764803079)) (node (lf 34637770743823) (lf 878307492936286266) (lf 34637770743823) (lf 34637770743823)) (node (lf 5436465167) (lf 9150593972437638709312) (lf 5436465167) (lf 5436465167)) (node (lf 62129454243881) (lf 7305757404690416893960) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 10268893319) (lf 3359035) (lf 8191093047033168429088) (lf 10268893319)) (node (lf 4362543145) (lf 123152819290179) (lf 4362543145) (lf 4362543145)) (node (lf 1108003719927611542) (lf 1146931) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 110620845065368920025317422) (lf 87970325807136) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 52229017165851) (lf 3285391) (lf 8707863092075386617892) (lf 52229017165851)) (node (lf 1135012671898730652) (lf 1035911484695953432) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1826911) (lf 16577822828) (lf 1826911) (lf 1826911)) (node (lf 16980549861) (lf 1071978766501003358) (lf 16980549861) (lf 16980549861))) (node (node (lf 2751766563) (lf 954870333855924252) (lf 8707854109065387671632) (lf 2751766563)) (node (lf 8412634141899923931268) (lf 9371954882630858309662) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7181475939) (lf 891789701160681480) (lf 7181475939) (lf 7181475939)) (node (lf 141304224719069) (lf 8560280120191559106574) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 145138219294726) (lf 3383707) (lf 140750776959046) (lf 145138219294726)) (node (lf 1433769) (lf 963877535526600768) (lf 1433769) (lf 1433769)) (node (lf 16040714383) (lf 1144031966519083094) (lf 16040714383) (lf 16040714383)) (node (lf 136904835899593) (lf 8560289124092278980616) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 101165338640520) (lf 3293509) (lf 8560136014899087638560) (lf 101165338640520)) (node (lf 1531963) (lf 1144040762276560998) (lf 1531963) (lf 1531963)) (node (lf 1794139) (lf 107761535737924) (lf 1794139) (lf 1794139)) (node (lf 62129856946257) (lf 990882087370981412) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 122608365609119) (lf 3449251) (lf 1153049056546455594) (lf 122608365609119)) (node (lf 12953575583) (lf 8264925057125391384604) (lf 12953575583) (lf 12953575583)) (node (lf 140202833862863) (lf 1044923082466983968) (lf 140202833862863) (lf 140202833862863)) (node (lf 8658034793) (lf 120955809267726) (lf 8658034793) (lf 8658034793))) (node (node (lf 1026919682161262724) (lf 837756401438113822) (lf 9445795936206219739228) (lf 1026919682161262724)) (node (lf 8486466157489704943750) (lf 8265105207707556298792) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 59930162274341) (lf 8707502788712033533960) (lf 59930162274341) (lf 59930162274341)) (node (lf 70927023726687) (lf 107762474844186) (lf 70927023726687) (lf 70927023726687))))) (node (node (node (node (lf 9518817198302440800262) (lf 70927023841393) (lf 140748226822176) (lf 9518817198302440800262)) (node (lf 10920940896786378440740) (lf 1035935127954047016) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 12175328519692063621130) (lf 864790092018352180) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 9003074085041039229092) (lf 8191047997842755108872) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 7600842271574514024582) (lf 3440927) (lf 140753327095916) (lf 7600842271574514024582)) (node (lf 9002857885867424759972) (lf 13422911600) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14698569875) (lf 9150548947436481200212) (lf 14698569875) (lf 14698569875)) (node (lf 16846282987) (lf 1152999579328708622) (lf 16846282987) (lf 16846282987))) (node (node (lf 8043618171440365453450) (lf 3227993) (lf 8707863089876363362336) (lf 8043618171440365453450)) (node (lf 33539064504349) (lf 783709905562746904) (lf 33539064504349) (lf 33539064504349)) (node (lf 53332555817045) (lf 135805659086958) (lf 53332555817045) (lf 53332555817045)) (node (lf 2007251) (lf 1071960074803331132) (lf 2007251) (lf 2007251))) (node (node (lf 53330676293657) (lf 783709902542848024) (lf 8560280149878373056580) (lf 53330676293657)) (node (lf 12953559225) (lf 1144024266984898588) (lf 12953559225) (lf 12953559225)) (node (lf 70925010329681) (lf 936856486645727300) (lf 70925010329681) (lf 70925010329681)) (node (lf 16980598971) (lf 8781370833098833657870) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 7158066364012550996100) (lf 70926621089857) (lf 14764703786) (lf 7158066364012550996100)) (node (lf 15637881001) (lf 878307492533633076) (lf 15637881001) (lf 15637881001)) (node (lf 14027432133) (lf 109963645943866) (lf 14027432133) (lf 14027432133)) (node (lf 131407143526599) (lf 8117306057544056471560) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1204243) (lf 3457327) (lf 8191246166121964421146) (lf 1204243)) (node (lf 1564839) (lf 1144030866671910996) (lf 1564839) (lf 1564839)) (node (lf 1098999269653364932) (lf 1117019159479058534) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1135037413930598604) (lf 738675010679635994) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 121508719763613) (lf 3375461) (lf 8781496945983028166692) (lf 121508719763613)) (node (lf 106115557187741) (lf 1144024266716463128) (lf 106115557187741) (lf 106115557187741)) (node (lf 123709890928845) (lf 12013830180) (lf 123709890928845) (lf 123709890928845)) (node (lf 8121131093) (lf 999913475881549904) (lf 8121131093) (lf 8121131093))) (node (node (lf 15100813469) (lf 1116999920173121560) (lf 8560280150977884684358) (lf 15100813469)) (node (lf 1630403) (lf 9298275991627431346204) (lf 1630403) (lf 1630403)) (node (lf 141302345490641) (lf 1062970465587003443) (lf 141302345490641) (lf 141302345490641)) (node (lf 114852675792889672658419804) (lf 8191237152325639897102) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 4765048839) (lf 1157564759124410592) (lf 120959433146436) (lf 4765048839)) (node (lf 11142112669538808283150) (lf 963877535123947578) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 7449862223) (lf 1135012667536048192) (lf 7449862223) (lf 7449862223)) (node (lf 66527500738601) (lf 8191237149027105013768) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 10671546503) (lf 3506491) (lf 9445471644047699640352) (lf 10671546503)) (node (lf 8120639529) (lf 1135030264486920288) (lf 8120639529) (lf 8120639529)) (node (lf 8120885333) (lf 84671790997530) (lf 8120885333) (lf 8120885333)) (node (lf 140203773485231) (lf 936836692819181600) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 17044242358287) (lf 3457393) (lf 1044938474622779434) (lf 17044242358287)) (node (lf 4362592315) (lf 7084261378811794538524) (lf 4362592315) (lf 4362592315)) (node (lf 69825364451415) (lf 990890334647713818) (lf 69825364451415) (lf 69825364451415)) (node (lf 16443547829) (lf 1153049057351958632) (lf 16443547829) (lf 16443547829))) (node (node (lf 55528894308389) (lf 1008892087766876188) (lf 8781650092559614853200) (lf 55528894308389)) (node (lf 12027736550504854511682) (lf 900825489865179176) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 15369789603) (lf 1044912088491556872) (lf 15369789603) (lf 15369789603)) (node (lf 141304224522429) (lf 8707863079980758712334) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 13490266249) (lf 3260681) (lf 129756331606096) (lf 13490266249)) (node (lf 434227) (lf 1035935129564659776) (lf 434227) (lf 434227)) (node (lf 184725470322766) (lf 1117015866312949856) (lf 184725470322766) (lf 184725470322766)) (node (lf 1117020816129425608) (lf 8707908112678497615880) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 32437673631771) (lf 3227975) (lf 8117450185926272122912) (lf 32437673631771)) (node (lf 94905178124558541550665754) (lf 139651063988336) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6376087635) (lf 135802974732358) (lf 6376087635) (lf 6376087635)) (node (lf 70926084186217) (lf 1071946880663797796) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 122606218043535) (lf 3219847) (lf 8117459208518689669180) (lf 122606218043535)) (node (lf 17114325179) (lf 8264952078723155656732) (lf 17114325179) (lf 17114325179)) (node (lf 140202699612319) (lf 1153009474127978528) (lf 140202699612319) (lf 140202699612319)) (node (lf 136905641238713) (lf 130851414065166) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 6912548903) (lf 963877533244899358) (lf 9445795937305731367006) (lf 6912548903)) (node (lf 128107132035271) (lf 9298167911833444024360) (lf 128107132035271) (lf 128107132035271)) (node (lf 128108474425541) (lf 90169080578056) (lf 128108474425541) (lf 128108474425541)) (node (lf 115457138711701987074490430) (lf 122056126218266) (lf 115457138711701987074490430) (lf 115457138711701987074490430))))) (node (node (node (node (lf 1335429) (lf 70927023808609) (lf 108862657576996) (lf 1335429)) (node (lf 11342766245) (lf 1144021519011135528) (lf 11342766245) (lf 11342766245)) (node (lf 1925325) (lf 1008916279774150708) (lf 1925325) (lf 1925325)) (node (lf 9003074085041038983332) (lf 720650709988802568) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1319055) (lf 3277089) (lf 882790193923702810) (lf 1319055)) (node (lf 516153) (lf 136352865214584) (lf 516153) (lf 516153)) (node (lf 5704933445) (lf 9150593984532266614870) (lf 5704933445) (lf 5704933445)) (node (lf 68727060930667) (lf 1146922) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 51129505521691) (lf 3178845) (lf 8781695102167609573408) (lf 51129505521691)) (node (lf 68723570860061) (lf 900822190256504856) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332555767837) (lf 12013649934) (lf 53332555767837) (lf 53332555767837)) (node (lf 2023635) (lf 999906878811783236) (lf 2023635) (lf 2023635))) (node (node (lf 10625756967207516209176) (lf 109961364463640) (lf 8707863109667572662340) (lf 10625756967207516209176)) (node (lf 17248559293) (lf 8486511165991677591580) (lf 17248559293) (lf 17248559293)) (node (lf 8657838173) (lf 1044942877702815812) (lf 8657838173) (lf 8657838173)) (node (lf 16846250171) (lf 7674584203072756809742) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 11074117765) (lf 116061638510497148122693696) (lf 15972810794) (lf 11074117765)) (node (lf 90068884532267569981440010) (lf 1008913530995081268) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 15906480325) (lf 1144016568390123578) (lf 15906480325) (lf 15906480325)) (node (lf 9076843046387410583718) (lf 882780298319052808) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 14161240211) (lf 3424565) (lf 8707854079378573721626) (lf 14161240211)) (node (lf 2023591) (lf 117660831318102) (lf 2023591) (lf 2023591)) (node (lf 6376054855) (lf 1144052852273938544) (lf 6376054855) (lf 6376054855)) (node (lf 62129856929839) (lf 891797398010511386) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 990895282853224602) (lf 3359079) (lf 8191237164420267802660) (lf 990895282853224602)) (node (lf 139100906021021) (lf 8265105198911463276568) (lf 139100906021021) (lf 139100906021021)) (node (lf 139103322218653) (lf 16577495108) (lf 139103322218653) (lf 139103322218653)) (node (lf 8389566517) (lf 1153035863212425296) (lf 8389566517) (lf 8389566517))) (node (node (lf 15101075617) (lf 878294296783290396) (lf 8560289158177139441734) (lf 15101075617)) (node (lf 1459221260487139394) (lf 900822190659158046) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 141302345474209) (lf 1112519965414375528) (lf 141302345474209) (lf 141302345474209)) (node (lf 114852675792886373586534460) (lf 8191246159524894654478) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 10134610055) (lf 1157564758855778496) (lf 130855037943876) (lf 10134610055)) (node (lf 16040452263) (lf 107214866874426) (lf 16040452263) (lf 16040452263)) (node (lf 14966989007) (lf 9372081002112122585152) (lf 14966989007) (lf 14966989007)) (node (lf 13282196226605860044840) (lf 8707754990291166740488) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 1253401) (lf 3408193) (lf 999887084515049504) (lf 1253401)) (node (lf 12416622745) (lf 1035953271707844708) (lf 12416622745) (lf 12416622745)) (node (lf 8120885273) (lf 135800424595488) (lf 8120885273) (lf 8120885273)) (node (lf 1144045712696983758) (lf 1062937482385784864) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 52228882882575) (lf 3391859) (lf 1044942872669356074) (lf 52228882882575)) (node (lf 4228341807) (lf 9150296715071022415900) (lf 4228341807) (lf 4228341807)) (node (lf 105784551419033653416149022) (lf 846764694902824992) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 974951) (lf 84671925010446) (lf 974951) (lf 974951))) (node (node (lf 99517145063557) (lf 1035935127148740636) (lf 9445804936808404729936) (lf 99517145063557)) (node (lf 118210990497927) (lf 1026930677478359080) (lf 118210990497927) (lf 118210990497927)) (node (lf 8634112179769926238370) (lf 78074452492296) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 139104127525053) (lf 8781695092272004923406) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 352267) (lf 3244303) (lf 127558113624156) (lf 352267)) (node (lf 1482931) (lf 1116999922857476160) (lf 1482931) (lf 1482931)) (node (lf 123709085573321) (lf 125357748256868) (lf 123709085573321) (lf 123709085573321)) (node (lf 1117020815994978472) (lf 720654015100354574) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 85231410240267290920763402) (lf 3162443) (lf 8781532972581023940640) (lf 85231410240267290920763402)) (node (lf 138001528610971) (lf 1144050657881211000) (lf 138001528610971) (lf 138001528610971)) (node (lf 104576584825608357357961242) (lf 120955675271260) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 111225898279995991999184976) (lf 108861046964266) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 8191210140627843104918) (lf 3539325) (lf 8117459212916736180292) (lf 8191210140627843104918)) (node (lf 1581121) (lf 8264979100320919928860) (lf 1581121) (lf 1581121)) (node (lf 9371954918371161194654) (lf 990882084149420068) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 1153058410315284664) (lf 7231817309306648477710) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 15503515811) (lf 1135014319085289502) (lf 15503515811) (lf 15503515811)) (node (lf 114912455598217) (lf 1035920280788975656) (lf 114912455598217) (lf 114912455598217)) (node (lf 125909316706469) (lf 108860778528776) (lf 125909316706469) (lf 125909316706469)) (node (lf 141304358887615) (lf 140747824168986) (lf 141304358887615) (lf 141304358887615))))) (node (node (node (node (lf 1335431) (lf 70927023611969) (lf 127554355527716) (lf 1335431)) (node (lf 15637749927) (lf 1008913530592428078) (lf 15637749927) (lf 15637749927)) (node (lf 1925327) (lf 8486511179185817124916) (lf 1925327) (lf 1925327)) (node (lf 57731273252903) (lf 8560009900915381501960) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1319053) (lf 3424553) (lf 1153006175592464410) (lf 1319053)) (node (lf 1515699) (lf 139651400097918) (lf 1515699) (lf 1515699)) (node (lf 7852433477) (lf 1135030259722092640) (lf 7852433477) (lf 7852433477)) (node (lf 8389501029) (lf 13959790672) (lf 8389501029) (lf 8389501029))) (node (node (lf 88521223397517) (lf 3342685) (lf 9445804910420125663264) (lf 88521223397517)) (node (lf 4362575901) (lf 9298023787849274884120) (lf 4362575901) (lf 4362575901)) (node (lf 12839366271999406669852) (lf 1112510063769780238) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2056371) (lf 1153029266142658628) (lf 2056371) (lf 2056371))) (node (node (lf 106113677910169) (lf 963877532842246168) (lf 8781713136357328388164) (lf 106113677910169)) (node (lf 141300197695649) (lf 9371954881531346681884) (lf 141300197695649) (lf 141300197695649)) (node (lf 70925010313249) (lf 1112519962998456388) (lf 70925010313249) (lf 70925010313249)) (node (lf 70926889607277) (lf 882783596853936142) (lf 70926889607277) (lf 70926889607277)))) (node (node (node (lf 1105927) (lf 141304359002305) (lf 114361826410556) (lf 1105927)) (node (lf 7315365925) (lf 1116991671687995444) (lf 7315365925) (lf 7315365925)) (node (lf 15906480269) (lf 1117002671636545600) (lf 15906480269) (lf 15906480269)) (node (lf 62129454243941) (lf 999873890375516168) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 5838725143) (lf 3359031) (lf 9445777885523826507802) (lf 5838725143)) (node (lf 4362543157) (lf 1026943873429831776) (lf 4362543157) (lf 4362543157)) (node (lf 118211661586583) (lf 12013600776) (lf 118211661586583) (lf 118211661586583)) (node (lf 61030076833839) (lf 1044919785341386778) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1302559) (lf 3539303) (lf 8781587017975575740452) (lf 1302559)) (node (lf 139100905971869) (lf 1008889886931681304) (lf 139100905971869) (lf 139100905971869)) (node (lf 9298167940976811344028) (lf 14899634270) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 16980582645) (lf 1071977666989375580) (lf 16980582645) (lf 16980582645))) (node (node (lf 11208532131) (lf 878307490923020316) (lf 8781695123058330501190) (lf 11208532131)) (node (lf 117111478853765) (lf 109961766895646) (lf 117111478853765) (lf 117111478853765)) (node (lf 9445746397716005126304) (lf 720652915320291336) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 139105067180253) (lf 8560226076996030562318) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 13356032135) (lf 3318163) (lf 122059079008326) (lf 13356032135)) (node (lf 131403384938639) (lf 1144021520219095098) (lf 131403384938639) (lf 131403384938639)) (node (lf 16040714439) (lf 1144030867007455316) (lf 16040714439) (lf 16040714439)) (node (lf 128108608659625) (lf 8191345235418162102280) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 10330428900450345598984) (lf 3178821) (lf 1153009474127347744) (lf 10330428900450345598984)) (node (lf 12416524441) (lf 1144039662764933220) (lf 12416524441) (lf 12416524441)) (node (lf 8120967193) (lf 9396215850) (lf 8120967193) (lf 8120967193)) (node (lf 1144045712428351662) (lf 846766899294863396) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 105014166282395) (lf 3252619) (lf 999913472794427434) (lf 105014166282395)) (node (lf 8523341871) (lf 8412471988117571960860) (lf 8523341871) (lf 8523341871)) (node (lf 123710025195735) (lf 990879885126164512) (lf 123710025195735) (lf 123710025195735)) (node (lf 2023655) (lf 103363622961166) (lf 2023655) (lf 2023655))) (node (node (lf 810740302977712260) (lf 1135014318951071772) (lf 9445732885811436437596) (lf 810740302977712260)) (node (lf 8486466157489772093634) (lf 1144024267790204968) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 59930430971973) (lf 7231763262812585050120) (lf 59930430971973) (lf 59930430971973)) (node (lf 9445872513899808129212) (lf 87971265249306) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 918820095354028164) (lf 3391763) (lf 127558247841886) (lf 918820095354028164)) (node (lf 1482805) (lf 116561655914580) (lf 1482805) (lf 1482805)) (node (lf 1008921229322191048) (lf 1117019164847833190) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 7449960547) (lf 882783601685987342) (lf 7449960547) (lf 7449960547))) (node (node (lf 85232590957989897410068490) (lf 3178833) (lf 8191291205416773091360) (lf 85232590957989897410068490)) (node (lf 1126003273486450842) (lf 900805697581842456) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 14832853147) (lf 127552744914995) (lf 14832853147) (lf 14832853147)) (node (lf 13577380161132188991568) (lf 127552744914986) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 18144022470681) (lf 3441023) (lf 9445624786226239815748) (lf 18144022470681)) (node (lf 11806492703664705601592) (lf 8265006121918684200988) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1843297) (lf 120954265763882) (lf 1843297) (lf 1843297)) (node (lf 8523849851) (lf 720654008523685902) (lf 8523849851) (lf 8523849851))) (node (node (lf 8486285992611741450374) (lf 878304193193394216) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 936859236700815496) (lf 1008916279371497518) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 134705812644037) (lf 127552476479496) (lf 134705812644037) (lf 134705812644037)) (node (lf 140203773386943) (lf 107762877497376) (lf 140203773386943) (lf 140203773386943)))))) (node (node (node (node (node (lf 548871) (lf 9408965512754617893054) (lf 127554087092256) (lf 548871)) (node (lf 57728185999397) (lf 963877533915988008) (lf 57728185999397) (lf 57728185999397)) (node (lf 745551) (lf 7084387492795500675124) (lf 745551) (lf 745551)) (node (lf 130307497435301) (lf 6936669400828223897608) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 9961593105864873598986) (lf 3277083) (lf 130857453863016) (lf 9961593105864873598986)) (node (lf 134702591025317) (lf 125357748936804) (lf 134702591025317) (lf 134702591025317)) (node (lf 14295916691) (lf 1144050658216755320) (lf 14295916691) (lf 14295916691)) (node (lf 15906726115) (lf 1044913188271620110) (lf 15906726115) (lf 15906726115))) (node (node (lf 6862900449933387776138) (lf 3342673) (lf 8781641058972081029152) (lf 6862900449933387776138)) (node (lf 35738222026781) (lf 9297870665461944008728) (lf 35738222026781) (lf 35738222026781)) (node (lf 16846119067) (lf 135805524869228) (lf 16846119067) (lf 16846119067)) (node (lf 2023669) (lf 891816089708183612) (lf 2023669) (lf 2023669))) (node (node (lf 53330676293663) (lf 711652313336627224) (lf 8781587035567761784900) (lf 53330676293663)) (node (lf 12953575613) (lf 109961632677916) (lf 12953575613) (lf 12953575613)) (node (lf 6510338129) (lf 1112510066856788028) (lf 6510338129) (lf 6510338129)) (node (lf 17114833147) (lf 8191075022739054264334) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 1335443) (lf 70926889525313) (lf 13153894442) (lf 1335443)) (node (lf 128105521160357) (lf 1135014320159031342) (lf 128105521160357) (lf 128105521160357)) (node (lf 1794187) (lf 9298023806540972556346) (lf 1794187) (lf 1794187)) (node (lf 131407277777095) (lf 6936714436824497684488) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1712265) (lf 3457325) (lf 8707745992987516633114) (lf 1712265)) (node (lf 1564851) (lf 116561319690324) (lf 1564851) (lf 1564851)) (node (lf 120960574963908) (lf 1035953266137808996) (lf 120960574963908) (lf 120960574963908)) (node (lf 138554371817700) (lf 15973056622) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 121508719730843) (lf 3318163) (lf 1062939679261016100) (lf 121508719730843)) (node (lf 68723570810909) (lf 109961364242456) (lf 68723570810909) (lf 68723570810909)) (node (lf 139103322218715) (lf 10737836064) (lf 139103322218715) (lf 139103322218715)) (node (lf 2007157) (lf 1071965572361470022) (lf 2007157) (lf 2007157))) (node (node (lf 10805813401) (lf 1026927927625547800) (lf 8781587036667273412678) (lf 10805813401)) (node (lf 680003) (lf 1116978477548830748) (lf 680003) (lf 680003)) (node (lf 123710025212113) (lf 1112519963132674118) (lf 123710025212113) (lf 123710025212113)) (node (lf 70926889361469) (lf 8560136005003482988558) (lf 70926889361469) (lf 70926889361469)))) (node (node (node (lf 1543626759) (lf 141304224751809) (lf 130854501072956) (lf 1543626759)) (node (lf 61026049810447) (lf 109963646165050) (lf 61026049810447) (lf 61026049810447)) (node (lf 6375989319) (lf 9298167925027583557696) (lf 6375989319) (lf 6375989319)) (node (lf 66527500754985) (lf 8781496930589865377800) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 14429659287) (lf 3391803) (lf 8560027928508030550048) (lf 14429659287)) (node (lf 4362543129) (lf 123158389456992) (lf 4362543129) (lf 4362543129)) (node (lf 1108007568553853078) (lf 1466508) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 110621361578709332567638062) (lf 846764700271607840) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 18144022421519) (lf 3309935) (lf 8781650068370359042084) (lf 18144022421519)) (node (lf 1135011022429913244) (lf 1116976278525575192) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 69825498701911) (lf 15972810803) (lf 69825498701911) (lf 69825498701911)) (node (lf 16980549845) (lf 1153043559793819742) (lf 16980549845) (lf 16980549845))) (node (node (lf 55528088969251) (lf 963856091493089308) (lf 9445723872015111913552) (lf 55528088969251)) (node (lf 8412670170696942895236) (lf 9372080983420424912926) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7181492323) (lf 936825697434468360) (lf 7181492323) (lf 7181492323)) (node (lf 141304224719037) (lf 8707854072781503954958) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 145138219417609) (lf 3178761) (lf 120960238452816) (lf 145138219417609)) (node (lf 1581231) (lf 1008911878976176192) (lf 1581231) (lf 1581231)) (node (lf 1712209) (lf 1026943873765376096) (lf 1712209) (lf 1712209)) (node (lf 136904835899561) (lf 8707863076682223829000) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 828750302635278472) (lf 3342661) (lf 8781496943784004911136) (lf 828750302635278472)) (node (lf 33539064422427) (lf 136348770959472) (lf 33539064422427) (lf 33539064422427)) (node (lf 6376104027) (lf 135802840514628) (lf 6376104027) (lf 6376104027)) (node (lf 70926084202601) (lf 999889286625738788) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 87421577519247) (lf 3473785) (lf 7305793462074738245692) (lf 87421577519247)) (node (lf 17114341567) (lf 6862999529118679597084) (lf 17114341567) (lf 17114341567)) (node (lf 123710025097375) (lf 1071944679626792992) (lf 123710025097375) (lf 123710025097375)) (node (lf 8121032761) (lf 122055320911886) (lf 8121032761) (lf 8121032761))) (node (node (lf 1026919682362613892) (lf 864777999202385950) (lf 8707908159957497610334) (lf 1026919682362613892)) (node (lf 114912455614661) (lf 9150548923247225389096) (lf 114912455614661) (lf 114912455614661)) (node (lf 107598678076773038304280644) (lf 8781289765007005958152) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 70927023726655) (lf 108861986488346) (lf 70927023726655) (lf 70927023726655))))) (node (node (node (node (lf 1106053) (lf 70927023841377) (lf 11006197796) (lf 1106053)) (node (lf 89464347826474012186542088) (lf 107213658914856) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 1695949) (lf 9298023803242437673012) (lf 1695949) (lf 1695949)) (node (lf 8707908163813707907236) (lf 8559982879317617229832) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 9597722761) (lf 3178785) (lf 8707583863400931000346) (lf 9597722761)) (node (lf 1098981675520925874) (lf 13422690371) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 8043744303020015894674) (lf 8486511196778003169364) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1126030764565946594) (lf 10335911962) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 8043618172539877081226) (lf 3277145) (lf 8781650066171335786528) (lf 8043618172539877081226)) (node (lf 68723570860085) (lf 900818891721572376) (lf 68723570860085) (lf 68723570860085)) (node (lf 68725718605909) (lf 140746884644915) (lf 68725718605909) (lf 68725718605909)) (node (lf 2007219) (lf 891820487754694724) (lf 2007219) (lf 2007219))) (node (node (lf 10625756950164884652056) (lf 878300893584719896) (lf 8707854102468317904964) (lf 10625756950164884652056)) (node (lf 106115557171361) (lf 8265096193911231774748) (lf 106115557171361) (lf 106115557171361)) (node (lf 53332689952801) (lf 1112503470323793988) (lf 53332689952801) (lf 53332689952801)) (node (lf 17114816747) (lf 9445453619753585475598) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 9463472261) (lf 70926620958785) (lf 14898937898) (lf 9463472261)) (node (lf 15637749897) (lf 109964250480692) (lf 15637749897) (lf 15637749897)) (node (lf 14832771277) (lf 1144024268998164538) (lf 14832771277) (lf 14832771277)) (node (lf 131407143297191) (lf 8191093033839028895752) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10109185075051814371347) (lf 3522863) (lf 8560181047596826542106) (lf 10109185075051814371347)) (node (lf 1564823) (lf 1008923977362178134) (lf 1564823) (lf 1564823)) (node (lf 134155184283844) (lf 1144040757645934694) (lf 134155184283844) (lf 134155184283844)) (node (lf 138554371768524) (lf 84671790923802) (lf 138554371768524) (lf 138554371768524))) (node (node (lf 121508719730829) (lf 3391845) (lf 7305793448880598712356) (lf 121508719730829)) (node (lf 139101174472891) (lf 7896161310237346398232) (lf 139101174472891) (lf 139101174472891)) (node (lf 139103322218709) (lf 1466410) (lf 139103322218709) (lf 139103322218709)) (node (lf 8121131061) (lf 1044949472155336784) (lf 8121131061) (lf 8121131061))) (node (node (lf 123708011454621) (lf 1135014318682636312) (lf 8707854103567829532742) (lf 123708011454621)) (node (lf 1728707) (lf 9372062967922403770396) (lf 1728707) (lf 1728707)) (node (lf 141302345490593) (lf 1062970470351863900) (lf 141302345490593) (lf 141302345490593)) (node (lf 114852675792889672658419772) (lf 8560172033800502018062) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 10134560903) (lf 1157564759124410560) (lf 122058944790596) (lf 10134560903)) (node (lf 11142328850567594852390) (lf 1008908580441292858) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 6375989263) (lf 1144019866925006912) (lf 6375989263) (lf 6375989263)) (node (lf 66528037642281) (lf 8560172030501967134728) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 14429708439) (lf 3522875) (lf 846764694902751264) (lf 14429708439)) (node (lf 8120639513) (lf 1144037459110920203) (lf 8120639513) (lf 8120639513)) (node (lf 5839167513) (lf 84671791554586) (lf 5839167513) (lf 5839167513)) (node (lf 140203773452495) (lf 990879888347725856) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 52228882915351) (lf 3482023) (lf 936856480001851434) (lf 52228882915351)) (node (lf 4362592303) (lf 7822131141761518780444) (lf 4362592303) (lf 4362592303)) (node (lf 52232909938719) (lf 999897533902471194) (lf 52232909938719) (lf 52232909938719)) (node (lf 16443416757) (lf 1071986463082397804) (lf 16443416757) (lf 16443416757))) (node (node (lf 6778429477) (lf 1008892084880957468) (lf 9445732879214366670928) (lf 6778429477)) (node (lf 12027664488512300269574) (lf 8265006128515753967656) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15772475619) (lf 1062926487001071624) (lf 15772475619) (lf 15772475619)) (node (lf 139104664527069) (lf 8781650056275731136526) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 7379454317793297612932) (lf 3326217) (lf 130855843250256) (lf 7379454317793297612932)) (node (lf 483379) (lf 105562445316160) (lf 483379) (lf 483379)) (node (lf 1513271053890756686) (lf 1135030264822464608) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 1117020816129425576) (lf 8781713103371979554824) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 50029859676187) (lf 3260743) (lf 8191237162221244547104) (lf 50029859676187)) (node (lf 105016045559963) (lf 1135043453861691459) (lf 105016045559963) (lf 105016045559963)) (node (lf 8255168603) (lf 114361222922320) (lf 8255168603) (lf 8255168603)) (node (lf 62129722695761) (lf 1153011673956614180) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 122608365592719) (lf 3391869) (lf 8560181066288524214332) (lf 122608365592719)) (node (lf 12819226783) (lf 9297969746852769595420) (lf 12819226783) (lf 12819226783)) (node (lf 140202699579551) (lf 882803944261713956) (lf 140202699579551) (lf 140202699579551)) (node (lf 141303956185273) (lf 140747018862606) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 6912598055) (lf 1008893187278503966) (lf 8781713156148537688168) (lf 6912598055)) (node (lf 114912455614601) (lf 8486529186987256873000) (lf 114912455614601) (lf 114912455614601)) (node (lf 128108474425509) (lf 9127149576) (lf 128108474425509) (lf 128108474425509)) (node (lf 141304358985967) (lf 127553684439066) (lf 141304358985967) (lf 141304358985967))))) (node (node (node (node (lf 1597573) (lf 70927023808577) (lf 114360215797796) (lf 1597573)) (node (lf 92919941079177) (lf 878300895061114926) (lf 92919941079177) (lf 92919941079177)) (node (lf 1679499) (lf 1035937877538422836) (lf 1679499) (lf 1679499)) (node (lf 1892455) (lf 6936696422425988169736) (lf 1892455) (lf 1892455))) (node (node (lf 1712271) (lf 3326241) (lf 891797393312661530) (lf 1712271)) (node (lf 417831) (lf 138551888011388) (lf 417831) (lf 417831)) (node (lf 51132995625029) (lf 1035951067114553440) (lf 51132995625029) (lf 51132995625029)) (node (lf 68727060930661) (lf 12617613372) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 51131384569883) (lf 3195229) (lf 9445777888822361391136) (lf 51131384569883)) (node (lf 4362575925) (lf 8264979098121896673304) (lf 4362575925) (lf 4362575925)) (node (lf 68725987057693) (lf 1112477078420455438) (lf 68725987057693) (lf 68725987057693)) (node (lf 2023603) (lf 1044942875085570116) (lf 2023603) (lf 2023603))) (node (node (lf 10805829789) (lf 109961363873816) (lf 8781650085962545086532) (lf 10805829789)) (node (lf 141300197728417) (lf 1008892085954936860) (lf 141300197728417) (lf 141300197728417)) (node (lf 6510321697) (lf 1112516664463523908) (lf 6510321697) (lf 6510321697)) (node (lf 16846119099) (lf 8117306060842591354894) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 13221601413) (lf 116061638510494949099438144) (lf 17180917802) (lf 13221601413)) (node (lf 4093992997) (lf 1026927929504596020) (lf 4093992997) (lf 4093992997)) (node (lf 13758931085) (lf 954873085050912832) (lf 13758931085) (lf 13758931085)) (node (lf 9076870068535266164902) (lf 891787497708011528) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 945853788618670227) (lf 3473717) (lf 8560289133987883630618) (lf 945853788618670227)) (node (lf 2023575) (lf 1117010368419266646) (lf 2023575) (lf 2023575)) (node (lf 6376054807) (lf 9372081032898448162936) (lf 6376054807) (lf 6376054807)) (node (lf 69826572574823) (lf 936833394284298266) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 8117414157133615939724) (lf 3408231) (lf 8707745998485074772004) (lf 8117414157133615939724)) (node (lf 106115557138589) (lf 9150548914451132366872) (lf 106115557138589) (lf 106115557138589)) (node (lf 139103053717661) (lf 13960110160) (lf 139103053717661) (lf 139103053717661)) (node (lf 7852564565) (lf 999920072951316572) (lf 7852564565) (lf 7852564565))) (node (node (lf 8265006124671624773784) (lf 878297595318222876) (lf 8707863110767084290118) (lf 8265006124671624773784)) (node (lf 178126521409602) (lf 9371783745845017919518) (lf 178126521409602) (lf 178126521409602)) (node (lf 1153045214564942032) (lf 639588122027474952) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 141304224768237) (lf 8560181040999756775438) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 11208351879) (lf 1157563659344150720) (lf 140750642741316) (lf 11208351879)) (node (lf 12819226767) (lf 1116994970222878778) (lf 12819226767) (lf 12819226767)) (node (lf 16040730831) (lf 1008922878186094676) (lf 16040730831) (lf 16040730831)) (node (lf 13282196226605860028456) (lf 9445624753240890982408) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 1677910025) (lf 3440961) (lf 1044923081459843104) (lf 1677910025)) (node (lf 16711622837) (lf 125357412712548) (lf 16711622837) (lf 16711622837)) (node (lf 8120967253) (lf 90169349136420) (lf 8120967253) (lf 8120967253)) (node (lf 1144045712696983726) (lf 1071944681640542240) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 52231030431759) (lf 3424627) (lf 1062957271447273514) (lf 52231030431759)) (node (lf 4228341791) (lf 9371657643955939688476) (lf 4228341791) (lf 4228341791)) (node (lf 105785658228184424664121374) (lf 846764698862321696) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 974935) (lf 87970459942926) (lf 974935) (lf 974935))) (node (node (lf 125906229469349) (lf 107212853608476) (lf 8560289170271767347292) (lf 125906229469349)) (node (lf 127007083520135) (lf 1035937876733116456) (lf 127007083520135) (lf 127007083520135)) (node (lf 1876069) (lf 5682236760618164142088) (lf 1876069) (lf 1876069)) (node (lf 9445872513900345131228) (lf 9445777878926756741134) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1155211) (lf 3260687) (lf 129757136912476) (lf 1155211)) (node (lf 1532083) (lf 1135014321366990912) (lf 1532083) (lf 1532083)) (node (lf 14027448521) (lf 1117018065336205412) (lf 14027448521) (lf 14027448521)) (node (lf 1925227) (lf 738668413609869326) (lf 1925227) (lf 1925227))) (node (node (lf 85232590831888008332066826) (lf 3195211) (lf 9445615759235775758368) (lf 85232590831888008332066826)) (node (lf 855787295844221082) (lf 1144052856904466556) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 14967087323) (lf 135804451127388) (lf 14967087323) (lf 14967087323)) (node (lf 13577380161132323242088) (lf 114358605185066) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 8191210140627843104910) (lf 3359103) (lf 8560181070686570725444) (lf 8191210140627843104910)) (node (lf 35738222010401) (lf 837755300114546716) (lf 35738222010401) (lf 35738222010401)) (node (lf 9371954918371161129118) (lf 990882085961695268) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 1121531563521933496) (lf 7674539167076483022862) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 11745419399) (lf 1144021518340046878) (lf 11745419399) (lf 11745419399)) (node (lf 128106595131529) (lf 9150620980841263448104) (lf 128106595131529) (lf 128106595131529)) (node (lf 134706081112293) (lf 114358336749576) (lf 134706081112293) (lf 134706081112293)) (node (lf 141304358756543) (lf 90170691190816) (lf 141304358756543) (lf 141304358756543))))) (node (node (node (node (lf 1597575) (lf 70926889590897) (lf 129753378816036) (lf 1597575)) (node (lf 12416524453) (lf 1026927929101942830) (lf 12416524453) (lf 12416524453)) (node (lf 1695883) (lf 1008905280094470196) (lf 1695883) (lf 1695883)) (node (lf 108203214782563847118798886) (lf 8707583853505326350344) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 14027071629) (lf 3457321) (lf 7231970438291049119770) (lf 14027071629)) (node (lf 1564857) (lf 963886881576763476) (lf 1564857) (lf 1564857)) (node (lf 64327672045637) (lf 1144037459111051360) (lf 64327672045637) (lf 64327672045637)) (node (lf 13429788193594314408036) (lf 14765097052) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 103914654638235) (lf 3162463) (lf 846766893926006820) (lf 103914654638235)) (node (lf 8389140541) (lf 954873082366558232) (lf 8389140541) (lf 8389140541)) (node (lf 12839492374438441861148) (lf 999897533097164814) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1859795) (lf 990900779068653638) (lf 1859795) (lf 1859795))) (node (node (lf 123705863954585) (lf 1008889885857349643) (lf 8117504250012521594950) (lf 123705863954585)) (node (lf 17248559265) (lf 1026906484464451612) (lf 17248559265) (lf 17248559265)) (node (lf 8657838161) (lf 936857586157355078) (lf 8657838161) (lf 8657838161)) (node (lf 68727732019293) (lf 990869989521440782) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 1006706695) (lf 141304358969569) (lf 120958896275516) (lf 1006706695)) (node (lf 1351139265865924644) (lf 1116999922052169780) (lf 1351139265865924644) (lf 1351139265865924644)) (node (lf 5436465223) (lf 1144024269400817728) (lf 5436465223) (lf 5436465223)) (node (lf 66527500755045) (lf 1044909887320309768) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 84023517438318590189256710) (lf 3408183) (lf 738678302637850656) (lf 84023517438318590189256710)) (node (lf 3825639465) (lf 1035951072684589152) (lf 3825639465) (lf 3825639465)) (node (lf 122609976533143) (lf 16577003528) (lf 122609976533143) (lf 122609976533143)) (node (lf 69826438324271) (lf 1062934183850901530) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 18144022454295) (lf 3309929) (lf 8191345250811324891172) (lf 18144022454295)) (node (lf 864795044787683484) (lf 9150593950447406153752) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 9298167940976811278492) (lf 15570722920) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 16712114405) (lf 1153042460282191964) (lf 16712114405) (lf 16712114405))) (node (node (lf 15235063971) (lf 109961632899100) (lf 9445777909713082318918) (lf 15235063971)) (node (lf 125907571875973) (lf 1144024267119116318) (lf 125907571875973) (lf 125907571875973)) (node (lf 1153045214564843680) (lf 738667313829806088) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 139105067180221) (lf 8707800029585975410702) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 7305658333200028598407) (lf 3326211) (lf 127556637229126) (lf 7305658333200028598407)) (node (lf 131404458745999) (lf 109964048818240) (lf 131404458745999) (lf 131404458745999)) (node (lf 13893165199) (lf 1008923977697722454) (lf 13893165199) (lf 13893165199)) (node (lf 136904835915977) (lf 8560280116893024223240) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 101715631349897) (lf 3195205) (lf 7231970441589584003104) (lf 101715631349897)) (node (lf 16711622825) (lf 126456924340326) (lf 16711622825) (lf 16711622825)) (node (lf 1549291054145634328) (lf 135802303643708) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 9372022478413690945710) (lf 882795696313892900) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 122606352326811) (lf 3375481) (lf 1062963868517138474) (lf 122606352326811)) (node (lf 8523341855) (lf 8486258964412544385052) (lf 8523341855) (lf 8523341855)) (node (lf 140202833862875) (lf 990879886938439712) (lf 140202833862875) (lf 140202833862875)) (node (lf 2023639) (lf 107761669537806) (lf 2023639) (lf 2023639))) (node (node (lf 1026919682362613922) (lf 1144021518205829148) (lf 8707908158857985982556) (lf 1026919682362613922)) (node (lf 7896134315035445444742) (lf 7896161319033439420456) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 59930430971941) (lf 8117206978352254140424) (lf 59930430971941) (lf 59930430971941)) (node (lf 9335178535360133824700) (lf 90170288537626) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1171471) (lf 3277079) (lf 129757271130206) (lf 1171471)) (node (lf 93091568025198314593337380) (lf 117661167542358) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5839167571) (lf 1144040762612105318) (lf 5839167571) (lf 5839167571)) (node (lf 8255299691) (lf 891790800940744718) (lf 8255299691) (lf 8255299691))) (node (node (lf 87421711769747) (lf 3211601) (lf 8707800039481580060704) (lf 87421711769747)) (node (lf 1126004372998078618) (lf 8264843990133075312664) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 14967070931) (lf 127552745037928) (lf 14967070931) (lf 14967070931)) (node (lf 1007733) (lf 129751768203306) (lf 1007733) (lf 1007733))) (node (node (lf 35736342749213) (lf 3473791) (lf 8117504248913009967172) (lf 35736342749213)) (node (lf 96718788228421268288241696) (lf 864776897878818844) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 6510338141) (lf 882808893070671932) (lf 6510338141) (lf 6510338141)) (node (lf 8389615707) (lf 6936696425724523053070) (lf 8389615707) (lf 8389615707))) (node (node (lf 1384489) (lf 878307491728326696) (lf 1384489) (lf 1384489)) (node (lf 8560226109437932765320) (lf 1026930677881012270) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 134705812644005) (lf 129751499767816) (lf 134705812644005) (lf 134705812644005)) (node (lf 9445881521099734106334) (lf 108862389141536) (lf 9445881521099734106334) (lf 9445881521099734106334)))))))
set_option maxRecDepth 524288 in
private def p38779 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4bba0cec0c303394bd625184a125e14a5e3af92969213259448442f984ee0be2979c2e105714a9627b92a4912f234444b52f1a5de10aa94ac75f25294bbe346868b0e49469e8dc91a7089a46828dcc443088246e2976c4f725b649dc2bb52eb805210aa963c5af258d4ba63fe8576a5cf1fcc36d52e58f1a0be2971c3b10e494b864a28894922f25b448b44c58ebe131296fc4f70aed4b6e27b87f325b54b7627b92db8b5215da96cc5a508e54b5e08c851ea5ab0eac21b80370c020f12969c59f08e54b463af875b0af54b3e3af875b0ae11c8615487210c654b3620a840f2597189c36c476d8eda1c92443c945110d4b262d08ec8a58f1fcc2bb52c58b263a0a961c03300dd1f1e3dd87c70e494b0602983eb07c14afe59684dd190d4af620a840f0c4e1b5295dc411082e4ae613d827900594ade2c985a122014ad62c98f36a567189c1f483e0a39f1fcc426416382c615ca8e3c907123a11ac203851c8b2b16548e185870b2647728e1c595238e15fc8e745958b12167c2ca91c2a5630084009843d00f94abe0f691f09287166c2394579924e250a16ec43700f9039e16e80e68aeb15e420d8574a55b10742128572a557032c26152678eb60db493348038eb6200a954c77d0ea6203435d87e8a54f09d416a828e90e3018c438896b10cd4a962d5853e91f723ec206521f874611ac1db8be791be23fa3bac7590ee92bce3ac8be690d725744354a6792da25024f3c81b13cd27be3ac921e93cf20b457949a1a4d20a024c8c2e1243d261e4c38a6713de26824c3c9e7130e26424f3c18d13cd0bb613780ed05d94a8e13782eca5430a8c14f817092ef25e44bb529f8eb20b7c3b9529d89e2054407b529b90e6237e4b688dea5331d049264be78cd62f9a94bc0cf252b120c262529391da257443a5291923e25ac47e48d991b2236c4ba48b592ca22d2462c9791189261e0c3898693df060c0c689eea51f075c19f528d83e218d2945c5eb0e494a260bb8280a4bf1d6416f925ea4f31d643338772a23f1d6492f4ae7839e34b2561c71b0fb529ce1b886d894df29cc5618ae7105e29ba539ca73223e20ac533511f905a20bc5614b378462447a45dc8bb166d486e1068a798536486c44c48bba4f229e2431c86311750a061368280a50f1d6c3c387fea50301dc9408ea100f601e40a581451ea94a1613a833905a21d2414752838c9e2a32940c07b00f23d5c802927f82a23f7244fc94f113d2b467628ef9022a3aba28ac51501da3faa53cca79105e2b4293ec8d712c725944b1527b8e8a1f6a4f3c18513cd0a4e13a8292a4f3205440b8a66a4ef1e1c3ec5275913e253c4b3527384ea0b441474177916625820b9c173055e05da938c7190fad49be43188d89277253c49d526d8eb21cfc93582a10ee5254e3ac874305ae1dca432c86512a61c12935c5c90c6949a646a88b392e222ca933c7931005499615f826d0412080c90e8282917b219445e829aa4c7235c44ec965113924d64bc8934a4c340642cc9016a4bf1cf43b9494d929e253292ec7870e49496e3a6829086f7234c1bd4ac98eb60dc440188050e3a095415c4a7394e620c456448819d22045474f486190c22202906c2772419496613b875b0f261c92146c27505190a4613a8290a4af0d5411882eb8f0209bc175520d8f26483292ac1cb0419494e49a8979113149463c38800a49f0b7406380e496732cf434c8b3883fb06f40fe524d890612aa3f0c4fd02110a2e13a828a8fbb1f8438487dca49709dc3c682fca4931d7c06384830985491e3ac873f16690bde13b82f6a48b1d1c3ef524387060a6c90d88d297c31d645f052418eba07d42e886328c2b1c2438d84a88c1f183c385861481d312647b240e181d20a8c070523f9892327c4168ca29963312c6588811196548f63a5860a833b0b640ce80e6927f0e6c1c582b890bb217449f48e192ba23823bcc2db0ef1242e46f896d1215481601b920484a3094414d88ab12ca23021f0c3ad07c12fae3ac8be785be1de259bcaf31592207453944af966e0abc40244a7894e1c342574be58e121c6c25247ed8ea60d743f68251167f25fc456c94f11592cde3ad84c30e361ffa31bc1f10c6d2cd616f877696672cd45998b3709962cfa5f1c2e10ef12f86170877697bf2f7c5f38beb09962f8a5efcbdf17ca13345f04bdf89a2135c5ef4b35965e2cd42668b30965f134426b8b2ea47707e42e48632a4731cfc3b852378222150291ac3a30bba0ee2919c2d1074148c64a2891aa45f0e8c2f283b8a45b082403248a590ba2292915c685085548a627f8724a44f1f3c39252258d0a1aa2451c96d1145485690a88a2a447140c2155221808a019290fc73d0ee90216038808491d325ac474521d853622c490dc979117948660258084a4270dcc3c39212a42f25ac438488392d6220a90ac96d10e5484e3ad85691076200a908c4610db9483e3ae81f105710ba61378231060a0ba2906c36d05fd482e1b6879305f54826232808ca40f07440ec802ca40b10dc1e2520386a2061c1c1520185b206c40734cad8eb61b445fcc1f90c712fde5fc8cad0c962fda5fcc63d0c822fe28ffc63d190147f60f88632a3f707c433183d30c6947e631e85c30bd147de15e826d039e0c5c13f51f5818e130a10ec22d043a0ae28f9c2bd06060df28f8c5c30c3d2c4e15e82c71625) (ReplayFast.packedGroup 6 0xee29dfc3ab086a10aa9ded23b0db14eee3b28832a77307fc03253ad886a4eb29dbc685255d4e7e227939ea76b06fc31285d4a76717ec21c82230d5e19d400a87cf0f924ec616b8774a75f009c0f053ad8c0e4c829d5c2d7051d4ea61e8929324314e9e104937b268e01929d2c5050e494e8e21c86a526471f3c3de930926461c929d0c36912614e7e0a88082a73b1f0c392539b88724e663e486a4a72f10d41f5860725554e5601c860707914e4e42b88550f0e201a9c8c36d0f26201a945c5f725154e3e2e48632a71b17a449388c0a71720e43ed538988a2091c8f85387881e107435453858906130a9c1c74f254d03ee27580faa703139c28e537f897e034a9b0c4e726c14df61db88e911b94dee2f083b8a6f3072c1dc53778bf61aa29bac7470fb54dce4748866a6e310d42fc86a8a57b1fcc95e536f890e02da9b6c7f30ae1033606480cd00594dae90b8082a6d3221c43b8082a6cf057408682f912621c6c38484ab0a814d963a584aca6c7189c1ee46538bbe194a9b0c57f0a39488e2309222a6bf1d2c306535d80a600b24b2c42512c94d6e05b802ca6b349241ef535790e602129aad34707714d4e43388e9079d4d4621286d4a3e706fc8f9534f8c9601929a6c45f00b20904046534b89320eda9a4c1bd00594c662fa86090e494bb63f98852a5cb220c27592e501ed4ba644184eb01f64b96005887ca5b7186c1e848f187a21b144a388f0a59700fc03152c7896a25c2959c16105714abe22e92caa53b00fc04151ff88ba0f7a8f9c5ef0c4617528f8c03f010946e622f80590119469e03583de965f1e4c1b682f892b705444ad89818006020a4bcc62707c108ae02c892a8437086c11582b892e3012c1e7496f88c24bb24b6c43f08d925ae232931892cb1184963495d88c24ba24adc073253925663aa92ae92af1d3c25544af8eb612ba4aac4dd165d253e3aa91f08c431d54310461f8eaa187a1dbc3a3076d08d603a8234876b0e8c1da43b987460ee225cc75709711da63a887688fd71d4c3f547e98ea61fa207ec07301f903d603980f481f701cc07d40f980e603e21e6c3a507990f461d283d0928b18fc8ff40f780e603da043c071010d09fe136827e850709b4141408180e20202041c07101050f3e1d283ce92670d348f942e986aa0ba2498c27725c924be8d3843f237124ae22e92b291b7118496d48cf91b6233a457c8db115d228646d88a091eb259447a429b92ca0a6a468c9651261217e468885e90f7234443d487f92da21fa006c96d001922264958888924f253c49948a7929e229a48fc97112a902be4b880ae922725c44b7491192e224ba463c971118d22a64bc88a8911725e4445490f924e260205fc945017d24364a2890e91f3257448648ed92ba23b243ec96b10f921664b5885891ef25ac48f470592b61c1247ac9570e0923064ac870489eb244c27a48bf922213d2206c8f9081921fe47b840c90fb23d4206429b91820a6a42dc8bf053502fe43f80be815f21f4057400d90b6003242fc85f0019216642c800ca68701ec03c8172a433112c0389218a55700cc1e249918eb2264216ec07705b94aa61ae92a8a51b1d74946527989164aaa928c75b24a149b616f9278a4d71964936523b8eba49aa3f0c07b0fc12f8e3ac8be2a4731d6491c47798eb21de259ac759166948263ae923a8c6f1d7431b410b80f6042a083c07b020d043603d810c821f01ec08743e5875a0f921eec3ad07b947de03c9208811b01e404647ff8eb61ffa589c2c916250bfe13b82fe85fb09dc17e48078eb6201a400c75b1001042603d8108891f0ebc247407d80ee01f23bbc7590eed1dce3ac87728ee31d643b843c387560f0a402c75b100902de13d80b6851f09d414746358eba18d25fcc75d17f118e63ae86388c631d7431847398e7247da8fec75d23f918ce3ae863287c70eb41f143df875a0f7a2eac3b10ba90f061d583c087930eac1e443c787560f1a1e2c3ab0789070613c81c0a3f71d7c8fd51f58ebe47d2260c75f098113263af84c889871d7c26144c78ebe131a390c3ab26851c5e38b8720a48f199c923520587564812492c94512494d1e46f8868a68b18943925343807210cc251860907914d0622e842aa61313ec984533f84a607f24a3c927128d4cf62f685fd0e494cee21983ab08060f120b1c46309ee16ac0b1533988ca096c36c4051809e014299bc6170ce1014602882b8a66b019403182cb24354cce30d8650a663118427b85ab0ae5494e929820c90df2344437532f8f56147a996c0db0b2e06520f3c045262d077e11382b8802b079c00a81dea657059c15c530989f21c928d3d1a7088e11248e648c38536236c461488592da221244ad3091129246e984891aa6531dac42b532787fa19c2992c3ab085a0f0a758cec71d6204547845323875e10aa990c3ab00720f12905c27724154c7e48d894511c54c7627b853aa6371e4440153198fea097c36d531781b6018a755ceab0226046475c4eab9d9e045c75553158b3a147a17dc27705f54c4e17390d89273259449c531189061c92987c76f109d25564aa8704a61b00740f0530b82263fa2984c94510d94c1e2cb851ca60b1fe43925303828a4c062c592ff81b6063a97ec51d25f7245c47f4941928225b447f52f588664bd297cc42d07e611f297ac3ab25ea14e297bc4a30942)) (q (ReplayFast.packedGroup 6 0xf22aabc3d128b611b29f8c10d27e20422aaac43f2aa716842355551804e078aaa7c58f08d555362258970aa971114235554982a24a72aa3c433078155163e787c52119550e3ea87d30c15550629787470fad54fe2b48373100954f621d812f00f954ee3a882cf01720a6aa9cc4c3166554de98c953580720f22a84c31d06460c446034bd7aa122f6c3218bd6a6d700fc9b58064976b05441738bb4aa671104a98c58708d5549e13b82752a4d4ca63e29328a15f4d540314bdf9f6e054485740c584122f7a060c0c5018200b2a97cbe708d554b62228084aa571114a94c03f10e20212a93c12d072e1f341a1552591fa11b24adc883242e113c4ad4887910e240aa91c5eb2611548601f804b1b89547e02594c4aa3b032c016551b8c5a0f92a8cc74f05213ba677485e51e91318e3e2874b0a792ca63d8891312f52c865908c63164613445944c6389aa134c6364b2198be2c8426e8c62aa2f111404355158b0e544e2208470aa231114236550f97ce11b2a86cbe707692db65b68b75061e2e6aa18c72f2861542e43189749747191c5d155098c9e191463e5507884a106ca82c75d0eb61b52a81c03f00c9540602d83e0992b00fca624c918842109c155805f2571323632f877696672ccc4aa8c8b9916134c2678c909917323426c8c9492ab136c4aa84d5191553fe311930897ab2f54a7f8c750c9a3202a7fc64b0c9e31da5eacbd917b619245ea54fd88ae11f2a7dc679088621f2a7cd47108dd53de09e8572a9eb139c220887ea87301d4a1c454380960f4229ec53d0826150aa79c59308d553c609087e08a434c7c29046938d260ee2a77c3b7263e14729b3d367021153b647e846aa9d701141e754e98b26126490f54e797ce0eda1c1c2c50705539640287ff053e2cd638487748d5f19ac59a46a78d4e105435754e383f218caa70c2b30c69498e281810a83e700b495c81f305710e0e10892630705537e3c4878b085553760cd808b02f1536e1ae87e8a9b318fc4a754d7801e00740f254d587e2014c4bc54d3875610cc21542fb86c20bea0d7c1af066e0e82a68c77d0fd1533e39982c706360a021bfc35306fd53361a8837ea99710b495554c9867a4a9aa63d2910aa55316222846d28ea0212a61c6850d5553063c38802a97f10c423e48fb80e2054427888fb010552f627b94bb88c210aa99dc039267552e622186e908d952dea3a9218a4231fcc90854b5808a52ce96d86e92963516c4b654af8fca327aa56c373100d52ae24793d0a9531e6c29c54a78cee1e6c35554a5883a4ab42b883731001528e44f88b69223083448885e8a7db4fb408454a18a1a0edaa4fc4250d51527612092189223244444d549b884a14eaa49d4931be152662d4936ca92f51d4235548d806e17e4a4654958b42523c98b5493a07a5186a30903b292310fc2d081e7291f5194235548d80fa0f2429b86aea91713f408654898fe617049565461a8c23a5a9b6c46126d94dae9b58866a90f1d6433753d18d5e1aa43c493d0a90b4a1400a54838bf24892a40c7c90b6a14fca3fc4250d4951f6344868709461284392547b8b3651e60a09477888a51bc235547590f6241aa39c13d0aed51c643e88fca8df23f490b929ca8db0504041546b8b3611aaa33c6ef28cd51a647e8468a8cf4f9c4b6946590de241aa31c00d015e216aa2ad45507a1518604e8ffaa8bf1f2429c545d8c0e005299dc6072675516e4768900a8b34bec291545789d621faa2ac641244117361d685cd0b9200b41f183e108b649e2a29c5a90a7d514622d9248a86f0eb4a1b544f8a0605e2a26c8df076d512e34286da91f721ec47d529b88964a7494d83b8a857100c902489389d6036c0c7889111262214435942b01ed51263c682faa88f1264a1e53c388924f0aa22c5c90e49510e28084ff28395106025844b010550fe48a9306a87b4c1c48c88e1076d50ee43d93f2a7fb036c9fe54398cf621fa9edc3f727b550de22e92f0a7d704349f58108a86b4c7c9c054338f461674291543185861da2a17c247243150b629f853b0e8e1e24392542b8006018aa14c13d2539509e48987aea84b120c2545423912a063aa10c6150d1d507e2838505283b17c43018724923b21ec48e541b89761c92a0cc14125394ff601f93fca60f1264983541783ea17440e05415819e131a485c3b71216137aa09c7450c195046226887ca81f133c0c7416d82da05bc15c53818b0a4e029a9c1e7008a111c25a9352a81b12ec24748cf83a600b2382c8cf0e09015602a805705714fa621a93e8a5b7112496d532b82d24caaa05d3d3085550260f6925312b14da6275814126d203daa03c01d03c550169779222a80715ec2b994018fe617029ffc4bd091d4f7e1d693dea7fb052c2c593f3031e4fee9708876a7f3219c90b93f2a7ef00c4110806ea7eb017415c53f3889e052c04153f186d60be29f7c685244701ec91153ed8a8204349f5c36b12614fa63039224a7cf082491053e581b64b2a4bcc45d12f14f8e21e93e1806a01f29efc68526814f7631583e2a7631d0c9d853db886a17e495553d9896a4f529ebc5b50a7d4f56224861b07994f4e34493d18d0e1c929e7c1dd03c2181414753cd8f921aaa9e5c3d10482185c36c53c991da24629e3c4b5079d489e21c842b0a7e1a2491353c5a6121c94344842aa7871a0443f53c18bae) (q (ReplayFast.packedGroup 6 0x2562af0c43b2bc15b0619b9272ac630ce4b184991908a2642abcc0372af1557621b955caa330b54a8c54c98e92532294ac0c7252947ce34591f2a4f31d7c93c526d8e7e49b2b5fc41d0d555af622296bbad6a11b2af7c4392bdd5ae61478014ad6f0eb421556b597ce0ee2b58c439045e00c42fd8015244a07840de81bf0d4e1f24b5a801d2d615ad61f88639276219bab58d6b100dd5ace27e81210a7d5ac64c88674ad5f1684aa556ad8faa5a32b55c3b917ce52e2b54c50f0d3d5a9e2738554ad4b1aec2ab56a389ce160435a86bf2b724a469488556ad431d3430540fb84e609bc07d4a7394e61b52b11c0312c455a7e2e4865d23f95a7627b85ab0a755a6e22294e8ab531bbcad456998dde11b242fc445074601c41398271007e11b442f890685bb00dc16e569787d64aaaa65c3f529955a562d8847cad2713eca0e5691808a018ab47c43f2b2d5a3627e81270a815a2e0af8503023e0422b44c2e10ee95a1e22294f2ad0b175c912568388a60f7ab40c45b08554d8624c9360a66b02e499a567f8a4e10aab3ec4d9076d59ee220858108d5553e220954eacf312c42705677807e4fcab3ac03d262d59ce273851ea5c70ebc97153f9807e4fe498b5671880e11aab37c7410ee14bc61d584a10a4a4bc2b36c4430dca11b2b35c3a509ce111c43e56698db21b5c1b9868d2ccf15a44015665887e598e435890129e5598602293c6acbf0fcca5f565d8a3a1104ab5d2312ad54e5621a9394acb700cc1f583c2acb30824ade546f888a51bca35565791be4d2ab2ac44528d5594e9e086a8aca3139ca0856338dde25b236ec45b08c218c236bc6dd083a1b5a0bbd63302ee50c2b27c43d00f94d261d6805d26914f1e22393c6ac9b031c07146cd8d9a1b4c215564b8e621e0434b87aeac9301ec03b8eb19d563ac2b23c1ef0d72253ab22c31f0d3a1ebab21c72b0c9a59061668768ac7f253437b562980f601dc03c9628ac7b1d04357563b8e52193c3b4563983d60832b1bc735050158d646c87aeac671cbc13f563185a258be3a4828cac5b211c16d89eeac5714d42e04f719efa3dfc1738f70ac5339dc0a08eacac4f08e476a562580460044b11c22103c1588639e8770ac3f3c0c7a882391ddd58761b88804ac370da417f5619904e0e12b0bc3690db5585601180112c274ec45f581e2ac2325dc3f4560f97ce11bab06c7cd0a7d582e1598260ac131e143f556078e9e4932b02c2d30e9a075c14856018e865802b01c36507414d0e0bd9343130d491629b86152489580616b8776abff0b5c3a1828cabfb112c9e555fb8852105c35555f990061b52afbc29b1156093a939c74f24e557d63e586aaabe7227410655f19132051c45e55ef8faa1aaaaf6c007010957ae1d683af2abd57a641c89eeabcf21ec49455e592e223f2af1c031050a08940ee55e1825e4f82aefc12500f95726ae484deabbb1f4c39255db89fe15c2aecd2172a4955262279548abaf166c23755d5a8ca11caae9c4b107c9574602592daab9f01cc173868125d1573697d851eab97108c01655c991f224020a3c047028e020aae3c743254d571609e80d5036d23ce479887b285e455a61ec81d18794c36007930cab87007492083e0ab83014c1f055bf8b9218c2adec445007e11b4a328064a44325b4a329220a6e708dc8ab4251869e0942448c04524424dcc96d408182820644448888f110a485c0438081080e000c07b55bb8c0a17cc39255b98b02544aa4fc2472a55229e2218441232d0ba6209949e847f08c4174823f114e232a1e3c033078d56de2028453080118862e18620ab6b052c9b5545591fe23f448088df11d221aca2a83b8ab67110c372846ea5d701ec28382f325d525c62258970ab63168406d955aab5f110c23655ad8cf219fc9c655ab8d0a10e4a5e931b085556a6a879234ab4f17ecad2c43d24494f2e025921711d24f2c04255a383c200540df82890e4950ee963804b287623caad0c4eb022a03da997c1190b0a139c997559f8b3e11aaacec3f72555566e21683e7078125c64749217009625c404184b129ed56660e58064a74f00fc9d35597808a0f42acac5f10c06564e9848538ab230edc98f851aab1f033c261558d8bf61a9aac5c42d07ce0f0aac4c5030976561e05a848eab0b10c42d6847cab071d1c2545581923223841da557f81223a9aabec38d04d555ee3e586a6a8bf13dc2d4945ea6430fa499053dd80ba4f729fac05b27e955e621b83c281cf01a407355778de611ca238c59f08e155d63b28c5aaae706c4ab8c06b01c155a627b845b0ae1559e04c83fcaabb00dc1e453fb8f9e55a43e7954527f6168c80453fb8f9e1f4c82287cf2a8a5574ab3900902223a9409280912ade02847f88f6b20da11140a0929d27f60642ab7c0991bfd559e1bc9008aabb1f4c3e287470f9e5514aae9566aadb072489b42d986ce0b62ab5c90308d5559eab595670a7555ae804904506f213dc27e907f1fe21644089814516fa2d4c1b2817505460e82ab3c43b1d4955763e7955d0f9e559cab4c09d1d494d061d69340aacf15f48048dff1d4a036c050809120da5596aad8f6aaac700fc222887190e24a72ab0c05908be0f7a9b1c45d26c50b6616c83a0aabf031c262447987be11e422d85beaabb026475252eba5d60432aadc03f088a523ea478062a80f003ca0355598866) (ReplayFast.packedGroup 6 0x125c33e56b781b64022adbd5b72d6e1002c13c31b16d55ef622a85a72f7960961359823853e0982b8ac1b504d5398eb8a8e5d0b1a398a871d0490b4a163487158218d4e1f449e84f77828a3ddac0fce2305f224c434486a4b03b10942a0581b88863f3a99bc5d7266d606663588271871605e31c866eb02b113c438531d8b4e4c72a55c2e92955604e2eb9702b02324c4353580f87e20f7ac06cbe72a955bceb7983b8b0171edc3924f99acf63e62c04c241300f07fc135580591fa567ac01c14b28815dce30b9772b0030d9c36d53cb889611849e557f584aa5fd2bffc75d0eb219cabfed21904825f72bfdc27504f20772bfcc13d28815fde47089012d5d5fd612c82b8afe7486435c8542afe327bc3ba87410a815fbe473886f262d5fb60b6933f80b20854317933eafd70614aa557e9888a56a2bf3c127275e1f82bf2c617264d5f8e00a826b072a4ec2b95c76f02d9015e02b972aafc35dac4b657df908a4ec2beec39504d55f6e47494eaafb314242155795a8225e52b83d70712d95f5ebc88947120a59b2beac58d08d15f4ebb5966cafa3189c9b195010daa29cc261871b10054a9e3a692a6af9f014c1f157cda7ea12fc1f257cb8cf21b8c34f57c98cf21b8434f57c58bca5f12be3c7a30d3d5f162ee901c90e300fc43857c38eb61b5ab97d72f2cd95f0613a8277067d5efe24c905aaf7b13dc4b857bba9821b6a99ac3d3166509163ac875b10a9090e8f8808300c6090c1229334ac1f164cb07934a92f3117431389792a025ec410e57b9a74a043aa73d4e708d95ede4988b2f10a55ed61508260af6717fc3a4801492f3117431389790ce6540402e876f05725ec612c87f50dad5ebe26c954aaf5b03a41db57ab85420392bd4c42f0b6253f2bd3c05907bd4c563d19314af4b1d4c3aa86c2af4713f4093853ead2b10bcb4a57698de24b4aa87c6e50886543ab84d7692e11503e265940eace71614b3957a1913e0832b93c1212e4d5e7e1b0832f12615e76098853c8cff19fc277887c973f19345cf579b8e8a184abc8c4432f2156b636885708cfb19f4ad6579991be48babcbd50725a1148624c852126955e5646e934a92bb16ac27b895caf271b4433757918cf21b12bc7c44329d15e36258813d2d4d5e2e262857aaeb7164cbad94698dca110ca34578989d63fb2a8ad5152f0f516c9e35785888639a2bc1c7ab022e147a48fd4391df9216e480951486ef247c1bb885aaf030f7cbbfc65b07c95df6258857d0ae55dee31186d4aef319e4224887eaeef12d453f577586ce2012929c4b129d503664ac81ed01b2494abb9c2410dad5dc63ca82fcaedf18bc1f240f982260b9c07c56f58932164cb7a576d888256a2bb5c8ff11be0edc480886b11fa23a421f94eb2ed3133cb485767887e53a2a08c07528215d5e06d9756aeb701ccbad4e1b8b02386aa29c4f728a55d9631383e4aec71fe43cc57618da20f92b80c0732e015d7e48f893712b15d763f186deaeb713aca7d575989aa2ad2863c5e50bba431ababc49912155d563f985a910a95d4e058802caea349d43b4574f84ea09e40f1574d97ce4deaba5c2a101c55d26a748f3aae8f089410b82b8ae8b48bc47089012aa95d0e917843f2a1d5d0647f88df2e7f48bc749543d893213ac08a943cae7b033c0ba573b8b1e4ada9a6c13d26995ce601381dcae6f05bc12f91b8ae37117cb8d451d89d6045428e55df8876577ab9ac25f02de47dab99d32b011607f2b98c07309d6575cb97d4fb11f9077e10c81deae5b02c4087572b8c5207f22aac14509e21552b94c1252e4f13f40855725a85a10aab66c6852d995c8e2ce83790321233e0ed88cea75f004c9d7572184ea09e40f2571f87260d22b8ec413084a1aaab8dc75d0ebe01641f2571989061292238c4430dd611c2b8bc4430882476ab8ac5810b3239aab89c393073e4122711c7d50d4d388671086eb1c455bde3ea96f72bdd5c462c0859922215c3e3ae83e4a78b10e49e2570d88721a942128538ad7f103cb5f570ba1ba163486a5709889253aab83c43f28ab0114a2a570588c6096c34292e6ae075ad4aa75701888213c443e541189ce1a04a0856ff808a4b6ab7ec21f2dc503e6278814501f15bee13a8277068d5be613d8277021947762c785a523b94e9628393a4adef109429f55138b1e544ab7ac3b72de72f9c23956f1888253a2b77c41328fd5bb647f95b8add7535cb74c749051d5b9e20283e0adcb005c01581dcadc70a1400a56e1881e107435656df8e9a0a32b6ec3412db7047c17f56d98e121c6430856d787ca1002b6ac9012cf55b4e3af80cf05715b461a0810106915b3e3e594c0a90f1d74a4356cd8c4e4ce2b65c5e12d555b2649f826aad8f10e43ea812d254932be30d86e70fca32bab62c7450c215b0eb5a896cacd759ac47e56a387722f9cb3d55cf88125a8a389c1172b9d173638985cc91f7113c47d5369822a4da2974c07325d14b9603992e4ac8b1cc4b22543b889650eaadac44f2b6908fe182823eac7710fca355481887252029e1c075278505de1618176a48b0cf49225615a4725852a6ec81f2c754b1e22592c692ab03544aa4c9185523242a46c43d291906be16881aea6ff0dbca6e405b80b64dfa057c273015d591e31e96468a87112c2a1560986b25822ac2c4552b09546e22e951a991b1d0464649598c82)))) (q (q (ReplayFast.packedGroup 6 0x485c13b827b01064fcc09e8cba97672ecc6924ae795ce23f4b2a8d3a95cf331c5738bb3888a2ecc68f8cf31107220c47e96549a3f350c04c8d1e8d2b245c22280710b36045427595d710fe1a5428f4d1f9a76346465e4d1b91fa5aba68cc44502824a7490b88fd10e6245c01f80710b36045427593692bae147c005869510fd2ece15382ab05520a74663985d1a5e2eccaf082391a592ece11d8d309237119c0554883a42e220c4c04279998e34bcbd38d290132246c65e8d1904f234ec573d4af1a4909e668c8d1b054e0aac07581711a3209e413b82751a2a34ec22281412832508c9b588731a6207fc46f82e703ba0ee45738bb29a3700d469d8d2d284608dc6984d199a323494a3d8d149a3309dc13d8d1528de04f40a58cbb821e140c69e491b9a66026421e8077075600dc16e92b9022200f46a58407088a110c2208cbb1a46347c9f486851a324dc4a5e94c31a42346c3cd922d0b36246c28f4d4b813232f468a82a90556026401b807707564ae402f803d05ba10f4c48929d28324fcc042813d2cea21ac48096551a9a04946a78d4b09ee091c9ef8d509a9b09dc13d8d4d2cf236aab3ac03700ee0eacb3a92b8b12321dc90b92e111fa595469d8111024a036c69285a10282063ac47d217311b23f4a79587d89a611aac2dc22130b5619621a83e930c9601e21c93deaf4f024466356fb84b6119434286d8a6bb09e413d83ad26b952be09294aeacf3140c087558f824e52be27e96f8a84704bc3ea96faa79b088c2fd958d067a00529adc43927a21f3c353534d8bee4f125a3c0db168b082403340018002001ca7d4b1ba846019a582c05908be5c6c10a821f16092c2e08c93cc960b05b4c3549a390ae214c3b787f7057122061c6877481df03bc6de8e9a8cff0fa431040ef81de61a22e7c5bf295d03be02c845f1d3a1b9422180ef0d62024c2e780e10b42036c23589051202241c4a3886b11f2225c03381ff164e0fa47518b1b16165e44120867f11022c140b58e8e8cff2c9c1f48ea308be01e427b94d30cfe04f44cfc19312770dd413545cf9d3a016422f86e5088603bc33c809301c21684ad988ff120a2404483894710d623e444b8ea101b6019c5a38ea304123a4c58d86c316161f945828ea9027a064c1ba85cf0b723a7c4cf89a329e9173e372867908861b0c3f180390126038402c845f07561a44358807912762d141f29241005a03242e78175055a4d6a2e7c72108660eac27e94d30b9e486c34782a129be1ddc4274b4587a62d125a3c3e9164d2d0e0338375300d2c6e30b86472cf20f92582d1b904ce2c140bf8b1a9277016422f86e507561a4435880792f4e0f84ae192790c2e00b4bc88039048224ecac791b896171b94ad98905120e225c4a3818f269a5e4233fc05908be46e4c35825304ce2c2c90d8b450cfe19043238b3d16862d1c2d49238af434e142a0521b8b9e18ca49dc70d0e3e120c306954691831d34392467f9636061c58246218c0261f2077ce991d3a03bc22184f3ab523a8a077d8691d3a36f474c86e5088619e4a87846d11fe237c1dc85e30bb23a4c1118cc5088611b447f88df0772175c48289472f4a0edc4838897120223e443588fd074618ec2d080db262e125403380010086010443e84e5243604443108ea10cfe3a3c07784f30326230416297a08cff05ac9d781088c4321f4bd2867f118224ec44f8621041a1b0c166854d09c1486e0ca818f058a0d4490d4287850e17fc00a588ba6560ae412b808cb11353a488244f5918613d2a91c5f72a454c9e2fd868703c206f431c93268c6f18dcadf924103c1621ea4393d2b10b106c2a056eda9ea5bb2c41c68905fd62066f682391bdd36f60488dbd1d3961fe942826ab0fb00e421983c49b7b024cc3e98711b7961f6a488e90b08b1f54c22587b920225b2a54c4330e4200e4aac85d70bea1a7c98494a89cdb1b943748e6cb0f31e6c291587788064eb2c3ac09330e161ce2d484a6b0e352446dc586f808a23fc47e890111be23a443583b92d1e01942eb861703fe19baaeec4392bb95a4e27c96928aab1554b30586d8f921a9ac35c265011961a60498db8b0cf1ba46fe58658bf20f02c31c5f91c4561862d286eb08e55f2e2758115262922461048890a7b31e8cbe54009801208d29e6c7ab0a451c4e38988fca6b718cc920871f26b5248e2aa93d890b7107420793cc8aab23b442d450f9dbe08e477944af98e212bc62f41f78a1e0ed207bc4b5028a155427881131242248c44288ed03ee03dac2fc7e51d5161766a28d430571543ea87922ead8b0ec420884230d565b14354585b80625feac2ccef5046e3c1ac2bc5a508d161562cd85811da1614e1db985189323a7ac27d37b1d45613622184411e89612e3798f52b0933c2c0898ed2b08f0d24b688132afab1bccbea4ac38e1a2b0ac22c8df30695e8e0878109023e0be2aeec7d52f451f063e095dca3bb166c8ee58438d4214e2c20cbd7190231ec3238bd8b07f21cc43a921711be21ac47e83b9269e11b2c1ec3790b460642c1dd5a1275d60e691e871f0955513ea27810cb06f126483b55a1843e085415c498182822604ad0580db01a4deab41c05307de5a0ac1ac3b90bae1a9ac19c43f08d507de00193c683e707cc0fb82b8b0631264833582f84d6608e1509822b05b540cc15c241305307fcb8a467d8e6e) (q (ReplayFast.packedGroup 6 0x60562b586d4a9f710eca3e98432ab953de0a894fa90fb01c490b887d01061394a7b55118296605296dc04b25b61ba4a885909896210949b6590794e653029d4c04b08964ea29b4c77124721cf435246958d0a10ec09284fd25624fac355400b888a05049b48083001621cc90b88fd0d29641622288dd11c2485c474890132075104aa6854908d5640629784a68e571cac3248768b1ff1e3c3ff4ae789322b9ca7458fd87465042c7cc4310d5563de98c95370e4a1d3c0f2522b80f2119491554598b365164a35549b882a526ac05c53506761f72a13d42712c15f66bec93d30f8617dc35357d98d521aac2fb85eb3015111e2f285df231903de22380f6a2ab455417390a4ab03158ca0a53138e3e1c64284508fa08a4c4c84750c78766431cc7b9112a16f1264ac08522994f1c2438c86128ba700ac0e0871f0e32174cbec4bf38c8a2fca5fac3ad31f12fc60a58141216d2fbe5f78ca717e218fc5fa4ca78c9a191c6534bef8c9e190c3248beeb1ef63dc86485e121e563ee31e86fab1f3114c21558f78bba177c86046618cc24a3237dc6b70df563d693c802d07b6034426346fb8fd21bec8b2c94d12fd42f682490bd05ce4592c79c1cd203963c60a8936aa8170eaca21940a912b05040c7889527c963bea2182e89107111444158ed8b365734b2a58eba88251d4c1958e98d0a11849df58e78db61b540fc8634b1cb045498154fb8b0e51daa34d4fb28d15446a2d9510a91f0114a4758e3a5de1592c70c97131bf1094afe58dd8b4e495622a847ca4871d1c926425f84be47da605c5070a0a4cf25bccbb520912366413830906fa2364b2547b583d649523d9c7b30dfe1ed25b7c659271d0e163aa82c503da490a1c0c839250d0a561c2829507010dfe15e89a106fd2d9e5b3830b064a0c8c5bc4b6796de2d9c1948c0a96df0c4c1888b6e980f0c941898c06b1b7116423e528990862012397c72f251250c265ac305063e0c5c6054cb1989a32c465a8c4eb1b34114c6bcedd04723bc2c6ac04b31a1634e47e954eb1a3553ca3a93f2a71b00cc9c6589ba7e651d4a894b1b81b62c6a6a8c4351aa1626601983eb00a601ba626c7e318995cee40b989aad8b10f4c4c53d788724f5aa57c2c7295d08661d596c480af086402b571182f65cea64ac59b2e21322e3778c9492ab255464553c3874a4f0ac5dc5f33175508e39d9422b14310f4bd34287844e0a1a4aec16512b95e5e2309796a9bb0b34a6e537f81864dfa978c0cf314136a665e8da88a5b14b497855a3ae9e568aa16c4252859633e43588e1269e0ee2c66c78f08556066c0c8c6eb1971fbc36a58c98e9612a2c63c4412a6323f4a9858c580961fcc23093a98db61b54120861727514d463f9936d08c24d42963c445258d5f6e2a497dab187111c02297878b0e5e1a003c44f00e2485c43e800727e55e463729790a6b311bc24892fca5870fac02982290c024b0cb4b83c7081e4d62c60c3f725a9260647f898111f962fe2f096f2a69b17ac9a6531f87724c7c28f58bd806e2c62c5dc1bf317318b494b58b78f925c749eb58b5911a0562c59c46d28ca4b2ac58c3e912f14de643588e126f2540abf5c03f01065fac96558af9256003c58c548f887e523a306c71f0c1962b636a8a73263562ae38f870b095162a61f694fcb14f130c15782f8b14b033c08758a387ba4e16a809384b143158c9c241f78bba19e41d18a6711be21fc0fb97c8b13f4a4caa645538fc6154a370c6e10c3619e422486c497bf2f7c8da52718e8a49c4309589db0a23a6265bccb51962314665a8cb6989b31446588cb518993146409881b101a314265bc827196d32d6416881719693136409880b189932d64118cb4b137202c40a8c469dd33ba42ee85e11dd51b2e36581f924354e36b4b83eb00a61734baf45c58b8a4e32bc3d78708d56266092803700f94b1e2c3846b28b64b1a9ebc7c927ad4aae2eb955c8b9700cc95583c30e96172c306589789060f7ac4ac0951b79624e281807b2d030eb4b405215a42a08d24c0c885242e2602c48d47d29a5623e0b58576a5db16bc976544589fe140421284610fe6530c35486d50f865112c2ed34b2fdf00fcbf757ab80ee55e497bd2f70ac95e9e3e594c2aec316b4a7e575fad2e4d7cb2d56798ad65d82b3ac44329e5517e09193e08ba310e4a2f41f583ea174431a550982825102a12c741284953363279430a9630b6c39f884b0ee952be0c194cca8470b04141536f8eaa170cbaf47238e461c3c2524b7197562e9c40a8b9696d354245b88b67060a2da25b8c31706162dc2973d2e726de311440d8ca2a6df20644188c52a5cf20b4415881318914a5e34385d4a3e30accbd54dab819203fc9b74d51a83a5a5a6a7c4f726da4a5c46d4565875610cca5e455f8aca157c2154d4d88721f24a614bbd98d62ef42a58c849a97122c06580b69a871d043ba4d3d84f2363269dd4b12d1d34c61b383610f3134be02c845f07c134b609493e29a5311148f84d2588c24b9a691c2230bf60052690d475285d347e342843929793456c478084997b32f413c4cf3814609e258cc435163132f604e8cc6963317e41f483c495f710d42fc86a495cf101ca774181830206140be8b7c83032c640c08afa84f35e9c694827915ce345265dc467176701840554ae7998e02645738445176632ec01f8cbc9977) (ReplayFast.packedGroup 6 0x235c46988b5111605640768c2f0666306c136873918f2491c32c8bdd070a31fa94ac747252a4924241845b25be12a2ceed26d0d4d676e27b853eac6f4fd41f2405580aa0232160c2c12c6d67563aa99d4b3b30b0414059d785b6350aceac1ef1759674e36a81f90db5674621a86070d51673e6358bd30c8a31a2641cc3b19060c2461656a582323a5aaf3c43507851ad60fa8635076200b2359c4e7088a01c42cd96a529ea1ad435980872bce155ace6c445130211bace5c6850da9111e8c78447226567263db86a4a64b00cc99259c78d0a10e4232950525c64c2491559c5b1d248aace1c58309325642ce0cc9b193a208c621560d86da0bfaa40c5b52c194f5ea4093d68b9b10ccb2d84a109465a5c02983eb0066106c21384fb33764d742e68724b37f48e4b379558a5db0e5c9765481aa465202b92c4a12e4966f60728b20ae4b4c24b9259bb8ebe1d741ee5693ad265bbacdcc49109c566de21984f909f64cf41e084a30836109498486250baa00741f055c5ab8a020acdad30909424bbca69417985460a7c0bc524d87764932c9cc7d5327163a627c842708364d32a21d44331d166ce27b85a91a9e14e2cd8c5052b7566becd486aaadc366a4b7058cb88460ec41d784190bfe196cc658724b35b1edc3e192e2b3572bcc53059a98f7e1f44971440b88161a7acd3c12305b94c7e35586a90f36175c98f59a5887601f2cd1c36502f1668660a83171871667e21683c0b33b1a142189368ace3111404194752ca9146e47188e124622404b38851aa94f245c43f94a70a3d666e2818108b333011403286452d1d59762c084e72cb9665e91889032cf5650ec8298dfa082633e23088dd31be662243cd38910f2251c43a803f0d02091c2289943319e1b12ccac05307e201bacc9c24732fd66463f99040b31f12242b58508b31b5104a3a9632b31721044005627ac4e3b12cc4c8dd11c225c4480857d3065661e9a4921ab30b12ec1f2598388aa13fc2155981891256eacbfc03f26f221d4a96597d886248929aad3552a0565ee02e862f07c165e6232852ab2ef121425459758182038a310c3f70c4165ce1ca884ea5eb1bbcb2c452b8a6214ac29b92f4b2e31a14af7452d894614b2bcac3a32f2955de2cc9576b2df1014ab0596d8f7e1c92c1dc0b1307565ae34285b91a4a170232ac06709aa195290ec26d06a24874caf567f86c2212419783a08a6714ccb3f596990725302cb3c2db0ee5659616d884b1a85658e1b3931ab2c30e84b0183610215657e39a831b04fd65763a09688a7571d0c9d5595b8202022c0b959598e860b5c148551d81a25472cabc0c13091655649388b6a8930cd4a2440b7890e040c05b5953b1fe4a1c35552ab89224aaab7bc12f2ded0fbe22983ef08f9654622284431d15653e1cf92eca6c3012c9b0594d8a5e1292ca5c2092b6934de111801499e7029c6798d36b293485ca0c59478c862a22ca2ccbd198e028469b5357a42e23f4b3d4cb790fe4d5a62acc4d196e3152c6ec42f31b9650e9c4887310ea237c435994307715b9e02c845f2dcd16162c296a6b2871904a815941914225a4b20472f85861cbac9fccbd1a6d61f6120952ca81724ac00783e926c6105434683c3078a120c99e47b5807e111434c846d298a62ccade88fd03d60b2c90b87b5010622645d6c35b017222f25d4c03f088a21a447588ff259661f41e74b918c06502a2cec5990b3a43aa5c7c56b26352e1e5c78b91099a2e625accb8916b2193c5c34ba597522e645d28b9697532ea45d68825174d64a60ed81d30e9a09d446795cb325264fa5d4c82b175164fe3cc92e2b27b2b44b1381151d5a08e475f593b875610443558612b2736074af7593786ce200ac9ad92d1d3d64ce3c892288e2b1c5425442178062085ac98cffd022a3f92c97cf3b1e261794772592d9d220454747592b88b60ffac59c4453165572e21495cab253109c210802cac4f589c7614217842e6452c93cebd1e72045476956e18822108c356547f886a0f221abd6e1323e51fc2bb42ed86ae0bb2c92cb8f0e5a2e62c91c6bb29b5459634b91650ded31ce3279640973716e45c24b7596ea0c4c5cd4945928a31cac90c43d0d4962162079884a56f161c95b591f881e104c2bb591da09241042c6903cb237646c4ec576f80ba1174bb74ba990422ea25d2c81f1749646e4e184d713996466c8b8ed31e5e3d04c6a8f22b22f024c7435915837a0782c89c411084214ea63acc751d2d607620a981cb223087433a584985aa06c407157cfaf9e0f7c22e9240ac93612475e544f8eb21d6c4264cab8bf619d25d2cbad10562e6a5b9cb8716e62e245c6881321792e8eb2489be96bf2e945d18b5f0c862d825d1c64f17452e965b18ba70c8a2e9263ecca902e125164a28c7d0c9231ea5fbc06b24012fce2eb8bf717e531de782823b1de531d674781171d3d31ce63b8c730c8631d2654d44f020d2fde3268649141d2fce5088ae90c962b625f7cbef17ee32ac5f98ca88a2f146428b8aa0a3c31b948f053c999aa33dc08c8cde97270d8417c4b5196a22e4c5c8855117392e4e2a5854917252d465a98b510a8e2d5a17dc78d05f54d869b093c9278d643e0a89476b21b25b4c85d45b2a995d36ba69532b0871a3421556a58296139c222859b10e623fc49080872d4a575aae4c4992b9253ca97cc5ad25f1))) (q (ReplayFast.packedGroup 6 0x129c22c87590eee4da4b1682a3053a1f2c3db95bb0d9e1bfc81e88b516e760c482548b598260c5c61b46ff802e0044009847d3306106c22984c7091d1b3e35085fb0d4611649b487cb070258b430383d9094e076c01a86cf1d3e12646098c5918ae317461b858106a60c5c37f46cfa09a40e42c999a088b3181c1ec84a703b217ec35198410c2e1d7464386cf08b22dcc45a51f18eba005c00885f30bf61a8435186dd0856537c5e8c4ff2b752e2663c83de916b129c82688b50b2631ac3278c6c96e700c465e83d900221a8c2eb83b911ba23844748901093237e4a5c968f2a6641e482d907319124f7c38bc5012b751b3e25386cf2095116622c8bd08d9f22d4c18845998b2193c62d43d983b22e2436785b330821d742f98745006a1a8c2fd8459190e1c5c98480110d42005c21586dd07b22dca643c47d08a6115cadf4b7383b22e2436785b330821d7422c8031006a00442f985fb0d421a8c3a2871726122dcc9a08c8696e72dcc31a4d4191be2ea2643d38f16e747c459045b3806a159e2fd8ea288b31f242fd86a10d464da42fd85f303b21f245c4801700221a8429984590ace16cc29785270f7a61043ae8035002617cc2fd83d9091e1c5cadd43d987b2538426345678dba48e4c2044598a6a005c00886a10a662e243e487d5070200d400985fb08b2159c2d592390fc22dca22cc53508b22e243e487d50702076c01a85fb0e8a3504925904316d2321ccb38b72990f410c6438e871e823af45da8efc990f06946434d41802635022d9c535002e0044350853317121f243ea838103b200d400985fb08a616cc22b95bf247261046a08b73a49659245b94d418a6a149c3ea93ea88b32e2400b80110d421a8c6a098db08b214ca6a0c7c90bf648e45c4803103b23504232846308be56fcc20906b20be37f4c61907c9a831f242fd92391712076401a8017002217cc35086a30e8a10ac38b93090eba61046a04b898e8a1a8c35085fb0c0e00440189945001e17ccadb841b18f24c243ae96d68d9f1f242fd86a10d464da21c0d94507021e1c3ad81db0062076401a8017002217cc30385fb0d421a8c3a295bb0d9e2e2461f8c790a0a12148fc931b32c64c24933829f0fb6447c19f8035249e04ca928ce711d425524747524f835a49360d38b32a3f31f2c3e4883d0272482c677cb691d2d30fe215934108ae0ffa5c4c7870eb600d40098b6b250e52b440393910f961f2441e97b9187e04e463a8b6916be3c2a367c75b3266660cc95842a87031e1c3ad81db03b200d400985f30bf61d143678b890f961f2441d883d10720e049c994ad27220a9c61f97b9308204e4643cb6920850e065c4883b006a1a8ca7e87170d461b3c3c3875b03b607642f985fb0d421d141c04b898d9e1e1c3ad81db03b217cc2fd86a10d461d1440182a707030e04add46cf8f0e00d400b80110be61a8435187450abe1b3c23087fd0fe652fc6438717997a33ba367c6a10d4607642f985fb0e8a1c5c5b598410d9e49441b391f896d720e488f829f24a11c5e3ad801700221c5c36e993308551b3e3fb883d0f921f2c35086a3002e00442af87870bf6410cbdb81db006a004c5b481390276140c0af97a287031e1c3ad80350026070c3678381250e52b4403939110121f2c3e4883d2f7230fc09c8c753082493a367c035002e00440e1924d10121f2c3e487f5107a20e493e86cf126210ac282813918ea2e245b48b6b16b205da93ec1c3308209ac36685050272482c63a924f97122da40bb8b6aa49b1e1c643993723f30dc41354c898022003c22e83df09124f7a643d4c1002e00443ad8801326652ea63cc75f0f166602632c6ef1a752f6ea218435078922d65ed8bd109ae2f4a37fc81b057a0df446b88d3116a25dc14086ff0fd530fe15687f50c6507ee02981fb0c6930be12c8d2498370fa49b148f1a542580a224c44911e10a5e2e1893911ea0a5c4a747038f0e1cf441c87d8833720940cd464d83961a74398864d2c86259c4b08927122617a438196448e570b243958c03a4fa677a3efc78d0fbd0c1e183831918112f763a59838977f3b1cb528f0884275d44109404f80f6013cba94b8d812e6252596c50308c6623a4d0c9a105292a6e3a5924c90a302e41a888bc841f0b2c10794a328451ce639a81c904fe528cb1c434b8f66542c13f433184fe65548fc419b8a261eca0c5c82706f90406a18896924de24ca034c19b190e040460d806912d249bc61f8c71105e0b2439c834b10a241240c58b8d066230bc1a6837c86971ce4a64834a8e730c7c18e8c8929922e320cdd2bf18e101a663899e3187e31c441784d718ba1d3c54e8a9b05aa54649c1830100d22f74b218c7903a6076c268997518ca066c0d3848324921ce4c8f92a5095101a6268806918c904066438c71187e20bc08084d118ca13745968bbf17ba01a6034924e977f321ca668c848203321c61f8c7133c220bc4b4926f02020d2e5c6818b83160a52080c96924de321c26e8b2d33c220bc16499df24060a541be893318062efc0bd834b185e030c080808b02e1678618c831b171a322426b8c5d09a214dc3a399e0a89304041b59448b3c7137459659e18952120c63259df869e0df2caec64f252b07240bb4c7f83da084239cc747171a0dd42be817b177e06dc1a8929518ca152405e84d1190e65745f08809052a) (q (ReplayFast.packedGroup 6 0x694cd799450832108ca829955339a66c462e59cd8822108c35459b1884610441d8802508324c8c3c3927ab35f06940c2842307561064cd78d973362670ea828d9cb3630eac1d68d8b0eba45fe30d86e715bd06960c281a522fe66beca294c8a2ff108c20886ab0eb21d6c8bf9843afd62bb4574881714e145fe20883ab002e0cec6c7c07d19cd06960c2842308420eac20c984322fe0a9415887590eb6363ca828d9d0dd62bb457487e5102a205c6c98ac714e24b440d283a0a2ff0eacc21842308224ddc8bf9131207a668611b914ea2ff0614c21917eb3031e1cbf55963941e073451d517fb28a108c2089377075e1aa4355928b0f1a45fccb18a55060a0c2c53896311475658e21184110d560ebc354928b0f0e106437599630db6672c32c82672fd5658e211841126ee0eac89c823722b145fe1d583ad1e0a0264a49459d8b3a45fc2d290ecb2ab108c20886aa9a63108c21082db1a620e82bead7d515d62ba44118a70b26764ac5658acd103e2b1ac95d92b15d620ac578592b904a208457458db950a2a644128a90b12b1e1cbf58aed102e2ba2c47ca35103a290ac21c0a130730eac74c57ebafd6206c4168af4b01f603c40d882715ed603e576881115d55fce3328a90afd729ec4098a74afab5edc53b881f14e95ede416882715e15e8e4168acaaea72a542688a7eadff2a8423d8a7c9383274423d89c0aa535bfc4f8818d13d147c690b88e92fe5447606d9528a1f7190c3228a10a0af07c431c41859d52061405090709cd728b41878a449caf2b5c505864f15b106161d5905701223dbc88e8099012243ec1d68445030a395c8f888dd11ce238490b886f12025faa0c2d11d0132024487d91f100966344210841911ba239c4709989242e21bc4808e6b288260cc0c29690a3e3447421184112ca543ee8f8842308223d5cb2991f1075a43ec2108419320a6624888511d813244741d690652922380aba8c305062629dab96c305061628b2b7fc185030629a29e0d3c114820c4c51553c186160c9452d511da3e2446c88e80911f1d44768f883ad21f610fc211841921ba5bfc123911d2782533423653c1a3e24374b7f8247223a0eac87b83ad21f6108c015801708321bbcafe911711ba48bc9e090ccadff47c486e83ad21f6012c1d590f70056005ca62921904721bbc43990cd222e237c9e0c22327820782b6bca7513265a9626a8a64ac8b166cce654cdabfa23f268dd5fd1a3552b6b4d8f3ea3e347c4054842308220eb404e80951e6a3ca4746804b295a0ee42eb94cd2c8a1aa47a856458dca53141238f02a99b02748f880a91e6a0eb479480a31ba6025474694ad0772175c211802b002e10647a995fd10ce540c0ff94cd1ea248bc0f08eeea9c32eb444c820ca99b47c404e80a9012a3a342088f35295a0ee4b428f52a993108c20899aea9770b3410954ad875a3ca42108419320a66247a354a3875a0eac1fd53f194ee29041818a5aa7272a1426584d9271f29fcaf58998a5bb2a8455492bf875e0eb426e84d11336557c54f527d8756129a927c7450c1547e625a857f155d47c61d5905699df331c55b84cf1359331e26684db13390c564de8a45062a29da657c0eb05ca482c07a813d25b9322623180790a02610a5c8c4351721037605c818301b9321e029980e98f323f490b8bf52a2d30fea178ef897eb091c77c4bbf84723be22e5c4150b950396155829d01c92e2603d84fd300d2d46470890130651fee253848e8d43047c0af926288ef09ec9f84475a94e23fa229c7fb289509ee13d80b52b75056e0ad972c87b3130cc4984c4870300d4665838107b2211c3508453328a004400b86a308ea11dc2158c7908f61edcadd84852ae62cca1ecc6a107b2114cca28011002e1a8c23a8477085611ec1c087cb03b600d41228bbf0272492c6774459873e02aa1c0c0350bf63a8c23a8035328a0e046658b8887030f6401a8607070233dc6448ce68703181c01a8e9907b2651423a8459070200d46638bf518f2322479b80a9012e64d4099817316a12fd6643847508a60f641c08031006a005c00886070bf61a843518c3f17ea56fc6448cae998f65145df8cc6995f3cdc79e8caf1e3d331e23a845300221a8400b86a308ee10aa644cc87006a1e6c75084e73385321e01a8ea89713005c00886a10d462e225dfc78b33611b7622097d488b3114c01886070bf610141ec8459015216ea2d9cc870c6111d622980310c0e17ec202445988a600c400b8011001e181c2fd86a10d4665148f8840508ea10ac200855d07c9114e1ec81d9006a005c008800f0be617ec35086a308b216cc2298bbf19120a74154911f30821b7491d842b0aba0f7a644c03503b20f6422c85b308a62efc2fd86a10d4647c46444bbf8f9616bc422813b16b222d67488bbf02323a7a229c8b50b660e0401880350c0e17ec35085d71d3a3a646dc8cc70772114c46e8e9b190e23a4b7f8ea699134da4c204c8788ae3176ce9923b0da922d622c83d918ba076422c85b3197a2124422984104d617cc2fd94e303f222d491d4c5d88ce16da5c4d98308aa537cadd44538022003c35086a317ea114c5c44459806a17ec22c8ea2916b004435086a32682541c45a4c59b33225b245ac0110d421a8c64493410f1656ea37fcf612dfe3db2367c84732cd11661ec81db0c0e17ec35086a30e8a) (ReplayFast.packedGroup 6 0x67e4530866b03c527461d58185034a68544e85895a29e283a8a8d1370f4644ca8a7caf3152142461d783ad33d927464c88081034a0614015801713a2686c3ee833d212207943a298950fad42460d283ab33de06943ee812902460eac71490531f3b08e48689151212a026405080911c6a453c68c8f9c9c530eac89990c12122026405080911c5244c4a3d8f90b4372744d0bc185341f0204bea5a0d87620eac0e481cb14822b6cd04c74d0c2567de49a86e312b167a63a084a4a62b0ec41d59314b36306941d883ab33621cfccfb860ab36300ac00b93b103c62bcc54c49d18056005c4e899b103ca07841118952b36300ac00b926d276207724e8c1a507620eaccac89d1262b1cfc30949d193a22b6c4c881a5030a0eac5208317039e44dc98a912a93a326440d281850fba1cf419e97f113a2206c56b881b067a28ec19e802b002e1cf4bf881e5341a4c561d583ad33de073c0918129225e424489990c109d64c5448a8091242e54247c849d1932206943ee833d0056005c39e97f103ca1f5c3c383ab1486274456e8699342d5fc61d883ab0c16184c33396e493a31cf40d287d70f0e2bb24c8c9d113b626449d889b8932327444ed89910102069413e97f113ba1f7439e87d70f1a0cfabf8c991034a06141d59a1493a302044de89d10309264604089bd030a26444ed89d1905a275a4c8c081137a06144c889d11062275a4c8c081137a60e44c889850a5e27142108411075e0eb4bf882a3098a133c4e45839830a108420883ab075e27742a0882313b660063a084aaa7f7133c55a518795d22bb44058aeaa30720545744e57954e13644d5408181020274c1c459d836a14fa040d1830102167413483ab141e395c11699b1147534f6d088e988b3b02048c181a507620eac1d68267144609a4507859d05a20e84156836706c246145768a550c7267a456f459d875608b451d81c9226e44ac11d91208103167404081a5341d02062ce8081230606941d580a1067260022cec081030a06941d59187230a48cc20c84232a0a34f48c1842107620ebc01493fb065e0cec3e0822d342204342ce85c107562744c9e8f12a7f706140d283ab230e461404087dd0846005c20c83ad3412602c63b80910132577c13388f129261b6ca60896f27f61bc411d914eb4130eacd088c76a4670ce49194081834a06141d5808105a268248c391851cae0e82d04c081034a683c72bc3371cad02068c181a534120202d07c3ab341d68261d580a1300308b4cf74081a30606141d580810de2453c11c9131045b088cb724081834a0eac8c19157045a02028c2c423083228761b19800845b0eac0158017045a0e340ee9045046e44da040c1a5075606148c39157010210642118e5704ce679436d823106ce0e841968a59103e296a040ce5702220dd40d2818507560b6c50e9a1b230e687c8c290f30b4a6824120825904b60e847d881270102429ad04c2db034a108c00b84190db60d9cd04953d0741687e0c286f1075600ac00b914f04d2077411c9130b43706941d5802b002e028413481dd0a1e6822d0cc2670db5287672b9183143a686421184193436197cd0ec2670db1686e211842108221064014847d014216ec133813b02661b6c1968569021d68660d281850756414c1d586e320a92cd616d8367166a200250ec2db030a0eac2ce85c11439461ed0c86f10dc6461ad0cd1850dd6467250ec1a5030a0eac566880d15a60d9c1d0832d14a21a6c8ab823104ce2872d0bc1cf226d68568269a138f46414ad08c411002e01f2d03c56924cd67be2879052a30767bc0d281850756681c8c19a0f814231da8c1da0f0dda1bc48c15a0fa3321bcc8c25a0787560eb463b80a101320ffc5484c7798ee3c62cf7c1a5030a67bc72b833b065a0cdcd035a0d8756414ad03c3ab04d2099cd0396e53416455c89b99fb13fa08c44fc5a0b8dda1a7656b869d15d568261d58f189caf10441d5801700fa3a625f9cbf31cad681e1d883ab0056005c307860b05120772d02c7470955680e4d584db154d680651d8a3f1026290acffca3b039a404acfec06107f967ee0e481cb146d67e653086652fa967de3328a98afe75fcc57b881d15995fce414881115a534d6bf997d49a6734cc1d58d34b3eb13345574d33875634cc81c594d8e8e6532cf9c2df13dd34ce69999a89b1b32f46c659f189aa262acf7c3ab20a167b62b084c0b3d72b843248ad4b3cf06d4c9950fba1f6679c57446418c7a190450759e18eb61e1c971595f857a657acd8c1c9202566be1d583ad00da0ffabf5c3ab075a362c30d8d9ca2ff2bc418f8a7486230eac1d691670c3645aa0d2d945084610443548423082206140d299e10d5608648bf99af075e56eccd88310a2ff0eb41d886310756362c6cb917f1b390c460d282190622466e015801712a6455693681dc8623108c2088185034a6784355878d075a0ec431899af08420eac01499eb2fd667bccf68af514ba20ac3218ad322d2466c188830b22aa1ae44ef8a43021e28a41b781aeb3db0eac40999ed14b2098ccf48a24b3df2b844098ae4b3db0eac40986b7142219148cd59eb830a0694cf0842308221aac3c68219075a0ec431883ab15d22b7c5768a55102e29c4cf48a2304c64a14b7259e984621b048ac59e78c8e283acf2ca23144a207c51359e3853a1c3c3b959e1875a))))) (q (q (q (ReplayFast.packedGroup 6 0x46c4c9831501ae0d0c53d92670ac25a9208dc185050620841a18a6901ae29ec0bd819f035208b4906811a862b05ec0d6811b868627a45228781075626f418a82ed01da2334444811b0a1614642538a6285070d0c53a99e70309083e26d89ae81af035c0c287e3041e461a13fc3ab075e255a107c813101a2bc206bc1850056005c414880f06f6083c9d8827f14821cec3bc94b10c76035c54c427f830a203c1bd820f0e662034414802b002e1de4a58863b1522035e579865f03c6035a107caab101a2a9a06bc18501ae2b6c5758a4114262b8c15f81cd0d6e256449b88b30505035e3f1841908461b543a9880d0efa28ec56b8a0f15be09b415f81cd0b8607b406b95eb156a11fc43288b1125a09fc3d285e881af28ec15f826d0ea626aca11820f204222c43f380d71179203e45b880d101e2b1a45bcaeb10322b32414c343030a29dc4068a70868706141a187e3301d0d0e1ba81852faa0d0c0c2882919c62a64332927690530d0c0c28adb19c62bac1bd8aab0e6e2a6493b8af30c76197c50993b115c60b140f68a410b860734106891133ee22621bdc3ab075e60021a1c18519c60dec1a188291a6a45540c2882707620eb4c078aa715ae4244656873315222ad456f8af30eae11fc32085c3141e4ec451d826d039a657c45888b710ca249c3ce85e8a2ab0614413873f2d12603c55389ab21224fea1bdc829030a0dec8aa980f030a209ca9f921d152149b693586d8a43b106493b865f2cd14556671818486f706141bd8ce29a6b0eac1d787411a6a60e425248518b8624421bdc829030a209c1d883af301e288c4f99091069e2ad43ab80bd22aa2b5c936873f141e5a2492c82c503d626ac52a818304de0c24428837aa2ab06144138a9115e6283c9d882c503d628ec0e6921c9a6b0eac1d7853133d120a60c283752fa9145e1b99666868706141ba97d502220614413802b002e34d493e93b10686145c332866b15ae078c5538a3b141e073428c90188a2f06144138a908687044469a927d068649dc8aa4343b3c64ec40888d3524fa0c840c2882906ea145c81f907524e20d0a93bc3ab075a11ec1fd52718eb202040c283b1075e5fcc92c873f157a1774b709076a2ab06144148a8514fa2a745f190911332133c53f515187560ebc8a7c74f0959282650491509a7b28245344d35884210441d583af30021502671cce315d620c45664ce3904e20a4563499187560ebc255444785a60a42116c42100520434d038108834b1d1c1d583af094902061d58081022234f2040c1a5045a111c4c88081030a338cbea882d105e14d45634ce3834a08b42238991030a338c29a92711595338e0d29a1693a35f540c246e387620eacb5041a593a208b42238991034a061437185350e062826671883110362b4a371ca090dc608b404081a5030a0ec41d5802b002e4ec40f199b10e7e209c69a4a09830a08b40ff8a09229d27468aa822d030a274437199b1104e02040d283b1075600ac00b81e10e7e34d669a860aa2ab08b40c289d1229f1b8ccd88827229d1f66015801722aa0792371c6e332b21b8c1168447132202040d281852faa061429a833d0e9249dc3ec554384724522371c081030a1b8cbea86e3045a111c4c881850a6a502693897a3158d49c6418882f15d1466e5508acb09b613344d295eb155d1f663ec8ad3102e2b2a3ecc82f103a2bd2371c6e30fb228264c884470a6a08b40c299f31411338e576881d158d28265078831141127463ac844707620ebc3e0829d13dd1f663718991088e14d43ec85d7045a06940c283ab13a267ec6b749d18e7a1d641d883ab075e1f0497187030f1a623c0e6912b0606294440e8a5c8dc71f644e88a4115321b8c5798a128dc708b415e81a5030a0eac0e6913719c6407432f8aeb15c61b8ca044ce3830a1bb457549d18fb208b40c289d1104e0eaccff49d1845a061441398948fb308b42238991034a06143ec83b1075614d44e8979b157a20bc56c49d1a62a2af44188ad68fb308b40c287d915b6209c56b47d9830a0eac0d2860f010208b498a97b71a6908b604081a5030a0ec41d5822d0fb2184c307874533f11f660408a6b045a111c4c88081034a06141d58a710fb229dcbea8697226e686c04099aa8fb30ec41d583af0a6a29a440c882b14f629d43ad87030f8204bc671422d932200ac00b822d0fb2274419e81e48fb30eac0c280810fb229dc0d290530f4a40e24e8c081045a0614bea89d1276267b24e8c02b002e584a3ecc447132202040d281850a6a29a45388819105629ec3818a74845b111c4c88081034a061411689d10a6a1d143ec8a690f0e454653d881914e1274604081a5030a67e453b83ab20a61e941d891690c161cfc3b28a74845b26442238127010206940c283b1075608b44e8828933f2182a4e8ca77030a00ac00b834103ba49b453a880b241a29ea116c3b10756550c19e822c888f264404081a5030a00ac00b89d1088e29dc3ee833d22a207740f2874524da1f5ccc08a70a2a302042238a77034a1f7419e8a2d075649c4cf78a6b0252048c0e78e28888f02040d281850756466c8a8860f14d6684c2235151875606140d2919b22a20204d07931514d66854d0dc1cb13fd68563358a60b41f06143cd9a0ea33706143cd80812faa1e6c9d880810056005ccf6919b03c967b60c2802b002e) (ReplayFast.packedGroup 6 0xeb438787450c7e4972b08c73d2bd3678414e95e88cc70ec41d68662abd709d43a48724aa7f54fc96e538b8f0e1cf49c55409a4da069454f4bf994ca132c5314a1787620eb4c9187e9142e1ac435b8bf9147124ce1818933207a411446986e52c2134f6a048a6914ea20ac5384a09941234f226bca6b25ba57ac26b553f9596132c55b44d789ae67d2a58c3b1075e1f1ca588724a99331d44e254b1884200a43c687b9021a3ac28c1d1831032204c5655183a3062b1aa52c3ab075e653216cc83d05b151163a39444a9071d1ccf0548186164102a22c3ab075e14dc256542d839228ea92ec3b1075e4afc5f9875d27e21d1492e53fb902620ac56953f187620eb435a86309a9f4ed46a78aeca76b1aec3608adea64b3bb411b8f008c8f0b340f6864732820842990c5450a96151c4fa926b1571256649a86b712b14c7657484cd15694be65558697154d4afe87d8a0d15be193c5704a5994b24fc294dd29b039a28ec34b8a40a537284c34b8a0e8d6b108c00b8025003e106401483ad33a61ad436a463fa51a18fa944c3b107566822735c3b1075e09d44604a5994b239aa93ac7590eb6213a8c3cae9057f0afc55a5057a0ae18fc574518595b2269c26a8ab08c7f415c56f863f15ad415ecf5863d0c862b62333c66723092a861d883ad20ad198e0f886630c6929ae96e8a6b09b613645654a6b934a29ac4d64a9f953e26748c3899a953f2a7c8c384d315412a7e55784d9153d49c6936920da4e2483455784dd156d49c64d289ad09a22672936c421075e10641d684c1098a033c2bb526b875e0eb406784c8a4af0ebc1d684c0858f0b3c1638a74a43b1cd43948a3ea41b13542698acaa30f133c26589a486870d0c08d8a7681af046c06b8af6a30b108c20883b107561cfc355860a8d3b1a748b2c69b0d322b6a8afc70910010d361a688d8a2ab052c94d40c38186668a8a7c5491575395e1668e569a9f1ae45724a218d6e288252cc31b061228aa14cc2c51a9e235c69a829914b2395e108927529b934d61628d3485330b1414c81ed03160c245294d4f92c62274a6e821103da2b8269ac34d0612062a698c63b023620241d883ad17f219643588a8722ca1fa2671c34d06120df2628cad70c8a2b52603c1c334192cd621294a48e730aac39c4a098afa282256ec73f2fe129ae26b92be94bb1a24ce44a37825a520251ac73b0501287e1d7998293d3065ccad49d180a65f3a4d1c0931be124b618f8c06924f206c628445588aa4be22f7c5ef27692336300932091970c4c92b48bd88ae52fa45bc42f263922b6424980a91130d9c944425d886a520a02bc25d00ad1b3e39e86ce90cb0fd4992485188ba65ea08dc79b023520a612289a281130224b99482188966312407c45d2fa11f9e37297308fb3104ca22473985465f32330c415285917a621c98b68a3316a46a740ef82f603ba198c439303d0ca61d29778862b0464b91428382360d0c53b8267030a046c566992b15d6108c015801708320eb436c926b15b606bc509864b03c2072c80e865f153106be1d883ad0cc1046e0c2811b035e64ca13ec06b07f906be13e83ab075a06bc23d83fc835f0614141881f035e26ac035827c835f0a0c0c280d7023606bc848881f2eb10afe26a89aa8507061408d832933ca2ba406b81af04fa0a0c211841108f609a43558a110d360afc0f58301062a29641aa92570462232c8af88ad0dd6093a194c267050509f608d827d15290c561b3879305fe0cb411642bf965e41141898a5884fb061440f8a90835f2bd440f8aec82370a0c16d87590236035c1d883ad035e34c41d082a7055a0d9c1b0918525c64ec45218a5d0c721c9c39f830f153a2bcc13e41af83520a0c16d80d70846106418081af24ee2bcc32f866527621dd4393870904fa0d9cd0e998a839f67ec50581cf13f509f65768a1515ca2b745218697057e073419841af81ae2a7418081a905061d64040818506ce6514a648269062a68440d782670fb24c5413e9a0b203e17845434315850609a43ac994529920c042118419075a099c3bc863b166a49b49d880170056078418a427d9432280c13e8a2e862b0c545488a030d2e072c7754315943e282c51b827d857e1ce20d4c18531b60a0c16d818501ae06a4ca283670eb2108c21083af08320eb413e87792abe1dd432f8709326e20042b986d901865fd213ec28305b6350c0c2802b002e09f418a89530cd619940f09958862b28d44128a3a84fb09f408d828305b6061406b81a90eb20d9c1d09945299210842088539062a2b1c19487a30fb24c5480f81cf15790ca683b86970dda2af43329074862b209472b42838686061414189d106860c54516873514e2298493b8af30cca18ec32f89ff14d629b415f81cd03da1a5c4284315a76227420ccc3ab075e14c48a7411b868606640c2811b050729a44128a70823706641a1811b06f6035c53d909114ca06cc53184cf132506660da8198833f0eac1d799e8833302740cf819883532bb44128ad2833f046c9d887d88333108c20886ab0726046c16d80d7084200a4aff81a9165e067c0cc810f1a8610842088282833f0e4c06b842308221aac08d95ff03522cbc0cf42838a7204e20d4ca43064a63620cfc19f31b1046e0c299e70235067e19483131375046e0c2828310420d0c53481a306860a0c0c2882114d2)) (q (ReplayFast.packedGroup 6 0x6bc0da88ad328a01f4116819f03ca09a413381cf011a28be7718ee11cee3ab4761814131d506be51a9213107628b43ad87870c7e00a40d7830114561f7490585350fc106be51a883b0f0e1d6c31f8a77035e08b451741af946a20ec0d74a77946a20ec0c28a2d0f0e55048489045207a1bc455387030de24c7251aca770eb61e1c31f818b146a01b41d68269165e524c515d72d148a0c5c5154a77831626dc51a866b0eb60ec41d78269328a34f43e38184946b584453b8a85030a1d6c3c3863f145a5b9452481cf07620ebcca2948314692a163ad8a7f87620ebcca287c694ef36d43a38a2d0e0610842088a77030a1f7469e853b05b306ac16c8a6a94ef0eb41d88a2d0e0626dc3ad87870c7e5b94524866f14eb32b441e826a94930ec41d5979a946b1f04930919a945f583419f431986320c0c4dd410194622aa4525810114c50c1e1838a70945b108c2089945033e1aa24fbc3ad07560ff24f8c3ab075a09f24f6d96315ad26dea51818a936b108420c87f10ae1258e39a995f2a161eba4acc95914ee0c945164959863e0c5c5204949805210843ac873d07620ebc392878d021a0094211841908224c8ccd486cf04ce684413493771d6226e44da89b7137607241858b369267108c2088419326a4bac45a46e38c1e1b8cb7248d594ee29d44ff8a2d03920c940bb48d388420ebc20c83ad2f150c6e18d8af09197073c80e48c9a3062bd49fd8aec90371ee40d247e99a7a21540c2454b8a962b4c8a789f68a97152c4f8854713d9152e2a58551155d1cbe13186da8def284439789fa8deb108420c8667a4da15c2326c675154219b231fc3b1075e57aa1aac42308221aa43ee434fa4d2533a190c3ab075e4d9218dc69b15d10b3e39482c9284e1da2161c7290592300c3b441af835a58aa0cfc74533c1062e0c58a85058629845488831030a067c42988550e7a2a741a982450832104423e83b1075e6514cd687c70e4a1dec3c687b9149224cc51795c72811067e161818b150a29845488831030a108c20883b1075e0b3c54c8857035e1a4435286670e7e280c92c82c514920c2467188d51226066c3d98a7d0a16067a0d7c2c303162a145308a9110620614167885715320ec41d583af035e199c39f860b262a280c92c863b0cb2070c1628a491516338c0f695f311ad06be16782c303162a145308a911062061442b8a99076200ac00b83af075a2a1c34b8731035e280c162864b06362a2c6568a19069e236452492590e861dac8f7431b950e2a44501864b0b8607b40e58910835f0b3c54c8a910d2e0b0c0c58a8514c220c40c28857035e2a2c31e82651432591c35c893512921bda167d945058629840c58a85152220c40c28839152a09141d883af33c21f1c3a4863f145e040416742c38586062c542826704d265145488a19140607acbcf8a4904620d5418d8a9d10321aec3c294db167e093a18dc83d33c2061439e882b15290b0e54c811b058621045488a9504ce09a418d8a031192258ca6e431b9432046c1ca88cb059f2cbc52442c38316108420c926d0ae229fc1618a8b153a2a142a384230822106423e8a910daa1adc8e684d30b4226640d8910e85872a74542926d14fe151c21084190ae22a642118411058611f454893f10cb22a1c35286972396134c2d0899903624432161d7531509062e0c5831b152a193419082c9059e0b0c5308999145e09fcc248a7d018e133453f432186422a545488a9d1026061437a83b1075e0dd44278a3512d249bc3f48301060a292413b878d062e28bc3a48725056224c23f4c35310260df2326ca9103160c6c54a86f50c9a202441d88431532298439482c90ed225a4937826514320c7ccef46f587620eb431d8643251a2a2a326c185105a0c861348a6086370c6c54e883f0236584454c431b83160b7c18d8a99108a27ba18dc18b035e2a4454586b70afa1e6c08d880d0efa199c4258a8714c21a5c398863d06a653444bd897f122625343d787ad0dea0c84573418b952215f41d68a0306362a543268a9902362024425883f14c22a74162877d06a6062c9f886b515161adc32281ed0df653448de983312fa25fc47f889d129a237c106922f0ded062e18d8a950c9a2a6408d884b14c220fc54e83530efa280c54882c51012206c0c588d312ee4aa43f48a190d6e34c4545481b8c9a2a6418d8a950236212c18f8a608c9b0c6c54a8a910846106442281852c222a7440d8a61036a0b6c133967f0db6286452486bb046240d218dca03152200ac00b87610c9e0c6c33a8a870c9a2a644ac8185105a204c5308a9d036a0d9c91991ef945e078cc7949599522202441d9643153a4fc44af8959151519365438a910c9e108c208879b0236207c34b86a523de210c3268a60a3df2a4454e93f10d6a2a2c35b91ee86370c6c54881850236204c54c8a9d0e8a36d6ca299e086372a44501831b14c221244218a99153a53744af89772552099c50c47df8d361bf218dc80914060b34548864f07620ebcca2831b15321d1441d8a9d06a628d44b4926f06fa36d4cd687250f720c043a287df060a29226daca91084610643ae95052ffe36d435b8a8a946b1da439694a514f90c6e1ba82cd0ec22a441d883af0f36537493a884f12c225a4459926f1a6a29243c992591cd61d2c5178a7d063628d292ec4cd09b64e3a31fc63b0762) (q (ReplayFast.packedGroup 6 0x3744fb806d060e0c6219fc6650d490c6606e8423082200ac00b80990d562b740f2869d039e3baa183c7590846108413a874325c61e6419593aa834b3144505409f81ba10842088539013e55c49368a9e813f035c2108029013e06c41cb81ab0342042463a94c9130a13644e0410187620eb482b928d17e5037606e8101031611ec0d2874705b30ebc1d684d725ba29ac56584cb2abe2ada0d2c0dd0202062c23d83af075a06943f499e10556131416c83f901ca483216cc3af075a0aac2628423084210441d580252b6e01ac90641a581ba04040c5847b034a20f493682d9288a135ca9f42d981ba04040c582d908f6069441e926d060e48345fb82ab056e0284a584307a4da27044ed84d113910b6606e8101031611ec0d2883d24da06c490641a581ba04040c5847b030a23246da81a501ba04040c5847b030a34f446487470fa60b64c8941a581ba04040c5847b030a34f40d2957314d50af61d883ab249d0406b16873d2bd204040c280dd035e2822080c1010eb229fa140cbf914d108b6332818a820308b44f780dd0202651417d822d05021dec04b80a10152029c38182ed0e7a119c21084110832202442287b908fa0b1c3bb926d0c76197c2b882bd02220c1c19f8319158e294455f83590df50cfe1d68f571da23b2c9b08ece8633162c6e58e8530ba3cda183d26d15a62ab42658aba857b202417d877b05da1cf43ac94b113be26ec4eb89d313aa0d64c7d4281903627ba116c0dd014e08b4211842108220eac0128419108a1dbcadb847c845b04043818185050206bc06e410181ba04040d7c47b031504060d781010eb6108c20883b1004a1064ca2819f264666a41aa41af82021e1c3ad863f07620ebc41e87c324b228ac3e481010eb620e43e599ad034a361424c92dc820304043db81af328a0bea0d7c0dd08221064080847d0f9210841d787e9035e0fe493681a50ae26514cd682b7240254e20d7c0dd02021fa49f881af335a09a495f8d3e835f4fc43f4841908421d7c15b92cf04d24afc6d8854b0342025ccd14101830a2324140818481bb06bc06e822d020228240c2410181ba06bc0c589f700d604043e494088203062c0d780dd045a1fa44fb806d057a005c39e82c72e9e0bec3dc8100858f0ec41d586650c150af606e81af045a1fa4176818b13ee01b415e8a492bfe073c51582c685db09dc3c682fa858f026476e42bd845a03741228a7e845b03740d7822d030a58b4464422db28a062c1d583ad2ace08b213ece111cc2387c4418de4845b10640d780dd0842199c1d6818b075622b4423979f045a06ac06e818b084200a4055806b04fa043c935920c84fb01ac423833b035604dc3dc87c504fa4b8a15ac1131fd90a06b168a08845b03741d583af045a6814c89427d8ebe4832116c18b07560eb413e80dd035e5022080c06b2811037606e97df031606bc06e8101005227c400b94a5250a104403e87490842610c0c2822d051e0a9431f878d0f720434a648c75130a136c4ed422d81ba040400b9285035e610c0c2841100fa09d41d883af19961f1a080c0dd0a6a0cf40c583ab075a0ff40d68099027503760c583ab075a0ff406e8535035a062c4f881af08420ec41d5841900520eb4030806d07f606942e085b90c7620244248845020204d409d96e5045a023c08792d111a609dc3c699ad05664b8c52487270cde073c31c8a350427266c5548a05058e084a116c18b00da037429a81ad07560eb41fd85c102025b9442481110afa1e6c1d89449145640f413c82b50bae1d1430990b71b0e66b2080c3b1075e1f2cb728a49290e073c3e382791ae503760c589f107560eb4116810105021e34c8089c5137226f44c2873b06320af4cec88b910c227dc03080dd099e26ccac089c8850304045168411002e0a040c287bb0f7201f463a4281831604043c6877b0e3a1c4411681af05da20241d59901084610441d8802508320eb414098430de21bac93b865f07fa1b5484580a326461702176ca2b067e40f2140c02b002e2bb452a8a3b14e20c1c4d58aa70e760af4140818906fe22c44049843118a2bcc93b866505da27b40f189f303463fda080d94505f604044a442b58056005c0f18a2b039e4042080c2fb145e08b40d7818b0846106440482b52a0a1ad4971863b0e8e1f1408089f7012628d62118419075a03a49d497be856b28bc0c583ab075a28d415982b5055a4b8c3e283fd035e062c014809314ee31f446985b8946b0ec41d6863905f628bc1168a35067e1d149718a2f045a104400b807d1456337a51aca85031528be5168a2f146a0612542c3ab075a0fec1fe806d0cdd29de1d583ad01460ff251ac27707620ebc17f82fd05621f1a517c27705f608b40d79842945b1084b7c802907620ebc5168a2f0f8e4faa517c411002e01f46654a2d88425be4014810d0f1a0bec4a4c22d035e610c0c242fb8eb21cf4971422d884200a4116979f021908b60da8849328a06bc11682fb0faa170217dc1b5109225242088185084610841d880250832680417d85c10b7e4b4499142fb85f6108c208801700fa0ec40128419075a23c4b018093054a524c9918eab061626ea116c1b50afa062c20883ab002e0eb403e82692dca29240e7822d115b024c1fe422d875a28ba0d7c4110056005c00f8419075a1d6c3c3863f145a28d42be883b2426) (ReplayFast.packedGroup 6 0x84e0d4818a8423046c06e869c841f046c06e809f0686062c42b884f035242448c280dd013e0d0c427811b0316215c84881a9041e08440c28697156a1354574421183d2046c33786170316037404f834310ae213c84881a90afa084c1168211306623fc46f8cef076d08460c580dd013e0d0c42b884f212206a410884110846046c3528e5901263efc677937d0a850a6621f983328b60f42116c18b01ba027c1a18857109e42440d4857d04221044211811b0d4a0eb48d28e5501263ee42228cef243d084e1d6818b04220eaccfe420f81ba027c1a1884f0316215c84881a9041d06960d2864115be192c50641e9936e0094211842108220eac0c580a72b6d05de87f91cb234a50ec7df411b823605dc109822d01ba027c1a1818b10ae2ba40d49091057d05de0f4811b01ba027c1a18419064205dc10886652d2905de1d881e90e960ebc10992590756046c31d80dd013e0d0c1d6818b13e20ff433486650cb6018442b9091063e0d5414c817714210d5604f96d6863f037410742138236037404f8343045a213a0f4c11b03d208b4108c0dd013e0d0c0c5847b10ad07a606e809f0686046c0c58665109e49d40f48e6b0fe20ec41d7874d24b2215c334863b084664ec0e18211068a06b4109430795561a6c553421381ba108c20886ab0316027c1a18857109e42440d488090756005c1d683fd0b720184a9e8ea50636331c5558729042508461d880dd013e0d0c08d818b0cca213c1d781e90e9a4964108842308221aac93a8e6b0fe20eb43f7892f10ae42440d4857d0bae40f4822846b063623fc46f8cc70769084604f80dd2ea2291418f8a5a83d303740c5809f0686046c3328857109e06a432d866905c60c1c0f48355165d07a606e809f068649d408d818b0cd2199442b884f03524244171830707620ebc92c85f706da09dc014863b0756007c1d685a90ad20ff406980610572461c0f4895906f60844c1b8aab1552395c502437b83160dec81e435586da1e4c06e9091013e0d0c93a84230832201c36c835513d20d221aac277031606a400f802901a65fd2108c3010762037404f83430236062c332884f075e0c1c92c872706da09dc42b81a90cd20b8c84892750c7620241d5801f00520eb42b483fd01a6018415c96d703d22c4c18d876912ce25a444f926f04220df41a889e0860f037404f8355060e13441a0903c89a30d5406e809f03160d041bdc0dd013e0d0c08d866510ae15f44278669208a134447f88df2dca0dea268c0dd013e0d0c1d6966d08d660cc220999122e10dee9179010860f0d5406e818b013e0d0c08d866510ae15f442792750bae0ebc1d68307207a32f494587f10fde24bcb5a846a86ab027c06e8a58860f03742118411013e57d41a142c1839228e213fc64f2975046e0c589b70236037404f83430846108420883ab075e00941d6847b2b6e215c035873f0eee0a8c2628a9e82370ebc3a583ab0955035e3a5842308220ec41d5802b002e1aacc9d923d0cd2077204fc4110846037404f83550e961a9406b827f0582046c183884d0d3a09a413397dd208a2cbc9e043559322027a183c37b013d0b0606b809f01ba108c210802b002e106456682c115e21d0416d8aeb0316350c646963d10821ddc13f8ae3142649b457b85710daa199452081e326421adc56d81cd228d0b0606e80d7159a0ebc1d683071572557c160430781ae03742688acc858313744d7428b875e0eb42b784c084ff108420896c10a7e45420bbd9f1140d035e04f827f01ba027ccb2818b07560eb423d83fd00da06a406b811b243a20244218177148628ec4c789fb147e1df463984d512be28cc4bb92f1142e0d7c4f1417781ba027ccb2818b01ae046c42183250236202490e81a902ee2ba457a89ad0efa0b0443189750f5e1ec434b850b06422b620bbc11b10120eac1d6847b07f618ec1fe806d03520ebca18817712c2244c25584a70e96142c2d49257230a27b434b87b281af0eac1d681a932ca0ebc57889af09aa2ae484884c130e6035a107cab915e213544d741b18fe24a2a0c2c9ab0d2e269a04fc185013e037410781b1060e046a107c18503160b640d4c47b13e1061606e809f0eb6061431d8841023665140d4820f2ae6062a107c39332aa09a45098c0704ce289c5558421082226bc1659639113622cca118a410e860cdc9718541342224cc4ee41a983520d620d8c20f15e1061604f81b1030a0d641aa802b002e09a41bf81e102020a0c168828a86ff0eac371435986ce0b6c42083a0860f210c535428387565b9430788ca830b027c06e81851086046c555884302361de406e818b15e2424423d89f1198d061604f839506ce03740c2993332ce0a0c8af41b181ba06d40d88307072e046c55589af09b22b32183c1b101ba06d404f8a6b035306ac21080290342042490581b5108206a421080290212104429c8aab13ba296c566851513e9027e1d583ad013e062c23d83fb06aa027c06e80d71096062c23d89f1036a0eac1d6826706b20c1c2d483fd012602647448f311e4a4b1c7a143598636083c34d9a02841f083c555430783160eac1d6847b0846106436d83592ace11ec1d6830701263a2479d8f311dfe3c94690968686b30eb48e991192382478cb1d986f1e9e0264737435581ba655218cc18b060f11ec4fb409f8316027c4f8809f14d6)))) (q (q (ReplayFast.packedGroup 6 0xb1494486f6858b283c15e8a130d36083c04f83ab1b360dfc06e808110125b94c658e6b233a1dec35c82cf13f2099c4ff420f813e0eac50782bd14261a6c6cd837f01ba02041d883af064a0c4c4fd89fd0e9a4a2492c98cb041e285215ec61701ba027c040842307620eac00b83af08320af452486692ff6283c0cf86d5142a1adc6ce919d0f8e45ac15fc23b22b1053e13780dd013e0204211841107561aac0a786691b2a365ccd6414f884610443558281002e053cbfd828a829f283c30b809f0102108c1d58419033e66b436a814f14290a2e04f83ab1ade08dc6bc4281813e34ca137c22d0c76027c040842308220ec41d583af083243ec35582190e8a1f2c0eb826f2a0a1ad4cd6883d24b228ac6bf426f813e02043e597eb062266b413b8269145508b631d80dd0846108420883ab004a0dfc109c06d2b6d08461d783ad0516557ca948989134a061c4c941e9887e25c4a9241a7834e14fa0d7cd4f1446353c5108a2881bb037453e81af01ba29f49c98a91013e0204404884b107e21145308a9d15320d4c0f492471406084454586b70c8a53444bf869b2c7d084632c93f083d3027c0408845153220fc54e877d109629841a98a91084610441d584190d4a2a1c34b81e9233208446988a190db61aec8ce4211953a2a4404f84230756106454586d5041f1adc8ce41e9952218ec31e93f1151506be92e8a948317027c04083ab075e1d1c25687b925c506160a586b281bb0ebc1d580dd095505de0c289ae81bb1d2c3a080dc82a745e425a9194829f1adc6ce40dda4fa027c1d580dd02a604046cb814e82a7037493e866d0eba053e04f8081150e2a4434b8a990e8e1ee408dd94525c5037693e809f0102108c9cd83ab075e0eb48bc8a95150e2a4432491990c9a146426097772329027e08d809f00da062a04fc3190236037404f83430316215c33581e88237046c06e809f06860ec41d783ad03d2083c3b581af029e214c92c81532abe08b414082c502ee2ad455c8ab1069a29320bbc0dd013e0d0c0f4820f0ed649d410881af029e062c0a9806b328a4b8c3bd83ad075e557c11689f70502119c1d8885324b218ec40481770dfa252c4a8891324de084c2658499093a1eb45664213955634d45254177857e2a9a0a9c09f01ba0d0c0a7885303d2083c3b59275075e0eb4ca292e30fe213041168a9e829f08440f480dd013e0d0c107876b0822108c08d86a507560ebc20c83ad0afa20fc0a78491094a16c42d485b5031627dc049865f0daa24bc90f83ad02ed053e10980dd013e0d0c107883f035e07a4211811b0832053c4d58999135e26c44d3899b0cbe1df439984950daa0c844d4414f81ba027c1a1820f107e15f40a7821103d218ec208842302361a944048419075a054c5558aa714c62ab43be835303165bfc32f89f701261b5455286b70df63f64c7591c082a7133c0a941af829e0eb44f081af2b02281c1168a05031606a4267898a835f0374509811b14161cc40a789e1013e27fc50781e90686083c3b5880907620eac1d7818b10a6197c92c828b141a27f450387550b8609bc3c083092c9625cc47a847f06bd053e0f480dd013e0d0c107876b07560ebc0a78355035e0d7e2558a0486ab053c04f822d14c506be162835f017a0d541d880dd013e0d0c0f4820f0ed60ebc0d7885324b2062c32f821124ea2024ca292e30ef60dec13784d106120e0c67187312c690e0e1a8811b01ba027c1a18809157a0e0c56a44d186a2037404f834310122b8c5668383830e0e121bdc351017a1044211811b01ba1a9404f83431012294452981870a9236cc1c2435f83d2037404f8343041e0ebc1d6835509820ec43b581af10a6496408d8ab514ca2ae45038ab1149a0d4416288d886ab027c06e8343035e214c09e81e9041e1dac93a8421075e10641d68573063f1fc426282ab25c506be0a7821103d2037404f8343041e1dac31d84110846046c352927510120eac1d783ad107e062c32f81a908f627dc6d4806125c60d543bd835f035e13042a285a90fd612944be8a0514c62a9444e82c518fd06be06e809f0686083c41f81e9035e062c32f81a908f627dc030835506be18ec4048a65140e2acc18f899c835f06bc06e809f0686083c41f8421083204f4258857b0afa08440f484110846046c35283ad031627dc049865f0352018436a83550aa246dc8f591cb1f9a4ed4a5b983286ab07a431d80dd013e0d0c4048a7b142a2b944d88351063f07b40c18382829f0c7c0a7815381ba027c1a1820f107e15f410884110846046c35283af075a12640a984c10b5a16a40c589f7012646bc8e28fc7321660ca0a9c49d092a1264108820f03d218ec08d80dd013e0d0c4048ab515722ac455d87530efa062c3d6865f12e62acc35b8296829f0c7c248813d042207a406e809f0686083c3b584110846046c3529275101210841d883af00520eb40c588530a72197c92c810f093236bc6d690b525c61fc426091d914ca281c559814f028a054c1c2431f893211fc248813d042207a406e809f0686083c3b584110846046c352927508320c7c41f818b0cbe06a423d86d51b524b8c3bd84cf093a26ac4c589a91362269c190c6b71a8e4dba18fc4b104220374208842302361a942108419075a14e42b991af096a476215fc4cb158d08b60f480dd013e0d0c107876b1321) (q (ReplayFast.packedGroup 6 0x2abc5588ab30afe1a5c2e187ad0bce23444b9401782a6027c1d58017075a09d46c4974f1b2235bc25a81a88237029400f8759013e02044da811a814b007c3ac809f01020ebc1d684c1063e49b2012c153003e037404f80810846108420883b107560ebc01283ad07f656dc0528199098249b426287f310820a8c31882110eee43c439f81a483330eac00f8199075e600454f4153803e03741d583ad00da19ac200402b8316007c3ac80dd013e02042118411075600ac00b83ad0cca1dac35281e325c626d40a99137225e44d425a81af956a2ae434b8ab082a7027c040801f0eb21dac97189b501ba19941d583af035212ac0a941a994662ac40e68a0682a71044211818b0d4a027c1d583ad033e4a6c0a9419f957a132c551418b803e037404f80810756005c423873d029e1abc0c582752e9e073c6b7418b803e03740cf865f013e0204422883924da1bd417688470eb20ec41d782fb0f8e062c3dc8a9f035206bc9bf854b2082571c51541a9813e020400f84231072106406e819f0cbe1b54422926d0dea0eac1d6919122f647e48cb419f813e020400f8845107249b439e875903321ddc54f829d0315066606e8423084210441d5802500d656da0a7c01f0e7a0bb43ac80dd013e020416387b7050218fc5154101958e2b3434b8abc805322448ce401f81ba108c20883ab075a00a40a7801f020211ec352865b07f504060a78101013e215c040401f829e040404f808110ae007c06e81a913522b84080814f013e0204427909109aa2aca0a7c1010052007c140814f14da066413a827714720c0c5294199803e053c0cc8abf0052027c04087c308420eac20c99ad33c21d7c9678ae51566151c6c94199803e053c5708029013e020406e83ab08f652946c68aa5335a1d7c2668ab2829f00a404f80810f9203741d5875d335a363423d8218820300a404f8081020221243e481990eba053a0ccc09f0102040441e80290f92212413381af0432067ccd6414f843266b2080d9550053007c06e8029020219a43318adf15aa1a640a741018052007c06e802b002e040432d820f15be28340cc869b15c629240ee92850202083c00f802901ba196c56f8a0d03321a6c571802b002e29240ee8ae1045a06a4a5289a909b62a920ccc0dd0cb6027c04083ab075a366c8bc8199319646745c68fb111e6150a0ccc09f07564a2416091368203027c1d5802b002e07840cc869d226e040404f808107560e549b9904482030664014866f013e02041d883ad0202213a0ccc01700560784014866f290e027c040842307620eac1d78419075a084c0cc8d9922f244dc3e381cf2c5e0a8431c86db2752096c7d84199802e00ac0f081988427027c04083b1075a29d2080ccad04d500a604f808107620eac1d6821306fe2fcc13780291b2e0a0c34e863127e21fbc31f4029803e2b7c080826f00524592116c275013e0204116885684df027c1d58101233108661d58218845b1d24cf087e884270374211842108220eac012821284331c8c16c419f813e108c1d584193385035e13286d8803f007cce680d70d3a053a0ccc09f075606640cf95432255067e2088017013e0eaccf7807d2a7a04a40918f9d1c51053e1d5809f20a5035e00f80d7339a185c04f808107620eac1d780290cde053c6cc8d9b0f8e41140cf8223226d067e04f83ab26e5053e111994501ba01b404f808107620eac1d783ad33de02840cc814f292608e46bd87c68333027c1d5823b047a44820a7c09f01020ec41d583af1ade44ac6b887c681af185c82b402981ba027c04083b1075600ac1d783ad1b2e36548cc87c722d208f478b901d2c4602841ff401f8846104400f86ab003e053c0ff809f01020eac00b83af0f6e00a487d97fb0bf6365cadd40298502027c04087cb0f6e108c1d583af08320864145928b033e0a94a828d9d1ae258bc0e4942d0d6e290a00fc14f03fe027c1d5837f041e035cb7285ff04de08b415e8029003e414a014c09f01020ec41d792590656213a00fc1ff2dca083c15e82bf004a007c014992901ba027c040839510ae0d140d49091033233bc18342bf813e02041ca9274857b027c040841107620eac00b83af0f8e0cf46c7426f84de053c0ff820f0c2e027c040842307620eac1d7841915d20af40cf86d515ea1adc6ce87c722d50af604f83ab0636414a137c0d7029e07fc107837f01ba027c04083ab060208b4574826f22fe0c6c6cd98cb04ce467435c8a2484df0c041168ae9029e07fc1078617013e108c1d58419033e1b5457a86b7057e4672116c14f03fe0dfc06b85ff2dca070c107822d03da027c0408809059a083444c88a1126a25a43b487010e5a1ca430f826f033e0af455386b715590af69c194a524e109be1d583af09562aaa06bc22d029e03741d883ab1492329c309928901ae1c9c137830112b22e4c9e0426f858a0af413742c5813e0eac18d956d147d0af60ff809f010220241d583ad32ba0b34b208647148228c44b3896112d21a6c4a6891324de45e482287df03361ecc0228395171a23547d8948f295e59c4b0c426f813e02044048ae9252a28ea107c3b10756005c38797fb0c25053e06e809f08460ec41d5801704de053c15e820f0e1e3654c9d86692ff5083e0a782bd01ba027c040820f0cd266bc23d826910ad083e0a7826f013e02044048a11041e) (ReplayFast.packedGroup 6 0x119ca1542fb808a444ca599118842309cc7fb821102d909ce13982d7841e32ea139c01702da3ffc022843f00c209e403b8437006e09cc7fb8091044618049f08d3701c24ebcaae930d030e491417d948704d6090480486e5201609647ab952d10ea485c47688fd2d1e53ac2358617096215f433782d727564ec40f999a710a6034c3f9817285f701141358241298a3d5a169c045242e23a4a9697732d1d0b3e69d81ef244262cc16594e084e705b401b8fff291a17e4b27947f012209749b8811109221a1c13982231a464f349d59915302d09ce85f90c31ef6432ca17859304e321ec8e3416d84e63b240b682731ffe10fc1388ed52b523b4a138c16d04e63ffc34881ed04e20b3c3748ed2859f018413c8467059e10e476b9225298618142f987bd338e02aa167d00b0d0a10fc7678ed30de6515476c846b30aa5c144108e7484e33ffc34881ed02da407437486f3219643346a68270851f1fcc62e416d84e63b241398fff05a605b4be98ed482db09cc14782d3059e088c7ff843f20123b5cbf086f11db20b64235816d1cea0bec21f88db319e04f41db84d910e105b666a827900ae096c232816d05f6236cb95975482db335413c838b073601540b682fb8b0e3b42176c16d00a90b3e1678ffe85a70a3c1398fff059e018423382c6859f10fca748ece857b348cac6822304b661fa147cec304e73ffc139828f1ffa10fc80495a9200d0a3e7fe82bd1fee00d4aef8fdd08760244af082731ffe01141d297e120121b94378900b201a3d5c14799050d2623ea147cfff1eae4014cd998cf11b61f141dc92a10bae0a3c69b42bd857a3ff2166c43f29e50af67ff8273057a10fc16682cf05a61ba43729112859f10fc1d282cf2b521bc48818d651ac6435c88b80911f12084c235967b0afa0bb488588eb10426424a7542d3a23256a488a42cd9ffe09cc15e843f059a1b94c4442cd9ffe09cc15e843f059a0b3c37894e905a50bb646f94a128710b66030846711fe23f446f88e907725a3c1fe933685a7024431d8045087e35746af90d31f0a4424109846b0afa4adc2308821319e10941db897109b2219c03142cf887e6222166c43f29d2441a139c0771ffe0184233843d059a09cc7fb80352bc20244aef82c707fe0b3c87886e90de643d46a690f6859f005c7ee843f200e1ba4379945508d6402c68f94c31a9a05cc871924b2e1644445da8f8e84e70b3421e8fff087e0e94030846704e200d49f182c5012204441ff82730dd21bcc16790ed1f0243d487b80710d0a208487784e72cf6160423a42cf9ffe10fca2a82cf0bae0ee446e88e711d221bc62c42cf9ffe10fca2a846b0afa0114c1f922505d21a9c9c391070c6e3e34b3d89452882443c5b5947284e7440c8788d651ac63e24167911521ae10fc139942e859f48942eb83b9319e64148854273842621cc139846a859b1a447ff81ed1ff90b1e1fe93b283db10fcb5d94e712da5c1c69d92210b861cdc48081ed10d624441659690858b00d421e93770446569c99342c189ee526215fd0ef0b1a43da15ec96d05175dac7fe4283a20e22448814281a68e4f9a13bc3b923e22372139c8df29424f0a138d0c32ece4302137d4652cf5090e00b868508ca01e421c99c5274508b601f84452b7a62cc23694c50402081447e9217010602e41ad829b115608e412742198dd25962109c03f088a23f4480921710d6090a108c06108ce61da107c4671b7a3ffa0f1c1e1002a06fc3a78724839f09c41398858835f0c0417e8b6883531d3c22341a783e2197491d41a58a7251f4355419f848e545a0cccf91225e44e4a17912083171bcc96c40fd89e205442ad89211252221443d80fd00064e7a0c3c2dd2d8255720c0c181030e060c0bf8afe82ef1d2c9884153a33e15fc8d0414f85a6075cb6f411b905a1caa080c65924750376c20920917a9029600b931b319a200a04fc5450d621f944448c84810310fcaab402b97aa48ecc2040258dde6634c86951f017a0d6cafb401f8dde250a00bc18b002e1c9c06e801f004a1a4416383ab075e12ac00b802b15b61cdc555402b802e1ccc0524025813e020400f802b107e00940c5842308220eac08086ab2329040600b8727023500ae012818b002e1c9c00f875901ba027c040841107560ebc1d6802b08f636341fd92e30cca29748ca85a9094a463c24d8aab014b1cc4551402b804a062c00b8727003e037404f8081084610441d588530dea0b6c8ca833f0eed00960c5802b014a108c20886a507560eb404f91790a8a005c1d784c1096a009455c40a581ba005c393801f08460b1cc7c801f013e0204423814e8057005c393801f0eb20eac04f8d8d25c6151406e808108220eb401584b507f645e43328a5c8057005c00f80dd07560ebc1d6818b09820fec55c8665004b1cc45584017813e007c00b842301ba0eac1d6847b07f610440c586650d4a27dc01280991e31009600f801701ba0eac1d6847b07f619940c5869c802f054c0c5801f01ba027c040842308220eac01286650ed61a94052811b002e00ac0bb9195035e062c08083ab075e132c4ab92f9033d05de2088423003e0374012818b0cca1a9404f842107560eb40cc84b522f20404269857f0b1605dc8ba81a721d1066604f8081003e00943b5875901ba1994052811b002e4b8c3bd865f0c76062c4048ab51572))) (q (ReplayFast.packedGroup 6 0x2d49f64383894617f4aae437f8bfa0a4a031c09900c50deea1794752cd90d7ec67922e869b012c222846d298a23f4120921711d251042a1813d0c2e042408586d7016a4962194d217062323f4b4342fb8922164c97e968685af256c47e42cd8d0a2082140c4e70b02147a031c0631bd5090e24c859329dd083e00b87210866119403c83c5078617d4cbc852d2e4905b600b8685087a48ac23280771a3e090cc74862332424e6cc8399ca80c7018c16b40bb84723b12031c20f02da3ffc0318281012202ec01b953d02da083c11e946081771ac421f82cd051602ec18842cd8d6210fc18c82cd05f60c466ad8d59045a1bc487b8309258e43ba184c04509ee236c2d4831126d90b3686f9943245d0a06031820f02da3ffc04882810612669c7ee8f5700e61ac4a339003059a0c8602283a506410c26a33828b047a0c22190c8fd039e23f419f88e90eaa5a3a188c13d0962020c94994ea86131ac421f8d5721c235541a14281887e0a0418483211f090c263589467087e0c2405dc43f245e179405d98cf320a5aec3789110851708e47be428185021ac4a33843f05160bec184d0ed1ab635641a142fba45e08ecc67990521a90a2e11d8f7c85031ac4a338f7f21be355c8708d55067e48bcb3d98de838b1d74be140f19a8248ba031c20f02da3ffc0488062817748bc2f2935511ba07fc90b97fc80c7011421f83a504720a0437286792cda488469d88ff11fa24041008205039607143aa8a67242e23a4435869f29d6018c05d8f7d00e25314a208329001a073c125848101e2153c3bf831f09e90a0611c90da84231a1423296fb2a0a188c121420f85ae08441079009087601dc7ff80911eae0a04a6186851a9a0c6c4b690070de64032140cfff02da402c4489006841f083c1088273a91a4022107c21102da070c7ff82730502005c21d807702da3ffc107828b298648943428d1f1a9a1ef42eb831b087e0d5423690f10de643da145c43f05160d342368471112247c4878911711ba0afe3e49834841f10ec0b681c3041e530c91287cf0c221724b7d8f56841f05b47ff820f061109ce1089009002e10ec03b8fff087e09e413994c3244a1a1468f8d4d0e8a1ef42eb85eb338e0bec2358311057e0d561dc935511ba07fc16995fd0da664dc13543119f0e16347c742fba44a175c34294c300ee23fc18d88df07720c42139c16d1ffe10fc1078f57051611b480591f108e2237413985d707723ff2139d86d1c46437411b9048842309cc0b68fff087e0bec1089113220a4f9c104889110ce21ac910911911d22404379968f29d611acb3d911b0c2e12c42be93512219084621b8077087e024410894c3244a1a141aa835f063653ca1afc2791f12345c9f3944310d65b547c343558d0a4894a61843f04f2440c6b08f8527ce0824a21831b10ce4dac88097db08d50a0e2a494ea8423024421f8283061208444488d651ac60d4ea79831f80e210fc1d288ff11fa485c47491f124325104b4794eb2442092435e824b017a081443f9651063d0846141843f222a0844b2c4281a1e6444c863828107710d3688a93a721e90c267c488911f1909ce17d830904e50d0ea79833f80e2011421f83a511fe23f4480921711d221ac90c94412d1e53ac03281ef06b602f4102829b1186223449e861f0b8e21fca7a84eb02b10c2612e900884e73ffc139843f0122400c8058f5723e2623217dcfff087e0bec184988921e50c2603b843f087a530c34283092ece0c4418d846b2cf61664877882121ed0c6e00b804511fa2404afe82d310d6106c23086cd0f0e01940ff831a862302447c04309887a48942eb90ed077202447c298cf320a440217dcfff02da0bec7ff843f06220cfca7988ff11fa237c90b942f06110cfe7ff843f041e0c86a748f8086233ffc21f94e921a10bee87690d308ce36f47c282fb26f221d2139cd3b12da488447f88fd11be09cc188825d087e25b447e88e929d612c490b84670aaa443423080911f16510416995fd027a5222188c43f242e07fc30b8311269643cc21e96fb29861a147c0921905a657f4120878708c20c6e135883d326d0c4687691052d7610f4b42427392da23f490b827306360c4218fc29b09d662d218dc0911eae50bc8054311806e240443588fd11d223fc48b90d921b6434c2fc964f0d4e04442c9970930f109ce139896d11fa485c47f88df08ce0bec1848dbd285e5bd47c04309a69643d217dd1071b7a50bc7c24273a1a25bd4869416d82da3a42108c21129e505b6139816d05f61bbc803421191fa2404474886b333105b67fb816d012209cc7ff806108ce0bec803830904225784a1585d706320c4411d8ffa86333df411d8f7e86130bec184816c8623354c18c43099ffe25b447f843f074a01842338ff9287208ec2758309292508467ff82730122084417d9007087e25b447e88e929d612c447f8045074a119c7c290d3331a19eca1c813d09ca153c880846110fa0c1ea00857a85f705b47fb821127d24022108c2731ffe084417d83070dde1b9488a43079ffe09cc7fb816d0122084417d8045087e0e944b688ff200e52cc6b38f8d060e175c18c8311220e08ecaf090e68633322ccc6835b1a76187402294b312da2404435890510ba1d54012824f041622ac033953b0cad0c4611d943921ce13ac184d9a71fb90c1e139816d00c2) (q (ReplayFast.packedGroup 6 0x21c4434800d027a050405690a7024a666a047c35f00c609e4a48808f012237547b4877b87ee08bcbff97aa8cbb01dc27a8dfe8c2701dc2a2865c86bf018c309835f0ed3012cc689491013237ea1afc61300c61da41af94910e511da603b84f50e83026439dd4911bfd1af60a08ff08c6f01dc27a86368c271cec03197450d7a184c031473b80c6524439d87408e9b1a149cc47418e823daa3a1d439204d1d060498dfe8e7710ec03b84f50122026491298131bc11cc604c8dfc8cbb407c27a901a82db1a140b684652a09133e03184cf0e621bd432e823929221cde04c8dee8e67026471a408f811e37ca398c0630e5b5244393472b8e1e5aba32ec37b201d0b3e33c843f0dca59b448289472f4a543c42f82ce899f018c37a84cf2116026432e8dfe8c6f524404c8e30899f005c37a84cf0c6e1cac04c8df3291a37f2395c0630cbb4f94a32865c8c6f1cac82a86371c011cae21f806301b621c40a09055291a5b1485d44cf8dea018c23383b30bce1c9c04c83fd01c25abc47f88fd11be23a48f883b72a9a133c5934729813237b2393c0991c011c460a08ff28e1f51d4a84427784ee5b0a380d6b52aa91bd62f38467013236f46ea4447b08a23fa18dc7d5306909f621d87d5025e676a00bc063063609f437a84470e1e1c44393801728760e2e11c8efa802f012c00583070e4e005c194c2391df9005e194824108c2140c1c587f304f21ca43808033045e0fdcbff80168717119c2e095e52d0d0ca61949218802f08bc13586d707360e2c3149417002e0ae2380d4910e011ca6356850e860f119ca1d9687060e3aea393c04b0016119c756943b2d0e3b9c47e872388c2140c90b88e912e248642a185c10482185c90847118dea111c18d827d0e221c7611c8e948e233bb41bd8eda809f013c2bd470f863609f47728bbf088f1bd4025831b04fa018c79d8f4929225a6c6e78f1900660fdc387943b2d0e220cb388f4311fa3afc09e84610a0657f420a959d088e0f0a387cf3b1e9e5a1c381c8fd242e50bc77f46f5863609f4738809300c61bd418d827d292236fc380c2391b811bf677682391e011bd618d827d00c61bd474446fb8162034a37ad4910126373a371d9a72021023e0478f5e8d5b179435646bd81263d62333d42f2065111e2f6827908ce111c230868d25a205dca01427d813209f22f3d49100c509f603185e70cce1af4a488ded04fa37cc37a86e28def08f471946f5b34e08f411c8e328dc7012c00582391c091b4ec01891d265d09f66f68e510da601fc13e46d3b34e4114366c2371c811af603186b9a9221ad235bc7ab25ad1ad60488dd4879b1d543ab83cc8d671244585469d81223d62341c7f3104210949b68577096204f4a759293288119b62309507259d179e03185e72c7623fc46f94911bda48bc6ff460b8d0621fa06cc045291e5a3c03280d90771179e031860b0bce5552326c21322490b3e025966d0dca23f4a629217059e51022f3c8ff11be52449178e608637018c336831b0132024c2f38e870d3a3c5c21a86b30c9a3d2a359c09301323a1cb43869391fa485c349469d80c658ecb2b88fe8bcf024c04c806327b65d9c73e85e70d0a5a1c32388fc8bcf4f6c04980991cfa3c6cb4388fd242e179a349d42f1df90c6e336831b30e2018a2f3d42f1de50c6e031827900ee10f42f38091244a175c34e831b0d5a33046f186932886012cc688e648d3b10f491294c30e8a175c13c80910d0a01dc031825d0bd6198c356869d1c9a50ec6ee45e780c6179c357d4911bf91a4ea488e4e8bcf10fc03197670d2600dc2fc82dd28fe1a9c08884910bcd1a4e04894910d26394a1e8c90110d601149dc83d0863710f491285d70d5a530c3a2879b04f2024434280772c761a7418d88ff05ba17c448b81110cc659cc7e546adad6a58ea34ec43d2986024434280772c760c6c7af46939bba10fca3588fd242e50bc71a466d80c6199c04c80931d06012c30f8f3d0cd7555447e9217187d0f4647f88fd11be23a41dc933707a119762d081e70cba11ca333c63d00c5187e34286671d06187cc6888fd1e6e60cc16685a51e7d199eb7d8617053216942c78f3f2e0a3cda331c461093a17d232ed1f110cd1936a1d88831e82151c75e4647a87657f42308f148c83180ccbb463f91fa11ca31ed4911bf118de9ed90868c47188c94b461f80966344afe84611e6d184ea488dec85b3240443583b3008a4ee416c460ba92238b22fac4612a0a48a421145e78f3651622e3c1cd1831171673b804b31a257f42308ee68b870ee41db8737092e17122c5c07328ad0ec602583b0860f23f4230921711d25104aa6813d09624f2c2128307255915fe21993950c0e1284a3e86ad0f7a078a2b4c7bf2985013e3f985c112e1005e00b804e8abf005c6444533802e14ca066c017019907ce00b81f28ab7005ccab4555802e54722a8c01732e9030600b80c08a97005c9154549802e63d22a3c01727dd145600b855e89eb005c68f44d7802e4d32269c017119d134600b93c48997005c36644c5802e56aa252c0172571127600b94de8937005ca5e447f802e489a224c0172809111e00b92228857005c9034423802e10aa016c017005910863f985b8883332548844411816656ea1e2d2172939018e0318e908763091c3408448875f0444a5343ad89320ed21d5c43b024a) (ReplayFast.packedGroup 6 0x1dd4194867303fa55cc37d82b8899f2cbc09d92631d41102e11480310cde5f8c597813b2756554408343298eb6006c02887fd06da5ee475d42d986e6512a15ec0931ce1005e00682c50016005c233807f0155036623085032805005e00682c500163a8c0318187087e51ac00682c5001639c40068063058a002c0c3801701b2180447e88e911fe245c2cd843f074a119c111825b057a185cb478dc100ea19eca7a858b1b9636ec0b5930d23ed0af612d82230c024ce433784152fc654d4359949281b3240443588fd11d223fc0e18db911be166c35880d91d31005e00682c5001639c448088f911fa23a403181870b360034162800b0d62070c11182bd1b9e5a3c20586171e324ce430084150cde54d43b08016830f0034162800b1d3d005e06d99b88017026431e8063099e184c35881c304f20b6400b818700c6012c005823b1fde669c8214187887e51ac47f88fd1202237c474886b20a2166c06c8dfc802f00d403b843f0446061c11d96870652088c01a843f074a23fc47e890111be50e490b88e910d6139490c9441048204f413580172072048c085810906565ce200bc59b0d62070c35b80d9002d0ca6b1d82230096002c2cd86b1038623fc48288fd1202237c487921711d221ac90c824104d60dd419497dd0d2642ac70486f10f4620d43f182d28d27166c0e180d91bd10ca6480886b11fa23a447f88df1c0e036484f42d9a062184c31e84cf006a01dc21f806304f2088c16c8187886e1804aae8d37290e1854248818703c651ac349826b090a23f426582d285b318f403184cf0c26012c00581c30d6e1c0416c86d3204e166c358963b1bde40bc47e8901319e0ca2380d45f1fc11ade20a840f299a58ea16cc0631c66452416c963a8c2718f4267806301321adc0488f6905ba0444048859b087e1804aae849128d6516447f87ab122e3d7428e86128d6f0244b1d81c30d62166c47f88fd1202237c474886b1baa03647af4693887e51ac47f89170b362c2c00b843f28d623fc48b859b0a3a37a231ec063013218f2335d7e1209919760488f64899f133c04c86af00c5133ead3874100c51256280868d0845102eb1d890110d623f447488ff11be166c06c42c5801a018c26782c5081639c424a8ea70b3656cc47e92170cb9125679e837b1df1102e031840b092a10dc335804b20ea166c00590870dca56cc47f88fd122e299c90b942f2132517c333914c8cd710dc21f83a51faa3f1437287e70b36575c7bc88ff28be245c5338fa70ccf051c9558b0a892b3da4843809920a20b3c6fe440b887e018c2338495086e1804c6095350922199c025840b0b36002ca3588ff11fa245c90b8b0b24320904335837b04464f84a498111334e5f74a19909c8cd73fcccd390468ccf180421b95350922630421f806308ce3d942cd946b11fe245c585851d2926184ecd38f54892b0f1424a859b0e5a56cc47e9217285e409c2cd95b311fa485ca1782cf0e6d179ea488e00892b0f14205d07906f640b21e2cf652ece3d7a162c00d099e0b14031840b078a3ce47a58e870d2658ea205cf4f1e763a24381963a878b003426782c5087e018c2b3840b1ce2246c114958d1a46588c10b81bf0c7219bc9d8884728d609ac1e288fc8817018c79e866b1d050b1603182c50bce102c3099084881710fc205946b11fa485c24a908a8bcf0b142f391df0c274eb404c84670805179e83b840b8c0200d49f1958d1a46088c9e692852dd26454c1242c58bce102c3988063058a422cb1d88fd242e12563338f6a8817179c20580991cbd102e03182c523c63f1caaa88fd242e50bc8b142c588ce026416243f78d4e1f0c9e8432991d221ac06c41478f56102c35b4017a8be37c2006c063002e023c3098147001a0ca480e400d80c6005c0478613028e003424a83f71ce2191ea1d8ea087ef018c2d0843f08d623f490b84f708c23a64219891b00660fdc1e1864719865fe4968464784f24bdc540852f152e1a6c54642b7856e0ac40b892d0892b023c24a45c5827a1f8c2ac4495b0ea018a0a3cea3001a09e42338147092a17145d9864727b63a24a1d8f428c8f372ca1d8db68b8b3c54a1d8e7c892b1254a488ea527b636e224acf191cfa10e434282cd0a8e191c78e8eb3111e0504af78f05022660f20a3c2111d4902be2ab86772eb90036aaa88ff11be5cfc751955511fa524435882790b8a1dec738955511fe237c1db84950e0223f447492170b4210fc1d28071009663aca849219028e150c0a481ef129e24dc49e80af115e00340dd824e8ef701fc049877a8b8b3bac6df8685012617123bdcdcf042236da3b4cdcf1b6e01e427a473386f63a5237ac2391cf1184e309808f00c65abc47e92171d4e1976a178e948c27023c73884cf88ce36f21d5c5a50b1e3d1a1afc5d11ea5023e00b8063099e023c3b486f4815b0264726408f86be018c13c84f708c2023c05683ab0c2600dca9e96af11fa485c47495092882553409e84b10af62cbcb94865d0ef63fba32ec467047a524a309d49104721cca1d5d013006e54f4808823b201d02b603b84f506be09e405690530cba1dec84240ad80c60d7c0478613087601dc24d868d08c213d427b843f04f2119c03080ad006e54f406d81e710e2219c09e814112e24b4429697ab2ab2100c99e83ab1fe102b60258071074a455c06d81e70376)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x133cad4869d81223d7a267d63311fe237c377843f074a1a742ee83b5075a133a34ec3cb013a018cb1988fd11d257442f39027047640e4a2f840f082a57f2267d5a9204d125604c8495015a0f2c04e8017058a10fc1e5809d00c6166c23588fd11d202442678f6b27d21bfa267c43f07960274031859b08d623f447492170c7632f423398030096020caa695d1027a12c4c3b843728be01dc6a2908b20fe140c16784610af650ac5979319016a043a24ac099086e02b423383cb013a018c00b9633058a23fca2f891714ce133ca4942c789ce1604ae695b8815b0b1c056865c858f02b406c82c7013210fc1e5809d00c651ac480886b27ce1ad2163c0ad0d3903661e5809d001502b604783cb013a018c00582c701b202b424a843d0da61c9c35b46d38796027400582c701b2018c0568495087a012c047854731a241ca24ac495231d1ab621e8546815b012ca59872d087e51ac47f88df009652ccc68808f0d5a52449bd9053087a151c05646ad80966344047901f087a1ab206cc3cb013a002c06c86d30dc61c9e83c88910d251b8e06c8437011e1b8c39387298a8e41ca393c2c701b241da371c3cb013a635403146d381b2406235bc04b31a252cc89f85472285036616383cb013a002c031804b011e10fcb38946b31a252cc47e88e92a9a524439383cb00c604f4258949108ce10dc06c80990a8e37ea06cc0d920fd1ab6810901f0a8e406a163c3cb013a002c03186ef058e1adc35690192e864132356c7290d5a02646f946b787960274005804b0dde64342588063331a04f4a5998d1011e119c35b86e30da6450a371c23920591b4e06c913e8d6f023ccd3963311fe299c48b84cf202208e481242c787960274005963311fe299c48b8063011e10fc03094672b521adc80984cf0dc503de39091f30c0266d41e4408f811e03dc23a95e1058e1abe7f1823b1fc103de04782c71fbe08e47f0408f8da60b1c07b808f008a52cc7f9408f858e3fc404783cb013a018c1638475087601dc23384f50d5e48942eb8fed2e063f92047c3cb013a1b4c163808f0e563f7c4488ff28e570b1c7f882c708ea1a14af78fdf1fc608dc7f046d3813237a4163c475058e1b4c3a1877b0e5657843d6c0910f033d7411d8f5a8ef705ec1e5808f2c66519c47e92172a121a723a1c6b90e571cac3694737847637ba163c2c701ee1b4c23a956f0e6e02447b54737887e54244398875242e221443588ed11fa4f9cae8818b203e422c84695e10612411481980f920fd0b1e04c80f70da632f423a846707960b1c35780910e6e3d646ea889127ce3db44358d4d1202062c7b747378796119c35780990c7610eca848875242e21ac47688fd2ba2062c39b87c91a9a100c3558d4928fa55e239bce0327ce408a163c09901ee1b4c23a82c70e6e1d06048873b9baa52d47b64737887601dc04884f5244a3d7cc098f66858f119c07b863b01320f2c1ff86d302f611d421d80772a1221d490b886b11da23f4ae8818b058e316470042c780fe13d434294c31a9a57bc0b9924b206e2de484140f78da605ec23a846707960034163809901ee1abe04c948d26750b1e23a86d301321cec23383cb02f6003404c82c70d5d1b4e1e581bf813a018a07bc4752bc2411401b82790796018c21d80771fe242146a281bf0c020f242d080f725ee41fa23ac099079602740058063058a11d4b1988fd242e02447b295091fd511d61628feb079602740058475058a119c369863b079661dc83b46d3879602740058063058a37e480c93e701221b4c43346fb9bf252d483c46b79bf2519c80c4475858a1adc82642c5887e0e941e584750df60274031800b013251ac47f80910e6e3fc47f080750cf650e4a7a84e50dde10fca3588fd11d2485c47f8a670c76119c1e58de91eaa3fb402294b529d659c416284b1027a11842bd87f328563fd42eb97c68e6f0274048843f0796018ca3588ff08ea0e9427588831ed61cc6a1c8f5a8e1f268c6ed46fb88ea1adc1e5809d00c63f94275843f28d61bec47f44758796026423a809d00c652446f44475887a10fc1d283cb00e613ac387809d05ba018c088859b08ea51aa37fc6ff1ba91c3e35b83cb013a024403188831ebd04a609482dc8e07166c03147018252593a37dc3a50e86414a16bc2d72cf51ade1e5809d00c6002c35b8feb0cba542443a921710d623b447e8c590d251b4e90b95091ec91ade1e5809d0016018c21f946b28aa1adc35cc0990d691ade44180991bd11ace34298cf2ca51a4e04c8df88ce710fcbc3463d8f92513c9eb46139f623774a338f90899f166c3778666892b012ca5991e322824decc8298cf23b10eb653383ac881710fc1e5800b00c651aca2a8dfe875b19ecb549438870f17741d6428f88c20a3a1bdc2cd059e1f6a194c413081e1ff40b2857a860f59acb3d42cf88c212520fec50108450786a878f96837f00d4af081fd0c02088c69b81e1322a4eac0df9816858b3db4a848ff283fb578401a806308ce577c16381fd0d720b14813823b20710b1616282cf06f659b43878fe0859f390c11d8e46858b0b3c81a823b208d07f639d8062830f099c42a400b802e018c0c3800d058a002c75182bd2d0e0af447e9217288204f490c8241087e600c4748981045247cc13c954d0a8612c430b86d70eb60c1c20585ff099e09acbee8387071a) (ReplayFast.packedGroup 6 0x4dea1a1c07906420f2c233800d0c76100c00b80251b92374430d86e92d96248c6e18dcb08c613dc9df86870c6231ea190c025057a0c84006801706863cf428b86f31e7e0b349638f368a2f1a1402580172a2a3cdc16684611e7e57f42cf863e864310e4006801707960c8434295ef0a9a1bcc05180630b4216bc27a8547059a118476090491e064ea40a082e7165e1fe4527851713c916be1e580a300c650ec37d454d86421a141e5804b002e545405180630b4211cc47e8471abfa0f462308ea0863f10e43e4874d0b6a0c7a190c00d002e0c843748ea68643003400b83cb0146018c2d0847311fa23a4ae88ea6863f180c2f883bb2b250af600b82bc804b009435a420788c215ec21286de809b16bc1a940258642003400b86ef2c66177c48288fd10ba23a411c8207009a0092126cdd101263a2a026d63311fa23a4482894711fe299c377843f0c36574433c94b3063e5f249ec86e10d8601343cf835d0fd62cfc126432186421ad21cec8db058204f4258989f28810d0e02594b300190c860068321001a1bbc2ef96330472241442e820711fa23a400b8025868664342a187570c3a336c01243438472005c6e08239002e024c73c4207840e1d9c32b4321ac66241442e894711fe299c47e85df0dde10fc30d89230cf252ccbe486e126661b0c000823d0eca1d8c3c1835d16521faa18fd63311fa23a448289470dde10fc30d867929664f54361854d0001013e474954d0962485ca20813d08c2013a184c7a111e909de21f887311d623fcc8141a5886a1f242da971d289e06920e7c4a1283a1fbc4268853073a1dda078c6851a9a57bc824400d899e102c3718061079600340bd843f08ce1bfc0e783b301e209dc184831f0f620ff4c6784610d0a0f441db95fd3066219c26c9690863f0f2c00686e30dfe073c0788277063e0c2600b843f06420ecc0308017087e119c1e583fd06120f441a142778766018421f8467079609dc3d7969107fa0f44c19896d23e22374b3e427781e209dc00b833f887e0c8604a866a84ef011419082770f5e5662190c3b300c2005c21f846707960ff41e88471067e0c262d583b30f920e7c2e888572532058c73840f1802e10fc184875501e25d22184c321002e10fc2d5875501e23d3c18483530e5b60147a84343ab3e0cfe04a8e8c8643005ca878ea4839f1bfc37183cb001a05ec3a181cf06420c7c19f825d0f610cfe00b843f19ca33847898f1b067e0b3423585991e390c860e7874300e21bfc37183cb001a05ec00b843f063e1cb43e383432b3e1bc41904343802e10fc6878d1106863cfa3e3c3cb001a05ec3718743039e1bfc18f8017087e16bc3d8835311fa53cc74f47b1802e10fc6848d0b06863cf21a9c46131c10c7e2d584f7002e10fc18f8ea92b3e23f44b884611d4d0c7e00b843f06123a9a0e7c7430dfe1b8c1e5800d02f61ec43e383530bf201c40228017087e0e943ef88fd242e073ca178ef919ba0c7a3efd4f308e23be479f82372af63c221a9c017087e339467083531e251f1e00b87bbad8e1ece74b82371d291ec63a180170e663a923d7c86710d647c4c3d477b905e30323aac095002e1bd47444743879600343a0c017012a39c239dc0951cf90c861908f3a8e5b01c40228017074a34ec4b6875511fa0c840e7822d1e751cae27e93eb0a5e004c1e44729808a005c90b82d328824e7c933813d2e4e3aca141d21711d20a0ca2047278dca1bac7a846ff8dc6005cc618ea08a9f153cb9746fb802e3a82371c0171b720f2c051800c8da7005c73846b98796025403146b7a9d23cda35ac0171d491ab63f1944a8d3b53a479e466ba9d23a0a32ec0171d5118de3db884e8c27005c75345e78de2615a2a9c4b10aa5133e00b8ea2892b4f1c7a1440b802e3a4a107c6851a4906664b28d2481b3302cac3933c811f175c1e340299b72005e00b8029006a083a014c029011e0f2c04e800d01321d02014c08f00520f2c04e800d0132012ca598e01009652cc9d39020811f133c24a80170876024406c808f0c6e3daa047c0d9002e133c0478091092a1a548228fa1046e3e6a06cc029002e0f2c267809d001a023c27e8063092a10ec04c804b31a2066431b80d9274e4dec7338461331106661e584cf013a003403180290096634404780170132125434a80d9274e37fa014c0910332005c20584cf092a0f2c04e800d0132023c014873a8333005c20584cf092a0f2c04e800d0876026404780290122184c31b8694805313f404c83cb00fe179c32e8875288204f408480132c9e06640148e508cbb23b4ae890548bcf10ec2f390530c6f1f54a6145e78d2a414a267c017024a023a24ac43f0796027400695a90796027400686910816125404c80910c25125600b808f09fa663409e81090026669223ac4fd26cd102e00b8037041f577c04740f788ca083c07b8402858b14bc57d40d9802e18dc8a2401781320b1423a80170796036404e806320ee10f432e804b31a21ca437d42c587960274005843f2b5202641e5809d00161bbc00b82c50cd6392a162c475334e005c056d03f047640b200bc099092a10fc1e580ad013a018c00b859b08d60b1447e921711d2133c2059455087a1ae4c0195d11bf6151c2f344cf8d3a10fc2cd846b11fa23a490b98032ba2179c82986ad209d02b624a80ad087e0f2c04e8017058a)) (q (ReplayFast.packedGroup 6 0x484402785c10a0621f475f867b1d5d02f605e8065009600a400b861e817b00a421f946b11fa019402598d10d0a005c2384065802e39c40149491002e61a2026c6ef0de63d42022c7a90bb61a7a014c01702be01941648029008a25b4378804d073a3aa2026c2cd0df5011601482c9059a0c82014c2c9059a00a4032815f002e10fc022896d08d609dc378857d009a5a1c79f404d88c21a0a022c2c9059a01940af86b10796018c00b890511fa243c90b88e924325104aa68543048207bc09e835b017a12c43ab86171d42013410387e303da3a7c47e815f08c20e940148045087e019416488e92a9a12c433d887d0afa150c30b921724320904a20813d040e1f8c1e58063009a02f41ad81ef120a243c47f8a67059a1ac400b858b02b2223449c8ea90de21e8c41994d90d3d07b677c8cdb1e06093c2c986f10f4607b4455431192ba0e7c12282c111b65d540b0876f2fea5b4c314921085a71bc475442cda58e0b261e5874100c509de00b96871e6d07b6419883505920a6a032c15f0796018c00b843f067e09dc014806503da0b347a1846109ee16ac1ce89710e5907b634284391a9a4894a6186b30bae1ef41aa4065805209dc0af86b1002e07b46818d051dfe3cec032967b30663d0c2cc82d31ea107b60148277067e057c00b843f0d0a07b435b8461319e57f41db886711fa5a4426c983283db00940af8685005209dc0e181ed067e012c1e58063002e64141dc85d7270e1a9cafe93a910ce23f4a81934f2cf660cc0ff8f390b1a3cfc1cf88392f2609aa169c33f02be0f2c031804d062100a61e5802900c509de00b833f04ee0d7c7528061328a057c1e58063004a005c23393e90d0a10e46a69377244a530c78e8f1707fe18142f987bd0de62a342fa8f150e5223f436e42cda58e0cfa13bc33f002e0d7c752815f004a005c21f93e90d0a3c4c13b8f15059a11842cc95fd29d909de00b8ce70d0a012c0388025087e0e9413b858109ce59ec47e921705a657f4a20939f081e106cb5f9387027a3acca53878704f60444084435f82be0f2c0318025002e3a949f480a31b850cfe0af83cb00c600940e1801707621a141af8095014636dc0f6833f087235349bb8e8d0de63a1a19fc017004a0f2c031815f07620cfc1af4065887e515403243b18796018c00b80951d110d7e9f4873a86a73a3c0a88ea0868710e43a6432182be0f2c031801711fa485c47494412a9a04f425893311d410a6624c950c83fb1fe49d4406580ea011401281c3087e0e9447f890111be0d0c0fe886b076e0ee414c8065093e125c9b7430789d65e0a0afc0171d4e057c5c686b5002e1ccc369428389424e520afc6130d721a4465e80250386005c21f82830bf6057c21c830700c20c84ac6822330da1f3c9d7948706a60d7c0f686eb23e23c0c46e942f076e21d424888ed24a652aa1afc0250bf6005c23383cb1de63c7437597e507610d4e01281c3002e39f474686eb03d90c8601285fb197a00e411194870afd0c1e01285fb002e10fcb58986d1b6e37046e9942f0dd657620afc025050617ec34883cb00c6070c1908029270e0ba41a987af02be5a440f691f111ba23f4bd783b682bf01c400b843f074a3c4c779942f0d0221cc43a9217060e162c47688fd1e2a3acca75954b02be5df21a9c2830d720c841e24029814600a2190c0250bf60f2c21a80391a46088c9bb99150d0e18e433793b12af64eaa141c6b90796018c012801708ce0a0c1908061267652d47438f170f5e5dacb488ba92a961364a264321802e0c840518dcc8643005c05192db1b6d0a0e35c83cb00c6009400b843f08ce028c1418403296a4eb479c94e91e2d0a0e00b8db725b637320fec07511be0d0c1db85c30a1a21fa0b1c68903f902be2c788f709e205140579700804b102c006c00d002e10fc1e5802528ce22449f3886710d6485c474890129d612c40b19441027a0a0c1af83531e9e3d0c79d839d26620c821a9c283001a00949f38867242e058c90c8241087e23a4acb8617002e0d4c34283d10db10d4e006802527ce21ac4808891002e12541a98f52892b005c006802527ce21a446f937b11223c6c21a82831e8a0d7c79e8867242e058ca20813d087e23a4a7584b10b521f2495686aa86bf0034012966527cd0a0e006802527ce219c0b1843f10d62404141846a82c70094006843f27ce219c47494eb0962565c30b886b1202519c022801702c65984a79835306be5bec24a8f3b05823d421afce851d060b0474643538de64b4a190c06303163d4215ecf4709ea3cfa0b1c00d004a4f9c43488df26f610fc43388e929d612c4435890128ce32f4448801707963d3c6868e8b00f23c6cb3094f31e8a3cf427b846302c6534c031947d03160d7a012c017087e0094190859308d623f41a98685057a4b1c2384353801a0c8421f859308d623f447482bd2ba2184a1a1c4e90c150af615e8028859b3c541668f1c86430094006863b002e119c1e583211b92100c1a184b51ba20d4c6e184fb1b9613d416680111ba666fc3b28a9289f74b1c1a14353802e0c841a184b51ba2012c006937b0a2e19cc46e857d06a6372a25ac00d002e186c37483b11b810d0e19083cb08ce003431d8403002e00946e4843919721a4465e8db70686152c3b484fb09f2372c2608587096a317c29285171b8650741e0451796a2) (q (ReplayFast.packedGroup 6 0x11d6164850909125dba238ce871cee39f47428e8d0bc25ad436e44498e7e1dda205d76f05710586b4d8f3880b7117434295050e72058425f862d0da2016c2bd802108265c743e88320863f653c74641cf86860c7c2da87c90c06073caf343fda4761b5a1e8c58109ce4bf4adc43cd888211147da435f84f60d7a1e2c3932af61f2c0eb96bf0d0a55ec3e58c5d06920d043f796da87631a1423087d908450e96b6e971e819b1a1436c944b03ea1fd4066920e873b033415c405180a202cc016435f8872048423a40bd872e16da032c7cb25d9012e342800b328a02f403b8091087a4894a61874506be569c04e80350be60194a9e866300950d7e05e843d012201dc005868506be019404e95ef0936012e34a903d1ec6002c025435f86be002c05e80911ec50d7e05e843d298601dc9128745328a1a142f5866304ba026400583cb07fa0d7caf798a1013a16e4253859516e6315a1afc0bd087a530c03b92250e8a651434285eb0cc6097404c800b06be0e741af80bd087a530c03b92250e8a651434285eb0cc60e942dc800b207a02641e5825d07fa0a4c25380e13062315c6098b1f062e30dcb1684dd18b50e96005903d017a10f4a618077244a1d14ca286850bd6198c04e86950097012c4398885200241a47f480f920550e768758e4926a64602025d441067e002c02590fc822f045c75b437b859e4a2c912435590562e021a6c43905261d3c3e78540867f052c93f42bd91ee0af2190c2cf0be90af6232813d01161ab42ab4065801641ac19f806500160c841aa93e9086a002c80b92250016400400583cb086a01fc69c8e9d069a01dc01b846105790d366fb994b20d1012e025800b27e65424858433fb28a0194005832120d60d3419f835f80160d5604e8e9c867f002c74e8077087a4894a6185d70e8a0dec19f904a869b02f404e800b069a412c0059017274e37da1a6c68500163a7403b843d0ad2489482585d70c0a17cc2fa833fa0d237dc8aa90008643002c04c8e9c861310d491242d397fa30044178bfa859b5b6414b42c98a12174c246802c857b1a14a218c9108450a5e98985090e1a184213bd7a7279d081e989842283df01ac59941ed826e2e8a052c515014907a641d94c0831701eca0f842281ef2d845ae864916c502f60058e9c815f50f475f4065971a002c73880a11ec50136156923b14e500a637791e0804b1c84ca2860726760a0c111988726e1005e111826b072602aa005c01708ce00a40bd806500fe02ac0328017009a1ccc0058025002e02bcb588ea4815f0134032804b2966133a040c4392d59013e11d8e78809b184c01480170102012c0f780bd0102002c012804f0e4200e4014817b04f2005c1e584f7009a47cc3009559094214641698461009610fc23694c511fa090490b88e9288255342a1813d0962185c9689305040d013602680171a0202f4040800b004a013c390802902f609e421f839d1e9a179c47e921711d25424aa68ebd09620af2040c0171ce2002c012804f0102005c014817b04f20f2c233862104ed020600b8025005205ec13c800b009a013c219803908ce0f2c7438d0100f2024c07b404f809e00a400b8065009607ba027c04f00ca002c1ce86b501021bc432e4081804a013c230806500160e7435a804b00e213dc2a2804d0052005c21f83a508da53140f488ff11fa09042be921711d25104a84954d0a8604f42588617040e1f8c26782232bfa19dc43f80811d6631dc012822323e610fc23688fd242e510409e97e7024e17fc1a64081887e11b447e88e9079a241448788ff11be0134358800b0a16197449d8481106a20dc3d0879d117e0a5c26683b4809b00a400b80af009607bc00581ed004a1c84057804b009e142c014817b04f2005c21f83a50a8a13dc1ce8461009a062cb19998d298a64340f4808111fe241409e8141048212c43ab857d0c2e186448792d1040e1f8c15e8ccd1d823abc3b284b3287220cc3bf8309117d0af627b84330579062e00580af073a13dc0f68433004a1c84027802902f609e400b8d071ea2062c47e921711d25424aa68ebf09620af603d844925ee561a0f7d8d11d4107b602781ef0d6902be3698025009e002c01480170126096c0f682bd059202bc0afce9704763a52057d63311fa002c012872108ca01e4014817b04f2005c21f83a5079636e4632861719963a84057815f1d1d0b26219803900f205ec13c84670796341c07b42bd809e024c15e81ef887e005c0f742bd8052005c21f8f191e86373ca2a954e83db005c014817b04f2002c0f68093004a119c1e58277999601e4219803901ed07b60498017087e07b40f7d5a91d3107b60058029002e52443b4415f89fa049ca69868b25de66d405a848f282a042205ec6b5009f002c01280170872013c2b39224809f013c02586850016142c0148017017a1bcc6a698d1057a107c68d40bd8c76013c025800b0052009400b84670796626c9f48ea109ea0fec546404f801610e4014817b04f2009400b9225298618142f987bd338e39c2005c04f00ca012c1e5802902f6002c00b94b31d4d013e032804b079600a40bd800b002e119c05e98d1009e3cec79b9633331a23f40a087231d71013e01480650096005cc688ea1005205ec032843f28d623f447485430c2e55342589217243209040258883002e02f423383a508c2) (ReplayFast.packedGroup 6 0x13167d58fad332e0a0224fccbd00ee11743429505087a4f7cb8e849d0d521d143ed83b10bae0ecc24f82970a124edc31389790912121412c99cb0cca0f940f4803d12aa42ba24fc43d0d0a1aa42eb83b911ba485c65e807708ba54149ef971d093a1d143ed83b1012214149d2928b0b921b64120849f1a5212d67cf82371f49127e1dc88e324621e6c140907d274e3d9a24ac45d04b612d48dc944b06e6530215ec03d07c9084640485b6840b4e949ef40fd81fa3a72100c62d0da9073eca284fa81fb3a4c102849f040232f4342845d1712073cc5782110c4e672c53987e3098a006401183e5096265c428b82bd1e0a3c5473e8eb31de6110417380fc857b189c22e8cbd33961a1453984c500320f9425880230fc64edc1208b890a2e14642208495007e0af224ac4411ce613c42c384948a3365fc74244b3807e39c20e7c54b0a9a1464100817d08ba1a14a82997108822e2465e8ea30412154c0e785670dba240443595030965159e74698f11d81073e1a186030be24c24c038011039e02aa2a9ce7d31e23aca2a6c5190402152c5c499710a9a3af4a7b8e868a97080465e817d09f514662a5820102fa32f4cb88553041212cc222803f2a06219c90b8085048214647504553b2e23c2c11b8efc8a9b08242f093550965152e100807909ea3a82292c25d22cd071e7da81c72369131634295050872108c26295230685146628c84f50032008427b845d0d0a541421c944b0db21fe4316848f0f9e180c3a584050a7215848ff451989ea008c00c802108ba1a14a8284390d4a1f3c3de98b9091f13dc39284bb23fe123c25084048a2f11743429505276e189c12c99cb0e720f943fc821d2fea12ec945866f0c461db2286cfad315e3f2a27dc45d0d0a54145c4843900f25bec12d96cd096a152c04a862d2372512c27c84d127460dcc30184e982ea033ccb7420184023a4a25ac45d09691376220929108d512d612d854b237215b4a2544978ade65ba16fc2df2af91256a63846a891b15bc1f242bdaa5a485ca9842019d3e125427385810882080424f82bd00b21174b3d88fd11ee3a8c313848d3395125624f82bd040205f403c845d0d0a096cb6686db23723d042b6856f277e65ba246c55307c9080615e849f02fa0814104807908ba1a1412d8095040246e436d848d0c761014ab084b10ade3b44c2a97571e2912361b9813d086a4efc2b6931b1da26154afa904102322c6a15ec49f08ba32f43429505040a123424a8497057a5a6c7428e87255e189c3358e790482095412c99cb0e7210249a5859309322b9c0dd87f30572239428d81111d1a22943cd87a7046a39ec172838d06890af69d3937b1d0a239c470886f12022d14abb8e8d057a0194259ce79046e39ea24bc205093e1234b7884958d0a39f4222803f092a3c5424b8f17255e090468a4497807e596491686f310ce3c7490b987d041d125601f84450d0a09bc78b92af04824d5c042448d840a127c24698af1d4512367388209088a598ca8142bd81b639d2102c17d1b71080627385810882096c137803d2cf647dc15e88fc838f00fc916415782a21604a3b4155874600fc03885812cf651dc47f890102aa055c46f886b076e0ee4a818497040a08040e3946284df09bc916417d812605f20f6c14102963fb20bec0991d3a0264738817d096607b45c494d50146123427a84b51d4665c422284951d5a3b74b148edb02260b9cb5788ff11fa221490b80f5000651b225acec31d8a65c411b8ec6891b05f425981ed29aa028c24684b51e8265c45c48ebd2c92256cc6944b5814612cca6a81ed171205f4246997109ba3b9c75684b51db9137622285e12e065aec3798d4d1e8d12367618ed31da24dec47089010dba353476c417d896607b40be8cbd0146123476f8ef3046e65c4782448d88ba2e2427b82b70872596cb4b84a3094217c439287bd298505f605184b303da2e240b9848d09ba2e24274817d1d66044c782417d8872014cb2d83eb0b9a12848ff980723ea27ac0be899489d32e242748eb31e2a12d478244e997121734c0383eb026226fa246c0a31d2107b673884b329aa07b4246969b1dca125479c448d891a137665e85171d3112360f684b3014612342748f13197a168426e44e9814612cc65e81ed091a166c74c84dd88ba014c34284350066596cb4b83eb312617c48ff99bb1d6204dc0bb8bdb139a17043db94c2891b12340f684b3014616e4b8884dd1e2512360f684b3014616e42cd84452d0e23fc47e8907122e23dc44b84dd1e0a3c5408c814b091a4e0226ec3eb150214320f6c0a309f612cc0518519096613a40518cbd08ba1a147648cd5086a5a5c1f584dd03da510a274c0a30966535427485252186440cba691008a4b5a6c27445178a2e12ca274c0a309661464274451788ba014c21a965b2d2e0fac2f891ff3376145a28cccbd00a63b2466a84352cb65a5c1f585f123fe145e2b4817689d3028c2748ec28a1b117434284352cb65a5c32093be89d3028c27484fbad363b3a274ccbd09661174051868509d23ac49e484dd1d9113a625980a309f613a486f44fb88ba014c01983eb258247fca0b854907d632f422e86852a0a137409b89be89d308dc86844dd886a062cb4b44cf8b4a163c8dd44b58226256cc6344b38132127e0258e9a892b1684c06448da81e1612240d8592029)))) (q (q (ReplayFast.packedGroup 6 0x46e41b9933f012a1a14a82994502d64cac10f826b07360d642de94c1023a22d409d810716ea055e8ee8418823b096c8dc845d28960dcc0b594c1012a4124083c8b502762e92052c11d0096029482c40fd81ca0a7c1b0925b069103961a3834505a2496a052c0fd014a0316ca28156814b03f403b843d27be11740be8685018a189cce58a73020e6284912854b171e02942fb837b09fe4d8c25480e50cca2cca083c11d207a03f403b843d27be0314c5784e5298665143cd8107022205fc89d8521226105fecd08521046e456a062c17d023a03146fb416d979a0c5c5e440c5823a405c07e99450122047406282430aa605fc82593a720d5031607e9945012201dc21e845d2986127491293df023a1a1481e81bf02da142414b8489090a00dc04e957908ea0f5c2dc86d90daa09949c580c50502113c19f895510e10a0611b915c818b03147de416d81fa65140df811d012210f491294c30e8a1174342950500ee4f7c9d2941f0c5a1b640bf803f048205b4227808510ea21ac01f922d20d505fe08e8f6282db3eec8c093a7239104760be817f009637d4025817f023a03f414086852bde32f40b6807709ea027434a80631a9a133c2928f61067e51da140c04b02fe405408e997102fa012c07e811d02fe01dc27a809d01221a540318d4d099e0b5c82f82090a4a56d47b040f9aa9e221c07c417f81fa32f408e815780ee10f49ef845d09ea1a14a6195051a9a4c8c31698ac823b012c0ab90150a32055c07e811d00ee10f49ef84e5197a0274a6182430ace1e6c007964f022205fc80c411d82ae012c08e9014838f1e5c17c411d997a03f40df811d02fa055c6f6411d81fa01dc21e93df09ca11740ab8cbd0d0a04749db86270a960904a828281020e530cbec81110f36122428283e5013a00f40e38f97256e424cc87913e838f071c28f89152462485c481952d1f310a0603b843d27be01641d8849e823b047407e82dd08ba0c2421e8cbd0d0a0274a82818b0269071e2c0859b2189047607e815700ee10f49ef84e5197a02440839225298604442eb82cd0f3604740bf9133227e5c0c861417f9fee63b47ac415782fa012c1e68df5079a03f465e8157038e0dec21e868500ee118421184e50a8e05f4025809d01224894a61854d18ba018c3e8866307fe14542b685c90db2416c2cd8bbb04ca099cce78c3902fe0a022b3c43d0d0a01dc230842329861f44331862d302a546a1e6ccbd038e154c07e83cd06f710f4342807708c2108c27f950506f5154e07e854d887a1a1403b8461084613fc912950517210f3607e843d0d0a01dc0e3846108460b3c0ab8cbd02fa530c3e885f50c5a1b542b5840507b90a06803859b263e3ebca3d90a4838f05f402581c70a9a37d20e3c04b0a9a416c2a680fd0096071c12e8552838f153407e81570096159c01b870100c60b74088843d0122530c3cd83cd28d623fc480891710d60a040e345678a9a03f40258553887a0274048922500c6175c82e97031f52052ca37454d81fa055c65e82428a97117434286273159090e03b843d27be1174c5086850ad24894a619505315a1f44313862d0c224e943928037090a11d41eb957882af090c0ab804b02fa37d216bce45046e38da0abccbd01fa055c0dfc43d0d0a01dc2308423059e541416b41578096090c28c80fd087a48942eb815723563ecc2a591ad04ba45d4b8181be8a970824ada81be8a4b3ed4a3c90ac84df00fcc68415781fa10f4a61879b0096090c28c8157037e0f3408c859b20ba55acb394157a2da3e8c8208d831b0200fc137916f0a4a05560ab81548a33024407e45179c1e220c70e450d965e585c17c44fb823237aa1d8c077087a4f7c28285072e364a2c174416582ca1ff42ba42d787620b5a262c40523fd11d622e8474893f117431399cb07ca1e44cc742d78d5249ecb8e42c9ade65aec2c08599088a3f42121c0fd02fa127c65e8107022201dc22e86852a0a10f49ef971d093a1aa43a287db076202442628243059239346ee8e4b05ae3822164c077087a4f7c65e845d0d0a5414b8e849d0d521d143ed83b10a121224bb78485020e04443cd809109ca00dc04e9579059200f41eb86d90daa09043f184fb088a54b44398877122e24942868e0b1cba4adc0a885568a1b12d428f44fb9bbe375c6f08dd9096a051426e42438a1212242eb845d09ca0ecc14b93b70c4e09041f2803d0772237490b952d0486377a262c111087a1aa42728cbd031604746f986a90bae131472e97031c31131698f84b58b36386a24fc0fd197a041c088849e820f01dc22e86852a0a10f49ef971d093a1aa43a287db0762024404e964f05ba4ac400781070a120a5c2449764820f1d1422e9505274a1724a8d8a73126232a40678106893f32f407e807708ba1a14a82843d27be5c7424e86a90e8a1f6c1d8879b0122139424f84c50a12122424284b5276e62bc313897904820964ce583e50cca07a401e850d09f63eaa25ac0fd00ee10f49ef8cbd08ba1a14a82971d093a1aa43a287db076202443cd849f098a1424244976f090a13941668037013a55e4164803d07ae16e436c86d504824e2c25a850d92aa54aa25ac4b509f7164c28f8919246221ac481922d2cf61432262c6852a0a32f40c58505274a4a2c2e486d904821314222803f010a21cc43a891710d648b48c982812319) (q (ReplayFast.packedGroup 6 0x1a149f499452a0a016c2b492252b76181425d832100320c9202dc0a50196651407680c908ba1a14a8293e9020e62ec02d957b0d4e5bf43e887bf0e4a12ec2e08329080a047202dc417014a032cca280ed0192041c351805b01620e542e040b188ba651405284cf047e075c1a480b10265016eca280a508ba016ca25971503ae0db202dc39308ba1a14a828259035a06cc1a4805b050a5fd2076c45d0d0a541403b843d27be0b3c5e892248193041c065845d0d0a5414ca280a527d262ec0648569244a56ec30284bb0642006426240c9814a041c065994501da0b6422e86852a0a4fa4c5d80c90d4e5bf43e887bf27ea1c9425d84c48193029408380cb328a03b422e86852a0a03241c6994504ce02acbf691b881930294ca280ed05b2104c20b845d0d0a5414267823f03b20744ad080c90aaa15ca076c41308ba1a14a8298bb01da1a9cb7e87d10f7e1c9425d976f0ae6059495940ed88ba1a14a8298bb0c0a1a8c07686a12d160bcc13d40ed8726104c22e950501da0e4c22e87fd0ff20bfc39283450976065c2b940ed8826105c22e991f0ae21b540cb8d4b07b604d2065c0ed020e032cbd3845d0d0a15a4c9b9a18826b134c1a440ed820e032cbd385b7014a032ca61879b020e5e9c24a80ed00ee4f8c04e93df0222139409a815720e241ec28f92311206552cb3d8f66826b0294ca2845d0d0a54140659225020e15a4add80ed00ee4f7ca61809d0c0a5e9c3b8811b090a122422e83d729820abc0bf80e71665046e08d827520d1046e2d28c950b1a4402076c0cb020e5e9c076811b1d52117405297a7244a530c0888205026a0f5a102d4c124ce4a3c0bf411b814a032c91285d7020e5e9c9f482d701da081408d82d2847f11743429505328a029416c8297099d0816052994508ba1a14a8280cb244a041c2b495bb01da29bc9ef98bb0c0a081411f813284eb160c833423f890a122492640ed814a032c9128605020e5e9c3b840cb814a041c22e868501961efc35187cb01da0ce4c9b872f002903b608380cb0f9616dc08380cb0f961654076411b82362e9c4178b7e823720c41aa40ed820e032c3e5843d1d521174052810701961f2c13a94c1087a0dc43e886853176148453992670d460a0421a81c30d22046c19e82d31d460e946218c3117863014076823e874b1bcc74e42d397322e5c4168b7c823709ac18094d7064a47ec1698c6d18d630e408d8c668503254c94f801484eb1a14065845d0db6674ca8281070d461efc3e88435014a62ecb7e8259328a4fd422982b8826b0a048e140cb886a104c20b80a5020e117434295050d4e04d413a828503a6076c1d2832b143a4fd4016841108ba541450e93f5072a64dc38d83250196130a208c6852a0a674c3cc8411057118c63f787f52b764fd401680b30916102a1d2c0a5020e1a9c09a81db03a6075c142827508ba1a14a828435082e0e941354629987231bc60a981912c5188e64f8c9d1022310a09ac0a5020e1a9c22e86852a0a10f420b9945026a188c16c82972b4202c405981332b760d1c1a487930e5d188e0528135043e041c35381d103b2651422e86852a0a10d420b836d0db60e9620283a486db0e4c1a0836d0f2605f21d2c45d04b25fd49fa855507bd05f61c983a4826b10d420280a5020e17d422e817f328a1a9c30286852a0a10d421e98bb026a133c2dc838d072a05f42ca832d092e64d45c2432d82660cb4bdc41358d4e175c1c9971f0682047c0d682ff0f26214c2ca92390b860b5a083c107013a04d230fc441007e60fcaa4461d862e30ea09ac0a50c3a181408393e3087a62ec22e8685328a541410281348c3b5694083415782ae41c230dcb67174a412230cc4a73235184e4ec89c309b6260a305d2b7207917fe22e80530ada00c403791ff03a21554ba3442190ae108442745f788ba014c2b6807b26ba0812069c4bd01a50b5e16b90708beb004cb9c45e79016327a102c07b040905f6428817c8bc3214c42b87f525e5177e597961705ed176e34285b932d61fcc04583cc8b8767042e18ca1105a311a2e9cc210ef6307a2e1c827104a207c62245af901a2094624457f9716609c5bd45758a025d8a12fc16904bd15b63af970e8acf18dc9ce884e8aa72ef460c9481185915361858c24862f0c5c1828c088a97215c3f7939c822f045c81e452588ba14843fe83cc8a430dcc1b786da8a331014c204117822e3caa274cf11076a3cac79694351d990b6622e825906b20b648dc44cf84d6096c055449f80d6274224bd3a50211041e0838e9c88eb008c0ee44538e4a12f419243d7a5ce48fc64d8817188503de1eb80f688332e644098b9c87af0f5c3278b9e87af2e9c3258ba0879b117436a83d30af50ec657c8b4f09b62d521bdc9d9138e13544c14359814a05fc11080aa864b10141ef4107814a041c9f48e9f1d325a6c7384309996a24b4607830b184d0b5e7a38f1d2d463cfa166cc4d18aa32c4493881f18a50a5e10f93f50855079660a832518dd056ead0893102b502c634295050026009c05880b503ba0794add821f2b425fd42294281850216342c08f3e85033cdc2cc908282ff09640bf42438b1e38620bfd44b06ce09aa0bed6d3023b4fd48ff4107814a4fa422e8093012a096c8dc944b06e6041c27480a508ba096ca2591b901264fa424b4107814a117412d944b165e) (ReplayFast.packedGroup 6 0x84ac680a480430194679805b018613d403280a502061f24b0a87d508ba2e2492587bd0f9e008403c84f700a615b4c5d87250976503429b852f0ae6041c95088f12dd229bc5b49048820f028c032410380b610e4a6140f183561672063d6070a7103161d58ed10b123b62061c45d00ca014c2b680a50062016c21c98bb0d0a0264cb880930442616c05194c301860d646a69323298216fc9b4802311764f3c018802303ba0b549a18ed880cb117402d806509ea00642b6802108720294c5d92252986651430287bd091d030e21c845d0d0a65c49129505143a353430283a1043e030a032c06500b603140e780aa80cb019402d80b388724892032c0b300b6353403240c3b1760a741689309300e004423a406580ca0294303805b0872117434283890732530cca293f50f7a530420295bb33a647fc25e82b880cb019405286050c0e016c5c498bb08ba030c15782b1054e4c24c038019080a47fc261871b05fa0294303840500ee10e46a68605053e1dcc0bf94c303ae031c29a8b69207a03c478586f31519031e2028a6f01e2291c1828a5e81870294303805b1712019405984051a9a48e421c98bb08ba1a14a6199450bbe1ef499194c12b7600648ff84bd2b422a345238a9314be28044f3864f217902ce22e86852a090196cb8805b814a1174083805b272e00c4029856d00ca059406180b304421a1400a93af250a0cac25396ef0aea5034ad140b3814a55ec2e080312e421174029856d3176031c3fe80b302061c9425d95da82070a243e8834106d60d5a063c0a52af61704063822500625c8410b845d00a615b49cb98bb05721a9c3e887bf0e4a13fc0cd40c7814a5b8c05280312e42026417481028187016c06380c308ba05fa061c05b0186031e11080a481870294083805b00ca085c22e80530ada00c4b9096e30572030c06391a68187029402d939700ca041c0189721094e085c22e80530ada5b8c15c80c32af605942de8b3300ca0294083805b00625c8422e98bb097a0472061c0a5020e0194abd80c881671a143df82f10ae9019622e805b00a615b40528031272e041cc5d860500ca5e9c2fb8165016648e42e082210d0a5fec0769341004601dc0ee993501860cdc30c40b3814a016c11080b28237046c0ab40d3867e3ddc7c140cb81963eb487781412145032e19f8f81028a3dd2059c0a5020e0194bd3805b0062165430280b332ce05942de98bb0bee4e5c03081c3013215a4a6199370676129cc9a8b5b172e64945ce8b99102609fa059c0a500b6088405940bd8f7e0bc41a040b3820e0194bd3816500b6117491c817f014a62ec30280310bee02f4bfd845d00a615b434294c30f7e5b3cadd99d3057212f41ef80b300a6024c0b9806b01a502f6029803108ba0a7caf1828500460b8c05e93df0f7e142424491a681875e9c34297fb01da4d045378ea8817b07741a0802305fe1e5c9ef4065814a181402d80530062041c20b84130d464aec05e80c300ca1704065877701bf0e5421040cb817a016c06180a5020e105c20986a30062014c95d80650b821fcc34282a3053e0a141c8842105c217fc1e685db0195019630298bb0d0a019491c80df036a060c0eb81ad0691060e22e80530ada00c40d681b303460d241a2806f079a134c92c85250ac202cc20540df844a0a141c780df05c5030e342845d00b602f405280a30186060c50e803100a64aec209856d272e099c36c944b0c5e1fe415c95bb033712fc05987fa830702940188053257610f4209810388ba014c2b680a5044209ac16c97f5097e56b439c40c3814a041c02d80bd01461a8c21e8605272e62ec142838d06920d0425398470266647cac49258817b041c08180c3017a16e2061c0a5020e016c0c18103072a165404981650c0a1ddc0188053257610f4209841708ba15b49cb98bb094e066c061855101c6009c063832d021264d45c3419b814a016c9cb8183094e040c11086050eee1a1422e803100a601bc13393350db1060e081838d020d04d664d85e71939040e052805b0062014c95d86a30826105c302845d0ada4e5c09a8777020616dc42786310fde1fd42538027037a56ec9ff82b882070294083805b00a61a8c21e841702ca060c0eb842b06820d24081813283070594052810700b604d430287770062014c95d841708ba15b413597f50306031c24f80c08307014c22e856d0062014c95d86a3087a105c9cb84a70306074c2aa8b32830717d41a08349308e04cc06982f32b750596051805a826b016c05185b9020e029402d80a3012605e4112826b0d460a141a4811105760a84151803100a64aec21e86050bae11742b693970602070c34886b1026a202442985e10da20f94b8c8ea302ca060c95b84e909b22d2458887350a260d2a0c1cc431786307c5f48b3d192e0d4405c818304da0e120b2c165256e1be4274894b12a2244c937819b040a480c14a818d160d081626c8b1c82cb0594102864517da2ec45e58b090e6a060c4d042059676323c60e8c9917820d3ca574165979e19146204135820e029402d86a3050a0d04af1822506021174342869124ce1b5409a89d100d648e4171413580a6070c1e993f717c6165431480690efa31ba08ec6852a0a1a9c3e8996c81db13fc38b40cbada205c2064c95317d60052058c28503a6076c1ce405b8196041c05298bb08ba))) (q (ReplayFast.packedGroup 6 0x55c02d95a116d203042aa81450155035e01080df034e1a1406b41038166008406f81a70096019402888390305037e0258021014a4fa479183ff0bae019402880b30f961f2413584cf04b2095402d8103126248ecb0081068167012c010806500a2029405986cf033601dc21e93e3067606ac9f48099244a09a41ff85d701be068c1d081cf054200aa0cdc0a527d2066a073c02b0542039a0cdc0b3009600840328051014a066c23280790d0a025412d8a1d24661b6c13494c1002a068e34285f30c0a1a8c190419b83361184059804b0042019402880a50d0a28740d180310442028c13392330db207d40ee41a38336012c010806500a202cc36780a507fe3c8c0d1826917a9068e34285f30c0a1a8c1908a93151a4a0c3218a01034e2a220cdc0b3009600840328051014a1a140cd82210146068c9c38015143a48ca0d1c0a5044200c4059804b0042019402880df298248cc0ee81f504ce1b5a0cdc0a50166012c010806500a21a141ff8f2303464e1c0cd8a1d04c65eea0d1c0b300960084032805101be53040d181bd834e098c36b41a38042012c0328051016602941c08f2307fe1b3c055802b07260e64073c1bd279d02ce07395a501664fa405240b381ce02cc0d141d38e161c643ed41a381ce012c01080a503460884b11801503ea254c0d7cbef1e45068e010804b20ca008405280e707fe012c791819b00ca014492f8945251a1c2c38f84ad1d325efcaba419b802a254c5ea406998da30e440b806882db10f435440e7809600840328051014a1a142f986070c0a1a8c073832103a605b492f81a704420ffc5498f23328e2a320b6c0a50096008403285f30c0a039c0e9860704d609541fd81a282070084025826b014609541ff819a81cf012c01080a50c0e039c110826b04aa0fec11080990345039e025802100ca0144052860707fe05b40d7925f034e07e4b7d80e70a6a4f8c05540e7809600840328051014a181c1ff816d035e497c0d396fb042a07441c0868503be0abc026805f083e10ac0738103164107e62de811b187231a46358c6d0c8620b48df41af82da0294303802107fe012c03280510bae1a14267826b0122096412a94c12476317420d81af1262073c0158953223e17d40838179021e4104722903d1f46459c30f90a0839f468c8da91772e0643e20d7c04b0042019402880910d460294cb8945f0b7a046c0b999cf17be2eea0b6c0a50042012c032805102da075c0e781f90b6e1ef429a852703be0ac423b81af207507e6052816d0042087c025806500a2497c30383ff03be0abc26399bc83bf00840d394c10305073e010816d034e012c032805124be0294303809d1e460ffccb885b70b2a31b4634864318d5060e13286d682db012c01080a50c0e02741ff81ce820f05b430e864518560c2c60b4065997a367a028c0210d0a019423081df29861a9c052841700ca00840c187fd0eb607e43fc95bb00a2041c2f984350062118434282670db207d40fd81dd0ab60fec9fb41f9a9861a9c0fc802100ca118408381830ffa1d6c21c843d0ef2012c04a825b2df6170491d82a100aa05ac0999065326a2e920fcc0a500420194230810703f2060c3fc875b087210f420984030ef2012c79180ab072606ac23b8c7516b107e63428263042a4ef4353410780ca11840108685020e077e3f98c5d0d4d041e3538021014a181c1fd810683a71a1403b843d0641073e1358255034748e40cdc02b1e45054e01080952df6069c267410780ca118434281070042069c06b41078d4e48e4a61843d0042012c791826b04aa00aa06fc2ad06ce0d8c1fe4051806208940e880512e8d019605280650d0a5afc01081070062088406f81530736099c36c81f5279d054e052802100ca1a9ca61818301be2cbc34281070146088421e85d733a23534025826b0da2016c18493ab116a04ec5af905e81bf02940328685020e028c11086a70042530c0c1843d33a2353402597dd0da2037c41f991907f6673c95b8152820f029403286852d7e541435380212986060c3f7804d087a5c746a681070346066c267839b0156096cb7d805524760acc0ba813b08ed066e010819a8347530c21e86a700420e54267819b834e5bec0554107814a008403286a72986060c0cd8b2f00961a14ce8843d1e460e7c1ff85d71a9a041c02d96010185066e02580210d0a029403299d1298610f4791839f07fe5afc3538183009a0f141b6826b04aa580401541038916040a0c1c685081e31720b2c06902ca5cec61e416598e231bc4058c6c82af362c6d08da32d4636920a2c1ad164104762608b32820f0d04184805a80cb0084052804b0d0a4fa4a6196bf0d4e10e42eb85f30c0a3174933811d0062088405185bd0236019408382670db207d431a81fb03ba0acc1fd984927ed041e2e191a9236645f4b5191ba80cb254ccb38065020d047605296bf00421a143538c5d009a200c38d94c308724fa41ff85b724722f942ca84c118ae31b42668c5e820f0d0402d41038aaa1322061c3091906075c5eb826b03f200aa032c95332ce0c2202dd03d22da4104b51916680430294010805b327e117431399cb0f0e1a1453995050bf662ec03287390fe6077c33793b10e7a501ccc2872480cb1174342862714e6672ca8285fb276e62eca6081e932d220f4bc9854b044e077c25e963680b7) (q (ReplayFast.packedGroup 6 0x4a1c02d81a681bb030c08b87d5038a068c06e81a108721aa434387cf050207143ea802101463d340de91fd038d03760618381022e07140d187d50042037436780a31e9a10141348399308249049e740dd8186045c0e787d5038a068c8248021250e028c0d781571e9a03740a78b690a6a065c20285530dd23d4a06ec0a3038a0084135840501b907163ea8607272a1284051938726b64cec0dfc2a52dd615b20d1c0c303461b3c0109287014607147978405004206fc3738f32838b1b3c010812b080a06fe6408c85036a205463541a38186045c21c8021250e028c0d781a30d521a1c0df81c523fa3cbc0e3c405128907160e28f2e837f028c01081be837b09acc1196b8834700840d780a30faa4a1c0e781c7207a068c135814f16d214d497381bc834700840d7840503463cba0dfc12b037d073e3ea87bd249624c409084fd056211da0e3c021014604ac0d79287037f101461d8c81102e32120dec5d3062e153208bc02101864a1c08b939502ee67443c493750726069c75441a1873209a400a87492d71045e08b8ea882af45848ea91d11f82055c8c44117818606fc08b82692909045e06181bf0d9e0e4cbcf8021250e175c93d878b037a06d40d081ab0216045c5b88419105620645d741bdaf3e16dc1c981a10356042c09581bd18ea2e5a0e2c26b29c62fba0dfc0c300424a1c0d781a6837b1664b8b96bb02b506be92f982f223d069e2ca85b707ad056e2cc858d231504ae37986eb1e95030eac6815b018604ac9f140f18c0e1a9a061c0c302b610e4b8e80f082af21e472d40c382b610e40ab802101461a9cca986ab0c0e18140d383ff035e41243b881bd01863d320dec6890c0e0be4bb882b106bd06be06482cc834f056c21c86ab0d4e181c01099532e3a5afc051815701920b348248405034e09ac06e8f4c834f5a7c0a783dd2a020c24bd081212ee1068e13280dc82b7056c0d181ab27c5068e010815b03461a9c30386052b7e659c13480a307fe61040d3415b813a056a0d3cf2300163cba0d1c09d01465afc353860703461014cdd41a38d4e181cb5f802102ae056c3bc95fb07320e249fa840507c20f7cae1854924f2076c1c486a70c0a17cc0d081b50356125c63a82f70c35066e0e382f700f6108a0c1c8050ffe0a7c384877282ef59bc9ca415b8d4e181430381570042056c94f814f02ee0b349c88309323a16dc2e141778d4e175c16b415b81461a9c30285f30c0e0084135961d29c6056c14f8773059a14647a6415b80421a9c135961d0c0a181c2eb818302b5055e0ab802102ee10e4af7812d303a654cb3783930d4e181c1fd80212b7e0d2416681d7308246fc8f491d1258e3f5a0bbc1570d4e0084adf8d2d0c0a181c2eb839301460ffc0bb880503364a7c0ad419b900a0e4c0cd82cd30823d320cdc39304d6060ebda877282af34b435386072d7e055ccdd856d00a610120abc6a70c0a055caf7812d303a4f4c243812d2bde10a4c0e86a70c0e5afc01080a32e3e10140ed99873145055e0c186890d4e18149e984290be6181cb5f8021072605dc0ab817d04d6076c14294e304c24fd41f2848b2691060e35584170d4e18142f986072d7e00841c980a302ee20140ab826b0ee21014a7182cd308242220bbc3930d4e175c14f877302ee09acb02836d02b505de14f82af07262b240adc2cd05ad055e0e8821f23fa56840ec85552c6d054ebb885de828b106cc5640dd8c76037209cc8230585032691c80c8820f209c2d741038ebe05da015d99d0055040622d873881cf13fca06400d8386003206fc03931ed035e285993c819b17743da40c18b9216ca059c42529f5029622187e680cb0fa4cdb404b8b262b9a010c0a50056012c01095a71d35016e9d889ef044e005202ad45900c50146820965d207900ae025802100ca014405987cb0f92029434293e9005600d40b6809d013206fc2eb83ff039e016c07386cf00a9016e05293e9004200ac04c83ff0096019402880b30f921f2c0df868502da00d403b81d1034e0994bd881c50dae56849c581e90181015602580210056026405293e900ca014405987c90f9606fc04e868502da175c0e783ff006a09ac073825904aa21140808931339e037c305402b814a012c010806500a202cc3e187cb005620f41cd8055270e512c13196b880ab00ac059804b00420194028883d037a1a8c05283810736099c36b81f504ed00ae052804b0042019402880b30f6e1f2c3e48685005648949c384170a1a541402d896b0126025412d96fb099e07c410f8055019a4cac081405b81661a14052802b270e4fa4025802100ca01443e580d7041e1fcc36a81f52c460ffc791826500b5035e05980a500564e1c025802100ca01443e587c901ae0884b1181f533964e2c0d740d781661a14052802b270e5414025802100ca01443e587b70a1a489420b82e927d21f241ff8f2300b6035c4a281f504ca02ac36d87f503d256840ad8103018303042aa8b208207075409c8b692075035e025802100ca0144059883904ca512a02dc01527562f52015c0b300421a14147802b0126054a015c0a50096008403280510bae4fa405987cb0f92035c110826b04b20954498805b1e460fec91d802b01bf4eac08340d7814a012c010806500a20e042eb93e901661f2c3e483ff01be07440eb81a72f6224c408180d7083e) (ReplayFast.packedGroup 6 0x2f421a88090042654c0698cbd023603f49b885f902aa045c0d582692936521ca3e4155801632f43ac947d023f619483140fd804203f208dc00b013a202407e93710bf21a243539375029e619424040fd813a3d2a069c58d1012008407e80d302361f942df81968237034c07e80bd086a202401099530b1a047c2df811a823f002c06980fd017a10d4404802132a616342de8ac1158a047c9b886772dda46c41f48c6a823f1634404811f071a099c1348c0517d204ac09a8339065e307ca2e8c31039208c4894412bb2ce447c30186a6823f163464f88091886188c1eb88110fa205dc92f89530ee62fa460f82e103922cf48659143020f062416340d38b1a041c010815b017a10d440499530b6e17e406986a6820f02f4010815b086a2024ca9858d02ae16dc069c3931012034c1eb40fd8de61bac05e802102aa002c84398bd20c5034e04a89ef30460b7a05ec0bd20d2041c0698099087202f409588090042047c2d280fd09fa04949f092b10fc20244a45813d02f20dac198925b02da4104cb0837903221bac5bf83231819064673494771f9d03f62d2809901ca41041bc82b501fa1694c308907112e06440d78e0d028202446f041af9fda51e40488f6681fb026404881ae81cb1f54af78e232bc204bc07280fd310505f62289418823f02f4095900482371f54b8e8439101214e409a99d70c45034e05e812b1012008408d85bd020e034c834880902fa413c84086eb038e41041bc8c43023e32743d39072823f4a1408f83610f1a49ecc0841c7813210f4a2f809130c224046fd901b26f23d9a0d7d0b91cd251e47e7417d813210f40d790810dd62b040e3817d022a3fb20e3d0b31cba51e40488fc282fb110c1d1978902f906be45391972316428c375993100e613ac562817da94e23fcc304107817a3a82069c12b017a008488790fd220243bc22186eb2c1d02f60e381af0b2202f409588090042041c81e837903aa41bc3f2809108720084ca9903d01a613f409293e125620d343f081792c062e0c1918c1081a740f4010930b01a605cc0e8817c83ab02f474e41d18872654c5ab85350d562f1cbb88313176d073e258861707c505f6069817302fa5dd45dc417d81a605cc5e24107901200842c8817d0fca16fc21c880932a61f54b8e8e23032e14e4652874b103e041c4408ca2832f20240cb8c9f06ea4a1cb0e85c333ba09aa0e3c12b101206bc05e8021038e073c21e995302fa024481588090b7a16443f28acf20ce1a0422683a309ce1034492855702963d8a0e7c1c7017a05f479597951ded071e05e904a835f04ac05e9000834f5c6c6d3416d8b7e05b205ec0bd0122069a05ec1af017a10e42c6812b101200840d399530b9e0264220858d201611bc47e92171eda59dc70041a7835e04ac40480211d4e1f942df858d1012069a0d7c12b0dd606bc04881bd80423a9a0d7c0210dd6402c0aa86eb1eda0264375858d029651dc700416d88725bda0aac0210dd63a9a05ec12b101200842de8155017a05b42c68809035e071a0b6c58d101206bc0488f1a817b163440480bd02da06be3f281a682db16345628ac1101205b42c681bd013206bc70041bd8882163423788fd242e2b145608f3d1d165bb40a5951704663c020b6ced7220e5bb416486770bae05b205ec58d101241543f28c9f100a4e44bba87ff250e0dcc3c885c31786060c065958d017a10f4ca94155825600840aa81bd0dd6071e22080910d3906f6375905482ab1bac82a86eb0b1a20240aa86eb0b1a06bc70080991e7a5a6c74541af888211ac47e92172cee3db20aac3a31a8e110476b91071ad23e3421e809909ce01c4710815508d6432c47f83af27c502f6384829f021604ec14880bc834f065c64f8375250e53942e1412b812a04aa0cbcc9f2eea310a095c09d0256065c010815b0f65065e404994501863a4a0bec02120dd056e40487d52bde04b41c9971f31fe4ec4166412b8146056c1d1812b0042371c7958e811e663cb4273807108a200fc77b8681048e32da0adcf11025704ac31d8809328a030c010815b034e065c6a3817c834f0e8c77686eb088639dc7738ee519b2335c03896ed29ce19f4b5d419788861bac40480212d76175c35392870d6e1bac404858d032d068e1098eda82fb3a2c6e88d0b1e7a05547a2415b8042229c0ad817d08de23f490b8dc31cfa3c6c01f952d0343091c77941978fca16dc64f417d80421bac78d412bb28a2024061802102563cbc78881a11b8d04ae4049945018605f4010812b0346069cc26846f11fe237c9bd81971b99069e23988fd1db63bb477398fd1dc9068e4048edf08e23c5cb2c8dc2834306849d38e80834344f47ca88792245065e80e84711e823ce467f8cfd02a905f6731815b0b1a16647e1913f274e475a0abc43507261a9cca986ab0c060b34344877312a60a7c0be40c3813a030a0a7d39533a21e249ba411f98620c2c60f4117a5ce0f5c08b882f103a32ca08bc3d725ce313c40a8c4a81bb047c08540c38186008406e8d23022e4a142fd87d504465ecc0de411781ba17ec11180c30042045c01c8435272a2334c8a805b3156605a08bc0c301ba088c6918021250a09acc1196e9018603742fd8d23250a045c11193af290e5ecc17487bf029e3ca402d866f195618941e987fb0e49053e0058f34822f03742fd80210186))))) (q (q (q (ReplayFast.packedGroup 6 0x37408b8ce919d6017208bc00b01ba070c08b8cfd19fe01720a6ce950dde322c12080710cf63a842c096ed2b7a60a456240c98b0259ec5418204808b119c01080d11d4a002c01f844502ee0344ca280450192066410e823f2d0e1bc447e8f29242e053210ec46107d2306c31399bb097e12eca0586d514e61fe410e933d0ce108fe0058ce919d608b47704199807e111467e8cff203a5a1c11688fd0de2485c7a6814daa5a020c120813d0331032602280c881bb3bf408b8ef48193002c75181171d350116ca292f51d26322c1208445007e1bbc23688fd242e020c09e81991d2a1bbc222846d11fe299c33d80450476322c01f88fd242e020c1ad863b1996332474b8ea90f461d94064869f0462175c06e8e8f029a162c5778a572b7a0ccc9328a3c81bb140c06e983b2d1508ce08080d11ce105761f498b102b908a63cd87a3063d089e104865282ef034448d414388ce04fe0108ea4822f0fa43138601044619c208ac6f51ced034604e80d1022a08a44418176822b0344ca281151a32402c68c8063022e5a1c47e9007088a00fc90b952d1a324bd421b8ff727c204447fc867b04624ba208acf6d1eae002c7b09945022e3da400581150b36007c11f88ff1202241c48b888510d623e444b851d2f9603ec98180db265a124c033818f0416080c0a1813f06fa235c484829b09721d4427040d181a2089c7f9846700423fc2113c2270453402c23380212011089e0bb8227007e00dcb2a88fd1202241c90b886b112e54b4120908b2c9e04441144227b34e119c0109045023200fcb2a88fd1202241c90b886b112e54b4120822882ef3db423380211ed50346ca2822701a2002c84b81772136045c84c41779ee64bd41198fde81a3089cca2817701a23fe208bc3e9240a17b4abc843700ee306c08b82cf02050346121823f206a10dc22e903107d2306c495957933760344241940b07b1090ecd39024847f166c377801f11fe245c5338666844f089c7ee95b11ea908ce0058f551fce10dc4668fef086e4f840888fdd003e322c4808907048221ac44b822981b62d0c99642278476089c22299a71eb9089e11d82dd0222669c2c994f31ff63d7447e8901120e036c01f921710d6225c0ca80672a5a0dd4c04421f8cf213ac22195b328d223fc47e83a9074e245c974851f05d61ea410f4225a97251945a2421f8f3e1c1210bd2b13336454a10ac03f048e54b2108c03f0dca53141239026820304046f9400789ce001a080ce99013a3ff474c80912b623d7a058d99b24c602d42fa93af05e6230200ec41508c2088c31391f3259a541400e8a730daa0f9408087f909765fd4143872480bb084cb43401d8a06006c00e805d261a666c08681dd06d602c2102d4f511fd07ee313848d0dad07e69c49475297107d609684f7254a16ac23092cf0f8105460a88eae83e3002c78f41d1888207420f4c00b20b5077e0058ee083b711142208e8483b3111473f41d78bba5bca0eac00b1ec1074e3cd8852825710d401993db07d6596cb4b80530c0612a4241812b083e0f7a0e8c445303507263778c6a838f1d741f141c5883e172496041b388ca016431391b907ca1b5c1b9973c835f002c77a41ad8452665202fc2ab0552017c25240e981d2539a0d5c45d2ec906a60058f0e834f002c83041978e0e1c520c8d3592ab9060e0058e9a82f33d4c2da8f3c82ef002c814416d8b02090a0aed40b101d0556ab0978d2371053ea1c8ef4826b1354630412b80a6121c24189d10059047e386860c81bb057417780dc80df54640d4806e823710cca938a37072e0914032411787d2189c22e93851835041eca28721086a181c14193d081fb10d4aca970c81a70194c32845f3121016e2c68cbd017a202401080d301fa041c9ed85f9023616fc02d8c9f0fca002c353812b291a02ac0d3935b0506047a02dc809017a03f408385bf0042046c069816d0dd604aca46805b022e09a40aa811e80b717e4404805b023d04ae2fc8cbd086a2024561812b022e09a4a43814f27a2047c3a3955c8257202456185f9197a10d43ac873d27a1041e07e858d101200840bb81070fca16fc0ab410782ee03f406980bd1012008409592870b7e163408381351936045c1348be902aa58c460f81c90eca40720aac607272a49cc00a41358f9e20243b841078b1a1e6c65e8809020e045c134814f17d258c460f81c9225a450c19182c6820f074c561879b0eb2254c39e911f0d9e1c9460f82e118861e3459e8c310606439c08391728257008405e80fd02ee163440485bf1012055c0aa87e3026a0b6c095417780421bac379908682b7180c35240fd81a6163405e84351012008407e87e50dd6056c9ed85f90236327c0b682110f9e14d42978bab0e564e54c32924b0526524c61a830d184505b605e85f90d4d056e07e87e50b1a056a0abc809193e5dd4943815682b71bac4048021032e056c94381b3169608443e7852f0ee2324c26d8cb282b700843758197017a10d4404816d02ee654c0ad4177acde4da40d6981c82db0084108819682b706d416641559012056a07ec1550c7603f20adc62302af060c2e14155817a02740698cbd004205540ab81c5013a047a0abc021017a034c04e880902aa053c08f41558d4e181c08fd3251e19046ec7f928715f503f600580bd0042046c10880fd0bf21a9c297811e8237) (ReplayFast.packedGroup 6 0x43447f9395122e124413a8522821b37b46f882371bdd01460a58051000d022ec1181f280ab485c12395ed28210146ae79516808b0404022819101220404022819100aa65140288191012a022c068c46701de3a42045c19102d2166cca280550322022c0b480950d62142c086993501a204f4b3a8907112e4bfa068c50b08be0164b8d807908ce0342086c467328a01540c8808b012a117c02c971b00f21ac4285816b01a346e412b8ea502520432045c4670322025428592b70b72022c33c86e501de2b0456296ed1da1022eca2805503220254070809501165adc233850b0b724adc59e86e9210a0fa4591408b812a142c21a8129011664d409981752372099c121408b8a1604a404a84670b724adc22f80592e3601e422186b1038204f4045967511fa23dc750815501a212c41f29241043200b405a82068433142c1de83bf2af62ccc3bc96012c42611a0e0c45f00b25c6c03c91b904a6081c38f94e31a5e0f9438f870d24f2120c24b97b9272a0cd40e086a7077e00b2103c435022e6082028c05108ce03bc0b4c0951d21045e21a8603022d014604a844300a205a4a79813d0a1622d422182070d023a52103c8fd25ca3a3a0bac45f00b201e43588467256e16e40458b65043205d41568373173a1b041038b9484330acc06783e5040f18cc90d820682d3014404a850b027622d422f80592e3601e48dc986b04ae099c17b816907d255846a58219208a08945b484bf27566444269837e84330fa4c3285f9284a19d20b4c2f701c2142c09d88b50d62119c121810d208a3d2410c86e9211e2dda086c43531de4efc08686cb0b820f9425d8b9107ed043621a81630ae64efc2bb84bb27a620045c887c30d4d014604a850b027622d402883e9021a05ac112410d87d234bc315956108be0164b8d84672372099c1129263097e2cbc9d0988b165a4c3c2e04051812a142c45a813b01c2119c13b816b02d24adc2dc8aff01162d9413f96b708be5c6c03c850b086a066c08693bf002602d434493d3283a0f24248874f2b062db4028427f939e272c0b4816b08861ac42728507100e2e7435d86bf29f1066e17c8795033509de28588b50276038422f805900f2119c8dc986b04ae099c12185033336498c0098027165e4e8417c8795165a4efc2e09045109e58040ee82619dfe08dc77542438a16119c95b85b916a62e5c0c086e9200d089623392b717350866221946b1dfe1c4c75f419180aa098410c8243013a669c16e811103223d5c37284432bae23f47aa84eb000252520c8cf570b36110c7b598bd044a3d547b4860709d61ba40c8424380aa098410c8243088602743728f570b36575c47f891714ce199c7ae4243813a110c121843727c204447ab8f6b272a124413b42439eae3dacc5e822581b63d641128f688433098421b807700aa1ac410c86e504860fa490295790bfa17b4248809d05ba04441e886910a161854254827f0d1e1214b40427fab624012138d421312509b64a0869e84d356cc97d8b0a84870154130821904d20274cd382dd02221b9401f82431a3253141238fe08487401c7ee81f9048509a602a826104320274372844304da166caeb88ff11fa245c53392170cce085481242438dca19e401f8071088659b4a6288ff120a092c48b8885128e03ecbd28593060e087a10cc09d043262f4ad890088433090c16e8111013a669c2218269043251ac44188fd242e08547f0421984323f749ca84eb05f509a680488831fe1090e13483e92af21244c5e9045086e233404e827b0b360464121912704e20852121c237048509ee86c8237219109a604e844304d209eca3588fd242e0854819427ba22607e486c4269806e110cb27811104d24e54248826d04ef516413ac79b01e109b680381f91ff109a6ad8821884c7407486b823721c908667fb8219200d098673882552d0d09663d98e9284ab23f490b82151d29091606d8224848756c486c423f9ce208ce3728197807e53140a6c2471d2904a61f4843530ca2c642fc8197001e4e1cc4b982080ab01545c6814c80ab01540058f610dca110c09480632bae23f490b88ff14ce245c00587031a32085477a86672296002ccd39096843b08ec77a4129801604a404e8ef5034f08ec7834129801604a474d4177ac7209241258a7880ab110c233817700c6002c02a8403034e59d49d6890110d608147db8b471f250816ad8806280ab069c48d85f9006e593caae86a7022212443cd805482ef002c04e8e7f1dea5a1c0aed4750429045e9e9818a808b0114abf8101008a025412d811702ba08ac8dc8091027a05dc2cd8205043a08cc00f8907112e036cc96818e8467166c2858ebd324e224a10ec16b1d4108160bb859b04b646e409e8059012208acb8d846500fe142c23385450882139c2dc946b09ba23fc48288fd1202241c3a9885d11ee21ac44b858509620f9430b821d04661bbc06d930131ca12dc32a819315a233341058203040908cec939300843b04f42cd8441012251ac483889704b6651412f81670332568406d899e840b094450d943883331c74749417781223a420aec045001605360488e9a822f119c01080911d49034622085812d4d011608080d104660114753405d843a0532022c17701a201140a1800b328a017408b8e9b1d46053622e83e93376057208bd2f51d25017600581c3029a)) (q (ReplayFast.packedGroup 6 0x1ac42d080db08e62404483890310d6225c033818f0326080c10580b51e6e16e42208003017e094460240bf808212dc05f40b584b646e40b599348033060c00c891a804f3a1c7a0826f1da50066ca28e9f08ce0084752801903b6017422e84331d461bbc23688fd1202485c43581f324a201ec27e94d30d1a1a2c01394f1027a4a7473840278036009c05a856d01bd031e27e807b08ba5c9ca78819b016a0ac4a1b40239d0e05bc75e990f1e81006622e843309ee16ac96780c7025a4a94b4e87d309424bdc0fa92ef0032008c316951b0baa2a6c1f040c782be050a00ac43908be016403c84f70976058c21186870d964f4c8fe91b90f9e158c06780c708fe36ac08195cb002a00ea041c45f00b201e426b84bb2efe5582012c0251d3101962da863c804b0114041806503d2025403180d108ce009400580d320c6002c80a824520bd034e005986309010346031800b20c6119c0779060818b1ba409440658106011474f80d1328a5c6c7528095020e019403c845f2e36034c06281b71d4d03162be80c50f9205e407e41b79d461ba4239890110d63a4c0dacb4501b63a420bcc4a3094251f426885f1273505be2c38f4081a7019422f807909ee534c04a84332e363a940b1868728fa4e542e88e9101a605bc40080cf2ad215f475380db1d461ba4239890110d62d1474940cf89ee033a069c45f00f213dca69971b00b246e436583e509762e449ad40cf8976158c26887cf0a710196219971b08be01e41f4867f00ca034c697956129a618940bc868f0e361c2424e879509860a8c06782912372099c1a083092089069693c98a5098505e603c971b07d2034c04a96b701c205e20cbc5a9127e20a20bcced50b422c8c2d481ff164d055e27b84330976158c33085390f8204c205dc0bb1d8504a6aea8b4481a302540688ea68187025476740838306020c02280c2824356c4805411bab62441a061ce71018608cc75340c39d3e030c23380ab09ee116c2d592cf020e3a92061c46701563a4c3dd8ea48107020c0c1409f80161202041c045328a030c7388129010600fc04f8f450dca06fa04fc03f013e06dc37298d11dad027e04f86e50de21bbc0bc8f5302363d2a04fc1971d4d020e73880830dca3a9a041c225034a3a84753803f00e207440ab8ea90b1a11bc47e9217010606d404f867f1d2608f474b409f9d52027c09041b58fca1634541854f095d055e0e883e902423aa42c687e5036a055a090c46d120a243c090857d1d521f9474b8ea30f4a4eea112c03f036e3d140dfd4c5048e3bea0dbc03f31363a420d2c1d11d420e7c2da8121807e11b447e9217010604f4aa48121036e0354c59412182423a3a094ce831e7a00fc3728bf52989030e06181a5037e04a20e3c75f038d06fe233822503a206fc12982430b3e161c8f6424384da0e4c096846b11fa240490b886b1a5260b413a41ff8e4e3d3a0dfc467044a10cc3e6839524ea06fc0328a3704fd06fe0e881ff048606fa112d5ef1c46107413b9939025a02aa094c12923c61bac11291e4837f06fc2354225a3b23f1c0df9532825304a411242539fb21bac7ed41a581860694129424384861ba42c391ea83ff3f643748fd2837f240443588fd242e119c6949503048207fc22c826a81e3181c08380f1270e06fa0d2cea5034a0fa4c3285f909424e1ccdd935a834b0a1c219805b0f9203c435381a510b61aacb8e828304ee48da143ce870dd23a2a13bc27728f90a0e1418f4527fa3b5a141c6e904c64ff47a0405b80b61ba4c25405b88ce3d0402d8f4c84a73cec21a825284e33f243748fc484a709c446682259e7a1ba479c40c38186094c112827f850209b6b5b956484a7089479d812d0726094c0e8827f1ed508961128467015604b42f4812d0faa09b421a857d05065a4c29f422582523a0c79e8ef903f23ce2061c0c31d123d3c77f82250429095ea4393450ce1030e12b8467015609b41438467034a030a143c58720823bec11b8ee6850b1504c42856d26110a0e67d858d1a25095e12b921711fa081c23942818b0e1684886427f88de23f490b803f2a5a09d4c1595bc844b485c47e822508e509de1dd99ba84eb00fcae2955a84e33c2477282371df109b623988fd242e39c401f952d1d2a091c75342579d063cf410a8ef884a7161c83f42438b0e479a112c5871e85081e2c392b483e712cc0e0d22d1d25000e001949483234c64ad1415584da11ca022c04502aa05d2028d21700a105d60058df482ab01140808155012201146dc4155b28a05546dc8dd5013a38040e0805d0322669c0ba86ef0a2d0646222809d1c02070402e81910b2611bc47f891714ce37c4333823b1c29070623380211bfd06463778dfc82ab36e40aa809d334e07cc0c881c082eb05d46f541f3813a669cc5e9867038337ac6ea8175ac8a37a20aacdb9086e110c0aa8175013a164c0f986e51cda411446681c083e7081c112846f11fe245c53381f2844b1c3c70b96451c0d081e1038de483e7199c0f942079c3e591470841759b7205540ba850b013a164c10384370d6239b41f492052af217b4138421989f637c2103cdf1088611bc47f8a67122e37ac3338dfe83e70c1c7ee41c18d9a38c20bac09d088605d40c8c6e51bfd05d625a846f11fe245c6f88dfb1bd64cbc6ff4155b17a37f43748593006e593c088844308de) (q (ReplayFast.packedGroup 6 0x484479f86f12ed208b410940b38166006405f978f1d4d02fe79e80bf1d9e110caa988ff11be614a05fc17b018502ce00c80b320f25a6c7b640b380325e3c05940bb807e21a44399503301254b2059ce8308862fd4056c03f010a525c01f952b010a011626c944d10e5007e91a8be7003d00a60058f272a1e3b8200dd60f1df1006600c8100802b5b9c2029241002a558200cc01902ea00640228467003637e401480211bfe00dca9e87371be100a600d8037008a00646fc953d005202b40788dfe815b024470080372bbe37bc6ea80011bd100a601b953d0219009637b8e24803700646dc4001848e1b9433c84452cda531447f88fd000a228c90b8001046a03cc04340198032006c059809103a9006e00c80450052006c0488f5f003200a4022801b013a02ea00dc01b004a00dc04e809108ce0084aef8f6b2d6e111443886bd2011006eca28037012202b406295df328a006c01b953d0f59006e02e80372a7a0274222803f017e006c07e86ef08da23f490b946d0d5d03f6818823b2085006e21b93e10e42111404e805d08ba01dc7ee90070dde11b447e9217253a03f409e856509ee4b44c71852b0976039c2bd801b0d920f9205fc03f088a4074377846d11fa485c05f946d1fbd031604e8091018a040e11c8f5a818b56c40e180be815b027402e80c51fd6669c05640c59eca00fc222900328da41d490b88fd2d3100a600c8091005102fe7fc82391fed00a600c802900163d84059c09d040900a600c8045005202cc8268f5f013a11147fe80db2a2221c4a95813d028202fc12390a9233a049495887e0817f04f484a8125042e455a059c0b31ebd02eead88ffc8167084482a4029b28a00dc01480bb013a54f405980e1017e03140788f6a818b02747ab80db1eda16847ac80c51ed102ce04e80b301c202fc22281032d8a036c083871110e1041eb6280db0b42111443892cb293e0504435890108e61ba484c4103a116037e04e96b7293e40ca05fc0372a7a027421b8077291a0fa496a8383208a5adc9029579052612841f48b0f017e0a04591852f0a622cac1938afc817f0fa422d84f73376108c99e849d0f2a2cac1878b14816700dca9e809d086e02fc06f900b006e0274092953d016603c480440b3a01202cc7fb8445200e4014104833f26d502ce01f843700ee116c27b8423056e02cc131857d0dd211cc47e8901242e21ac10a922d217d037e04e8272817f593c9f0827b208902ee7b29079017e02ec83a86e90b4240b40ae8472817f027480140bbb17a478c7e3809d220a036ca4f9162805302fc0e880290176040c06f8037086e04a49f095df0222041cb368907112e3d9c9818f54820f1b9401f989b2cda23f490b94191fd9040e04e900b006e0274aef8fdd2cda23f490b8f5701fb552480240bb813a0fa496a80e10176037c37280db164d02ee01b953d013a3fec11e8ff6805302fc0e880bb0052027495b846911fa485c80180fd1f9259dc8ed40bb817603447b297112b6623f490b967720e502fe01b9945017e040c04e80e1020e04d4aef81431eda1114b5788fd32923fca0a1c03708b6577c21b93e10222041ca9e8143088659b4483889711fe22142d080db000605560ca8f551eba0de47b785a9195e0c1458b41438dca00fca62966d048e23f490b817d1fc104d606f8129acda240443593e52cda240443580db00ce3da41048f58820f02748058f572cda23f490b82151ff1040e83c80fd9eca59b4069c8fd242e085481640cf83f2434a05fc0bf01a6033c06fd5b11ed9033e1f4817b240a116ccdd957909424cf403b84f729a61e243ca80cf0f1e19dc01b953d0bfa4b5414985d70dca59b447f8a670d3e0b74298956925be12fc9508171055a0d940cb892d20921dd42d2806881a70fa405f80d10dca05ec90285fd08b655e407084a909764f741ee8b6f190204d459340d1ab623f2205fc0bb07d2027403b845b09ee534c90299bb2af2128499e87890f2a02fc067d579086e0494b9499db28a6522c978801b08f102fe03b845b09ee534c1f49205337655e4250933d0f1e1e543c480372a7a17f496a8293013a02fc2be956925be12fc9508171055a0d940cb877502ca403205fc0bf2cda552c7c640bf91fa485cabc82dd0a624b7c61481e5027a3dc4873819f219d02ee1f492d5013a430c11c90d2816b56c4882402588ce008483b4019808a009474c8019016a060c23380211d4a119cca280cf0456096c8dc80952e360164219846500f2038475186ef01761c8499f8e910b4211cc47f8a67017e13f412f816729a650dcad08677094252a4b6485be817f1bbc2d08473120e225c480886b120623fc12d91b9027a01fc35880db00ce064c101820b1d42110400180bf01a6333c66680d081a711042788e9519923314a1c8251131902ee04a8ea30dde02ec04a85a108e6240443581c10082010c483889704b646e409e807f0d62036c0da80670326336466b820b01a3094458640cf88ce008475280790aca1a2c33b84330abe096c8dc816b2e364bdcb9b822b012a01642328ea30dde033c390933f2a6e2c14a9a82ed0976175c1f286c92ad215f40aa879b050a55f409840cf9d461bbc345815707ca185c36495690afa11cc482885d044e3a4a05ac00b1e3e08ac23380211e763ce4377825b012a3b3c0058f1f237204f46788cf500fe) (ReplayFast.packedGroup 6 0x5c00c8023088a56a404e90051a56349c2c3954b1ff208e41094023813a4022001c01f002e006404e8023004e3d5c233802101c23db421d844300b6011401a93e12bbe044406d800b1ec2116c2d09553000623fc4838885112e055202dc27d063615f4a9740458886036c7ac955311fe240446f886b0772072c0334027803e005c01180272bc21e047b540279ed6040c7ac402388ce006400b809d00460084090809d2b6211140598ff88047006400b8023013a007c22284f70876006409080272d6e556c96588710afa21a409e88df076e124429d8539025e25bc80485a52a89009e00f8019004e56c40e184452b5200fc022886910e623fc9659503253a54b423682cb03d604f4378820d11b622646b58d6d1759011646f83b91a4e34ac0664027ab62111401388dd11c2485c480929d08da04f437888db2019009e9178ff68047025406f40179ce2005c0ed801908ce00fc011805b004e56a4022802100ca00fc0fc8efb31a23b1202dc03f08ce016c02280210156019676b98d11e89016e31d803f00b663442c38cd119a603c4762405bab623b42022cf4331a23b52011c017003e00642339945008a0084753806508ce00840ed802300b609542364023887200fc0ed85b50f925acc011983f03f24a740a88efa80cb119c1d980bd1d5201943e4812d2b1a0962022c019002e01140ed84f31d49011600b81db003202d40c1801f0032651475380b90c4e02b40228241027a1b5c933972706a502e605c813d008902e62da839f265202b40228241259a4abc2128a37018e0d4a05ac0951d49005e00b8e7081571114ad880ad048e3b1200bc0170156119c09f8ea68167091c05640ab803211140a680ac808b1114a3b9563008a4a7200bc467015639c4005823f0032007cca284452b5202cc0e180171e9633fc67e8d011e46118477e821308da1bc47a687f3329e0b043e287b909761c949778200802f02cc00f817b047e651400b86f10b563a9c1888ea8802f070c00c84452b5200fc005823f0a8a0e8c233846d2b7a62cc42f94c511fe23f40f582cb0482485c106929d113202e41ad888b115267545d68159049e33ac68580eb2872116c313801702a603cc61940b380321114ad4823f003e02cc7a58cff19fa5f1480e822d07721bc446e8f4d242e50a446d40b3b28a02cc37880b5245e237c05d839f2e2608ec78140b58b563bb41888eee81671114ad4846d2d76217c2f28cd90345025633c86e5088659b448289472f4a23f490b95a92a1e00fcade98b310be531494e80b9059605da031c6811ff1007e00f809100c502262f2970280c7119c0318021016a3dac05a808900c6007c00c809501663d9cbb68f688167006400f8063011202d404a809d1ed256a437785dd246a03f420488e50afa166c2cc85791f1e02cc18c4095874602547b3844109ce59ec39888fe812b118404e81d50c4e02fc06180952dea012c37881111f1e4af49f040c39ef602562cd934b268e025205fc461245e239c437828b0b360256bab8095262d02d600c969b0113007c0448f6481671a7c3f9839503a5025601e95d281130274ad8900280c7018c00c80892f1e3db2044c0192d36018e7b28089007e007c04e809500c64adc069846a812b441cc6891da8113006400f809d00c6022404a827101d1025608d95b1019e440a044c00b013a0eccca280950112088c0598d1d1f663f1c21e8d230bf656349bb84a70e924ebc07393d28167088c1d980b5087a348c2fd958d26ee521c3a493af27a6129c07382048113018c0448f850b4211ac47f88df2f59022604495b12185022604499932b62434a04ac09d00c602540598fc90dca03a2059c63b023600fc0e186e52cda5314ade98b310be23f41258249048e0b2c90b90d31afa57c41064095812a07847e440958c76027404a91431aee35d4326966c812b543c044c0d1220d018e22284431f91007e00c80b3328a02fc2338021003e018c04a98550112030cb788f428187030c07ec6ef03ad030e1d18f410882139cb3d891f11fd022606180950111030e005846700423c8422084e72cf623fc79280af8746053a044d85508ca016431383e509625d5cb788ed080c7002c12d846700420ecc04a8cf71e763b3c78f8f3700b246e422097032b52175cc978f390446189c0d98089255e19bc36b825f0d1a1dbc401401f8016096c2338021012a030c00f8f251daa46e40b580ae803f030c07e809500160404031801f1e45040606180fd012a096c8dc816b0766119c20295610ac6164c02581c9324d03f60c180c588ca096c02c81fb2371030e04a800b08ca096c233802107663cec7678f1f00b246e40fd8f392dce56a491a86ef0bba185c20488e52de615e442e857d0b4a1a7c3288f3f0f361d848e740bf803203f423380c3003202cc01080bf0202031400c96f52d361bbc743410188ce0084062863b0016040473f806319d633a4b2a88ff11be3bd4917821282031184313969b1cea19ac2cd84992dea036c203959112161a5c25882bd215d030e00c80c301fb03f40ed94e881fb076c23380b30042006467a8cf11d063cecad48ef9040e03c6aa588ff2f32084a061c0bf01660064233802101860316b4d8e888187164c24c969b269608a428d40bf88ce02cc01086b1003233d46788e8303e23cec22295a91e72189c77c80ad0482)))) (q (q (ReplayFast.packedGroup 6 0x647688e7500aa3b1200cd8552b6623f433c84670b7200640288e7900ea032200cc1c91e81005600080991d4d0026004869100020264b134009802600140e886e52bae23f400080990012014408a400987163b9a002c009002a1b9422186790002116c9608617000a004c0038e832b6624144a38bf50d89005600080050d220064b138015003300041f5805308b60f7c25f92c104f208849fb80170b921804ba58632802f0fac029845b07be12ec0e38033078e18540f14015888619e4372800108b64b0430b8005000e56cc48289470d861f8c362835d120e225c47f8a6707d6014c1ef84bb00261a440198467282e005c03d8503002a00b4b0f85c127b215dc2eb813d01fe04141e383152b0601bc1a398d8802f19e422186e52b6624144a397a511fe221448b88fd0d22035c00b807301f60c1c9748231043d005e73982471d5d0056000845b2582505c30b86790dca110c00280072b6624144a386c5048223fc533891707d6014c1ef84bb097e1a44019807b005a00541e385d72d3e051cbee98d8802b1a4400084912b0601bc02b98d9072a0d0405b83488027024c00040078b26001a004c001000a3a9a003c5a11d9d00161f5805308b60f7c25d9205319255e2001d6790995000600c8069000200240028015088a000c00b95e12b5238fc11c901c8003000c005800100d200240028dc52bc2012a000c00700d20004ca28009000a000c00b845d0c4e01dc21d953d2bc204bc009800f035615b400e805b2e0617946f6401d893613dc16784bb0d161c943e086610a82158c2b0874f0fc21b5cb0d8346800f01a400f8009000a000c00b8e152bc208e47094005800637e40348015088a000c00f8005010211ac47e8deb1bde19ec0038dfa800b0054222859308d623fc0028069002a111400f80030b2611ac47f88df245e002c0008009002e09e403b8deb1106010c01a8de90246517c00e8df48087000c6f6400591be01a400183871bf900060018e010012005c00095e100f201a2000c0690012000c00b8001024600540218e3b048e01c43728679074656bcb9794c511fe23f427280051146485c11a819f05ca04f4085404380ce007c00186b11bd6010c03486e52b5e23fc47e9217002a01c422181f72a1e005c00480010246002cca280031bea37f465f8ded1bde517c111819f082a04f42f780b0802b000c0338dd48003007c033804500d2000c00a8e0b000238ea00ac06900060052022c0030d6201941d18dd9008a377a040c16d096a397203cc003310101a60018dff00cb000c0058df508ce00840018e01002e000c03280092a7a04bcaf08013001e019c03c8083010257743f0948b25e204f4172808d00d2378c80e8681048e067c0dd9214811b1f5471196bf2f01020e00b806501ca002203cc447297101a671296cb1c7d01960018069003e119c00b802100ca0244021869280d3007c03285a1088611ac47f88df003e005c0048077087a116c0b18cbd08ce00841dc85d72af6170422d86a70d520ba43e88687166a4b3ca0d40678122005a032c0031bd5018e23381bc80b738bc11c8e3c809738ac11c8e36804b5fdc91740098096005c21d8009024a4f8400180251c4e38cc02d82392089009621d812527c2016c6ff823b0049016e21d812509fa4ac408493eb29160dacb5f819a801300240018df108ce00846f7823b1bfd0026001801f002e37a40048e170e1e391c0a096af11fa485c0cf8e32801302446f581131bde0b9c6ea814100123802025c003009637e202cc6ef317d015e2cd826880970064001801f0432012a021c0431baa37ec02888fc80131a04123819f10e62214451800901e901062228040808b375c6f280a51bcd010e25a967b2f0a11aa020c49928b1007e04e8017800636e200ac3a32eb637a2001c0030122000c00f8019328a005c00a816908ce0ecc05e8ea908ce0084c2685a1004f11ac47f88df057d00560058e9b08ce00841d9971b002a020c0138e2304b1009eb8d8083087201e423184f70846058c582958d30da4d6c9d784bb01ce14bc59a401780060064ca2801702d2002c01390610016119c0778f2119da3c9c22097032a9e096c23295a90bae179447f8f231dc202bc02b84f11dea3ad4a4a803d011a4cacb7e81a6804f0064001801702d23a940138ea1088213ca013c0591d421104aa7858f11fa23dc013825b0356189c8dc84b10b8a1b5a013c46701de3a9a011c3a329721a04a38401783063a940018467328a008c582971b002e118c0778ea704b64cfc062973705da46e42a2807f00320ecc23385a101b61014ab085630ade2c8c5e98bfd18e20b840ce81eb00d21fb2011c00b0046009c830402380463a92013c00b1dc208e477a402388ce651400c8003002e0164b8d846300fe0ecc07786fd04b60314b9a91b92dce3ba4307813d0c5e0bb415d80190772239c43788e325c20ecc23385a101b64c5c20280fd0326010c0208bff19fe33f4128401782d2000e00f8019002e000c0118045004e3d9cb8185d730da119c1d980bd1edd011600c801f002e000c0118027008a00d4af095df1ece3d747aa80f91eb501160138f6b1ece02247ac4027813a3d5a011c003002e007c00c80232b62027401380352bbe3f742338021007e0e8c802900b00c623ea013c09d08ce00847fb900b33263fe2011d5b10006) (q (ReplayFast.packedGroup 6 0x504172810f1d1d001600080130132018c233800b0002004c04c80050dd61ba4004817b088a01fc003800d0746006400a85b900361adc0b094ad045e0fc4b818bd30bae0734abd86752bfe305200dc00b000a002477281851dcd0056000807f001205ec00980990016003400c8053000a1bac3748cbd08b615b40b0822f07e2321c1f084bf09761894a56862b127e007414f87f70ace19643b5957b04ae4f4c14687b70a021e6417a8eb1026e5a6c2bf8f088017000404c80050dd63aa4004800d0b4211140138012800b0004009809900c6003400a800b0002004c04c800902f6111403f800508ce001c23788ff120a23f445188df128e485c00c8053309e0fc400d8681048e06ec11b819f046a1b143638141029605243c292a30c2e231c1f0897b08b602f4b044019803e07c200ac00b001a000404c84452c1e3b92005c00d00160064000801301325af42eb8015045e388c24083f10cea2f64aff85c6802b003400c96cb0029006600c8000803b000411783f100a6004c65e845b190e0f8425f84bb0c4a24fc15c876f0cea06c42b340098012000404c8e9080330264749401380263a940008099000200640498029003a00b4012802f1ce200cc000818329aa3a9a019c0330296163c000822f03b61b94ad9989b11fa00f490b808704825f74ad988fd11ee24144a386e50cf2076c000818307e2617c01a403380661a64b8140338066052c2c79513120e225c0c18001006253540d68f0d01aa064c18e818e8067076c0a5858f2b6623f490b80870496067c33c86e5120a251cbd28907112e0004018822f0066064c06a9995035d00ce0a5858f2b6623f490b819f0dca626c0248047074601c4a3484ed09de5c0c2f185d91de2336c1bb402f805a009401480190b1e00bc01940358d86073c2ac4033811200040ef94d51dd900beba095b2805b00247484019805200740028f15000a0024764858f0002024c73e80190296535478d95b311fa485c0cf8ef28053004c00e8ea11d465db40064025803a3a82006c013001900760098025001a002400e8029005a001c00080310126060c22d94d5190e06b4ca884b101aa5722016c00b0002024c7418f1f08b653541f88f3d2b821b9430b8bf52fad00960068009003a0094003802d0002024c00f94d532a25d04235402d8016000478f8ee529aa543c79e4025801a002400e8ee9000e00b401282992a9500960008093322e1264012402d9e720164772401f803e53a2014c00d0002024c00e98511d46009637785dd076a2384480969908e61114962401f887e076200ec001013200040498e71003a00040c194d51d465fa4006401d800200a400e802f2a790076014801d000200c4004818308b6007c0d68c87097e038c1108093071a60ba00fc0010126003475197e91ce100760048005000201840128009005a007422d801f00020fc4ae08617012600149648e7d2b6624144a381a12f2100b60168ea32d963a4a016c0050a1d00a6000809902bd009676b8f1b049a0094776401faa1e3a4a00ec029003300140d44017855e582a006ce99000b00140008467004202647528001000a0034679800b00ba007a006c00d002b000404c8ea2801b00b4006801d000208840028099003200240038cf3012600cc3778015198639e403a867b001639fc1f5805323fe626454784b101aa5bb42398e8511fe240425d801714ce23e40c885d70c1213843fc869f17c21d943cd99731d1900563778445000a006400080990012001c00e801508de240447c88ff00a60fac8ff822131320354258802d1d2a2a3c26f8491011e0eb2016c001003a0884002800d01320064004800708ce024c79c8e831d9e07c477c86ef2d5e0fac02991ff313219ec47f89010962035453388f909be138424887610eca0f1c79f85d7072a1a7c3cd8420803b000404c8198801b000404c800508ce0084752800101323a5c00080930132013c0008009001a026400c801d006a00b41f583cb000e111408c87ab000a000404c965528b223fc248891714ce0f1c2eb814704761bbc06e402d805a002c783402d8016087200ecf0904763be2006c01308ce0014010800d04c24112006c005000233cc006805d013d0036c6b800100320024003802d08ce0014010800d00a60fac8ff803308ba4b04a0b862d2ebe105c2a485550b9633cc3d58035023200741f58053038e349461797f504366264170813b16b23a8a01ac23b1d8900b65df8ee4803b1f742e08c6e801b0034005823d1dc1003676e800d1e0d00660008cf3000a00cc21980190e42088400a83eb00a61734b2d845d313247fccdd80a309425934a1b82d508e9006623380050042000400a94d5003900160058019005a32f4000800508660fac029965b038e51f42508d510f7a1aaa00cc019005b000400fc0991d35006600080050866596cb4b80a307d6014c0198019003a08849fb802d003e4a9c0ee402dab8651444e8401f803e107c22d924913a2578c2a8401f80a60f7cae195e32c9900762199697271a0714baf40198002001404c8ea5000218840cc4005800a005600080990305004e04c8000800b000404c8009000a3a9409580008013028c0004005800202640048f3d0012000404c800500261b9479b8ecf1d06052c63c951280130054000800507d6004c04c800925860744c2a95b311fa) (ReplayFast.packedGroup 6 0x65c40988027008201fc0b986a5008a109c01f853e808b1a1401084572a0a10c4211805f2a4501061f6880e807b000400e801b32e204c4013802108ae1a1402084010096010c3de803d0a650106000801d003665c409880270056038401b87bd007200f601e8001003a006c03f817301c200849a1803f88f600b201ed93704ce014201cc02108ae10c434284230a6601542949335009500de0218000806b07bc0254027804210c41a187c90b62009a016d28113d5009e29f853d18c61214255401d804e00740054027801a007603d800100fe1a14010843108ae5414211850509fa009c00e8053006e00a4a3f958b00be045a014d58302b612a200ec027003a00043428021086201ec22b842309fa012401a8029005a413cc2e8dfa805b04642cb8685004210c403d8457084613940a593fd005a50fc6f94035805241cc9fc8df88053014c0004027800201243428021086201ec22b84230a0a13f40138029003a046401a80392a0a372c67c8045007a3c84afe886703cd00f601084310d0a1a94ac1959a80734ff46dc40358d0a0084218807b08ae108c27e85050045009e00e80010d0a0084218807b08ae108c2728049005200d400d8026806b04642cb814b27fa005c6e19307005a2452014c00100921a14010843100f6115c21184fd00520072016c44f242e23dc043855704821f8c0284029860222d400d907327fa37e2013cdcb30ba3c52011d4cb10ca180c254401d8002007400fc0a10041007600d80010d0a0084218807b08ae108c27e8049003a410445a93fd1be100760008685004210c403d8457084613f4282950500920074ca280453041007607080010042115c2188685094e57d42dd8055009e52fc32d840100564cd200dc001002f029c010401581aa0634007cb03177206245a94009885e22dc921802880030024000800b8142006a004c00d00030024000800b0142008c03980992bc20054917823911ce005c43793e48017001405380010012010421785a7007a62a46dc8ea5005a3a8a000c00f0016007c004801d006e54f4011823b0001003e050800b804e3a94002801901c2002403f800f1d32002c1f398dd02e600c4580400b8012002c74d401981b636e2007c03f00163a6c00c8047006a115c03d842f09fa108c346994507ce11f4cdd852d2b16566c0078039023e0f7cc5381a4808f63741f38e98807f002c74d8019007e011c01ac0351b85011eac7845700f610bc27e84230d160f9ccdd80472d1a562caa387c10072047a01fc1272b1e10bc2d38069116e676c6e18bdd0f9a036c78e85a31671006602e83ed1b86637401a400b879600f432340098012002c04c80050012029c005c00b00ae3a7a005c01930ba02840054019b0ba36e2004c0090132009c004c0090046028475280098012006482680090142002400c8dc301b6165c07084a7313a018a00cc0a11d3e02846dc80410b2e006406d80e100b2018401c80db007e165c21680671d360f9cac597610c2a016a033c457089601bc02d87f30b5a0e544108855084a1d842b884b100cd01be34681fc80b7016c01c806f08f62ce4304869b0fae2d02037c42d24aa0f0caa0869b1655018600c85970082036c070806f00e210b41f392552ec2115c02d8995059e0184345862d0a2a1b52030c3e700c2566ca098b2b0f463aa2030d54126be0182038ce9b01b64b2c43388e9242e165c02d92190a86090430b92111d461bb4754406f885a00642cb804101b6038402c830108ae65141f9805d29fa115474d92cb10ce57f433b8071325a01ba038c44b01b6265416789970c7601c4965887110d2219c436813d10fe485c47492e1121a5e5c90c954d096201d406c83c080eb036c2cb84912a82138c595851102724cb200cc0a1001b00347534009803e002c0048005086e00dc00c811100f900662cb80db00ea225400c4075b34e01ce000823b003901be0998afc80d301ec09385a7116e19b497b405db28a0172033c3cf11de2434270401b801a006a032c3f9297d018e598847b163d003603f800c80c32c9434b8b2a80b72c9c23d8b3c80b304ec45a8afd08f62bfa02bc0a1001101562128144805f00bc0bf405381360082028c02f2895010e02194c2809f65f4010404b917a0082024c0430a8d011e25199b4808b10d40c5404388620082017c45700410036006802f01320284228800b003a091c88e40419b7200d601f8035242e59dc750403daa4200d4bde8e9a806b219c98b8db88063052c018402f801a009c0178e7080670fcc2fc999e8063050475d402f9b7200fc22893e510ce485c0a68084805b5fbc91a40298b4e676a013c0a70009009605480048003000481e4023800241b200fc00120950076000902a80370004837401980023fa200bc0011c7100560009016802700047b1400d801a004c0508e90802702a4006c007013a0012005c0011bed00260009066800f000480040059d3a00060008093000a02647384005800202640098063001200340038013000a17ec174958d0f36000411093af2c4a521c69196b1013205ec018807f197a119c010928504d6005cc11808b06de0da4071810f035a64d402081f0800f000404c8ea3001a001c2eb96aa800f003400494b911fa485c47f88a3000a000404c8221088a01c4b1193af03723a5434082470046067c11a84e5027a))) (q (ReplayFast.packedGroup 5 0x108a00ac02108ae1a14ac287f307ce1b54060804e80230084218868500460fd44df8a1e801f01fc00e8173001264d40998001002e0384018801915f1000e00e8009326a04cc000802108621a1403f800f0022000c00b80e10036010c4f7962d0e7a0a74950802703022be400a8b4c804f115c23d89bf0a2a5dec190401b8002002400e8133326a129c0078003002e0384010845708621a1401b801b00962ccc013865b009d009e36a86d90ad615bc13389870845006e342802108624ddc01d845700fe11ec02789bf0e8a17ac21183210aba4d8c64840038002003c0088009094e008422b84310d0a00ac00d80e1004e012c599840107a60f5436a86d90ade099c4c38002804f00dc000801d001e004400499350266008422b84310d0a11ec4df849d0a2a013c02886d50e8a49ec13385c92f820c82008c02108ae1a1410795850b5a1fcc36a80110cbe061a008c0212b0a16b43f980110f86115c34286d5041e5414053840104ca18b41e9804f0c224db41c097fb01d9004601084570d0a1b5421886a510a6213432d82db0891003e00484a70002008422b800f0b76012c01b801100ca009c0274011800200242dd804b00fe00740b999350266008422b84310d0a00ac00883ef00d601b401c83b101ee2fc2008c07f003a05ccc9a813301c200c41d8400f8002013c00d80e1006e003c03f801d02e60024253993502660004013804b108a0042013c0e100fe00740b98009094e64d409980010042115c34286650cb6009c1d886d9080e05040a58241223a3832013c07f003a05cc2538665076205040a580cb288e42ca007c027003a0024253993502660004010845708621a1401b800f005a108cc4e89c2805b1edc01084570d0a4c4c28484892d06639c41d938b0069003e03f801d02e664d409980e100620ec457c8b4f108a58b426c800e804f000401084312f4d00460f683b0801300043428021003a002400898dd2bde04c445b83bb009d00460008009005a007400d802701c20042016c02108ae1a1401982c52cbd004601084570d0a00ac021802d002200bc027803998ba0134a60402f80420f9cac5852f009500b601084570d0a534c299803909f214a408e402780421a141a187c90b625ea41dd95ef2f39002600d80e10002008422b8685003a01fc01684f709ea169caf78131004e22dc0048573254223c46a18a6f06f641240898ff4805b00043428021003a006ccb88131004e00f4020807f08ae10c49bb803b007e1f3c022804f00021ef400e807f02e600b401084570d0a19a432d802f2bf10116a82842300be53fc02a403f80360004342803d004210c49bb803b003a) (q (ReplayFast.packedGroup 2 0xe0008002800b00040094003802602440024001800602740004003804a000600180a100023a42001c0070003000c000800a80070034000c001003e000400e8009026664d4001825d001e004407080150056006401580168033008421886850052120c1bd8a1e802f6514342802108ae5414218861331de) (ReplayFast.packedGroup 0 0x3000a02840004003812e000a000c0011ce1)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38779 : (runProg 6 (evenMask 217) (s38779,get4 s38779 0) p38779).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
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
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4503 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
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
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6033 := (m.poolC false [5, 9] [24] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [58] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 12] [24] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [58] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6049 := (m.poolC false [5, 20] [24] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 20] [58] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [24] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [58] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [58] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6297 := (m.poolC false [15, 20] [24] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 29] [58] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6327 := (m.poolC false [15, 45] [58] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [58] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6427 := (m.poolC false [20, 45] [58] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [58] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6661 := (m.poolC false [45, 53] [24] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6677 := (m.poolC false [46, 53] [24] 0 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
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
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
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
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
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
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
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
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h2 h6 h8 h10 h22 h24 h36 h38 h44 h72 h74 h85 h88 h108 h120
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u86 := (R u22 Z1095 22)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s38779 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3259,(R (R Z7194 u10 10) u74 74),(R u1 Z8 1)⟩,⟨Z992,(R Z4274 u36 36),Z992,Z992⟩,⟨(R Z1868 u108 108),(R Z5548 u36 36),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2583,(R (R Z6762 u10 10) u74 74),Z2583,Z2583⟩⟩,⟨⟨(R Z321 u8 8),Z3437,(R (R Z7285 u10 10) u74 74),(R Z321 u8 8)⟩,⟨(R Z1330 u10 10),(R Z4562 u36 36),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u57 Z2076 57),(R (R Z5783 u36 36) u120 120),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u37 Z2716 37),(R Z6893 u6 6),(R u37 Z2716 37),(R u37 Z2716 37)⟩⟩,⟨⟨Z647,Z3691,Z7474,Z647⟩,⟨Z1500,(R Z4927 u36 36),Z1500,Z1500⟩,⟨(R u101 Z2316 101),(R Z6088 u6 6),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z2916 57),(R (R Z6969 u6 6) u85 85),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z781,Z3891,Z7743,Z781⟩,⟨(R Z1630 u24 24),Z5145,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2437,Z6497,Z2437,Z2437⟩,⟨(R u57 Z3112 57),Z7072,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3276,(R (R Z7213 u10 10) u74 74),(R u65 Z28 65)⟩,⟨(R u88 Z1027 88),Z4404,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R u101 Z1898 101),(R Z5647 u120 120),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2618,Z6791,Z2618,Z2618⟩⟩,⟨⟨(R u88 (R u72 Z395 72) 88),Z3515,Z7344,(R u88 (R u72 Z395 72) 88)⟩,⟨(R u91 Z1380 91),Z4596,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2148,Z5850,Z2148,Z2148⟩,⟨Z2784,(R (R (R Z6912 u6 6) u10 10) u74 74),Z2784,Z2784⟩⟩,⟨⟨Z701,Z3752,(R Z7491 u85 85),Z701⟩,⟨Z1516,(R Z5013 u36 36),Z1516,Z1516⟩,⟨(R Z2354 u38 38),Z6154,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 Z2943 121),(R Z7004 u6 6),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u72 Z811 72),Z4094,Z7771,(R u72 Z811 72)⟩,⟨Z1655,Z5180,Z1655,Z1655⟩,⟨(R u44 Z2453 44),Z6572,(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3169,(R Z7104 u85 85),Z3169,Z3169⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3297,(R (R Z7243 u10 10) u74 74),(R u1 Z90 1)⟩,⟨Z1148,Z4464,Z1148,Z1148⟩,⟨(R u37 Z1960 37),Z5733,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2651,(R Z6815 u85 85),Z2651,Z2651⟩⟩,⟨⟨(R u91 Z541 91),Z3575,Z7401,(R u91 Z541 91)⟩,⟨(R u27 Z1397 27),(R Z4657 u120 120),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2217 u108 108),Z6016,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z2824,(R Z6931 u6 6),Z2824,Z2824⟩⟩,⟨⟨Z726,Z3811,Z7554,Z726⟩,⟨(R Z1548 u86 86),Z5040,(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨Z2380,(R (R Z6220 u10 10) u74 74),Z2380,Z2380⟩,⟨(R u121 Z2975 121),(R Z7027 u6 6),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R Z878 u85 85),(R Z4152 u36 36),Z7794,(R Z878 u85 85)⟩,⟨Z1759,Z5293,Z1759,Z1759⟩,⟨(R Z2487 u108 108),(R (R Z6718 u6 6) u85 85),(R Z2487 u108 108),(R Z2487 u108 108)⟩,⟨Z3194,Z7151,Z3194,Z3194⟩⟩⟩,⟨⟨⟨Z141,Z3337,(R (R Z7262 u10 10) u74 74),Z141⟩,⟨(R Z1200 u85 85),(R Z4516 u36 36),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u101 Z1998 101),(R (R Z5764 u36 36) u120 120),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2682,Z6871,Z2682,Z2682⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z3635,Z7438,(R (R Z613 u74 74) u108 108)⟩,⟨(R u91 Z1430 91),Z4700,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u44 (R Z2248 u36 36) 44),(R Z6061 u6 6),(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨Z2860,(R Z6950 u6 6),Z2860,Z2860⟩⟩,⟨⟨Z757,Z3859,(R Z7611 u85 85),Z757⟩,⟨(R u91 Z1580 91),(R Z5084 u120 120),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2414,Z6328,Z2414,Z2414⟩,⟨Z3052,(R (R Z7044 u10 10) u74 74),Z3052,Z3052⟩⟩,⟨⟨(R Z932 u86 86),Z4192,Z7838,(R Z932 u86 86)⟩,⟨Z1814,Z5383,Z1814,Z1814⟩,⟨Z2557,Z6743,Z2557,Z2557⟩,⟨Z3210,(R (R (R Z7175 u10 10) u74 74) u85 85),Z3210,Z3210⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3264,(R (R Z7199 u10 10) u74 74),(R u1 Z15 1)⟩,⟨Z1005,Z4288,Z1005,Z1005⟩,⟨(R u37 Z1880 37),(R Z5594 u120 120),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2587,Z6769,Z2587,Z2587⟩⟩,⟨⟨(R u72 Z331 72),Z3456,(R (R Z7289 u10 10) u74 74),(R u72 Z331 72)⟩,⟨Z1351,(R Z4570 u36 36),Z1351,Z1351⟩,⟨(R u121 Z2102 121),(R Z5788 u36 36),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u101 Z2734 101),(R Z6898 u6 6),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z666,Z3719,Z7478,Z666⟩,⟨Z1504,Z4945,Z1504,Z1504⟩,⟨Z2325,(R Z6093 u6 6),Z2325,Z2325⟩,⟨(R u121 Z2931 121),(R Z6986 u6 6),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z789,Z4056,Z7747,Z789⟩,⟨(R u88 Z1640 88),(R Z5154 u36 36),(R u88 Z1640 88),(R u88 Z1640 88)⟩,⟨(R u44 Z2441 44),Z6534,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨(R u121 Z3136 121),Z7078,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3280,(R (R (R Z7218 u10 10) u74 74) u85 85),(R u65 Z32 65)⟩,⟨Z1031,Z4420,Z1031,Z1031⟩,⟨(R u101 Z1903 101),(R Z5665 u36 36),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2627,Z6796,Z2627,Z2627⟩⟩,⟨⟨(R u88 (R u72 Z399 72) 88),Z3536,Z7360,(R u88 (R u72 Z399 72) 88)⟩,⟨(R u91 Z1384 91),Z4612,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R Z2166 u74 74) u108 108),Z5854,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,⟨(R (R Z2802 u86 86) u120 120),(R (R (R Z6916 u6 6) u10 10) u74 74),(R (R Z2802 u86 86) u120 120),(R (R Z2802 u86 86) u120 120)⟩⟩,⟨⟨Z711,Z3757,(R Z7499 u85 85),Z711⟩,⟨(R u22 Z1520 22),(R Z5018 u36 36),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨Z2361,(R (R Z6174 u10 10) u74 74),Z2361,Z2361⟩,⟨(R u57 Z2947 57),(R Z7008 u6 6),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z816,Z4104,Z7775,Z816⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z5188 u120 120),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2464,Z6618,Z2464,Z2464⟩,⟨Z3175,Z7128,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3306,(R (R Z7247 u10 10) u74 74),(R u1 Z100 1)⟩,⟨Z1167,(R Z4476 u36 36),Z1167,Z1167⟩,⟨(R u37 Z1970 37),Z5737,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2658,Z6840,Z2658,Z2658⟩⟩,⟨⟨(R u91 Z550 91),Z3593,Z7408,(R u91 Z550 91)⟩,⟨(R u27 Z1401 27),Z4662,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2222,(R (R (R Z6035 u6 6) u10 10) u74 74),Z2222,Z2222⟩,⟨Z2843,(R Z6936 u6 6),Z2843,Z2843⟩⟩,⟨⟨Z732,Z3826,(R Z7578 u85 85),Z732⟩,⟨(R Z1552 u86 86),(R Z5052 u120 120),(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨Z2389,(R (R Z6228 u10 10) u74 74),Z2389,Z2389⟩,⟨(R u121 Z2979 121),(R Z7031 u6 6),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u22 Z894 22),Z4160,Z7808,(R u22 Z894 22)⟩,⟨Z1763,(R Z5342 u36 36),Z1763,Z1763⟩,⟨(R u121 Z2516 121),(R Z6725 u6 6),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3198,Z7161,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u72 Z184 72),Z3352,(R (R Z7267 u10 10) u74 74),(R u72 Z184 72)⟩,⟨(R u88 (R u72 Z1244 72) 88),Z4528,(R u88 (R u72 Z1244 72) 88),(R u88 (R u72 Z1244 72) 88)⟩,⟨(R (R Z2032 u36 36) u38 38),(R Z5769 u36 36),(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,⟨Z2689,Z6876,Z2689,Z2689⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z3642,Z7444,(R (R Z617 u74 74) u108 108)⟩,⟨Z1468,(R Z4712 u120 120),Z1468,Z1468⟩,⟨(R u37 Z2284 37),(R Z6065 u6 6),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z2865,(R Z6955 u6 6),Z2865,Z2865⟩⟩,⟨⟨Z764,Z3864,Z7693,Z764⟩,⟨(R u91 Z1590 91),Z5116,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2418,Z6343,Z2418,Z2418⟩,⟨Z3074,(R (R Z7049 u10 10) u74 74),Z3074,Z3074⟩⟩,⟨⟨Z936,Z4212,Z7845,Z936⟩,⟨Z1847,(R Z5399 u120 120),Z1847,Z1847⟩,⟨Z2563,(R (R Z6748 u10 10) u74 74),Z2563,Z2563⟩,⟨Z3233,(R (R Z7180 u10 10) u74 74),Z3233,Z3233⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3268,(R (R Z7204 u10 10) u74 74),(R u65 Z20 65)⟩,⟨(R Z1014 u24 24),Z4304,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u101 Z1890 101),Z5607,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2591,Z6776,Z2591,Z2591⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),Z3470,Z7310,(R u88 (R u72 Z382 72) 88)⟩,⟨(R Z1357 u74 74),(R (R Z4576 u36 36) u120 120),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2117,Z5799,Z2117,Z2117⟩,⟨Z2753,(R (R (R Z6902 u6 6) u10 10) u74 74),Z2753,Z2753⟩⟩,⟨⟨Z671,Z3737,Z7482,Z671⟩,⟨(R u22 Z1508 22),(R Z4987 u120 120),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨Z2339,(R Z6099 u6 6),Z2339,Z2339⟩,⟨(R u121 Z2935 121),(R Z6993 u6 6),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z801 u8 8),Z4078,Z7757,(R Z801 u8 8)⟩,⟨Z1645,Z5165,Z1645,Z1645⟩,⟨Z2445,Z6550,Z2445,Z2445⟩,⟨(R u121 Z3143 121),Z7085,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3284,(R (R (R Z7223 u10 10) u74 74) u85 85),(R u65 Z64 65)⟩,⟨(R u22 Z1044 22),Z4436,(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨(R u101 Z1934 101),(R Z5689 u120 120),(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨Z2641,Z6803,Z2641,Z2641⟩⟩,⟨⟨(R u65 Z443 65),Z3563,Z7372,(R u65 Z443 65)⟩,⟨(R u91 Z1389 91),Z4628,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2170,(R Z5869 u120 120),Z2170,Z2170⟩,⟨Z2806,(R Z6921 u6 6),Z2806,Z2806⟩⟩,⟨⟨(R Z718 u74 74),Z3778,Z7523,(R Z718 u74 74)⟩,⟨Z1532,Z5022,Z1532,Z1532⟩,⟨Z2368,(R (R Z6190 u10 10) u74 74),Z2368,Z2368⟩,⟨(R u57 Z2951 57),(R Z7013 u6 6),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u72 Z820 72),Z4120,Z7785,(R u72 Z820 72)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5201,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2475,Z6676,Z2475,Z2475⟩,⟨Z3181,Z7134,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3313,(R (R Z7253 u10 10) u74 74),(R u65 Z117 65)⟩,⟨(R Z1173 u24 24),Z4488,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u37 Z1974 37),Z5750,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R Z2668 u36 36),Z6845,(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R u91 Z558 91),Z3613,(R Z7413 u85 85),(R u91 Z558 91)⟩,⟨(R u91 Z1421 91),Z4670,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u44 Z2229 44),(R Z6041 u6 6),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨Z2850,(R Z6941 u6 6),Z2850,Z2850⟩⟩,⟨⟨Z739,Z3832,(R Z7591 u85 85),Z739⟩,⟨(R u27 Z1559 27),Z5065,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2401,Z6286,Z2401,Z2401⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7035 u6 6),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z913,Z4164,Z7814,Z913⟩,⟨(R Z1788 u36 36),(R Z5373 u36 36),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u121 Z2529 121),(R Z6729 u6 6),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3202,Z7166,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3382,(R (R Z7271 u10 10) u74 74),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z4540 u120 120),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R (R Z2036 u8 8) u36 36),(R Z5773 u36 36),(R (R Z2036 u8 8) u36 36),(R (R Z2036 u8 8) u36 36)⟩,⟨(R Z2696 u120 120),(R (R (R Z6884 u6 6) u10 10) u74 74),(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨Z631,Z3649,Z7449,Z631⟩,⟨Z1477,Z4724,Z1477,Z1477⟩,⟨(R u37 Z2291 37),(R Z6077 u6 6),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z2873,(R (R Z6960 u6 6) u85 85),Z2873,Z2873⟩⟩,⟨⟨Z771,Z3875,Z7703,Z771⟩,⟨(R u91 Z1597 91),Z5127,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2429,Z6364,Z2429,Z2429⟩,⟨(R Z3099 u108 108),Z7053,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u91 Z971 91),Z4228,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1854,(R Z5404 u120 120),Z1854,Z1854⟩,⟨Z2573,(R (R Z6753 u10 10) u74 74),Z2573,Z2573⟩,⟨Z3240,(R (R Z7185 u10 10) u74 74),Z3240,Z3240⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3272,(R (R Z7209 u10 10) u74 74),(R u65 Z24 65)⟩,⟨Z1019,(R Z4384 u36 36),Z1019,Z1019⟩,⟨(R u101 Z1894 101),(R (R Z5613 u36 36) u120 120),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2597,Z6787,Z2597,Z2597⟩⟩,⟨⟨(R u88 (R u72 Z391 72) 88),Z3508,(R Z7328 u85 85),(R u88 (R u72 Z391 72) 88)⟩,⟨(R u27 Z1371 27),(R Z4584 u36 36),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u44 Z2128 44),Z5845,(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨(R u22 Z2766 22),(R (R (R Z6907 u6 6) u10 10) u74 74),(R u22 Z2766 22),(R u22 Z2766 22)⟩⟩,⟨⟨Z687,Z3745,Z7486,Z687⟩,⟨Z1512,Z5005,Z1512,Z1512⟩,⟨Z2348,Z6114,Z2348,Z2348⟩,⟨(R u121 Z2939 121),(R Z6998 u6 6),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z806,(R Z4084 u36 36),Z7763,Z806⟩,⟨(R u88 Z1649 88),Z5175,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2449,Z6558,Z2449,Z2449⟩,⟨Z3155,Z7090,Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3291,(R (R Z7238 u10 10) u74 74),(R u65 Z71 65)⟩,⟨(R u22 Z1102 22),Z4452,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨(R u101 Z1939 101),(R Z5710 u36 36),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2646,(R Z6810 u85 85),Z2646,Z2646⟩⟩,⟨⟨(R u27 Z518 27),Z3569,Z7390,(R u27 Z518 27)⟩,⟨(R u91 Z1393 91),Z4644,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2196,(R Z5956 u6 6),Z2196,Z2196⟩,⟨Z2813,(R Z6926 u6 6),Z2813,Z2813⟩⟩,⟨⟨(R Z722 u74 74),Z3787,Z7529,(R Z722 u74 74)⟩,⟨Z1539,Z5036,Z1539,Z1539⟩,⟨Z2376,(R (R Z6204 u10 10) u74 74),Z2376,Z2376⟩,⟨(R u57 Z2955 57),(R Z7023 u6 6),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z830,Z4140,Z7789,Z830⟩,⟨(R (R (R Z1735 u2 2) u36 36) u38 38),Z5261,(R (R (R Z1735 u2 2) u36 36) u38 38),(R (R (R Z1735 u2 2) u36 36) u38 38)⟩,⟨(R Z2483 u108 108),(R (R (R Z6714 u6 6) u10 10) u74 74),(R Z2483 u108 108),(R Z2483 u108 108)⟩,⟨Z3187,Z7142,Z3187,Z3187⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3317,(R (R Z7257 u10 10) u74 74),(R u65 Z127 65)⟩,⟨(R u88 Z1183 88),Z4504,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R u101 Z1988 101),(R (R Z5757 u36 36) u120 120),(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨Z2675,Z6860,Z2675,Z2675⟩⟩,⟨⟨Z582,Z3619,(R Z7420 u85 85),Z582⟩,⟨(R u91 Z1426 91),Z4684,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u44 Z2236 44),(R Z6047 u6 6),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R Z2855 u120 120),(R Z6945 u6 6),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z747,Z3839,(R Z7595 u85 85),Z747⟩,⟨(R u27 Z1566 27),(R Z5078 u36 36),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2407,Z6309,Z2407,Z2407⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7039 u10 10) u74 74),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z925,Z4178,Z7834,Z925⟩,⟨Z1808,(R (R Z5378 u36 36) u120 120),Z1808,Z1808⟩,⟨Z2547,Z6733,Z2547,Z2547⟩,⟨Z3206,Z7170,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3388,(R (R Z7281 u10 10) u74 74),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4550,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u72 Z2046 72),(R Z5778 u36 36),(R u72 Z2046 72),(R u72 Z2046 72)⟩,⟨(R u37 Z2703 37),(R (R Z6888 u6 6) u85 85),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z642,Z3666,Z7457,Z642⟩,⟨(R Z1495 u85 85),Z4904,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u101 Z2307 101),(R Z6082 u6 6),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R Z2883 u24 24),(R (R Z6965 u6 6) u85 85),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨Z775,Z3881,Z7738,Z775⟩,⟨Z1622,Z5136,Z1622,Z1622⟩,⟨Z2433,(R Z6410 u85 85),Z2433,Z2433⟩,⟨(R Z3103 u108 108),Z7064,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u91 Z980 91),Z4260,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1863,(R Z5412 u120 120),Z1863,Z1863⟩,⟨Z2579,(R (R Z6758 u10 10) u74 74),Z2579,Z2579⟩,⟨Z3251,(R (R (R Z7189 u10 10) u74 74) u85 85),Z3251,Z3251⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3260,(R (R Z7196 u10 10) u74 74),(R u1 Z9 1)⟩,⟨Z999,(R Z4276 u36 36),Z999,Z999⟩,⟨(R Z1869 u108 108),(R Z5550 u36 36),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2584,(R (R Z6763 u10 10) u74 74),Z2584,Z2584⟩⟩,⟨⟨(R Z322 u8 8),Z3441,(R (R Z7286 u10 10) u74 74),(R Z322 u8 8)⟩,⟨(R Z1331 u10 10),(R Z4563 u36 36),(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u121 Z2093 121),(R (R Z5784 u36 36) u120 120),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u37 Z2720 37),(R Z6895 u6 6),(R u37 Z2720 37),(R u37 Z2720 37)⟩⟩,⟨⟨Z650,Z3692,Z7475,Z650⟩,⟨Z1501,Z4930,Z1501,Z1501⟩,⟨(R u101 Z2317 101),(R Z6089 u6 6),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z2923 57),(R (R Z6970 u6 6) u85 85),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z783,Z4050,Z7744,Z783⟩,⟨(R Z1631 u24 24),Z5147,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2438,Z6499,Z2438,Z2438⟩,⟨(R u57 Z3117 57),Z7074,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3277,(R (R Z7214 u10 10) u74 74),(R u65 Z29 65)⟩,⟨(R u88 Z1028 88),(R Z4408 u120 120),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R u101 Z1899 101),(R Z5649 u120 120),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2621,Z6792,Z2621,Z2621⟩⟩,⟨⟨(R u88 (R u72 Z396 72) 88),Z3519,Z7357,(R u88 (R u72 Z396 72) 88)⟩,⟨(R u91 Z1381 91),Z4600,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2160,Z5851,Z2160,Z2160⟩,⟨Z2796,(R (R (R Z6913 u6 6) u10 10) u74 74),Z2796,Z2796⟩⟩,⟨⟨Z705,Z3753,(R Z7493 u85 85),Z705⟩,⟨(R u22 Z1517 22),(R Z5014 u36 36),(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R Z2355 u38 38),Z6162,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u121 Z2944 121),(R Z7005 u6 6),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u72 Z812 72),Z4095,Z7772,(R u72 Z812 72)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5183 u120 120),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u44 Z2454 44),Z6580,(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3172,Z7119,Z3172,Z3172⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3300,(R (R Z7244 u10 10) u74 74),(R u1 Z91 1)⟩,⟨Z1160,Z4468,Z1160,Z1160⟩,⟨(R u37 Z1961 37),(R Z5734 u120 120),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2652,(R Z6816 u85 85),Z2652,Z2652⟩⟩,⟨⟨(R u91 Z544 91),Z3579,Z7405,(R u91 Z544 91)⟩,⟨(R u27 Z1398 27),(R Z4658 u120 120),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2219 u108 108),(R Z6032 u6 6),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z2827,(R Z6932 u6 6),Z2827,Z2827⟩⟩,⟨⟨Z727,Z3816,Z7555,Z727⟩,⟨Z1549,(R Z5043 u120 120),Z1549,Z1549⟩,⟨Z2381,(R (R Z6222 u10 10) u74 74),Z2381,Z2381⟩,⟨(R u121 Z2976 121),(R Z7028 u6 6),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z883,Z4154,Z7803,Z883⟩,⟨Z1760,(R Z5294 u120 120),Z1760,Z1760⟩,⟨(R u57 Z2490 57),(R Z6721 u6 6),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3195,Z7158,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u8 8) u36 36),Z3339,(R (R Z7263 u10 10) u74 74),(R (R (R Z163 u2 2) u8 8) u36 36)⟩,⟨(R u88 Z1232 88),Z4520,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R u101 Z1999 101),(R Z5765 u36 36),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2683,Z6873,Z2683,Z2683⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z3637,Z7439,(R (R Z614 u74 74) u108 108)⟩,⟨Z1446,Z4704,Z1446,Z1446⟩,⟨(R u44 (R Z2249 u36 36) 44),(R Z6062 u6 6),(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨Z2861,(R Z6951 u6 6),Z2861,Z2861⟩⟩,⟨⟨Z759,Z3860,(R Z7620 u85 85),Z759⟩,⟨(R u91 Z1584 91),Z5085,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2415,Z6333,Z2415,Z2415⟩,⟨(R u44 Z3066 44),(R (R Z7045 u10 10) u74 74),(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨Z933,Z4204,Z7840,Z933⟩,⟨Z1815,Z5387,Z1815,Z1815⟩,⟨Z2558,Z6744,Z2558,Z2558⟩,⟨Z3211,(R (R Z7177 u10 10) u74 74),Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3265,(R (R Z7200 u10 10) u74 74),(R u1 Z16 1)⟩,⟨Z1009,Z4292,Z1009,Z1009⟩,⟨(R u37 Z1885 37),Z5596,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2588,Z6773,Z2588,Z2588⟩⟩,⟨⟨(R u72 Z334 72),Z3460,(R (R Z7290 u10 10) u74 74),(R u72 Z334 72)⟩,⟨(R Z1354 u74 74),(R Z4572 u36 36),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u121 Z2106 121),Z5789,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u101 Z2738 101),(R Z6899 u6 6),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z668,Z3726,Z7479,Z668⟩,⟨(R u22 Z1505 22),(R Z4948 u120 120),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨Z2329,(R Z6095 u6 6),Z2329,Z2329⟩,⟨(R u121 Z2932 121),(R Z6988 u6 6),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z793,Z4060,Z7754,Z793⟩,⟨(R u88 Z1641 88),(R Z5155 u36 36),(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u44 Z2442 44),Z6536,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨(R u121 Z3137 121),Z7079,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3281,(R (R (R Z7219 u10 10) u74 74) u85 85),(R u65 Z33 65)⟩,⟨(R u88 Z1032 88),Z4424,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R u101 Z1904 101),(R Z5667 u36 36),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2630,Z6797,Z2630,Z2630⟩⟩,⟨⟨(R u72 Z401 72),Z3539,Z7361,(R u72 Z401 72)⟩,⟨(R u91 Z1385 91),Z4616,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R (R Z2167 u74 74) u108 108),(R Z5857 u120 120),(R (R Z2167 u74 74) u108 108),(R (R Z2167 u74 74) u108 108)⟩,⟨(R (R Z2803 u86 86) u120 120),(R Z6917 u6 6),(R (R Z2803 u86 86) u120 120),(R (R Z2803 u86 86) u120 120)⟩⟩,⟨⟨Z712,Z3763,Z7512,Z712⟩,⟨Z1527,(R Z5019 u36 36),Z1527,Z1527⟩,⟨Z2362,(R (R Z6175 u10 10) u74 74),Z2362,Z2362⟩,⟨(R u57 Z2948 57),(R Z7010 u6 6),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u72 Z817 72),(R Z4108 u120 120),Z7782,(R u72 Z817 72)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5189 u120 120),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2465,Z6654,Z2465,Z2465⟩,⟨Z3178,Z7131,Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3309,(R (R Z7249 u10 10) u74 74),(R u1 Z101 1)⟩,⟨Z1168,Z4480,Z1168,Z1168⟩,⟨(R u37 Z1971 37),(R Z5747 u120 120),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2660,Z6842,Z2660,Z2660⟩⟩,⟨⟨(R u91 Z554 91),Z3594,Z7409,(R u91 Z554 91)⟩,⟨(R u27 Z1402 27),Z4664,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u44 Z2224 44),(R (R (R Z6036 u6 6) u10 10) u74 74),(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨Z2845,(R Z6937 u6 6),Z2845,Z2845⟩⟩,⟨⟨Z733,Z3827,(R Z7579 u85 85),Z733⟩,⟨Z1553,(R Z5053 u120 120),Z1553,Z1553⟩,⟨Z2392,(R Z6242 u85 85),Z2392,Z2392⟩,⟨(R u121 Z2980 121),(R Z7032 u6 6),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u22 Z896 22),Z4161,Z7809,(R u22 Z896 22)⟩,⟨Z1765,Z5345,Z1765,Z1765⟩,⟨(R u121 Z2519 121),(R Z6726 u6 6),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3199,Z7163,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u72 Z185 72),Z3353,(R (R Z7268 u10 10) u74 74),(R u72 Z185 72)⟩,⟨(R (R u88 (R Z1249 u86 86) 88) u120 120),Z4532,(R (R u88 (R Z1249 u86 86) 88) u120 120),(R (R u88 (R Z1249 u86 86) 88) u120 120)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R Z5770 u36 36) u120 120),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨Z2693,Z6877,Z2693,Z2693⟩⟩,⟨⟨Z618,Z3644,Z7445,Z618⟩,⟨Z1469,(R Z4716 u120 120),Z1469,Z1469⟩,⟨(R u37 Z2285 37),(R Z6067 u6 6),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z2867,(R Z6956 u6 6),Z2867,Z2867⟩⟩,⟨⟨Z765,Z3866,Z7695,Z765⟩,⟨(R u91 Z1591 91),(R Z5117 u36 36),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2420,Z6345,Z2420,Z2420⟩,⟨Z3089,(R (R Z7050 u10 10) u74 74),Z3089,Z3089⟩⟩,⟨⟨(R u27 Z941 27),(R Z4214 u36 36),Z7846,(R u27 Z941 27)⟩,⟨Z1848,Z5400,Z1848,Z1848⟩,⟨Z2568,(R (R Z6749 u10 10) u74 74),Z2568,Z2568⟩,⟨Z3234,(R (R Z7182 u10 10) u74 74),Z3234,Z3234⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3269,(R (R Z7205 u10 10) u74 74),(R u65 Z21 65)⟩,⟨(R Z1015 u24 24),Z4308,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u101 Z1891 101),(R Z5608 u36 36),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2592,Z6779,Z2592,Z2592⟩⟩,⟨⟨(R u88 (R u72 Z385 72) 88),Z3471,Z7314,(R u88 (R u72 Z385 72) 88)⟩,⟨(R Z1358 u74 74),(R Z4578 u36 36),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u44 Z2118 44),(R Z5813 u120 120),(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨Z2754,(R (R (R Z6903 u6 6) u10 10) u74 74),Z2754,Z2754⟩⟩,⟨⟨Z674,Z3741,Z7483,Z674⟩,⟨(R u22 Z1509 22),Z4988,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨Z2341,(R Z6100 u6 6),Z2341,Z2341⟩,⟨(R u121 Z2936 121),(R Z6995 u6 6),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z802 u8 8),Z4080,Z7759,(R Z802 u8 8)⟩,⟨(R u88 Z1646 88),Z5171,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u44 Z2446 44),Z6552,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨(R u121 Z3144 121),Z7086,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3285,(R (R (R Z7224 u10 10) u74 74) u85 85),(R u65 Z65 65)⟩,⟨(R u22 Z1046 22),Z4440,(R u22 Z1046 22),(R u22 Z1046 22)⟩,⟨(R u101 Z1936 101),(R Z5698 u120 120),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2642,(R Z6807 u85 85),Z2642,Z2642⟩⟩,⟨⟨(R u65 Z447 65),Z3564,Z7383,(R u65 Z447 65)⟩,⟨(R u91 Z1390 91),Z4632,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u44 Z2172 44),(R Z5870 u120 120),(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨Z2808,(R Z6922 u6 6),Z2808,Z2808⟩⟩,⟨⟨(R Z719 u74 74),Z3780,Z7525,(R Z719 u74 74)⟩,⟨Z1533,Z5026,Z1533,Z1533⟩,⟨Z2369,(R (R Z6194 u10 10) u74 74),Z2369,Z2369⟩,⟨(R u57 Z2952 57),(R Z7014 u6 6),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u72 Z821 72),Z4124,Z7786,(R u72 Z821 72)⟩,⟨Z1712,Z5235,Z1712,Z1712⟩,⟨Z2476,Z6677,Z2476,Z2476⟩,⟨Z3182,Z7139,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3314 u120 120),(R (R Z7254 u10 10) u74 74),(R u65 Z118 65)⟩,⟨(R u88 Z1180 88),Z4496,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u101 Z1985 101),Z5751,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R Z2670 u36 36),Z6846,(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨Z560,Z3614,(R Z7417 u85 85),Z560⟩,⟨(R u91 Z1422 91),Z4672,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u44 Z2230 44),(R Z6043 u6 6),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨Z2852,(R Z6942 u6 6),Z2852,Z2852⟩⟩,⟨⟨Z740,Z3833,(R Z7592 u85 85),Z740⟩,⟨(R u27 Z1560 27),Z5066,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2403,(R Z6297 u85 85),Z2403,Z2403⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7036 u6 6),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z918,Z4168,Z7815,Z918⟩,⟨Z1799,(R Z5375 u36 36),Z1799,Z1799⟩,⟨(R u121 Z2532 121),(R Z6730 u6 6),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3203,Z7167,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3384,(R (R Z7278 u10 10) u74 74),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4542,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),(R Z5774 u36 36),(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,⟨(R Z2698 u120 120),(R Z6885 u6 6),(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨Z634,Z3651,Z7450,Z634⟩,⟨Z1483,Z4726,Z1483,Z1483⟩,⟨(R u37 Z2296 37),(R Z6078 u6 6),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z2876,(R (R Z6961 u6 6) u85 85),Z2876,Z2876⟩⟩,⟨⟨Z772,Z3876,Z7721,Z772⟩,⟨(R u91 Z1598 91),(R Z5128 u36 36),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2430,Z6370,Z2430,Z2430⟩,⟨Z3100,(R Z7055 u85 85),Z3100,Z3100⟩⟩,⟨⟨(R u91 Z973 91),(R Z4240 u120 120),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1856,Z5405,Z1856,Z1856⟩,⟨Z2574,(R (R Z6754 u10 10) u74 74),Z2574,Z2574⟩,⟨Z3245,(R (R Z7186 u10 10) u74 74),Z3245,Z3245⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3273,(R (R Z7210 u10 10) u74 74),(R u65 Z25 65)⟩,⟨(R u88 Z1021 88),Z4395,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R u101 Z1895 101),(R Z5616 u36 36),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2600,Z6788,Z2600,Z2600⟩⟩,⟨⟨(R u72 Z392 72),Z3509,(R Z7330 u85 85),(R u72 Z392 72)⟩,⟨(R u27 Z1377 27),(R Z4586 u36 36),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u44 Z2129 44),(R Z5847 u120 120),(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨(R u22 Z2768 22),(R (R (R Z6908 u6 6) u10 10) u74 74),(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R Z694 u10 10),Z3746,Z7487,(R Z694 u10 10)⟩,⟨Z1513,(R Z5008 u120 120),Z1513,Z1513⟩,⟨(R Z2350 u38 38),Z6146,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z2940 121),(R Z6999 u6 6),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u72 Z808 72),Z4088,Z7764,(R u72 Z808 72)⟩,⟨(R u88 Z1650 88),Z5176,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2450,Z6560,Z2450,Z2450⟩,⟨Z3158,Z7092,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3293,(R (R Z7239 u10 10) u74 74),(R Z87 u74 74)⟩,⟨(R u22 Z1104 22),(R Z4456 u120 120),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨(R u101 Z1940 101),(R (R Z5713 u36 36) u120 120),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2647,(R Z6812 u85 85),Z2647,Z2647⟩⟩,⟨⟨(R u27 Z522 27),Z3570,Z7393,(R u27 Z522 27)⟩,⟨Z1394,Z4648,Z1394,Z1394⟩,⟨Z2207,Z5958,Z2207,Z2207⟩,⟨Z2815,(R Z6927 u6 6),Z2815,Z2815⟩⟩,⟨⟨(R Z723 u74 74),Z3789,Z7540,(R Z723 u74 74)⟩,⟨Z1542,Z5037,Z1542,Z1542⟩,⟨Z2377,(R (R Z6210 u10 10) u74 74),Z2377,Z2377⟩,⟨(R u57 Z2956 57),(R Z7024 u6 6),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u1 Z836 1),Z4144,Z7790,(R u1 Z836 1)⟩,⟨Z1752,(R Z5270 u36 36),Z1752,Z1752⟩,⟨(R Z2484 u108 108),(R Z6715 u6 6),(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨Z3188,Z7147,Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3319,(R (R Z7259 u10 10) u74 74),(R u65 Z129 65)⟩,⟨(R u88 Z1184 88),Z4508,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u101 Z1995 101),(R Z5758 u36 36),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2676,Z6862,Z2676,Z2676⟩⟩,⟨⟨(R u44 Z583 44),Z3620,(R Z7421 u85 85),(R u44 Z583 44)⟩,⟨(R u91 Z1427 91),Z4688,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u44 Z2239 44),(R (R Z6049 u6 6) u85 85),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R Z2856 u120 120),(R (R Z6946 u6 6) u85 85),(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨Z751,Z3841,(R Z7606 u85 85),Z751⟩,⟨(R u27 Z1570 27),Z5081,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2408,Z6311,Z2408,Z2408⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R (R Z7040 u10 10) u74 74) u85 85),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z929,Z4180,Z7835,Z929⟩,⟨Z1811,(R Z5379 u36 36),Z1811,Z1811⟩,⟨Z2552,Z6737,Z2552,Z2552⟩,⟨Z3207,Z7171,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3390,(R (R Z7282 u10 10) u74 74),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4552,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u72 Z2055 72),(R (R Z5779 u36 36) u120 120),(R u72 Z2055 72),(R u72 Z2055 72)⟩,⟨(R u37 Z2710 37),(R Z6890 u6 6),(R u37 Z2710 37),(R u37 Z2710 37)⟩⟩,⟨⟨Z643,Z3670,Z7460,Z643⟩,⟨Z1496,Z4910,Z1496,Z1496⟩,⟨(R u101 Z2310 101),(R Z6084 u6 6),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R Z2884 u24 24),(R (R Z6966 u6 6) u85 85),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨Z777,Z3882,Z7739,Z777⟩,⟨(R Z1627 u24 24),(R Z5138 u36 36),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2434,(R Z6412 u85 85),Z2434,Z2434⟩,⟨Z3105,Z7068,Z3105,Z3105⟩⟩,⟨⟨(R u91 Z982 91),Z4264,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R Z1865 u108 108),(R Z5532 u36 36),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2580,(R (R Z6759 u10 10) u74 74),Z2580,Z2580⟩,⟨Z3252,(R (R Z7191 u10 10) u74 74),Z3252,Z3252⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3262,(R (R Z7197 u10 10) u74 74),(R u1 Z10 1)⟩,⟨Z1003,Z4280,Z1003,Z1003⟩,⟨(R Z1870 u108 108),(R Z5568 u120 120),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2585,(R Z6766 u85 85),Z2585,Z2585⟩⟩,⟨⟨(R Z323 u8 8),Z3443,(R (R Z7287 u10 10) u74 74),(R Z323 u8 8)⟩,⟨Z1344,(R Z4564 u36 36),Z1344,Z1344⟩,⟨(R u121 Z2096 121),(R (R Z5785 u36 36) u120 120),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u101 Z2729 101),(R Z6896 u6 6),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z656,Z3694,Z7476,Z656⟩,⟨(R u22 Z1502 22),(R Z4933 u120 120),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u101 Z2320 101),(R Z6091 u6 6),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 Z2929 57),(R Z6982 u6 6),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z784,Z4052,Z7745,Z784⟩,⟨(R Z1632 u24 24),(R Z5150 u36 36),(R Z1632 u24 24),(R Z1632 u24 24)⟩,⟨Z2439,Z6510,Z2439,Z2439⟩,⟨(R u57 Z3118 57),Z7076,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3278,(R (R (R Z7216 u10 10) u74 74) u85 85),(R u65 Z30 65)⟩,⟨Z1029,Z4412,Z1029,Z1029⟩,⟨(R u101 Z1901 101),(R Z5659 u120 120),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2623,(R Z6793 u85 85),Z2623,Z2623⟩⟩,⟨⟨(R u72 Z397 72),Z3524,Z7358,(R u72 Z397 72)⟩,⟨(R u91 Z1382 91),Z4604,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2164 u108 108),Z5852,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R Z2800 u120 120),(R (R (R Z6914 u6 6) u10 10) u74 74),(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨Z706,Z3754,(R Z7495 u85 85),Z706⟩,⟨(R u22 Z1518 22),(R Z5015 u36 36),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨Z2356,(R (R Z6170 u10 10) u74 74),Z2356,Z2356⟩,⟨(R u121 Z2945 121),(R Z7006 u6 6),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z813,Z4096,Z7773,Z813⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5184,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2455,Z6584,Z2455,Z2455⟩,⟨Z3173,Z7122,Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3302,(R (R Z7245 u10 10) u74 74),(R u1 Z92 1)⟩,⟨Z1162,Z4472,Z1162,Z1162⟩,⟨(R u37 Z1962 37),Z5735,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2654,Z6830,Z2654,Z2654⟩⟩,⟨⟨(R u91 Z546 91),Z3589,Z7406,(R u91 Z546 91)⟩,⟨(R u27 Z1399 27),(R Z4659 u120 120),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2220 u108 108),(R (R (R Z6033 u6 6) u10 10) u74 74),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z2829,(R (R Z6933 u6 6) u85 85),Z2829,Z2829⟩⟩,⟨⟨Z728,Z3823,Z7558,Z728⟩,⟨(R Z1550 u86 86),(R Z5047 u120 120),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2382,(R (R Z6224 u10 10) u74 74),Z2382,Z2382⟩,⟨(R u121 Z2977 121),(R Z7029 u6 6),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u22 Z884 22),Z4156,Z7805,(R u22 Z884 22)⟩,⟨Z1761,Z5297,Z1761,Z1761⟩,⟨(R u57 Z2493 57),(R Z6722 u6 6),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3196,Z7159,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u8 8) u36 36),Z3341,(R (R Z7264 u10 10) u74 74),(R (R (R Z164 u2 2) u8 8) u36 36)⟩,⟨(R u88 (R u72 Z1233 72) 88),Z4524,(R u88 (R u72 Z1233 72) 88),(R u88 (R u72 Z1233 72) 88)⟩,⟨(R u101 Z2000 101),(R Z5767 u36 36),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2687,Z6874,Z2687,Z2687⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z3639,Z7440,(R (R Z615 u74 74) u108 108)⟩,⟨Z1447,Z4708,Z1447,Z1447⟩,⟨Z2276,(R Z6063 u6 6),Z2276,Z2276⟩,⟨Z2862,(R Z6953 u6 6),Z2862,Z2862⟩⟩,⟨⟨Z760,Z3861,(R Z7629 u85 85),Z760⟩,⟨(R u91 Z1585 91),Z5108,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2416,Z6335,Z2416,Z2416⟩,⟨(R u44 Z3069 44),(R (R Z7047 u10 10) u74 74),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨(R Z934 u86 86),Z4206,Z7841,(R Z934 u86 86)⟩,⟨Z1817,Z5390,Z1817,Z1817⟩,⟨Z2560,Z6745,Z2560,Z2560⟩,⟨Z3219,(R (R Z7178 u10 10) u74 74),Z3219,Z3219⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3266,(R (R Z7201 u10 10) u74 74),(R (R u1 Z18 1) u2 2)⟩,⟨(R Z1011 u24 24),Z4296,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z5604 u120 120),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2589,Z6774,Z2589,Z2589⟩⟩,⟨⟨Z352,Z3463,(R (R Z7291 u10 10) u74 74),Z352⟩,⟨Z1355,(R (R Z4574 u36 36) u120 120),Z1355,Z1355⟩,⟨(R u121 Z2109 121),Z5793,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u101 Z2740 101),(R Z6900 u6 6),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z669,Z3727,Z7480,Z669⟩,⟨Z1506,(R Z4975 u120 120),Z1506,Z1506⟩,⟨Z2330,(R Z6096 u6 6),Z2330,Z2330⟩,⟨(R u121 Z2933 121),(R Z6990 u6 6),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z796,Z4067,Z7755,Z796⟩,⟨(R u88 Z1643 88),(R Z5156 u36 36),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2443,Z6538,Z2443,Z2443⟩,⟨(R u121 Z3138 121),Z7080,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3282,(R (R (R Z7221 u10 10) u74 74) u85 85),(R u65 Z34 65)⟩,⟨(R u88 Z1033 88),Z4428,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R u101 Z1932 101),(R (R Z5668 u36 36) u120 120),(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨Z2632,Z6800,Z2632,Z2632⟩⟩,⟨⟨Z406,Z3540,Z7365,Z406⟩,⟨(R u91 Z1387 91),Z4620,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2168 u74 74),(R Z5863 u120 120),(R Z2168 u74 74),(R Z2168 u74 74)⟩,⟨(R Z2804 u86 86),(R Z6918 u6 6),(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨Z713,Z3775,Z7520,Z713⟩,⟨Z1529,(R Z5020 u36 36),Z1529,Z1529⟩,⟨Z2366,(R (R Z6178 u10 10) u74 74),Z2366,Z2366⟩,⟨(R u57 Z2949 57),(R Z7011 u6 6),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u72 Z818 72),Z4112,Z7783,(R u72 Z818 72)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5190,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2469,Z6661,Z2469,Z2469⟩,⟨Z3179,Z7132,Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3311 u120 120),(R (R Z7251 u10 10) u74 74),(R u1 Z104 1)⟩,⟨(R Z1169 u24 24),Z4484,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u37 Z1972 37),(R Z5748 u120 120),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2662,Z6843,Z2662,Z2662⟩⟩,⟨⟨(R u91 Z555 91),Z3595,Z7410,(R u91 Z555 91)⟩,⟨(R u27 Z1403 27),Z4668,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u44 Z2226 44),(R Z6037 u6 6),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨Z2847,(R Z6938 u6 6),Z2847,Z2847⟩⟩,⟨⟨Z735,Z3829,(R Z7584 u85 85),Z735⟩,⟨(R u27 Z1554 27),Z5062,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2394,Z6270,Z2394,Z2394⟩,⟨(R u121 Z2981 121),(R Z7033 u6 6),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z898,Z4162,Z7810,Z898⟩,⟨(R Z1786 u36 36),(R Z5363 u36 36),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u121 Z2523 121),(R Z6727 u6 6),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3200,Z7164,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u72 Z186 72),Z3355,(R (R Z7269 u10 10) u74 74),(R u72 Z186 72)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4536,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),(R Z5771 u36 36),(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,⟨(R Z2694 u120 120),Z6878,(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨Z621,Z3645,Z7447,Z621⟩,⟨Z1470,(R Z4720 u120 120),Z1470,Z1470⟩,⟨(R u37 Z2287 37),(R Z6068 u6 6),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨Z2870,(R Z6957 u6 6),Z2870,Z2870⟩⟩,⟨⟨Z768,Z3868,Z7699,Z768⟩,⟨(R u91 Z1592 91),Z5120,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2424,Z6347,Z2424,Z2424⟩,⟨Z3093,(R (R Z7051 u10 10) u74 74),Z3093,Z3093⟩⟩,⟨⟨(R u27 Z945 27),Z4224,Z7847,(R u27 Z945 27)⟩,⟨Z1850,Z5401,Z1850,Z1850⟩,⟨Z2570,(R (R Z6750 u10 10) u74 74),Z2570,Z2570⟩,⟨Z3236,(R (R Z7183 u10 10) u74 74),Z3236,Z3236⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3270,(R (R Z7206 u10 10) u74 74),(R u65 Z22 65)⟩,⟨(R u88 Z1016 88),Z4312,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u101 Z1892 101),(R Z5610 u36 36),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2593,(R Z6780 u85 85),Z2593,Z2593⟩⟩,⟨⟨(R u88 (R u72 Z387 72) 88),Z3472,(R Z7322 u85 85),(R u88 (R u72 Z387 72) 88)⟩,⟨(R u27 Z1363 27),(R Z4580 u36 36),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u44 Z2119 44),Z5820,(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨Z2755,(R (R (R (R Z6904 u6 6) u10 10) u74 74) u85 85),Z2755,Z2755⟩⟩,⟨⟨Z675,Z3742,Z7484,Z675⟩,⟨Z1510,(R Z4992 u36 36),Z1510,Z1510⟩,⟨Z2342,(R (R Z6102 u10 10) u74 74),Z2342,Z2342⟩,⟨(R u121 Z2937 121),(R Z6996 u6 6),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z803 u8 8),(R Z4082 u36 36),Z7760,(R Z803 u8 8)⟩,⟨(R u88 Z1647 88),Z5173,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u44 Z2447 44),Z6554,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨(R u121 Z3149 121),Z7087,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3288,(R (R (R Z7225 u10 10) u74 74) u85 85),(R u65 Z67 65)⟩,⟨Z1068,Z4444,Z1068,Z1068⟩,⟨(R u101 Z1937 101),(R Z5704 u120 120),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2644,(R Z6808 u85 85),Z2644,Z2644⟩⟩,⟨⟨(R u65 Z450 65),Z3566,Z7385,(R u65 Z450 65)⟩,⟨(R u91 Z1391 91),(R Z4636 u120 120),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u44 Z2175 44),(R Z5871 u120 120),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨Z2810,(R Z6923 u6 6),Z2810,Z2810⟩⟩,⟨⟨(R Z720 u74 74),Z3784,Z7526,(R Z720 u74 74)⟩,⟨Z1536,Z5029,Z1536,Z1536⟩,⟨Z2371,(R (R Z6196 u10 10) u74 74),Z2371,Z2371⟩,⟨(R u57 Z2953 57),(R Z7015 u6 6),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u72 Z823 72),Z4128,Z7787,(R u72 Z823 72)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5248 u36 36),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2477,Z6696,Z2477,Z2477⟩,⟨Z3184,Z7140,Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3315 u120 120),(R (R Z7255 u10 10) u74 74),(R u65 Z125 65)⟩,⟨(R u88 Z1181 88),(R Z4500 u120 120),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u101 Z1986 101),Z5752,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R Z2672 u36 36),Z6853,(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨Z565,Z3615,(R Z7418 u85 85),Z565⟩,⟨(R u91 Z1423 91),Z4676,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u44 Z2233 44),(R Z6044 u6 6),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R Z2853 u120 120),(R Z6943 u6 6),(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨Z742,Z3835,(R Z7593 u85 85),Z742⟩,⟨(R u27 Z1564 27),Z5070,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2404,Z6305,Z2404,Z2404⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7037 u10 10) u74 74),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z923,Z4172,Z7817,Z923⟩,⟨Z1800,(R Z5376 u36 36),Z1800,Z1800⟩,⟨Z2537,(R (R Z6731 u10 10) u74 74),Z2537,Z2537⟩,⟨Z3204,Z7168,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),Z3385,(R (R Z7279 u10 10) u74 74),(R u37 (R u1 Z213 1) 37)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4544,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2042,(R (R Z5775 u36 36) u120 120),Z2042,Z2042⟩,⟨(R Z2699 u120 120),(R Z6886 u6 6),(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨Z639,Z3661,Z7451,Z639⟩,⟨Z1489,Z4728,Z1489,Z1489⟩,⟨Z2299,(R Z6079 u6 6),Z2299,Z2299⟩,⟨Z2880,(R (R Z6962 u6 6) u85 85),Z2880,Z2880⟩⟩,⟨⟨Z773,Z3879,Z7735,Z773⟩,⟨Z1606,Z5131,Z1606,Z1606⟩,⟨Z2431,Z6377,Z2431,Z2431⟩,⟨(R Z3101 u108 108),Z7058,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u91 Z977 91),Z4248,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1857,(R Z5408 u120 120),Z1857,Z1857⟩,⟨Z2577,(R (R Z6755 u10 10) u74 74),Z2577,Z2577⟩,⟨Z3246,(R (R Z7187 u10 10) u74 74),Z3246,Z3246⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3274,(R (R Z7211 u10 10) u74 74),(R u65 Z26 65)⟩,⟨(R u88 Z1022 88),Z4396,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R u101 Z1896 101),Z5633,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2604,Z6789,Z2604,Z2604⟩⟩,⟨⟨(R u88 (R u72 Z393 72) 88),Z3510,(R Z7331 u85 85),(R u88 (R u72 Z393 72) 88)⟩,⟨(R u91 Z1378 91),(R Z4588 u36 36),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u44 Z2131 44),(R Z5848 u120 120),(R u44 Z2131 44),(R u44 Z2131 44)⟩,⟨(R u22 Z2771 22),(R (R (R Z6909 u6 6) u10 10) u74 74),(R u22 Z2771 22),(R u22 Z2771 22)⟩⟩,⟨⟨Z699,Z3749,Z7488,Z699⟩,⟨(R u22 Z1514 22),Z5010,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R Z2351 u38 38),Z6148,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 Z2941 121),(R Z7000 u6 6),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z809,Z4092,Z7766,Z809⟩,⟨Z1651,Z5177,Z1651,Z1651⟩,⟨Z2451,Z6564,Z2451,Z2451⟩,⟨Z3160,(R Z7097 u85 85),Z3160,Z3160⟩⟩⟩,⟨⟨⟨Z88,Z3294,(R (R Z7240 u10 10) u74 74),Z88⟩,⟨(R u22 Z1113 22),Z4459,(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨(R u101 Z1941 101),(R Z5714 u36 36),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2648,(R Z6813 u85 85),Z2648,Z2648⟩⟩,⟨⟨(R u27 Z531 27),Z3572,Z7394,(R u27 Z531 27)⟩,⟨(R u27 Z1395 27),Z4652,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2211,(R (R Z5962 u10 10) u74 74),Z2211,Z2211⟩,⟨Z2819,(R Z6928 u6 6),Z2819,Z2819⟩⟩,⟨⟨Z724,Z3792,Z7544,Z724⟩,⟨Z1545,(R Z5038 u120 120),Z1545,Z1545⟩,⟨Z2378,(R (R Z6214 u10 10) u74 74),Z2378,Z2378⟩,⟨(R u121 Z2973 121),(R Z7025 u6 6),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u65 Z859 65),Z4148,Z7792,(R u65 Z859 65)⟩,⟨Z1753,(R (R Z5273 u36 36) u120 120),Z1753,Z1753⟩,⟨Z2485,(R Z6716 u6 6),Z2485,Z2485⟩,⟨Z3192,Z7148,Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3326,(R (R Z7260 u10 10) u74 74),(R u65 Z130 65)⟩,⟨Z1193,Z4512,Z1193,Z1193⟩,⟨(R u101 Z1996 101),(R Z5760 u36 36),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2677,Z6869,Z2677,Z2677⟩⟩,⟨⟨(R Z586 u10 10),Z3632,(R Z7422 u85 85),(R Z586 u10 10)⟩,⟨(R u91 Z1428 91),Z4692,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u44 Z2242 44),(R (R Z6051 u6 6) u85 85),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R Z2857 u120 120),(R Z6948 u6 6),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z753,Z3854,(R Z7607 u85 85),Z753⟩,⟨(R u27 Z1571 27),Z5082,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2409,Z6325,Z2409,Z2409⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7042 u10 10) u74 74),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z930 u86 86),Z4184,Z7836,(R Z930 u86 86)⟩,⟨Z1812,(R Z5381 u36 36),Z1812,Z1812⟩,⟨Z2553,Z6738,Z2553,Z2553⟩,⟨Z3208,(R (R Z7173 u10 10) u74 74),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R Z298 u86 86),Z3403,(R (R Z7283 u10 10) u74 74),(R Z298 u86 86)⟩,⟨Z1307,(R Z4556 u36 36),Z1307,Z1307⟩,⟨(R Z2058 u120 120),(R Z5780 u36 36),(R Z2058 u120 120),(R Z2058 u120 120)⟩,⟨(R u37 Z2712 37),(R Z6891 u6 6),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z644,Z3689,Z7463,Z644⟩,⟨(R Z1498 u85 85),(R Z4911 u36 36),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u101 Z2311 101),(R Z6085 u6 6),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R Z2885 u24 24),(R (R Z6967 u6 6) u85 85),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨Z778,Z3883,Z7740,Z778⟩,⟨(R Z1628 u24 24),Z5141,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2435,(R Z6427 u85 85),Z2435,Z2435⟩,⟨(R u57 Z3106 57),(R Z7069 u85 85),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z985,Z4268,Z985,Z985⟩,⟨(R Z1866 u108 108),(R Z5544 u36 36),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2581,(R (R Z6760 u10 10) u74 74),Z2581,Z2581⟩,⟨Z3257,(R (R Z7192 u10 10) u74 74),Z3257,Z3257⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3263,(R (R Z7198 u10 10) u74 74),(R u1 Z11 1)⟩,⟨Z1004,Z4284,Z1004,Z1004⟩,⟨(R u37 Z1879 37),Z5587,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2586,Z6768,Z2586,Z2586⟩⟩,⟨⟨(R Z324 u8 8),Z3446,(R (R Z7288 u10 10) u74 74),(R Z324 u8 8)⟩,⟨Z1348,(R Z4568 u36 36),Z1348,Z1348⟩,⟨(R u121 Z2100 121),(R Z5787 u36 36),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u101 Z2732 101),(R Z6897 u6 6),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z665,Z3696,Z7477,Z665⟩,⟨Z1503,Z4935,Z1503,Z1503⟩,⟨(R u101 Z2322 101),(R Z6092 u6 6),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2930 121),(R Z6983 u6 6),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z787,Z4054,Z7746,Z787⟩,⟨(R u88 Z1634 88),(R (R Z5153 u36 36) u120 120),(R u88 Z1634 88),(R u88 Z1634 88)⟩,⟨(R u44 Z2440 44),Z6512,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨(R u121 Z3132 121),Z7077,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3279,(R (R (R Z7217 u10 10) u74 74) u85 85),(R u65 Z31 65)⟩,⟨Z1030,Z4416,Z1030,Z1030⟩,⟨(R u101 Z1902 101),Z5661,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2626,Z6795,Z2626,Z2626⟩⟩,⟨⟨(R u88 (R u72 Z398 72) 88),Z3531,Z7359,(R u88 (R u72 Z398 72) 88)⟩,⟨(R u91 Z1383 91),(R Z4608 u120 120),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R (R Z2165 u74 74) u108 108),(R Z5853 u120 120),(R (R Z2165 u74 74) u108 108),(R (R Z2165 u74 74) u108 108)⟩,⟨(R (R Z2801 u86 86) u120 120),(R (R (R Z6915 u6 6) u10 10) u74 74),(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩⟩,⟨⟨Z707,Z3756,(R Z7498 u85 85),Z707⟩,⟨Z1519,(R (R Z5017 u36 36) u120 120),Z1519,Z1519⟩,⟨Z2358,(R (R Z6173 u10 10) u74 74),Z2358,Z2358⟩,⟨Z2946,(R Z7007 u6 6),Z2946,Z2946⟩⟩,⟨⟨(R u72 Z814 72),Z4100,Z7774,(R u72 Z814 72)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z5187 u120 120),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2463,Z6596,Z2463,Z2463⟩,⟨Z3174,Z7124,Z3174,Z3174⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3303,(R (R Z7246 u10 10) u74 74),(R u1 Z99 1)⟩,⟨Z1164,(R Z4474 u36 36),Z1164,Z1164⟩,⟨(R u37 Z1969 37),Z5736,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2656,Z6837,Z2656,Z2656⟩⟩,⟨⟨(R u91 Z548 91),Z3591,Z7407,(R u91 Z548 91)⟩,⟨(R u27 Z1400 27),(R Z4660 u120 120),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2221 u108 108),(R (R (R Z6034 u6 6) u10 10) u74 74),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z2830,(R Z6935 u6 6),Z2830,Z2830⟩⟩,⟨⟨Z729,Z3824,Z7559,Z729⟩,⟨(R Z1551 u86 86),(R Z5051 u120 120),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨Z2388,(R (R Z6225 u10 10) u74 74),Z2388,Z2388⟩,⟨(R u121 Z2978 121),(R Z7030 u6 6),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z887,Z4158,Z7807,Z887⟩,⟨Z1762,Z5312,Z1762,Z1762⟩,⟨(R u57 Z2499 57),(R Z6723 u6 6),(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3197,Z7160,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R (R (R Z167 u2 2) u8 8) u36 36),Z3351,(R (R Z7266 u10 10) u74 74),(R (R (R Z167 u2 2) u8 8) u36 36)⟩,⟨(R u88 (R u72 Z1235 72) 88),Z4526,(R u88 (R u72 Z1235 72) 88),(R u88 (R u72 Z1235 72) 88)⟩,⟨Z2011,(R Z5768 u36 36),Z2011,Z2011⟩,⟨Z2688,Z6875,Z2688,Z2688⟩⟩,⟨⟨(R Z616 u108 108),Z3641,Z7442,(R Z616 u108 108)⟩,⟨Z1455,(R Z4710 u120 120),Z1455,Z1455⟩,⟨(R u37 Z2278 37),(R Z6064 u6 6),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z2864,(R Z6954 u6 6),Z2864,Z2864⟩⟩,⟨⟨Z761,Z3862,Z7688,Z761⟩,⟨(R u91 Z1586 91),Z5115,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2417,Z6341,Z2417,Z2417⟩,⟨(R u44 Z3072 44),(R (R Z7048 u10 10) u74 74),(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨(R Z935 u86 86),Z4210,Z7843,(R Z935 u86 86)⟩,⟨Z1845,Z5394,Z1845,Z1845⟩,⟨Z2562,Z6746,Z2562,Z2562⟩,⟨Z3220,(R (R Z7179 u10 10) u74 74),Z3220,Z3220⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3267,(R (R (R Z7202 u10 10) u74 74) u85 85),(R u65 Z19 65)⟩,⟨Z1013,(R Z4300 u120 120),Z1013,Z1013⟩,⟨(R u101 Z1889 101),Z5606,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2590,Z6775,Z2590,Z2590⟩⟩,⟨⟨(R u72 Z380 72),Z3469,Z7304,(R u72 Z380 72)⟩,⟨(R Z1356 u74 74),(R (R Z4575 u36 36) u120 120),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2112,Z5797,Z2112,Z2112⟩,⟨(R Z2748 u85 85),(R (R (R Z6901 u6 6) u10 10) u74 74),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z670,Z3729,Z7481,Z670⟩,⟨Z1507,(R Z4981 u36 36),Z1507,Z1507⟩,⟨Z2335,(R Z6097 u6 6),Z2335,Z2335⟩,⟨(R u121 Z2934 121),(R Z6992 u6 6),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z799 u8 8),Z4072,Z7756,(R Z799 u8 8)⟩,⟨Z1644,Z5158,Z1644,Z1644⟩,⟨Z2444,Z6540,Z2444,Z2444⟩,⟨(R u121 Z3142 121),Z7081,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3283,(R (R (R Z7222 u10 10) u74 74) u85 85),(R u65 Z62 65)⟩,⟨(R u88 Z1034 88),(R Z4432 u36 36),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R u101 Z1933 101),(R Z5671 u36 36),(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨Z2639,Z6801,Z2639,Z2639⟩⟩,⟨⟨(R Z429 u10 10),Z3543,Z7366,(R Z429 u10 10)⟩,⟨(R u91 Z1388 91),Z4624,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R (R Z2169 u74 74) u108 108),(R Z5865 u120 120),(R (R Z2169 u74 74) u108 108),(R (R Z2169 u74 74) u108 108)⟩,⟨(R (R Z2805 u86 86) u120 120),(R (R Z6919 u6 6) u85 85),(R (R Z2805 u86 86) u120 120),(R (R Z2805 u86 86) u120 120)⟩⟩,⟨⟨Z717,Z3776,Z7522,Z717⟩,⟨Z1530,Z5021,Z1530,Z1530⟩,⟨Z2367,(R (R (R Z6182 u10 10) u74 74) u85 85),Z2367,Z2367⟩,⟨(R u57 Z2950 57),(R Z7012 u6 6),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z819,Z4116,Z7784,Z819⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5191,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2471,Z6662,Z2471,Z2471⟩,⟨Z3180,Z7133,Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3312 u120 120),(R (R Z7252 u10 10) u74 74),(R u65 Z116 65)⟩,⟨(R Z1170 u24 24),Z4486,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u37 Z1973 37),(R Z5749 u120 120),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2665,Z6844,Z2665,Z2665⟩⟩,⟨⟨(R u91 Z557 91),Z3596,(R Z7412 u85 85),(R u91 Z557 91)⟩,⟨(R u27 Z1404 27),Z4669,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u44 Z2227 44),(R Z6039 u6 6),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨Z2849,(R Z6940 u6 6),Z2849,Z2849⟩⟩,⟨⟨Z737,Z3830,(R Z7589 u85 85),Z737⟩,⟨(R u27 Z1558 27),Z5064,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2395,Z6274,Z2395,Z2395⟩,⟨(R u121 Z2982 121),(R Z7034 u6 6),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u22 Z901 22),Z4163,Z7811,(R u22 Z901 22)⟩,⟨(R Z1787 u36 36),Z5366,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u121 Z2525 121),(R Z6728 u6 6),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3201,Z7165,Z3201,Z3201⟩⟩⟩,⟨⟨⟨Z191,Z3359,(R (R Z7270 u10 10) u74 74),Z191⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z4538 u120 120),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R (R Z2035 u8 8) u38 38),(R Z5772 u36 36),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R Z2695 u120 120),Z6881,(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨Z622,Z3647,Z7448,Z622⟩,⟨Z1476,Z4723,Z1476,Z1476⟩,⟨(R u37 Z2290 37),(R Z6070 u6 6),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z2871,(R Z6958 u6 6),Z2871,Z2871⟩⟩,⟨⟨Z770,Z3874,Z7701,Z770⟩,⟨(R u91 Z1596 91),Z5125,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2427,Z6362,Z2427,Z2427⟩,⟨Z3096,(R (R Z7052 u10 10) u74 74),Z3096,Z3096⟩⟩,⟨⟨(R u27 Z954 27),Z4226,Z7849,(R u27 Z954 27)⟩,⟨Z1851,Z5403,Z1851,Z1851⟩,⟨Z2571,(R (R (R Z6751 u10 10) u74 74) u85 85),Z2571,Z2571⟩,⟨Z3239,(R (R Z7184 u10 10) u74 74),Z3239,Z3239⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3271,(R (R Z7207 u10 10) u74 74),(R u65 Z23 65)⟩,⟨Z1018,Z4372,Z1018,Z1018⟩,⟨(R u101 Z1893 101),(R Z5612 u36 36),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2594,Z6782,Z2594,Z2594⟩⟩,⟨⟨(R u88 (R u72 Z389 72) 88),Z3475,(R Z7323 u85 85),(R u88 (R u72 Z389 72) 88)⟩,⟨(R u27 Z1368 27),(R Z4582 u36 36),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2122,(R Z5843 u120 120),Z2122,Z2122⟩,⟨Z2764,(R (R (R Z6906 u6 6) u10 10) u74 74),Z2764,Z2764⟩⟩,⟨⟨Z681,Z3743,Z7485,Z681⟩,⟨(R u22 Z1511 22),Z4995,(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨Z2345,Z6112,Z2345,Z2345⟩,⟨(R u121 Z2938 121),(R Z6997 u6 6),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u72 Z805 72),(R Z4083 u36 36),Z7761,(R u72 Z805 72)⟩,⟨Z1648,(R Z5174 u120 120),Z1648,Z1648⟩,⟨(R u44 Z2448 44),Z6556,(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨(R u121 Z3150 121),Z7089,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3289,(R (R (R Z7226 u10 10) u74 74) u85 85),(R u65 Z68 65)⟩,⟨(R u22 Z1100 22),Z4448,(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨(R u101 Z1938 101),(R Z5708 u36 36),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2645,(R Z6809 u85 85),Z2645,Z2645⟩⟩,⟨⟨(R Z455 u74 74),Z3568,Z7388,(R Z455 u74 74)⟩,⟨(R u91 Z1392 91),Z4640,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u44 Z2177 44),Z5872,(R u44 Z2177 44),(R u44 Z2177 44)⟩,⟨Z2811,(R Z6924 u6 6),Z2811,Z2811⟩⟩,⟨⟨Z721,Z3786,Z7528,Z721⟩,⟨Z1538,Z5033,Z1538,Z1538⟩,⟨Z2374,(R (R Z6202 u10 10) u74 74),Z2374,Z2374⟩,⟨(R u57 Z2954 57),(R Z7022 u6 6),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z826,Z4136,Z7788,Z826⟩,⟨(R (R (R Z1734 u2 2) u36 36) u38 38),Z5257,(R (R (R Z1734 u2 2) u36 36) u38 38),(R (R (R Z1734 u2 2) u36 36) u38 38)⟩,⟨(R Z2482 u108 108),(R Z6713 u6 6),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3186,Z7141,Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3316 u120 120),(R (R Z7256 u10 10) u74 74),(R u65 Z126 65)⟩,⟨(R u88 Z1182 88),Z4503,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R u101 Z1987 101),(R Z5754 u36 36),(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R Z2673 u36 36),Z6855,(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨(R u44 Z574 44),Z3616,(R Z7419 u85 85),(R u44 Z574 44)⟩,⟨(R u91 Z1424 91),(R Z4680 u120 120),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u44 Z2235 44),(R Z6045 u6 6),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R Z2854 u120 120),(R Z6944 u6 6),(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨Z744,Z3837,(R Z7594 u85 85),Z744⟩,⟨(R u27 Z1565 27),Z5072,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2406,Z6307,Z2406,Z2406⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7038 u10 10) u74 74),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z924,(R Z4176 u120 120),Z7833,Z924⟩,⟨Z1801,(R Z5377 u36 36),Z1801,Z1801⟩,⟨Z2541,Z6732,Z2541,Z2541⟩,⟨Z3205,Z7169,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3386,(R (R Z7280 u10 10) u74 74),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4548,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u72 Z2044 72),(R Z5776 u36 36),(R u72 Z2044 72),(R u72 Z2044 72)⟩,⟨Z2700,(R Z6887 u6 6),Z2700,Z2700⟩⟩,⟨⟨Z640,Z3663,Z7452,Z640⟩,⟨(R Z1494 u85 85),Z4732,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u101 Z2304 101),(R Z6080 u6 6),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R Z2881 u24 24),(R (R Z6963 u6 6) u85 85),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z774,Z3880,Z7737,Z774⟩,⟨Z1618,(R Z5134 u120 120),Z1618,Z1618⟩,⟨Z2432,Z6379,Z2432,Z2432⟩,⟨(R Z3102 u108 108),Z7060,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u91 Z979 91),Z4252,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1860,Z5409,Z1860,Z1860⟩,⟨Z2578,(R (R Z6756 u10 10) u74 74),Z2578,Z2578⟩,⟨Z3247,(R (R Z7188 u10 10) u74 74),Z3247,Z3247⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3275,(R (R Z7212 u10 10) u74 74),(R u65 Z27 65)⟩,⟨(R u88 Z1026 88),Z4400,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R u101 Z1897 101),(R Z5634 u120 120),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2616,Z6790,Z2616,Z2616⟩⟩,⟨⟨(R u72 Z394 72),Z3512,Z7343,(R u72 Z394 72)⟩,⟨(R u91 Z1379 91),Z4592,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2134,(R Z5849 u120 120),Z2134,Z2134⟩,⟨(R Z2774 u38 38),(R (R (R Z6911 u6 6) u10 10) u74 74),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z700,Z3750,(R Z7490 u85 85),Z700⟩,⟨(R u22 Z1515 22),(R Z5012 u36 36),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R Z2353 u38 38),Z6150,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 Z2942 121),(R Z7003 u6 6),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z810,Z4093,Z7770,Z810⟩,⟨(R u88 Z1652 88),(R Z5179 u120 120),(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R u44 Z2452 44),Z6570,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3166,(R Z7101 u85 85),Z3166,Z3166⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3296,(R (R Z7242 u10 10) u74 74),(R u1 Z89 1)⟩,⟨(R (R u22 Z1117 22) u24 24),Z4460,(R (R u22 Z1117 22) u24 24),(R (R u22 Z1117 22) u24 24)⟩,⟨(R u37 Z1959 37),(R Z5716 u36 36),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2649,(R Z6814 u85 85),Z2649,Z2649⟩⟩,⟨⟨Z534,Z3574,(R Z7398 u85 85),Z534⟩,⟨(R u27 Z1396 27),Z4656,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2214,(R (R Z5964 u10 10) u74 74),Z2214,Z2214⟩,⟨Z2821,(R Z6929 u6 6),Z2821,Z2821⟩⟩,⟨⟨Z725,Z3799,Z7552,Z725⟩,⟨(R Z1547 u86 86),Z5039,(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨Z2379,(R (R Z6218 u10 10) u74 74),Z2379,Z2379⟩,⟨(R u121 Z2974 121),(R Z7026 u6 6),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u65 Z866 65),(R Z4150 u36 36),Z7793,(R u65 Z866 65)⟩,⟨Z1754,(R Z5276 u36 36),Z1754,Z1754⟩,⟨(R Z2486 u108 108),(R Z6717 u6 6),(R Z2486 u108 108),(R Z2486 u108 108)⟩,⟨Z3193,Z7149,Z3193,Z3193⟩⟩⟩,⟨⟨⟨Z139,Z3327,(R (R Z7261 u10 10) u74 74),Z139⟩,⟨Z1194,(R Z4514 u36 36),Z1194,Z1194⟩,⟨(R u101 Z1997 101),(R Z5761 u36 36),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2681,Z6870,Z2681,Z2681⟩⟩,⟨⟨Z608,Z3633,Z7434,Z608⟩,⟨(R u91 Z1429 91),(R Z4696 u120 120),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u44 (R Z2245 u36 36) 44),(R Z6060 u6 6),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨Z2858,(R Z6949 u6 6),Z2858,Z2858⟩⟩,⟨⟨Z754,Z3858,(R Z7609 u85 85),Z754⟩,⟨(R u27 Z1572 27),Z5083,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2411,Z6327,Z2411,Z2411⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7043 u10 10) u74 74),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R Z931 u86 86),Z4188,Z7837,(R Z931 u86 86)⟩,⟨Z1813,Z5382,Z1813,Z1813⟩,⟨Z2554,Z6742,Z2554,Z2554⟩,⟨Z3209,(R (R Z7174 u10 10) u74 74),Z3209,Z3209⟩⟩⟩,⟨⟨⟨Z300,Z3427,(R (R Z7284 u10 10) u74 74),Z300⟩,⟨Z1329,(R Z4560 u36 36),Z1329,Z1329⟩,⟨(R u57 Z2067 57),(R Z5782 u36 36),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u37 Z2714 37),(R Z6892 u6 6),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z645,Z3690,Z7465,Z645⟩,⟨(R Z1499 u85 85),Z4914,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u101 Z2313 101),(R Z6087 u6 6),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z2915 57),(R (R Z6968 u6 6) u85 85),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z780,Z3884,Z7742,Z780⟩,⟨Z1629,(R Z5144 u120 120),Z1629,Z1629⟩,⟨(R u44 Z2436 44),Z6494,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨(R u57 Z3111 57),Z7071,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z989,Z4272,Z989,Z989⟩,⟨Z1867,(R Z5545 u36 36),Z1867,Z1867⟩,⟨Z2582,(R (R Z6761 u10 10) u74 74),Z2582,Z2582⟩,⟨Z3258,(R (R Z7193 u10 10) u74 74),Z3258,Z3258⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38779 ok38779)
