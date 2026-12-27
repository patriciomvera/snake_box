import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s39355 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162383) (lf 96767761055776) (lf 57349)) (node (lf 12550791341) (lf 126457260564582) (lf 12550791341) (lf 12550791341)) (node (lf 1630279) (lf 6862972514117985091624) (lf 1630279) (lf 1630279)) (node (lf 136904835670185) (lf 974928) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 7379454317793767399558) (lf 3195205) (lf 140750642741316) (lf 7379454317793767399558)) (node (lf 106114751733905) (lf 810740301567524904) (lf 106114751733905) (lf 106114751733905)) (node (lf 5839167571) (lf 8264952088618760306734) (lf 5839167571) (lf 5839167571)) (node (lf 132507192107241) (lf 135804584968272) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 3825475609) (lf 3375485) (lf 9445777908613570691140) (lf 3825475609)) (node (lf 16711622825) (lf 1134990677302804504) (lf 16711622825) (lf 16711622825)) (node (lf 123159933780172) (lf 136355549610104) (lf 123159933780172) (lf 123159933780172)) (node (lf 8658034745) (lf 7305793433487435923464) (lf 8658034745) (lf 8658034745))) (node (node (lf 10625612834976808796184) (lf 109964250300446) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 12953575599) (lf 1116987273641295900) (lf 12953575599) (lf 12953575599)) (node (lf 13134604257418583777378) (lf 882803942651101196) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 9445881521099734106302) (lf 8707745985290935238668) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 873787397950718084) (lf 3490079) (lf 7231970441589584003104) (lf 873787397950718084)) (node (lf 11879686285) (lf 1144031966183538774) (lf 11879686285) (lf 11879686285)) (node (lf 128106595131529) (lf 9150449844055423057960) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040943843) (lf 16577839214) (lf 16040943843) (lf 16040943843))) (node (node (lf 148439304486918) (lf 3211601) (lf 129757942218856) (lf 148439304486918)) (node (lf 1532083) (lf 131953073455150) (lf 1532083) (lf 1532083)) (node (lf 16443416773) (lf 1080966177230372916) (lf 16443416773) (lf 16443416773)) (node (lf 1007715) (lf 1071986465699643500) (lf 1007715) (lf 1007715))) (node (node (lf 50031738724379) (lf 107212988088350) (lf 1153043558988234832) (lf 50031738724379)) (node (lf 35738222026797) (lf 9297942723055982067736) (lf 35738222026797) (lf 35738222026797)) (node (lf 105785658228184424395685918) (lf 1117024664016584800) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 17114833147) (lf 8707863076682223829000) (lf 17114833147) (lf 17114833147))) (node (node (lf 1008894837821472912) (lf 1135014319756378152) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 70922862567457) (lf 16107765788) (lf 70922862567457) (lf 70922862567457)) (node (lf 1099008067021611204) (lf 792718204798894106) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 14167680482238421270592) (lf 8781650055176219508748) (lf 14167680482238421270592) (lf 14167680482238421270592)))) (node (node (node (lf 581639) (lf 3408175) (lf 1153009474127659040) (lf 581639)) (node (lf 7449600047) (lf 1144040762276560998) (lf 7449600047) (lf 7449600047)) (node (lf 1925327) (lf 1080990365681238056) (lf 1925327) (lf 1925327)) (node (lf 139104396091621) (lf 1044938474622779443) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1728659) (lf 3457381) (lf 999895880608383024) (lf 1728659)) (node (lf 1515687) (lf 117661167124566) (lf 1515687) (lf 1515687)) (node (lf 8120885333) (lf 8265105217603160948794) (lf 8120885333) (lf 8120885333)) (node (lf 9224480056518695862450) (lf 7231817306008113594376) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1279055281669775372) (lf 138551552508028) (lf 1279055281669775372) (lf 1279055281669775372)) (node (lf 68723570810925) (lf 9150539907251877609496) (lf 68723570810925) (lf 68723570810925)) (node (lf 9371950412022486253726) (lf 806221308240166920) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 14020088513050675347516) (lf 87970325725196) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 11342766243) (lf 1116999921649516590) (lf 11342766243) (lf 11342766243)) (node (lf 106115557171361) (lf 6862945487022662680606) (lf 106115557171361) (lf 106115557171361)) (node (lf 9076870068535266394310) (lf 792721498770374688) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 141304224686305) (lf 127553684439066) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 92919001325703) (lf 3424567) (lf 130853695766576) (lf 92919001325703)) (node (lf 1369129474381430828) (lf 105562780467228) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 6375989319) (lf 1026930677746794540) (lf 6375989319) (lf 6375989319)) (node (lf 13503584176538449985582) (lf 1112519962998456388) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1237015) (lf 3342703) (lf 891820483728162884) (lf 1237015)) (node (lf 3825639449) (lf 131956697333860) (lf 3825639449) (lf 3825639449)) (node (lf 1794259) (lf 1135039060378615872) (lf 1794259) (lf 1794259)) (node (lf 16980549845) (lf 103363220307976) (lf 16980549845) (lf 16980549845))) (node (node (lf 122608365592731) (lf 107212987154460) (lf 122608365592731) (lf 122608365592731)) (node (lf 1135012671898730676) (lf 131951998779420) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 140752589668512) (lf 135798813491208) (lf 140752589668512) (lf 140752589668512)) (node (lf 16980484285) (lf 129751768203276) (lf 16980484285) (lf 16980484285))) (node (node (lf 10920940896786378440712) (lf 1135014320964337722) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 581699) (lf 963880282023968798) (lf 581699) (lf 581699)) (node (lf 128108608659625) (lf 12013928496) (lf 128108608659625) (lf 128108608659625)) (node (lf 3252619) (lf 8191237158922709663770) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 548871) (lf 3293455) (lf 10738073632) (lf 548871)) (node (lf 102266259734690) (lf 139651400097918) (lf 102266259734690) (lf 102266259734690)) (node (lf 12027736550504384708614) (lf 900818892795314216) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 9150634525732254580904) (lf 16577708126) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 147337511018500) (lf 3162439) (lf 129755660517446) (lf 147337511018500)) (node (lf 7084346957107568115856) (lf 1026913083681701928) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 14698602707) (lf 8486340039101441851438) (lf 14698602707) (lf 14698602707)) (node (lf 132507192074417) (lf 135805524607056) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10268893321) (lf 3473789) (lf 1044943972181082182) (lf 10268893321)) (node (lf 11585104751533025091634) (lf 6862900447727854010392) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 138553499222220) (lf 1144052857240010876) (lf 138553499222220) (lf 138553499222220)) (node (lf 1153058410315284712) (lf 9445615746041636225032) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10625756967207516209176) (lf 1144021518340046878) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 12819325087) (lf 1116988373152940060) (lf 12819325087) (lf 12819325087)) (node (lf 130307766132963) (lf 98415686582284) (lf 130307766132963) (lf 130307766132963)) (node (lf 2105473) (lf 8191246158425383026700) (lf 2105473) (lf 2105473)))) (node (node (node (lf 4630618117) (lf 3326241) (lf 7305793446681575456800) (lf 4630618117)) (node (lf 15906218125) (lf 131956429316192) (lf 15906218125) (lf 15906218125)) (node (lf 1044945627757707400) (lf 131954818482216) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 2056427) (lf 882803945067020336) (lf 2056427) (lf 2056427))) (node (node (lf 88520417976457) (lf 3342673) (lf 140753327095916) (lf 88520417976457)) (node (lf 11363716799950966136882) (lf 1008908580776837178) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 52232641470535) (lf 1144024268595511348) (lf 52232641470535) (lf 52232641470535)) (node (lf 2056437) (lf 76974940848136) (lf 2056437) (lf 2056437))) (node (node (lf 10404369013426501148690) (lf 107214464483380) (lf 1071986461069115472) (lf 10404369013426501148690)) (node (lf 33539064504349) (lf 900822190256504856) (lf 33539064504349) (lf 33539064504349)) (node (lf 140202833862863) (lf 1080990369707769956) (lf 140202833862863) (lf 140202833862863)) (node (lf 17114816747) (lf 9445795890026731372552) (lf 17114816747) (lf 17114816747))) (node (node (lf 1008911880453030032) (lf 1008913530458210348) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 96718788228421268288241712) (lf 1144031961552699420) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 61029808365639) (lf 882803943590625306) (lf 61029808365639) (lf 61029808365639)) (node (lf 141304359002353) (lf 9445795892225754628108) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 13355786375) (lf 3178801) (lf 9445732852826087604256) (lf 13355786375)) (node (lf 16040468655) (lf 1135043458626453624) (lf 16040468655) (lf 16040468655)) (node (lf 1053962173398220994) (lf 1135039058768003112) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 139104127590573) (lf 1062952878165819452) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14295441555) (lf 3424615) (lf 8560289146082511536176) (lf 14295441555)) (node (lf 1466535) (lf 136352864796792) (lf 1466535) (lf 1466535)) (node (lf 8120885273) (lf 9298167921729048674362) (lf 8120885273) (lf 8120885273)) (node (lf 8121131061) (lf 8707556831907562078216) (lf 8121131061) (lf 8121131061))) (node (node (lf 2214846487) (lf 878296495538143256) (lf 2214846487) (lf 2214846487)) (node (lf 95509714830349899516968988) (lf 9150593950447406153752) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 6510338081) (lf 806232303356608520) (lf 6510338081) (lf 6510338081)) (node (lf 16980599021) (lf 8191075021639542636556) (lf 16980599021) (lf 16980599021))) (node (node (lf 11745419427) (lf 1008913530995081268) (lf 11745419427) (lf 11745419427)) (node (lf 106115288670369) (lf 6862999530218191224862) (lf 106115288670369) (lf 106115288670369)) (node (lf 9076870067985174806694) (lf 846775146974248992) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 141303956250817) (lf 7231916395095520575514) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 92918464454789) (lf 3440955) (lf 12617121852) (lf 92918464454789)) (node (lf 106114751783081) (lf 136349106503708) (lf 106114751783081) (lf 106114751783081)) (node (lf 778319) (lf 1080981569856520236) (lf 778319) (lf 778319)) (node (lf 140203907735783) (lf 108863664291910) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10671562903) (lf 3424627) (lf 8781541999571487998020) (lf 10671562903)) (node (lf 8120705081) (lf 136355549151352) (lf 8120705081) (lf 8120705081)) (node (lf 16846151899) (lf 1026938376207237206) (lf 16846151899) (lf 16846151899)) (node (lf 16443416757) (lf 122054918258696) (lf 16443416757) (lf 16443416757))) (node (node (lf 999903581619609754) (lf 107215269134364) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 1564735) (lf 837761893560287260) (lf 1564735) (lf 1564735)) (node (lf 6913024035) (lf 1112516660436992008) (lf 6913024035) (lf 6913024035)) (node (lf 70927023726655) (lf 7305703363693911605260) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 128104447402121) (lf 963877535526600768) (lf 128104447402121) (lf 128104447402121)) (node (lf 1859779) (lf 1135017067864358942) (lf 1859779) (lf 1859779)) (node (lf 136904835915977) (lf 12617441340) (lf 136904835915977) (lf 136904835915977)) (node (lf 3547567) (lf 9445615755937240875034) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335429) (lf 3162395) (lf 130852622024736) (lf 1335429)) (node (lf 128655344124066) (lf 131955624009812) (lf 128655344124066) (lf 128655344124066)) (node (lf 8486466157489772093634) (lf 8264979106917989695528) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7449976939) (lf 16577790056) (lf 7449976939) (lf 7449976939))) (node (node (lf 112711552868493) (lf 3293511) (lf 15570108496) (lf 112711552868493)) (node (lf 8855301943827497287824) (lf 109962706681900) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 5704933445) (lf 131954818531374) (lf 5704933445) (lf 5704933445)) (node (lf 141303419347121) (lf 140746079264848) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 12416393353) (lf 3408255) (lf 8707863110767084290118) (lf 12416393353)) (node (lf 12685107355) (lf 8264852997332330070040) (lf 12685107355) (lf 12685107355)) (node (lf 53332690001951) (lf 9150593983432754987092) (lf 53332690001951) (lf 53332690001951)) (node (lf 1153058410315186360) (lf 8781541966586139164680) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 106113677910161) (lf 878307491728326696) (lf 106113677910161) (lf 106113677910161)) (node (lf 17114325151) (lf 1026919677798285340) (lf 17114325151) (lf 17114325151)) (node (lf 130307766132933) (lf 1112516660705427468) (lf 130307766132933) (lf 130307766132933)) (node (lf 70927023808609) (lf 9445624755439914237964) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 1155205) (lf 3408169) (lf 8781532972581023940640) (lf 1155205)) (node (lf 130304812884109) (lf 1035953271707844708) (lf 130304812884109) (lf 130304812884109)) (node (lf 876635) (lf 8265096200508301541416) (lf 876635) (lf 876635)) (node (lf 68726792429613) (lf 135801497845808) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 87970662154376) (lf 3244383) (lf 882802289357127728) (lf 87970662154376)) (node (lf 16443220149) (lf 109964048859200) (lf 16443220149) (lf 16443220149)) (node (lf 118211661586583) (lf 9298167918430513791028) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056439) (lf 630578719991365640) (lf 2056439) (lf 2056439))) (node (node (lf 119859250970779) (lf 116561319952468) (lf 8781713150650979549278) (lf 119859250970779)) (node (lf 68723570860061) (lf 9150422813661565763608) (lf 68723570860061) (lf 68723570860061)) (node (lf 140202699579599) (lf 1117024664285020260) (lf 140202699579599) (lf 140202699579599)) (node (lf 16846119099) (lf 7231817308207136849932) (lf 16846119099) (lf 16846119099))) (node (node (lf 15235080355) (lf 1135014320024813612) (lf 15235080355) (lf 15235080355)) (node (lf 96718788228420168508112928) (lf 1035953265466703900) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 131407277777123) (lf 999897533902471194) (lf 131407277777123) (lf 131407277777123)) (node (lf 141304358969569) (lf 8560009910810986151962) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 1122313) (lf 3375413) (lf 9445804910420125663264) (lf 1122313)) (node (lf 16040583343) (lf 109961364504600) (lf 16040583343) (lf 16040583343)) (node (lf 1941709) (lf 1080962878158569516) (lf 1941709) (lf 1941709)) (node (lf 9298240007368015970476) (lf 891820483057057843) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 14295670937) (lf 3178861) (lf 7305793462074738245692) (lf 14295670937)) (node (lf 2023615) (lf 1008923973939626070) (lf 2023615) (lf 2023615)) (node (lf 8120967193) (lf 9298276008120105762874) (lf 8120967193) (lf 8120967193)) (node (lf 7852564565) (lf 6936696422425988169736) (lf 7852564565) (lf 7852564565))) (node (node (lf 6375858207) (lf 954870333587488792) (lf 6375858207) (lf 6375858207)) (node (lf 103916399665325) (lf 1117024659184746520) (lf 103916399665325) (lf 103916399665325)) (node (lf 8657838161) (lf 792708304630841352) (lf 8657838161) (lf 8657838161)) (node (lf 17249050869) (lf 9445453618654073847820) (lf 17249050869) (lf 17249050869))) (node (node (lf 15503515783) (lf 1135014320561684532) (lf 15503515783) (lf 15503515783)) (node (lf 7121298999747529801888) (lf 8264979101420431556638) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 66527500754985) (lf 891800691847618592) (lf 66527500754985) (lf 66527500754985)) (node (lf 9482770506747171700928) (lf 8707655920994969059354) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 92919001391241) (lf 3350935) (lf 130854501072956) (lf 92919001391241)) (node (lf 132504104607919) (lf 109961767157790) (lf 132504104607919) (lf 132504104607919)) (node (lf 16040845519) (lf 9150611975841031946284) (lf 16040845519) (lf 16040845519)) (node (lf 140203907735727) (lf 999907980940656710) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10671546503) (lf 3375481) (lf 1062957271447371844) (lf 10671546503)) (node (lf 12953526453) (lf 1144050654458658936) (lf 12953526453) (lf 12953526453)) (node (lf 15101288661) (lf 1117015866312949856) (lf 15101288661) (lf 15101288661)) (node (lf 974951) (lf 140746616209416) (lf 974951) (lf 974951))) (node (node (lf 18144022470681) (lf 123158389325852) (lf 18144022470681) (lf 18144022470681)) (node (lf 8523358271) (lf 131952669949980) (lf 8523358271) (lf 8523358271)) (node (lf 15772475619) (lf 806229005090111500) (lf 15772475619) (lf 15772475619)) (node (lf 141304358985967) (lf 8781442889593360089100) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 128105521160329) (lf 131954483134528) (lf 128105521160329) (lf 128105521160329)) (node (lf 1459221259480481796) (lf 9150593953745941037086) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 132506789388489) (lf 13154312260) (lf 132506789388489) (lf 132506789388489)) (node (lf 3227913) (lf 999883785980477466) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1597575) (lf 3326235) (lf 792721500716531744) (lf 1597575)) (node (lf 59926672416781) (lf 1035945575126450262) (lf 59926672416781) (lf 59926672416781)) (node (lf 8486466157489704943750) (lf 900825489865179176) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040960235) (lf 16577822828) (lf 16040960235) (lf 16040960235))) (node (node (lf 112161729937549) (lf 3244363) (lf 127558247841886) (lf 112161729937549)) (node (lf 483379) (lf 1116987275252531244) (lf 483379) (lf 483379)) (node (lf 14295916741) (lf 7084387492795500675124) (lf 14295916741) (lf 14295916741)) (node (lf 1153054011731837104) (lf 1112518865902731368) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 17044376608787) (lf 3277185) (lf 9445795924111591833670) (lf 17044376608787)) (node (lf 16845856923) (lf 1080956279746527256) (lf 16845856923) (lf 16845856923)) (node (lf 69825364418591) (lf 9150593984532266614870) (lf 69825364418591) (lf 69825364418591)) (node (lf 8389615675) (lf 1062924286098538504) (lf 8389615675) (lf 8389615675))) (node (node (lf 123705863905425) (lf 1026927928699289640) (lf 123705863905425) (lf 123705863905425)) (node (lf 35738222010417) (lf 864793387331960860) (lf 35738222010417) (lf 35738222010417)) (node (lf 1099008067021611234) (lf 10335182874) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 70926889590849) (lf 1071933684510752780) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 73735) (lf 3375405) (lf 999887084515360800) (lf 73735)) (node (lf 61026184060967) (lf 1144039662764933220) (lf 61026184060967) (lf 61026184060967)) (node (lf 1794253) (lf 9150548923247225389096) (lf 1794253) (lf 1794253)) (node (lf 13429788191944845590572) (lf 882808885621522483) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 792721505079361672) (lf 3514795) (lf 8781532981377116962864) (lf 792721505079361672)) (node (lf 516119) (lf 131954281414720) (lf 516119) (lf 516119)) (node (lf 1108003719927611542) (lf 1008916280176803898) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2056371) (lf 8781280757807751200776) (lf 2056371) (lf 2056371))) (node (node (lf 33537319477275) (lf 126456924602470) (lf 9445804952201567518828) (lf 33537319477275)) (node (lf 35738221912093) (lf 1117002668952191000) (lf 35738221912093) (lf 35738221912093)) (node (lf 8265145767599913156766) (lf 1144050660901109880) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 70926889492541) (lf 8559982881516640485388) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 3154452519) (lf 109964250431534) (lf 3154452519) (lf 3154452519)) (node (lf 106115691323553) (lf 136355548954652) (lf 106115691323553) (lf 106115691323553)) (node (lf 128108608413863) (lf 10737836064) (lf 128108608413863) (lf 128108608413863)) (node (lf 141304358772929) (lf 107762474844186) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 1188972293469052932) (lf 3506485) (lf 11811815472) (lf 1188972293469052932)) (node (lf 35737416622121) (lf 86871082516508) (lf 35737416622121) (lf 35737416622121)) (node (lf 5436465223) (lf 9150422824656682041388) (lf 5436465223) (lf 5436465223)) (node (lf 69826438324271) (lf 1112511166905303108) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 116560313385106) (lf 3162479) (lf 8707755018878469062716) (lf 116560313385106)) (node (lf 9076653869361316282518) (lf 131956428898400) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 6376087579) (lf 1144024269400817728) (lf 6376087579) (lf 6376087579)) (node (lf 16712114405) (lf 8707583853505326350344) (lf 16712114405) (lf 16712114405))) (node (node (lf 122606352326811) (lf 131954482806808) (lf 122606352326811) (lf 122606352326811)) (node (lf 139101174472885) (lf 954849988058529820) (lf 139101174472885) (lf 139101174472885)) (node (lf 17248821471) (lf 882780298319126536) (lf 17248821471) (lf 17248821471)) (node (lf 17249050813) (lf 108861046964236) (lf 17249050813) (lf 17249050813))) (node (node (lf 57727649128457) (lf 1008913531397734458) (lf 57727649128457) (lf 57727649128457)) (node (lf 9445602264933327044768) (lf 7822284265248361283614) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1621361843598295080) (lf 1071955128343183392) (lf 1621361843598295080) (lf 1621361843598295080)) (node (lf 9482761497348356702400) (lf 8560136011600552755226) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 6198790635083801870468) (lf 3473729) (lf 122058944790596) (lf 6198790635083801870468)) (node (lf 132503030833321) (lf 131951999713310) (lf 132503030833321) (lf 132503030833321)) (node (lf 22549241934) (lf 9298276000423524368428) (lf 22549241934) (lf 22549241934)) (node (lf 8855513644349823500462) (lf 1153057307581481030) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1253401) (lf 3473785) (lf 8707863109667572662340) (lf 1253401)) (node (lf 12953526441) (lf 810731499300290584) (lf 12953526441) (lf 12953526441)) (node (lf 16980386005) (lf 1117018065336205412) (lf 16980386005) (lf 16980386005)) (node (lf 2023655) (lf 7305757404690416893960) (lf 2023655) (lf 2023655))) (node (node (lf 53330676293663) (lf 138551552344092) (lf 53330676293663) (lf 53330676293663)) (node (lf 4228243487) (lf 864785690750451740) (lf 4228243487) (lf 4228243487)) (node (lf 59930162520133) (lf 12013633548) (lf 59930162520133) (lf 59930162520133)) (node (lf 141304358756543) (lf 8781496932788888633356) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 1044936279962468488) (lf 116561655914580) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 7822338331541218279556) (lf 1144046257351671838) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 128108474212521) (lf 13288529990) (lf 128108474212521) (lf 128108474212521)) (node (lf 3244301) (lf 1153006175592775706) (lf 3244301) (lf 3244301)))))) (node (node (node (node (node (lf 155653) (lf 3211535) (lf 103364830920736) (lf 155653)) (node (lf 15772016813) (lf 16107765955) (lf 15772016813) (lf 15772016813)) (node (lf 12027736550504854511682) (lf 1080959579355201576) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 9150666052579048063176) (lf 2023504) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 7379454317793767399556) (lf 3227973) (lf 13288210502) (lf 7379454317793767399556)) (node (lf 132504104607913) (lf 837761899331797032) (lf 132504104607913) (lf 132504104607913)) (node (lf 6107603027) (lf 7822257252446690033710) (lf 6107603027) (lf 6107603027)) (node (lf 141303419363565) (lf 127555362160720) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 3825410057) (lf 3391869) (lf 9445795923012080205892) (lf 3825410057)) (node (lf 16711622809) (lf 6198817661073102192664) (lf 16711622809) (lf 16711622809)) (node (lf 138553499271380) (lf 138554572865660) (lf 138553499271380) (lf 138553499271380)) (node (lf 113643749955258445950943288) (lf 8191237149027105013768) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10625756950164884652056) (lf 1008913529518686238) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 12953575583) (lf 1135001672419213340) (lf 12953575583) (lf 12953575583)) (node (lf 13134568226422340206660) (lf 891789696731340812) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 9445881521099733975230) (lf 8781532961585907662860) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1089541) (lf 3178785) (lf 8560136014899087638560) (lf 1089541)) (node (lf 15906250925) (lf 1026943873429831776) (lf 15906250925) (lf 15906250925)) (node (lf 127556839325892) (lf 963880282695057448) (lf 127556839325892) (lf 127556839325892)) (node (lf 16846282987) (lf 17181335680) (lf 16846282987) (lf 16846282987))) (node (node (lf 148439304617990) (lf 3244369) (lf 130857453863016) (lf 148439304617990)) (node (lf 1466531) (lf 864790094165835828) (lf 1466531) (lf 1466531)) (node (lf 1761367) (lf 9150422829054728552500) (lf 1761367) (lf 1761367)) (node (lf 1007667) (lf 1153057310131617900) (lf 1007667) (lf 1007667))) (node (node (lf 10404224882845128286226) (lf 107213659177000) (lf 1062977062656868432) (lf 10404224882845128286226)) (node (lf 35738222026781) (lf 6862999526919656341528) (lf 35738222026781) (lf 35738222026781)) (node (lf 140202833862875) (lf 1135039062526099552) (lf 140202833862875) (lf 140202833862875)) (node (lf 16980599019) (lf 8781650052977196253192) (lf 16980599019) (lf 16980599019))) (node (node (lf 1008911880453079192) (lf 1144021519011135528) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 70922862534705) (lf 139651399532572) (lf 70922862534705) (lf 70922862534705)) (node (lf 1892455) (lf 1112485875318915098) (lf 1892455) (lf 1892455)) (node (lf 14167680482238152835136) (lf 9445732841830971326476) (lf 14167680482238152835136) (lf 14167680482238152835136)))) (node (node (node (lf 4764917767) (lf 3440943) (lf 8560289137286418513952) (lf 4764917767)) (node (lf 11142328850567662002214) (lf 136355549569144) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1794243) (lf 9298194933431208296488) (lf 1794243) (lf 1794243)) (node (lf 132507057823917) (lf 1044938479656304700) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10403111059) (lf 3539301) (lf 1044931877553176624) (lf 10403111059)) (node (lf 1515671) (lf 123158725263456) (lf 1515671) (lf 1515671)) (node (lf 5839167513) (lf 9150548933142830039098) (lf 5839167513) (lf 5839167513)) (node (lf 2007157) (lf 693629114774667272) (lf 2007157) (lf 2007157))) (node (node (lf 1302559) (lf 139651064135806) (lf 1302559) (lf 1302559)) (node (lf 68723570810909) (lf 8265105198911463276568) (lf 68723570810909) (lf 68723570810909)) (node (lf 1843297) (lf 1112466082901360648) (lf 1843297) (lf 1843297)) (node (lf 141304224768237) (lf 6493974566855176880140) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 11745435815) (lf 1135014320159031342) (lf 11745435815) (lf 11745435815)) (node (lf 106115557105825) (lf 8264898036627138740254) (lf 106115557105825) (lf 106115557105825)) (node (lf 9076870068535266394278) (lf 792721503333777440) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 141304224686273) (lf 129752707727386) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 110511187370119) (lf 3473719) (lf 140749300564016) (lf 110511187370119)) (node (lf 1369129474381414440) (lf 13422952476) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 7449731143) (lf 131954818514988) (lf 7449731143) (lf 7449731143)) (node (lf 13503584176538181550126) (lf 1153029268759904324) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 2080579607) (lf 3482023) (lf 8191246189211708604484) (lf 2080579607)) (node (lf 8120639541) (lf 1117018061578109028) (lf 8120639541) (lf 8120639541)) (node (lf 2056411) (lf 1144046259633373248) (lf 2056411) (lf 2056411)) (node (lf 16980549813) (lf 107761266884616) (lf 16980549813) (lf 16980549813))) (node (node (lf 855771900802187414) (lf 107213658325020) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 1135012671898730668) (lf 1116979577059786780) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 6913040483) (lf 999873890375589896) (lf 6913040483) (lf 6913040483)) (node (lf 9445872513900345131196) (lf 130851279847436) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10920940896786848227336) (lf 1144021520219095098) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 1614019) (lf 1008916278297755678) (lf 1614019) (lf 1614019)) (node (lf 136905372803303) (lf 16577331248) (lf 136905372803303) (lf 136905372803303)) (node (lf 3318163) (lf 8560172040397571784730) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 9518817198302440767492) (lf 3326223) (lf 122056528871456) (lf 9518817198302440767492)) (node (lf 128654538801314) (lf 963886881576763476) (lf 128654538801314) (lf 128654538801314)) (node (lf 98531217821735768159698950) (lf 1080962877890134056) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9150666052579047833768) (lf 15570108467) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 147337511141389) (lf 3211591) (lf 130855172161606) (lf 147337511141389)) (node (lf 8855301943827497320616) (lf 131952670801960) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 14430134419) (lf 9150422825756193669166) (lf 14430134419) (lf 14430134419)) (node (lf 141303419363505) (lf 130853897093200) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 88520954929289) (lf 3539325) (lf 1062958370958999622) (lf 88520954929289)) (node (lf 94905178124558541550665754) (lf 900806797093486616) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1826911) (lf 8265105231896812109908) (lf 1826911) (lf 1826911)) (node (lf 9445854497302812360888) (lf 891787498379329544) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 88521357598865) (lf 878296496611885096) (lf 88521357598865) (lf 88521357598865)) (node (lf 17114325179) (lf 837768490630152220) (lf 17114325179) (lf 17114325179)) (node (lf 128108474425541) (lf 135799081926668) (lf 128108474425541) (lf 128108474425541)) (node (lf 70927023841401) (lf 8560181039900245147660) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 9463472261) (lf 3391779) (lf 882793493264105504) (lf 9463472261)) (node (lf 103915728511117) (lf 1117015865977405536) (lf 103915728511117) (lf 103915728511117)) (node (lf 127556839325832) (lf 1117002670025932840) (lf 127556839325832) (lf 127556839325832)) (node (lf 1941613) (lf 1112496871911751728) (lf 1941613) (lf 1941613))) (node (node (lf 97316510998665) (lf 3227993) (lf 140753461313646) (lf 97316510998665)) (node (lf 1387172460663054386) (lf 131953878761530) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 52232641372183) (lf 8486511179185817124916) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007267) (lf 6493884492663606050824) (lf 2007267) (lf 2007267))) (node (node (lf 120409073868947) (lf 107214867136570) (lf 1153051255569743952) (lf 120409073868947)) (node (lf 68723570860085) (lf 7896044216647034552344) (lf 68723570860085) (lf 68723570860085)) (node (lf 123710025097375) (lf 9150621013826612281444) (lf 123710025097375) (lf 123710025097375)) (node (lf 17114816731) (lf 9445804897225986129928) (lf 17114816731) (lf 17114816731))) (node (node (lf 1335331) (lf 1035935128222482476) (lf 1335331) (lf 1335331)) (node (lf 96718788228421268288241696) (lf 131956428505116) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 61029808136231) (lf 891811142845382682) (lf 61029808136231) (lf 61029808136231)) (node (lf 141304359002337) (lf 9445804899425009385484) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 13355901063) (lf 3211569) (lf 8707908125872637149216) (lf 13355901063)) (node (lf 131403519221927) (lf 1144050657881211000) (lf 131403519221927) (lf 131403519221927)) (node (lf 1679557) (lf 1144046258022760488) (lf 1679557) (lf 1679557)) (node (lf 9298240007368016167116) (lf 1112518862949941308) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 14295670931) (lf 3457383) (lf 8707863098672456384560) (lf 14295670931)) (node (lf 1466519) (lf 139651399680126) (lf 1466519) (lf 1466519)) (node (lf 8120967253) (lf 8486529196882861523002) (lf 8120967253) (lf 8120967253)) (node (lf 8389566565) (lf 8781343808202534502408) (lf 8389566565) (lf 8389566565))) (node (node (lf 4228128799) (lf 878304192119652376) (lf 4228128799) (lf 4228128799)) (node (lf 106115557187765) (lf 9298167903037351002136) (lf 106115557187765) (lf 106115557187765)) (node (lf 70925010329681) (lf 9127223304) (lf 70925010329681) (lf 70925010329681)) (node (lf 139105067180221) (lf 8560009903114404757516) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 15503515811) (lf 1035935128759353396) (lf 15503515811) (lf 15503515811)) (node (lf 141300197695665) (lf 8264952079822667284510) (lf 141300197695665) (lf 141300197695665)) (node (lf 1908841) (lf 1112492472791433248) (lf 1908841) (lf 1908841)) (node (lf 141303956119745) (lf 7305703371390492999706) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 110510650499205) (lf 3506491) (lf 122058407919676) (lf 110510650499205)) (node (lf 97318524493969) (lf 138548129792028) (lf 97318524493969) (lf 97318524493969)) (node (lf 909391) (lf 1080987067414741036) (lf 909391) (lf 909391)) (node (lf 132507192058063) (lf 108859637760070) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 14429659287) (lf 3473779) (lf 9445624786226239815748) (lf 14429659287)) (node (lf 3825541145) (lf 138554572406908) (lf 3825541145) (lf 3825541145)) (node (lf 14967070875) (lf 1117010368754810966) (lf 14967070875) (lf 14967070875)) (node (lf 2023543) (lf 127552476479496) (lf 2023543) (lf 2023543))) (node (node (lf 999903581619609750) (lf 13423370268) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 4362592315) (lf 864783491727163420) (lf 4362592315) (lf 4362592315)) (node (lf 15504023779) (lf 1112518859460280328) (lf 15504023779) (lf 15504023779)) (node (lf 115457138711704186634747966) (lf 8191147079233580695564) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 101716705222793) (lf 1008913531800387648) (lf 101716705222793) (lf 101716705222793)) (node (lf 1613893) (lf 1144024267119116318) (lf 1613893) (lf 1613893)) (node (lf 136904835915945) (lf 16577429564) (lf 136904835915945) (lf 136904835915945)) (node (lf 3383707) (lf 891797393983979546) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1597573) (lf 3195163) (lf 140748226822176) (lf 1597573)) (node (lf 1417261) (lf 1117009268907638868) (lf 1417261) (lf 1417261)) (node (lf 7896134315035445444742) (lf 8486340035802906968104) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7315742819) (lf 15838576691) (lf 7315742819) (lf 7315742819))) (node (node (lf 94567664820356) (lf 3342663) (lf 15838576720) (lf 94567664820356)) (node (lf 8855301943827363070096) (lf 1008900884195442732) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 7852433477) (lf 1117002670428586030) (lf 7852433477) (lf 7852433477)) (node (lf 141303419314353) (lf 140754065293392) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 101715631349897) (lf 3441023) (lf 8781650087062056714310) (lf 101715631349897)) (node (lf 16845873339) (lf 8486213926217247342616) (lf 16845873339) (lf 16845873339)) (node (lf 69825498701855) (lf 1117024663211278420) (lf 69825498701855) (lf 69825498701855)) (node (lf 2056315) (lf 9445624753240890982408) (lf 2056315) (lf 2056315))) (node (node (lf 123705863954577) (lf 109964250382376) (lf 123705863954577) (lf 123705863954577)) (node (lf 1581121) (lf 1035926877187244060) (lf 1581121) (lf 1581121)) (node (lf 134705812644037) (lf 1071955127001006092) (lf 134705812644037) (lf 134705812644037)) (node (lf 70927023808577) (lf 999876089399083020) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 13221601413) (lf 3424553) (lf 9445615759235775758368) (lf 13221601413)) (node (lf 1062952877965025420) (lf 131956697751652) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1486246157188972610) (lf 1080980470076440616) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 1639378441399517284) (lf 1112511165563125808) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 96766755176584) (lf 3277151) (lf 8191237171017337569328) (lf 96766755176584)) (node (lf 1098981675520925874) (lf 954868683783176256) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 122609976533143) (lf 1080989266974900276) (lf 122609976533143) (lf 122609976533143)) (node (lf 2023651) (lf 8190984947447971807240) (lf 2023651) (lf 2023651))) (node (node (lf 119859250946194) (lf 117660831580246) (lf 9445795937305731367006) (lf 119859250946194)) (node (lf 35738221977645) (lf 9297996766251510611992) (lf 35738221977645) (lf 35738221977645)) (node (lf 140202699579551) (lf 1135039062794535012) (lf 140202699579551) (lf 140202699579551)) (node (lf 9372081034554964132026) (lf 7305604284502109274124) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1859747) (lf 1144021519279570988) (lf 1859747) (lf 1859747)) (node (lf 106115691421873) (lf 131956696973340) (lf 106115691421873) (lf 106115691421873)) (node (lf 128108608643271) (lf 1112511164086730778) (lf 128108608643271) (lf 128108608643271)) (node (lf 141304358969537) (lf 8707583863400931000346) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 1188963496369373188) (lf 3391797) (lf 103365904662576) (lf 1188963496369373188)) (node (lf 1071961176731410598) (lf 131951597060120) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1679501) (lf 9297969755648862617644) (lf 1679501) (lf 1679501)) (node (lf 9298226494919463764140) (lf 1112497972765573188) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 14295670917) (lf 3195245) (lf 8560172059089269456956) (lf 14295670917)) (node (lf 1368215) (lf 131955757809750) (lf 1368215) (lf 1368215)) (node (lf 1549304248956272664) (lf 1008916280579457088) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 7852564533) (lf 720650712538939400) (lf 7852564533) (lf 7852564533))) (node (node (lf 86441664369572614550798358) (lf 963877532842246168) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 139100906021045) (lf 1144046256949018648) (lf 139100906021045) (lf 139100906021045)) (node (lf 6510223393) (lf 846751500763291656) (lf 6510223393) (lf 6510223393)) (node (lf 141304224719037) (lf 96766418878476) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 8486285992611741450374) (lf 878307492936286266) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 9445602264933595545776) (lf 8486340030305348829214) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 66527500738601) (lf 87966299349024) (lf 66527500738601) (lf 66527500738601)) (node (lf 9482770506747171569856) (lf 8781442897289941483546) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 110511187435657) (lf 3375425) (lf 140750105870396) (lf 110511187435657)) (node (lf 132503030849681) (lf 954849992085504030) (lf 132503030849681) (lf 132503030849681)) (node (lf 130856783569094) (lf 1117024660526923820) (lf 130856783569094) (lf 130856783569094)) (node (lf 140203773452463) (lf 1112511167039520838) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14429708439) (lf 3408249) (lf 1071964470836330564) (lf 14429708439)) (node (lf 12416622761) (lf 1144052853481914492) (lf 12416622761) (lf 12416622761)) (node (lf 16980386011) (lf 1144037464077221984) (lf 16980386011) (lf 16980386011)) (node (lf 974935) (lf 7231916385199915925512) (lf 974935) (lf 974935))) (node (node (lf 35736342749213) (lf 126456924258332) (lf 35736342749213) (lf 35736342749213)) (node (lf 4228341807) (lf 1134999473395925020) (lf 4228341807) (lf 4228341807)) (node (lf 15504007331) (lf 1112473779751305228) (lf 15504007331) (lf 15504007331)) (node (lf 141304358985951) (lf 7231970430594467725324) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 828759099802173576) (lf 1116999922857476160) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 11953940565910645915652) (lf 9298167906335885885470) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 132506789388457) (lf 16577495108) (lf 132506789388457) (lf 132506789388457)) (node (lf 3326217) (lf 1044919782925271066) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1335443) (lf 3440925) (lf 8191147090228696973344) (lf 1335443)) (node (lf 59927477723149) (lf 131955758227542) (lf 59927477723149) (lf 59927477723149)) (node (lf 128106595147973) (lf 7822284270745919422504) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906726115) (lf 15972810803) (lf 15906726115) (lf 15906726115))) (node (node (lf 112161729912964) (lf 3260747) (lf 129757271130206) (lf 112161729912964)) (node (lf 417827) (lf 1144008873016803372) (lf 417827) (lf 417827)) (node (lf 16443416773) (lf 7822257255745224917044) (lf 16443416773) (lf 16443416773)) (node (lf 1153054011731804336) (lf 1071984262649856104) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 32437673631771) (lf 3309953) (lf 1044957166320730192) (lf 32437673631771)) (node (lf 9224227824150620029082) (lf 1080958478769815576) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 105785658228184424664186958) (lf 1117024663345496150) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 8523833451) (lf 1071931485487497224) (lf 8523833451) (lf 8523833451))) (node (node (lf 123708011454617) (lf 1035935127954047016) (lf 123708011454617) (lf 123708011454617)) (node (lf 35738222010401) (lf 131953878056988) (lf 35738222010401) (lf 35738222010401)) (node (lf 1062977070778040516) (lf 12013748250) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 70926889394241) (lf 1152998479011381260) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 4764803079) (lf 3440941) (lf 1044923081460154400) (lf 4764803079)) (node (lf 4228259887) (lf 131956831969382) (lf 4228259887) (lf 4228259887)) (node (lf 1925325) (lf 1080987067146305576) (lf 1925325) (lf 1925325)) (node (lf 1639378441399468076) (lf 882808893070671932) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 1204243) (lf 3375461) (lf 891809488611885104) (lf 1204243)) (node (lf 93696104730989123072213014) (lf 1116998270368809024) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1108007568553853078) (lf 131954818629690) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1859795) (lf 9445363544462503018504) (lf 1859795) (lf 1859795))) (node (node (lf 33537051025421) (lf 16107307075) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723839311917) (lf 1144024266716463128) (lf 68723839311917) (lf 68723839311917)) (node (lf 9371954918371161194654) (lf 1144052859924365436) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 14020102025499227619436) (lf 8707556834106585333772) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 6912548903) (lf 1008913530592428078) (lf 6912548903) (lf 6912548903)) (node (lf 141300197744817) (lf 138554572242972) (lf 141300197744817) (lf 141300197744817)) (node (lf 131407143526599) (lf 12013797408) (lf 131407143526599) (lf 131407143526599)) (node (lf 141304224751857) (lf 108861986488346) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 84122371432583) (lf 3522869) (lf 122057602613296) (lf 84122371432583)) (node (lf 35737416605737) (lf 94567664025628) (lf 35737416605737) (lf 35737416605737)) (node (lf 6376005711) (lf 9297996777246626889772) (lf 6376005711) (lf 6376005711)) (node (lf 69826438291503) (lf 1044942877702815812) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 954862087250788484) (lf 3211631) (lf 8781541995173441486908) (lf 954862087250788484)) (node (lf 1515577) (lf 1117015862554853472) (lf 1515577) (lf 1515577)) (node (lf 6107586587) (lf 1080987068756918336) (lf 6107586587) (lf 6107586587)) (node (lf 16712114389) (lf 8781370829800298774536) (lf 16712114389) (lf 16712114389))) (node (node (lf 122606352326807) (lf 1116999920173121560) (lf 122606352326807) (lf 122606352326807)) (node (lf 139101174472877) (lf 963857187447488540) (lf 139101174472877) (lf 139101174472877)) (node (lf 15101321377) (lf 891787497708085256) (lf 15101321377) (lf 15101321377)) (node (lf 16980549869) (lf 9395896332) (lf 16980549869) (lf 16980549869))) (node (node (lf 57728185999369) (lf 1035935129162006586) (lf 57728185999369) (lf 57728185999369)) (node (lf 9445602263833815416992) (lf 8265006123018195828766) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 132506789404901) (lf 1153019921635999776) (lf 132506789404901) (lf 132506789404901)) (node (lf 3162371) (lf 8707709964190497603610) (lf 3162371) (lf 3162371)))) (node (node (node (lf 7379382255801213173892) (lf 3522881) (lf 127556503011396) (lf 7379382255801213173892)) (node (lf 106114751766673) (lf 1116979578671136798) (lf 106114751766673) (lf 106114751766673)) (node (lf 184724396580942) (lf 9372062976718496792620) (lf 184724396580942) (lf 184724396580942)) (node (lf 9372026984762365821102) (lf 122052099571763) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 2214797335) (lf 3539321) (lf 8781650085962545086532) (lf 2214797335)) (node (lf 12953526425) (lf 1008889885857382424) (lf 12953526425) (lf 12953526425)) (node (lf 16980385997) (lf 1144039663100477540) (lf 16980385997) (lf 16980385997)) (node (lf 2023639) (lf 8560136001704948105224) (lf 2023639) (lf 2023639))) (node (node (lf 35736342732825) (lf 139651063988252) (lf 35736342732825) (lf 35736342732825)) (node (lf 8523341871) (lf 109962705862684) (lf 8523341871) (lf 8523341871)) (node (lf 59930430971973) (lf 9396215820) (lf 59930430971973) (lf 59930430971973)) (node (lf 140204578824415) (lf 7305793435686459179020) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 8560118009301034123400) (lf 117661167542358) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8412634141899923931268) (lf 8412490009113151242280) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 136905372803273) (lf 16577511494) (lf 136905372803273) (lf 136905372803273)) (node (lf 3260685) (lf 8707908122574102265882) (lf 3260685) (lf 3260685)))))) (node (node (node (node (node (lf 548869) (lf 3244303) (lf 107762877497376) (lf 548869)) (node (lf 12550774947) (lf 136352865214584) (lf 12550774947) (lf 12550774947)) (node (lf 12027664488512300269574) (lf 6862999535715749363752) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 9150666052579048063144) (lf 14898937907) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1155085) (lf 3293509) (lf 122059079008326) (lf 1155085)) (node (lf 132503030800529) (lf 109962438246440) (lf 132503030800529) (lf 132503030800529)) (node (lf 14430150867) (lf 8264979110216524578862) (lf 14430150867) (lf 14430150867)) (node (lf 132507192107185) (lf 135805256138832) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10330428900450345598984) (lf 3416479) (lf 9445804930211334963268) (lf 10330428900450345598984)) (node (lf 1531963) (lf 6420178589958019465240) (lf 1531963) (lf 1531963)) (node (lf 138553499271372) (lf 139654084493438) (lf 138553499271372) (lf 138553499271372)) (node (lf 141303956283625) (lf 8707745983091911983112) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10625756967207516225564) (lf 1116999920575774750) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 17114341567) (lf 810743593928343580) (lf 17114341567) (lf 17114341567)) (node (lf 13134604255219359170628) (lf 891811141905858572) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 9445881518900173848766) (lf 9445615748240659480588) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 872488965) (lf 3211553) (lf 8707709967489032486944) (lf 872488965)) (node (lf 12684992653) (lf 1035951072684589152) (lf 12684992653) (lf 12684992653)) (node (lf 110514207752328) (lf 1026930677478359080) (lf 110514207752328) (lf 110514207752328)) (node (lf 1958123) (lf 17181892736) (lf 1958123) (lf 1958123))) (node (node (lf 148439304618014) (lf 3260753) (lf 140753058660456) (lf 148439304618014)) (node (lf 1466515) (lf 864793392700719162) (lf 1466515) (lf 1466515)) (node (lf 6376054867) (lf 9297996781644673400884) (lf 6376054867) (lf 6376054867)) (node (lf 111830139851395718072385586) (lf 5682227753418909384712) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10404368998033204142098) (lf 107213927612460) (lf 1071984262045827152) (lf 10404368998033204142098)) (node (lf 68723839311931) (lf 8264952076524132401176) (lf 68723839311931) (lf 68723839311931)) (node (lf 140202833862871) (lf 1144046261780856928) (lf 140202833862871) (lf 140202833862871)) (node (lf 16980599003) (lf 8781695088973470040072) (lf 16980599003) (lf 16980599003))) (node (node (lf 1008911880453079184) (lf 878307491996762156) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 70922862469153) (lf 1117009263874179100) (lf 70922862469153) (lf 70922862469153)) (node (lf 61029942616135) (lf 846775146571595802) (lf 61029942616135) (lf 61029942616135)) (node (lf 14167680481138641207360) (lf 8707908114877520871436) (lf 14167680481138641207360) (lf 14167680481138641207360)))) (node (node (node (lf 10134560903) (lf 3457327) (lf 8707863089876363362336) (lf 10134560903)) (node (lf 11879702695) (lf 138554572824700) (lf 11879702695) (lf 11879702695)) (node (lf 1925315) (lf 9371981909726180720680) (lf 1925315) (lf 1925315)) (node (lf 139104396091565) (lf 1044938475629772860) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 14161240211) (lf 3359079) (lf 1062946276331094064) (lf 14161240211)) (node (lf 2023609) (lf 126457260146790) (lf 2023609) (lf 2023609)) (node (lf 8120967255) (lf 8486511182484352008250) (lf 8120967255) (lf 8120967255)) (node (lf 8389599349) (lf 8191047997842755108872) (lf 8389599349) (lf 8389599349))) (node (node (lf 2214846491) (lf 107212584484888) (lf 2214846491) (lf 2214846491)) (node (lf 68723570745373) (lf 1080981568514342936) (lf 68723570745373) (lf 68723570745373)) (node (lf 6510338129) (lf 806229004821676040) (lf 6510338129) (lf 6510338129)) (node (lf 17249050875) (lf 7231844329804901122060) (lf 17249050875) (lf 17249050875))) (node (node (lf 11342766215) (lf 878307492533633076) (lf 11342766215) (lf 11342766215)) (node (lf 141300197728433) (lf 1080956280149180446) (lf 141300197728433) (lf 141300197728433)) (node (lf 9076843046387410583718) (lf 1112485875721568288) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 141304224555201) (lf 130852219371546) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 110512261111943) (lf 3522871) (lf 107764756545596) (lf 110512261111943)) (node (lf 97318524526761) (lf 123154966773788) (lf 97318524526761) (lf 97318524526761)) (node (lf 647239) (lf 1144024268058640428) (lf 647239) (lf 647239)) (node (lf 132507192090855) (lf 1153057307447263300) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 5838675991) (lf 3359091) (lf 8560181070686570725444) (lf 5838675991)) (node (lf 4362543145) (lf 131956831551590) (lf 4362543145) (lf 4362543145)) (node (lf 1794203) (lf 1144030867007455316) (lf 1794203) (lf 1794203)) (node (lf 16443547861) (lf 108860778528776) (lf 16443547861) (lf 16443547861))) (node (node (lf 999887088878043286) (lf 107214463729692) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 1135011022429913260) (lf 1144001175226662940) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 7181475939) (lf 999897532694511624) (lf 7181475939) (lf 7181475939)) (node (lf 2089087) (lf 140746884644876) (lf 2089087) (lf 2089087))) (node (node (lf 97318121824393) (lf 109964250579008) (lf 97318121824393) (lf 97318121824393)) (node (lf 1630403) (lf 131954818400286) (lf 1630403) (lf 1630403)) (node (lf 132506789404873) (lf 12616958003) (lf 132506789404873) (lf 132506789404873)) (node (lf 3326211) (lf 8707745992987516633114) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1106053) (lf 3408153) (lf 127554087092256) (lf 1106053)) (node (lf 128655344124076) (lf 1008922877850550356) (lf 128655344124076) (lf 128655344124076)) (node (lf 127008023060679) (lf 7084387486198430908456) (lf 127008023060679) (lf 127008023060679)) (node (lf 9150666052578913616040) (lf 15570722920) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1206988891270258692) (lf 3227975) (lf 140750776959046) (lf 1206988891270258692)) (node (lf 8855234388183685070992) (lf 1116985076229275688) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 8043744303020015894674) (lf 954873083842953262) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 141303419347177) (lf 135805658841168) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10805780617) (lf 3359103) (lf 1071965570347958342) (lf 10805780617)) (node (lf 12819341499) (lf 7822131139562495524888) (lf 12819341499) (lf 12819341499)) (node (lf 69825498701915) (lf 1080981572540874836) (lf 69825498701915) (lf 69825498701915)) (node (lf 1153058410315284664) (lf 8191246156226359771144) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 106113677910169) (lf 878300894658461736) (lf 106113677910169) (lf 106113677910169)) (node (lf 12819226783) (lf 864790088797028380) (lf 12819226783) (lf 12819226783)) (node (lf 130307497681093) (lf 999897532962947084) (lf 130307497681093) (lf 130307497681093)) (node (lf 70927023841377) (lf 8707754992490189996044) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 1122437) (lf 3457315) (lf 8191237162221244547104) (lf 1122437)) (node (lf 130304812916909) (lf 1135030264486920288) (lf 130304812916909) (lf 130304812916909)) (node (lf 127556839309448) (lf 1144024267790204968) (lf 127556839309448) (lf 127556839309448)) (node (lf 68726792478821) (lf 96762392371248) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 97317584773261) (lf 3162463) (lf 7231970450385677025328) (lf 97317584773261)) (node (lf 1387172460931489842) (lf 1116994971833925690) (lf 1387172460931489842) (lf 1387172460931489842)) (node (lf 122609976631495) (lf 1080987067951611956) (lf 122609976631495) (lf 122609976631495)) (node (lf 2007251) (lf 6936606350433440595976) (lf 2007251) (lf 2007251))) (node (node (lf 102265185853586) (lf 107215269789760) (lf 1153052355081388112) (lf 102265185853586)) (node (lf 33539064438813) (lf 8264979098121896673304) (lf 33539064438813) (lf 33539064438813)) (node (lf 140202833862815) (lf 9298194966416557129828) (lf 140202833862815) (lf 140202833862815)) (node (lf 17114816699) (lf 84671790792716) (lf 17114816699) (lf 17114816699))) (node (node (lf 1306097771362959395) (lf 131954482970668) (lf 1306097771362959395) (lf 1306097771362959395)) (node (lf 96718788228421268288176160) (lf 1135030259721961500) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 108203214782563847118798886) (lf 98416626106394) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 141304359002305) (lf 87971265249306) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 13356032135) (lf 3309873) (lf 9445777888822361391136) (lf 13356032135)) (node (lf 131404458762415) (lf 1144052856904466556) (lf 131404458762415) (lf 131404458762415)) (node (lf 15906480325) (lf 6862999537914772619308) (lf 15906480325) (lf 15906480325)) (node (lf 9298240007368016167084) (lf 1071960073394044988) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 12147957893) (lf 3539303) (lf 8781650074967428808752) (lf 12147957893)) (node (lf 1564839) (lf 131955623592020) (lf 1564839) (lf 1564839)) (node (lf 6510256153) (lf 9150620990736868098106) (lf 6510256153) (lf 6510256153)) (node (lf 8389566549) (lf 87970057289736) (lf 8389566549) (lf 8389566549))) (node (node (lf 6375612447) (lf 878307490654584856) (lf 6375612447) (lf 6375612447)) (node (lf 106115557187757) (lf 1080989265095852056) (lf 106115557187757) (lf 106115557187757)) (node (lf 53332689952801) (lf 12013600776) (lf 53332689952801) (lf 53332689952801)) (node (lf 16980598973) (lf 8707583855704349605900) (lf 16980598973) (lf 16980598973))) (node (node (lf 11745419399) (lf 131954483036212) (lf 11745419399) (lf 11745419399)) (node (lf 141300197695649) (lf 9150395795362336374814) (lf 141300197695649) (lf 141300197695649)) (node (lf 66527500755045) (lf 882793492458659872) (lf 66527500755045) (lf 66527500755045)) (node (lf 141303419248833) (lf 792718202181648410) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 92919001325701) (lf 3522875) (lf 127555966140476) (lf 92919001325701)) (node (lf 132503030849705) (lf 774706006990356510) (lf 132503030849705) (lf 132503030849705)) (node (lf 14966972615) (lf 8486529189186280128556) (lf 14966972615) (lf 14966972615)) (node (lf 132507192058031) (lf 135802974240838) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10671546515) (lf 3539315) (lf 999906875724660804) (lf 10671546515)) (node (lf 8120639529) (lf 139654084034686) (lf 8120639529) (lf 8120639529)) (node (lf 14698569883) (lf 1144031966519083094) (lf 14698569883) (lf 14698569883)) (node (lf 991351) (lf 129751499767816) (lf 991351) (lf 991351))) (node (node (lf 999903581552459926) (lf 116561319460892) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362592303) (lf 109962437394460) (lf 4362592303) (lf 4362592303)) (node (lf 15772459235) (lf 1153019920025387016) (lf 15772459235) (lf 15772459235)) (node (lf 115457138711704186634616894) (lf 8560081960708442816524) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 128105521225897) (lf 1026927930309902400) (lf 128105521225897) (lf 128105521225897)) (node (lf 1459221260487139394) (lf 8265105202209998159902) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 128108608430249) (lf 13153894451) (lf 128108608430249) (lf 128108608430249)) (node (lf 3178761) (lf 8191246166121964421146) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1204359) (lf 3244315) (lf 7231916398394055458848) (lf 1204359)) (node (lf 33538393350157) (lf 1135023667417153620) (lf 33538393350157) (lf 33538393350157)) (node (lf 8486430125394151096454) (lf 1080966176425066536) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8255283307) (lf 15839158380) (lf 8255283307) (lf 8255283307))) (node (node (lf 112159850864772) (lf 3162443) (lf 15972810832) (lf 112159850864772)) (node (lf 1466419) (lf 1026915282704957484) (lf 1466419) (lf 1466419)) (node (lf 14295916741) (lf 1144024268192858158) (lf 14295916741) (lf 14295916741)) (node (lf 1153054011731837160) (lf 1153057309192093790) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 828750302635278472) (lf 3473791) (lf 9445732873716808532038) (lf 828750302635278472)) (node (lf 138001394393243) (lf 9150296712871999160344) (lf 138001394393243) (lf 138001394393243)) (node (lf 69825364451415) (lf 1144046260975550548) (lf 69825364451415) (lf 69825364451415)) (node (lf 8523849851) (lf 999873890375827464) (lf 8523849851) (lf 8523849851))) (node (node (lf 123708011454623) (lf 963877533915988008) (lf 123708011454623) (lf 123708011454623)) (node (lf 35738356260913) (lf 131953475354652) (lf 35738356260913) (lf 35738356260913)) (node (lf 134706081079493) (lf 1112519959240359948) (lf 134706081079493) (lf 134706081079493)) (node (lf 70927023611969) (lf 1044912086343876620) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 1613957) (lf 3457321) (lf 891800692518862880) (lf 1613957)) (node (lf 1433647) (lf 1117018065000661092) (lf 1433647) (lf 1433647)) (node (lf 1695949) (lf 9150539916047970631720) (lf 1695949) (lf 1695949)) (node (lf 1639370194860933164) (lf 1112516663121346608) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 96767761850508) (lf 3318163) (lf 8560172052492199690288) (lf 96767761850508)) (node (lf 516153) (lf 963875883037933632) (lf 516153) (lf 516153)) (node (lf 1108007568553951430) (lf 9298276004821570879540) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2056419) (lf 8559919828922833928200) (lf 2056419) (lf 2056419))) (node (node (lf 981886983952621714) (lf 123158389719136) (lf 8781713156148537688168) (lf 981886983952621714)) (node (lf 35738221977629) (lf 963880281621315608) (lf 35738221977629) (lf 35738221977629)) (node (lf 140202699514015) (lf 1117024664419237990) (lf 140202699514015) (lf 140202699514015)) (node (lf 2072701) (lf 693631313797922828) (lf 2072701) (lf 2072701))) (node (node (lf 1368103) (lf 878300895061114926) (lf 1368103) (lf 1368103)) (node (lf 106115691421857) (lf 1117018059967332380) (lf 106115691421857) (lf 106115691421857)) (node (lf 131407277777095) (lf 1112516661644951578) (lf 131407277777095) (lf 131407277777095)) (node (lf 141304358904033) (lf 96767358402586) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 1188972292462395396) (lf 3424565) (lf 107763951239216) (lf 1188972292462395396)) (node (lf 1450033) (lf 1116976280136253464) (lf 1450033) (lf 1450033)) (node (lf 15906480269) (lf 7084387488397454164012) (lf 15906480269) (lf 15906480269)) (node (lf 9298240007367613317292) (lf 107764152664132) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 98966248243332) (lf 3309933) (lf 8707746011679214305340) (lf 98966248243332)) (node (lf 2023591) (lf 1117010364996714582) (lf 2023591) (lf 2023591)) (node (lf 1549304248956256280) (lf 1026930679088971840) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 7852433461) (lf 8191075019440519381000) (lf 7852433461) (lf 7852433461))) (node (node (lf 88521357615255) (lf 1008913529116033048) (lf 88521357615255) (lf 88521357615255)) (node (lf 139100906021037) (lf 810734797835190300) (lf 139100906021037) (lf 139100906021037)) (node (lf 8657838113) (lf 846775145363636232) (lf 8657838113) (lf 8657838113)) (node (lf 17249050861) (lf 103363488743436) (lf 17249050861) (lf 17249050861))) (node (node (lf 1384489) (lf 109964250529850) (lf 1384489) (lf 1384489)) (node (lf 9445602264933595545760) (lf 9150422816960100646942) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1621361843598311524) (lf 999887084515123232) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 9482770506746634698944) (lf 7231970438291049119770) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 110512261177481) (lf 3408193) (lf 108864805060676) (lf 110512261177481)) (node (lf 106114751766697) (lf 963857191340261406) (lf 106114751766697) (lf 106114751766697)) (node (lf 184724396580942) (lf 1135039059036438572) (lf 184724396580942) (lf 184724396580942)) (node (lf 9372026984762366017742) (lf 1112516664597741638) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 14429642887) (lf 3424633) (lf 1153029265336959044) (lf 14429642887)) (node (lf 12416622745) (lf 711652306021744664) (lf 12416622745) (lf 12416622745)) (node (lf 16980336853) (lf 1035953272043389028) (lf 16980336853) (lf 16980336853)) (node (lf 2040055) (lf 792708306576998408) (lf 2040055) (lf 2040055))) (node (node (lf 53328528793629) (lf 16107724828) (lf 53328528793629) (lf 53328528793629)) (node (lf 4228341791) (lf 810742494416699420) (lf 4228341791) (lf 4228341791)) (node (lf 8634112179769926238370) (lf 806232303625043980) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 141304358887647) (lf 7305757406889440149516) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1044936280432255142) (lf 1135014321366990912) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 125908377215173) (lf 9371954882630858309662) (lf 125908377215173) (lf 125908377215173)) (node (lf 136904835899593) (lf 13288128563) (lf 136904835899593) (lf 136904835899593)) (node (lf 3178765) (lf 1062934181703188506) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1597587) (lf 3490077) (lf 8707655924293503942688) (lf 1597587)) (node (lf 1351139265865973805) (lf 1117010368419266646) (lf 1351139265865973805) (lf 1351139265865973805)) (node (lf 110514274869385) (lf 7896071247040891846696) (lf 110514274869385) (lf 110514274869385)) (node (lf 16846266603) (lf 15973376110) (lf 16846266603) (lf 16846266603))) (node (node (lf 5301854215) (lf 3342667) (lf 130856782774366) (lf 5301854215)) (node (lf 417811) (lf 864786795630952494) (lf 417811) (lf 417811)) (node (lf 1745093) (lf 8264979113515059462196) (lf 1745093) (lf 1745093)) (node (lf 1153054011597586608) (lf 1153049059969204328) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 50029859676187) (lf 107212585435160) (lf 1062971565098647632) (lf 50029859676187)) (node (lf 1548349) (lf 9371720692151699734552) (lf 1548349) (lf 1548349)) (node (lf 105784551419033653416149022) (lf 1080989269927690336) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 8523833435) (lf 1152996279988125704) (lf 8523833435) (lf 8523833435))) (node (node (lf 123708011454609) (lf 131954482937896) (lf 123708011454609) (lf 123708011454609)) (node (lf 35738221944865) (lf 1116994970222805020) (lf 35738221944865) (lf 35738221944865)) (node (lf 1099005867797004484) (lf 10335739930) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 70926620958785) (lf 8560289126291302236172) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 188423) (lf 3457325) (lf 1062937480238071840) (lf 188423)) (node (lf 7449485359) (lf 1117019164512288870) (lf 7449485359) (lf 7449485359)) (node (lf 1695939) (lf 9150593959243499175976) (lf 1695939) (lf 1695939)) (node (lf 139104396091627) (lf 891816085010481203) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1237139) (lf 3391845) (lf 8707755012281399296048) (lf 1237139)) (node (lf 1515699) (lf 1135012668878323776) (lf 1515699) (lf 1515699)) (node (lf 9076798001593970114710) (lf 1144024268998164538) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1859763) (lf 84671522357256) (lf 1859763) (lf 1859763))) (node (node (lf 33537319477261) (lf 16107724944) (lf 33537319477261) (lf 33537319477261)) (node (lf 68723839311901) (lf 7896161310237346398232) (lf 68723839311901) (lf 68723839311901)) (node (lf 9371954918371161129118) (lf 2023475) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 114852675792889672658419772) (lf 8781343810401557757964) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 3154436103) (lf 1035935128356700206) (lf 3154436103) (lf 3154436103)) (node (lf 141300197744801) (lf 139654083887132) (lf 141300197744801) (lf 141300197744801)) (node (lf 131407143526567) (lf 10738393120) (lf 131407143526567) (lf 131407143526567)) (node (lf 141304224751841) (lf 10335420442) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 92918464454791) (lf 3359031) (lf 127555160834096) (lf 92918464454791)) (node (lf 11215908654132681343016) (lf 98965710602268) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 7449747535) (lf 1080969475228434476) (lf 7449747535) (lf 7449747535)) (node (lf 13503584176538450182222) (lf 1112516664463523908) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 116560313335940) (lf 3285391) (lf 8707908141265799938108) (lf 116560313335940)) (node (lf 4362543157) (lf 1135030261064368224) (lf 4362543157) (lf 4362543157)) (node (lf 8255135771) (lf 1080989267780206656) (lf 8255135771) (lf 8255135771)) (node (lf 16712114357) (lf 9445453616455050592264) (lf 16712114357) (lf 16712114357))) (node (node (lf 122608365609119) (lf 1135014318682636312) (lf 122608365609119) (lf 122608365609119)) (node (lf 139100905971885) (lf 1008893184392282140) (lf 139100905971885) (lf 139100905971885)) (node (lf 141302345490593) (lf 1112497968739041288) (lf 141302345490593) (lf 141302345490593)) (node (lf 139104664527037) (lf 122055186694156) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10920940896786848227366) (lf 131954483085370) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 1597507) (lf 8412580075608140677150) (lf 1597507) (lf 1597507)) (node (lf 136904835916005) (lf 1153057305031344160) (lf 136904835916005) (lf 136904835916005)) (node (lf 3195139) (lf 7305793443383040573466) (lf 3195139) (lf 3195139)))) (node (node (node (lf 7379454313395251101828) (lf 3547567) (lf 129755526299716) (lf 7379454313395251101828)) (node (lf 132504104607917) (lf 1134993977180651550) (lf 132504104607917) (lf 132504104607917)) (node (lf 184724396580942) (lf 9372080991117006307372) (lf 184724396580942) (lf 184724396580942)) (node (lf 9372026984762097385646) (lf 122057803939920) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1677910025) (lf 3187075) (lf 9445732872617296904260) (lf 1677910025)) (node (lf 16711688377) (lf 1035911484024258584) (lf 16711688377) (lf 16711688377)) (node (lf 16980287693) (lf 1117019164847833190) (lf 16980287693) (lf 16980287693)) (node (lf 2039929) (lf 8707709954294892953608) (lf 2039929) (lf 2039929))) (node (node (lf 53328528777241) (lf 878294296917508126) (lf 53328528777241) (lf 53328528777241)) (node (lf 8523341855) (lf 1035922479140667420) (lf 8523341855) (lf 8523341855)) (node (lf 64328745918533) (lf 16577036300) (lf 64328745918533) (lf 64328745918533)) (node (lf 140203773386943) (lf 8191237151226128269324) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1044936280432255112) (lf 123158725681248) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 8412670170696942895236) (lf 8486276985408123666472) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 136905372803241) (lf 655411) (lf 136905372803241) (lf 136905372803241)) (node (lf 3293453) (lf 8781713113267584204826) (lf 3293453) (lf 3293453)))))) (node (node (node (node (node (lf 155655) (lf 3260687) (lf 108862389141536) (lf 155655)) (node (lf 15772115117) (lf 138551888470140) (lf 15772115117) (lf 15772115117)) (node (lf 12027736546106338197510) (lf 7084360464600666636328) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 8855486620552901755048) (lf 14899142750) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 147336437276676) (lf 3342661) (lf 127556637229126) (lf 147336437276676)) (node (lf 132504104607889) (lf 1008898685172187176) (lf 132504104607889) (lf 132504104607889)) (node (lf 14295916691) (lf 8412553062806469427246) (lf 14295916691) (lf 14295916691)) (node (lf 141303419363561) (lf 129754385449040) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10805780631) (lf 3441021) (lf 999907975236288582) (lf 10805780631)) (node (lf 11584834534455804051482) (lf 6641539518842936737816) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 138553096569036) (lf 1144050658216755320) (lf 138553096569036) (lf 138553096569036)) (node (lf 141303956185273) (lf 8781532959386884407304) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10625756967207516225560) (lf 1135014319085289502) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 12819325103) (lf 131953072652316) (lf 12819325103) (lf 12819325103)) (node (lf 13134604257418583777348) (lf 1112497969007476748) (lf 13134604257418583777348) (lf 13134604257418583777348)) (node (lf 9408965512754617893054) (lf 891789697402585100) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 4630585349) (lf 3277089) (lf 8781496943784004911136) (lf 4630585349)) (node (lf 15906349229) (lf 131956428505155) (lf 15906349229) (lf 15906349229)) (node (lf 1044945627757707400) (lf 1035937876733116456) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1925347) (lf 1112492473865175088) (lf 1925347) (lf 1925347))) (node (node (lf 1216014783430770694) (lf 3293521) (lf 130857722298476) (lf 1216014783430770694)) (node (lf 1482805) (lf 109963646206010) (lf 1482805) (lf 1482805)) (node (lf 6376054855) (lf 1080969475765305396) (lf 6376054855) (lf 6376054855)) (node (lf 2023669) (lf 5903588682303826657288) (lf 2023669) (lf 2023669))) (node (node (lf 10404369013426366930962) (lf 107214061830190) (lf 1153049056546455632) (lf 10404369013426366930962)) (node (lf 33539064504365) (lf 9297969744653746339864) (lf 33539064504365) (lf 33539064504365)) (node (lf 123710025162911) (lf 9298276029010826690656) (lf 123710025162911) (lf 123710025162911)) (node (lf 16980598971) (lf 8781713103371979554824) (lf 16980598971) (lf 16980598971))) (node (node (lf 8265006124671624741008) (lf 109964250415148) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 96716463925156082222497824) (lf 1008923970718318620) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 57731273252903) (lf 1112492472388780058) (lf 57731273252903) (lf 57731273252903)) (node (lf 141304359002361) (lf 9445777877827245113356) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 11208302727) (lf 3506479) (lf 8781650066171335786528) (lf 11208302727)) (node (lf 12819243183) (lf 139654084452478) (lf 12819243183) (lf 12819243183)) (node (lf 1925339) (lf 1117024660258488360) (lf 1925339) (lf 1925339)) (node (lf 132507057627309) (lf 1112516663926652988) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 12147957907) (lf 3408231) (lf 1071953475720052784) (lf 12147957907)) (node (lf 1564851) (lf 16107765904) (lf 1564851) (lf 1564851)) (node (lf 6510272537) (lf 9150593969139103825978) (lf 6510272537) (lf 6510272537)) (node (lf 8121131109) (lf 8559982879317617229832) (lf 8121131109) (lf 8121131109))) (node (node (lf 52229017165851) (lf 878294296514854936) (lf 52229017165851) (lf 52229017165851)) (node (lf 95509714830349899919687708) (lf 9150548914451132366872) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 8657838175) (lf 1112473779482869768) (lf 8657838175) (lf 8657838175)) (node (lf 141304224768189) (lf 720652911562194956) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 15503532199) (lf 109964250480692) (lf 15503532199) (lf 15503532199)) (node (lf 141300197728417) (lf 8264925058224903012382) (lf 141300197728417) (lf 141300197728417)) (node (lf 9076870068535266164902) (lf 846764694902824992) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 141303956250849) (lf 140747824168986) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 84122371432581) (lf 3359035) (lf 108864268189756) (lf 84122371432581)) (node (lf 132503030849709) (lf 16107307036) (lf 132503030849709) (lf 132503030849709)) (node (lf 7449862223) (lf 9371900847131911159852) (lf 7449862223) (lf 7449862223)) (node (lf 140203907735787) (lf 108857020432435) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 5838725143) (lf 3391859) (lf 8707755023276515573828) (lf 5838725143)) (node (lf 4362543129) (lf 1117019161089736806) (lf 4362543129) (lf 4362543129)) (node (lf 14967070931) (lf 1008923977697722454) (lf 14967070931) (lf 14967070931)) (node (lf 16443547829) (lf 9127460872) (lf 16443547829) (lf 16443547829))) (node (node (lf 8191210140627843104918) (lf 107214866432028) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1135012671898681516) (lf 810740295393411100) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 6778806307) (lf 1112511162878771208) (lf 6778806307) (lf 6778806307)) (node (lf 70927023726687) (lf 7231916387398939181068) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 128104984289447) (lf 954870336271843392) (lf 128104984289447) (lf 128104984289447)) (node (lf 1728707) (lf 1117002669354844190) (lf 1728707) (lf 1728707)) (node (lf 132506789404841) (lf 12617932860) (lf 132506789404841) (lf 132506789404841)) (node (lf 3514795) (lf 8781532969282489057306) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204357) (lf 3490073) (lf 129753110380576) (lf 1204357)) (node (lf 128655344107682) (lf 1035944475614822484) (lf 128655344107682) (lf 128655344107682)) (node (lf 127007083520135) (lf 900822191330246696) (lf 127007083520135) (lf 127007083520135)) (node (lf 1925227) (lf 15570231400) (lf 1925227) (lf 1925227))) (node (node (lf 95117487743109) (lf 3260743) (lf 14898937936) (lf 95117487743109)) (node (lf 8855301943827497320592) (lf 864785696119324716) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1744981) (lf 963880283097710638) (lf 1744981) (lf 1744981)) (node (lf 132507057856689) (lf 140746078945331) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 12416458905) (lf 3383707) (lf 1153030364848586822) (lf 12416458905)) (node (lf 105016045559963) (lf 7895918115857467949080) (lf 105016045559963) (lf 105016045559963)) (node (lf 69825498701911) (lf 9150548947436481200212) (lf 69825498701911) (lf 69825498701911)) (node (lf 1121531563521933496) (lf 8560181037701221892104) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 123705863954585) (lf 878304193193394216) (lf 123705863954585) (lf 123705863954585)) (node (lf 17114325167) (lf 1008905279020367900) (lf 17114325167) (lf 17114325167)) (node (lf 134706081112293) (lf 1112511163147206668) (lf 134706081112293) (lf 134706081112293)) (node (lf 70927023841345) (lf 8781541968785162420236) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 13221568645) (lf 3375401) (lf 8560172043696106668064) (lf 13221568645)) (node (lf 130304007577741) (lf 1144037463741677664) (lf 130304007577741) (lf 130304007577741)) (node (lf 876623) (lf 7896161319033439420456) (lf 876623) (lf 876623)) (node (lf 59930565189677) (lf 96765009854512) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 97317584773257) (lf 3211615) (lf 7305793455477668479024) (lf 97317584773257)) (node (lf 12685090997) (lf 1135009370343440442) (lf 12685090997) (lf 12685090997)) (node (lf 122609976631447) (lf 9150593965840568942644) (lf 122609976631447) (lf 122609976631447)) (node (lf 2007219) (lf 7305541231908302716936) (lf 2007219) (lf 2007219))) (node (node (lf 119857371898002) (lf 13423370384) (lf 8707908159957497610334) (lf 119857371898002)) (node (lf 68723570860077) (lf 8486340027006813945880) (lf 68723570860077) (lf 68723570860077)) (node (lf 140202699612375) (lf 9371981942711529554020) (lf 140202699612375) (lf 140202699612375)) (node (lf 16846250171) (lf 6493947545257412608012) (lf 16846250171) (lf 16846250171))) (node (node (lf 1368227) (lf 1116999921515298860) (lf 1368227) (lf 1368227)) (node (lf 96718788228421268019740704) (lf 1144037459110920220) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 108203214755541699262988326) (lf 135800021450778) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 141304358969585) (lf 720660608143589402) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 891803995751907463) (lf 3326257) (lf 9445795903220870905888) (lf 891803995751907463)) (node (lf 16040452263) (lf 711652313672171544) (lf 16040452263) (lf 16040452263)) (node (lf 13758931085) (lf 7084360466799689891884) (lf 13758931085) (lf 13758931085)) (node (lf 8855504637150434525356) (lf 1153024867290284083) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 14295441541) (lf 3309929) (lf 8781695110963702595632) (lf 14295441541)) (node (lf 1564823) (lf 1144030863249358932) (lf 1564823) (lf 1564823)) (node (lf 8120868889) (lf 9298194943326812946490) (lf 8120868889) (lf 8120868889)) (node (lf 8389566517) (lf 6493974564656153624584) (lf 8389566517) (lf 8389566517))) (node (node (lf 6375596059) (lf 109964250251288) (lf 6375596059) (lf 6375596059)) (node (lf 139101174472891) (lf 9298194924635115274264) (lf 139101174472891) (lf 139101174472891)) (node (lf 70925010329633) (lf 16577003528) (lf 70925010329633) (lf 70925010329633)) (node (lf 141304224719085) (lf 8781370831999322030092) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 15503581351) (lf 1116999922052169780) (lf 15503581351) (lf 15503581351)) (node (lf 141300197630113) (lf 7822257243650597011486) (lf 141300197630113) (lf 141300197630113)) (node (lf 57731273498665) (lf 882803943993278496) (lf 57731273498665) (lf 57731273498665)) (node (lf 9482770506747171700960) (lf 8560081968405024210970) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 110511187370117) (lf 3309885) (lf 129754989428796) (lf 110511187370117)) (node (lf 106114751783057) (lf 864777999537930270) (lf 106114751783057) (lf 106114751783057)) (node (lf 16040714439) (lf 1080989266438029356) (lf 16040714439) (lf 16040714439)) (node (lf 140203907735759) (lf 999907975236206643) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 14429642899) (lf 3252619) (lf 1044942872669454404) (lf 14429642899)) (node (lf 8120639513) (lf 1135043455203901560) (lf 8120639513) (lf 8120639513)) (node (lf 16846119067) (lf 131956429357152) (lf 16846119067) (lf 16846119067)) (node (lf 1040503) (lf 130851011411976) (lf 1040503) (lf 1040503))) (node (node (lf 1318945) (lf 117660831105052) (lf 1318945) (lf 1318945)) (node (lf 4362592287) (lf 1035920280117379100) (lf 4362592287) (lf 4362592287)) (node (lf 15369789603) (lf 1153057303420731400) (lf 15369789603) (lf 15369789603)) (node (lf 115457101795695841518534718) (lf 8707655913298387664908) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 128104984289417) (lf 1035935129564659776) (lf 128104984289417) (lf 128104984289417)) (node (lf 1459212463387459588) (lf 1080987066475216926) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 136905372803301) (lf 13154803780) (lf 136905372803301) (lf 136905372803301)) (node (lf 3211529) (lf 8707755000186771390490) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1335431) (lf 3277083) (lf 7305703374689027883040) (lf 1335431)) (node (lf 59927477755949) (lf 1008923977362178134) (lf 59927477755949) (lf 59927477755949)) (node (lf 8486466154191170060422) (lf 9297996775047603634216) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449960547) (lf 15838666860) (lf 7449960547) (lf 7449960547))) (node (node (lf 918828891648401540) (lf 3195211) (lf 17180917840) (lf 918828891648401540)) (node (lf 434227) (lf 131952939237420) (lf 434227) (lf 434227)) (node (lf 1745107) (lf 1080987067548958766) (lf 1745107) (lf 1745107)) (node (lf 1085498367919587504) (lf 1062977067421630568) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1269787) (lf 3539327) (lf 8781695123058330501190) (lf 1269787)) (node (lf 12819325083) (lf 6862945483724127797272) (lf 12819325083) (lf 12819325083)) (node (lf 69825364451359) (lf 1080987070233313366) (lf 69825364451359) (lf 69825364451359)) (node (lf 8389615723) (lf 1044909887320621064) (lf 8389615723) (lf 8389615723))) (node (node (lf 106113677861009) (lf 1008913530189774888) (lf 106113677861009) (lf 106113677861009)) (node (lf 35738356162593) (lf 1116991671687872540) (lf 35738356162593) (lf 35738356162593)) (node (lf 9003074085041039229124) (lf 806232304564568090) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 70926889590881) (lf 1062926485121794060) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 1105927) (lf 3522857) (lf 9445624766435030515744) (lf 1105927)) (node (lf 3288719399) (lf 1135032463510175844) (lf 3288719399) (lf 3288719399)) (node (lf 1679555) (lf 8265105207707556298792) (lf 1679555) (lf 1679555)) (node (lf 1639378441399517228) (lf 1112518862144634928) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 96767761850504) (lf 3342687) (lf 8707746005082144538672) (lf 96767761850504)) (node (lf 466967) (lf 1008911879311720512) (lf 466967) (lf 466967)) (node (lf 1108007568553951382) (lf 1080969476167958586) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056403) (lf 8707493781512778776584) (lf 2056403) (lf 2056403))) (node (node (lf 18143888236557) (lf 125357412974692) (lf 9445795942803289505896) (lf 18143888236557)) (node (lf 68723839311925) (lf 1008916277895102488) (lf 68723839311925) (lf 68723839311925)) (node (lf 9371954918371161194702) (lf 1135043461646352504) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 70926889607277) (lf 8191048000041778364428) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 2751782947) (lf 878307492130979886) (lf 2751782947) (lf 2751782947)) (node (lf 141300197744829) (lf 1117019159478976540) (lf 141300197744829) (lf 141300197744829)) (node (lf 131407277777063) (lf 1071955127940530202) (lf 131407277777063) (lf 131407277777063)) (node (lf 141304358904001) (lf 103364428267546) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 1188972293469052934) (lf 3473717) (lf 108863462883376) (lf 1188972293469052934)) (node (lf 26941189365801) (lf 1143997877900525592) (lf 26941189365801) (lf 26941189365801)) (node (lf 1695823) (lf 1080966176693501996) (lf 1695823) (lf 1695823)) (node (lf 1957999) (lf 135802840023108) (lf 1957999) (lf 1957999))) (node (node (lf 116558434287748) (lf 3342701) (lf 8781532987974186729532) (lf 116558434287748)) (node (lf 2023575) (lf 1144031962760986710) (lf 2023575) (lf 2023575)) (node (lf 1794139) (lf 1117002671636545600) (lf 1794139) (lf 1794139)) (node (lf 16980582645) (lf 8560009900915381501960) (lf 16980582645) (lf 16980582645))) (node (node (lf 105014166282395) (lf 1035935126880305176) (lf 105014166282395) (lf 105014166282395)) (node (lf 106115557138605) (lf 109961766223900) (lf 106115557138605) (lf 106115557138605)) (node (lf 70925010214945) (lf 1112492471180820488) (lf 70925010214945) (lf 70925010214945)) (node (lf 141304224653501) (lf 107761535320076) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 26940786663433) (lf 963877535123947578) (lf 26940786663433) (lf 26940786663433)) (node (lf 9445602264933595480224) (lf 900825489194090526) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1621353597059760168) (lf 999897534305124384) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 9482770504547611443392) (lf 7305757414586021543962) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 110512261243017) (lf 3440961) (lf 13153992772) (lf 110512261243017)) (node (lf 97318390276241) (lf 1008893187614048286) (lf 97318390276241) (lf 97318390276241)) (node (lf 184724396580942) (lf 1144046258291195948) (lf 184724396580942) (lf 184724396580942)) (node (lf 9372026984762366017710) (lf 1153030368271532102) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 7895918115861830975622) (lf 3449251) (lf 8560289157077627813956) (lf 7895918115861830975622)) (node (lf 16711622837) (lf 783709901133414424) (lf 16711622837) (lf 16711622837)) (node (lf 15101239501) (lf 131956697792612) (lf 15101239501) (lf 15101239501)) (node (lf 2089207) (lf 7231970428395444469768) (lf 2089207) (lf 2089207))) (node (node (lf 53328528793625) (lf 136352529055772) (lf 53328528793625) (lf 53328528793625)) (node (lf 8523341883) (lf 837764092583575580) (lf 8523341883) (lf 8523341883)) (node (lf 1876069) (lf 9395658764) (lf 1876069) (lf 1876069)) (node (lf 141304358887615) (lf 8560136003903971360780) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1044931881915957384) (lf 1144021520621748288) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 8412670172896167502018) (lf 1080989265498505246) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 136904835899561) (lf 13289021510) (lf 136904835899561) (lf 136904835899561)) (node (lf 3195149) (lf 1071941381092147226) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1597603) (lf 3440927) (lf 8781442900588476366880) (lf 1597603)) (node (lf 12685025453) (lf 1135024766928781398) (lf 12685025453) (lf 12685025453)) (node (lf 128106595147913) (lf 1080969474959999016) (lf 128106595147913) (lf 128106595147913)) (node (lf 1941739) (lf 15972884590) (lf 1941739) (lf 1941739))) (node (node (lf 148437157003270) (lf 3178833) (lf 140752387571806) (lf 148437157003270)) (node (lf 1482931) (lf 1008901983707070510) (lf 1482931) (lf 1482931)) (node (lf 2007253) (lf 8486340042399976734772) (lf 2007253) (lf 2007253)) (node (lf 958563) (lf 1153057309863182440) (lf 958563) (lf 958563))) (node (node (lf 50029725442067) (lf 13087408156) (lf 1071978764487606352) (lf 50029725442067)) (node (lf 35738222026805) (lf 6862972505321892069400) (lf 35738222026805) (lf 35738222026805)) (node (lf 105785658228184424664121374) (lf 9298185957018279116896) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 8523833403) (lf 8560289124092278980616) (lf 8523833403) (lf 8523833403))) (node (node (lf 864779649745617040) (lf 1116999921246863400) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 70922862567473) (lf 131954280759324) (lf 70922862567473) (lf 70922862567473)) (node (lf 1099008066820260036) (lf 16577151002) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 14167680482238421467232) (lf 8707863078881247084556) (lf 14167680482238421467232) (lf 14167680482238421467232)))) (node (node (node (lf 319495) (lf 3359023) (lf 1071944679627030560) (lf 319495)) (node (lf 7449468967) (lf 1135033563021803622) (lf 7449468967) (lf 7449468967)) (node (lf 1794255) (lf 1080989266169593896) (lf 1794255) (lf 1794255)) (node (lf 139104127639781) (lf 999902477677985843) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 1269907) (lf 3424613) (lf 8781541988576371720240) (lf 1269907)) (node (lf 1564857) (lf 1144019868133081152) (lf 1564857) (lf 1564857)) (node (lf 6510272597) (lf 8486457139288823463994) (lf 6510272597) (lf 6510272597)) (node (lf 1728691) (lf 6936669400828223897608) (lf 1728691) (lf 1728691))) (node (node (lf 1279055281669775386) (lf 136352529252472) (lf 1279055281669775386) (lf 1279055281669775386)) (node (lf 33538661785629) (lf 8265096191712208519192) (lf 33538661785629) (lf 33538661785629)) (node (lf 9371954918370892693662) (lf 1466487) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 14020102025499227619388) (lf 9445426597056309575692) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 6912598055) (lf 131954482987054) (lf 6912598055) (lf 6912598055)) (node (lf 106115557171377) (lf 1135043453861691420) (lf 106115557171377) (lf 106115557171377)) (node (lf 131407143297191) (lf 16577200160) (lf 131407143297191) (lf 131407143297191)) (node (lf 141304224751809) (lf 122056126218266) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 110510650499207) (lf 3408183) (lf 129754184122416) (lf 110510650499207)) (node (lf 1369121227842879528) (lf 102264245534748) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 663631) (lf 9371810775139363586092) (lf 663631) (lf 663631)) (node (lf 13503516619794991923246) (lf 1062957276212330564) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 116560313385092) (lf 3309935) (lf 8781695117560772362300) (lf 116560313385092)) (node (lf 3825639465) (lf 1144037460319125600) (lf 3825639465) (lf 3825639465)) (node (lf 1827035) (lf 1117024661869101120) (lf 1827035) (lf 1827035)) (node (lf 16980549861) (lf 96766150443016) (lf 16980549861) (lf 16980549861))) (node (node (lf 122606218076311) (lf 1144021517937393688) (lf 122606218076311) (lf 122606218076311)) (node (lf 864795044787683500) (lf 1026907583170199580) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 17248821409) (lf 98415418146824) (lf 17248821409) (lf 17248821409)) (node (lf 16980549821) (lf 127552744914956) (lf 16980549821) (lf 16980549821))) (node (node (lf 10920940892388331929608) (lf 1116999922454822970) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 565315) (lf 9150449838557864919070) (lf 565315) (lf 565315)) (node (lf 128108608659657) (lf 11811577904) (lf 128108608659657) (lf 128108608659657)) (node (lf 3227907) (lf 882790194729222170) (lf 3227907) (lf 3227907)))) (node (node (node (lf 7379454317793297612932) (lf 3178821) (lf 130855037943876) (lf 7379454317793297612932)) (node (lf 132503030833297) (lf 1144001176435408926) (lf 132503030833297) (lf 132503030833297)) (node (lf 22549364817) (lf 6862999539014284247086) (lf 22549364817) (lf 22549364817)) (node (lf 9372022478413690945710) (lf 122053777408080) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 2214797321) (lf 3219847) (lf 8781695121958818873412) (lf 2214797321)) (node (lf 12416524441) (lf 1116976278524887064) (lf 12416524441) (lf 12416524441)) (node (lf 1135030266031145164) (lf 1144040762612105318) (lf 1135030266031145164) (lf 1135030266031145164)) (node (lf 8658034793) (lf 8781496930589865377800) (lf 8658034793) (lf 8658034793))) (node (node (lf 53330676293661) (lf 878307491057238046) (lf 53330676293661) (lf 53330676293661)) (node (lf 12953575611) (lf 131952938418204) (lf 12953575611) (lf 12953575611)) (node (lf 107598678076773038304280644) (lf 1112492471449255948) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 9445881521099734106334) (lf 8560172032700990390284) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 11745468579) (lf 125357748936804) (lf 11745468579) (lf 11745468579)) (node (lf 8412670172895966150788) (lf 1080958479843557416) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 132506789159081) (lf 1466448) (lf 132506789159081) (lf 132506789159081)) (node (lf 3326221) (lf 9445795899922336022554) (lf 3326221) (lf 3326221)))))))
set_option maxRecDepth 524288 in
private def p39355 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23fc39a925aa54f0e7413052a581fe014a951c6290d8149fe232927e919323dc46452a18c4a0832427c871109d4a7e24286c0a53b15dc2ec529b83b245a2473c8e70d494a6601880bf01b9208645c88209e6b04e479a529787c610849005285a50a1b0294ac0290af61f82949c5550309234e46988ff11414a4611a8260a51f0f8c225923ca45300a402cd2290111015e02c800100ad4a3616783d0a517126c24a9276a5131274943c3e3250d233e07488cea50f00d41ff51c98df64722942c3e90c4e1122941c1b300414a0631386c0a4ff117c841527d802e082293dc8a9105321c44145279a4ee11228e3c6fb238d49de31186210d8149d61ce8184a4e7127428451f189be47c2938c233151d49be936910d08ce441a936c45d08b6444a935c01d089149a60d98210a42f157490b52678efa14f2932c55b24c7112c8c9526187d21b0292fc4df2479497600d80d4a4b7234c31b525985f60f4292bc2f907a54956086807aa4a7003c0995251842e08547c6524f90e21ffa926c48f01ae03e4029524b88b64212413c8dd104d4926312924784660832922c6250cf5490e3128211003e1122920c8a1247f154c23f523d8c4a112291dc7752473137c2ac853ca46f155c23f52358dc21d8a919c0bf180d48c6182922f8c4a0842916c55108fd48ae275812ea4531ffc43888a908fd489e0128088a44b21344535223885e0ae2910c6fb0dee150290fc6fb0dee14da90ec02500a904c61888130902f237440b521b8cf61a2c11952198aa63d1290bc7750a791d4e017807e8e8f1d1c3a986c0a42b012420e8414a42710ec21a86870b6a19d215cc2b9011148461de83cd05b1483e15282a300410ae615c8636a41b16d420d8414a4171cd431b52098fb219c43e9484d916a2132903c00f240b115404d520383e2044403f5201806a112c24e83f8a2f711448bd51ff837644ea46ac8b511a914fe227809a8a7714fc21f853aa3fb1cac37b87b50a461dfa8fdc66f0cce11228fcc0ef096d467e37b838b233d1e0e37b8782a3ef0d543938762a3eb014c400c80111fa1fb28f9c2c3057e05b28f8c55b0a09227644e8432a3df0f7c014847707de47b644088a0a3d700a48f4c08923cf11dc8f2c7ff10e222a28f1c35701a914be37a852e8fe323bc3f847118dea0bf42fd8710a3c31bd438851df91fe234a8b3c6f522cd46868d082a8a3bb0c0c8b351db870a1edc1ec430b8532046c18551d985320c2a8ebc2c3057e058a486c90f1219475637a83010e15474e26c814f0249474616783d8a39f470c044488191fe22028e6c8110fe9472e1ef91c580524714043452f8c0214ba8e4c0f3238f121425c51c587de470e3ff8871110d470644688ef100946fe45688fd113d215647b885490cf243c43351bd8bce46ee0e385c4901b203415451b98b121b028dbc14f21ed46d637a85f70e15467637a919c90b70a641ba811b0dda0bbc071885aa3670e0c1ec51b1871e19e28adc2f9070a0a0c1e94c3583ba0aec8ad882e90b7054c15d8c35103d1fa63f4885a85530a5c15451af8dee1c843bf483591c620d247ac8f711e946b682e906d042a3d7a8d5c5f10d3946a6322876282d3214c479416582ca0b3c0b451a784fe1a728d2c7f711fe209243dc7e910f5232e47188ca91cb1bd436e82f70e151fae3f588e50d492036429880ca34715ac2e251a190ea214e4828852a33f1cb43c1485d8fd6217415d483390ee23dc41948c5921e23128cec6d70e15203e35c82d88fcf1f9c407519b85421bdc39686c085670a7c159519986e6465e38c830985320c22606c7210f01301e272812e96d72dac60383291819465637d80eb090a12da617c6f50db22d02610c6b50b3130761b683af0576456c4394c1b8dea30ba2d0c6f9039615cc2e1459b984230742608c1a87b7166c35585a087af0f6c15f83d69a6f337c69b878f1a71464e24e8500a32305648c7c0bf025d46360198094a3171b942cb51898f720e143c1518785fe07ea467c2fb031a04521e5c3cb07760b623f1c7e3119d220e4778882a30b0b341e9514988a630f6018809498730bf43884c378066452261ac8f710c110561f2841496931bd42974b478066113c04b452f86021c42244c6fb0cce1124244852f0e5612dc1678782908b238c42241fd81d604520fbc1f7058207f25a0c3010e1d2cfe59f8b41168e12fc5a44c3186061c42617c3030e1d2d0e5a18c39187a12fc61a4b43968630dc2608c30968713142658c2e967f2cf45a184c1167d2cf626284cb1679460e0e7856b0b85460636c8708a2ff097c425c7f711fe212a8bec2490cf11f8604487f90fc2220c1f8517b8c3e11228bcc1b30d8145de114864ea2eb043406a517389ce1b02187c30f02ae04b28b8c04122df08f4051516d89d611228b5c1c103e945a601d8054a2cf1b5c386516584462a428b1c017002207bc03e516185fe07d28afc2fb07b1222647e8888a2bb0aec428915b921e21728acc0410145453e1c88721229d455e3fa915591fa20028a9c10b05b1204647e88108573235445a87fc856f0adc15c83aaa2a31b3439f514f8dee14b43d58782a29b1be40e382d8a2970e2c396831aa293113c1fd514785f6065c08a51458dee19cc8a1c1cf0b9134d669a85cf188d45060e385c2a27f03ac25b41e783da079c16c513d8096106289dc5630b59) (ReplayFast.packedGroup 6 0x4e260a780a0a6bf187c111935ea70f115401580a90452025a9c2c22303de1a3c1465383894e2b029adc02f26b54e060f28078a6ff11449bec7550c954dee40192bb01154de601c8054a6ef1f643eb87210f0d4dd61c5872d0f0d46e62c791b8a6e715ac2e153718b02230444a536f886a1104327536d91960aea9b5c485096d4da630c86850c9d4cee235933aa2a71864340864e8227044c8a95367896603da9b2c57707e10e1e1c392aca6c71474459888ea6c311342ca86530dc20ffa9afc44d0d1e164432752138eea484a9aec03101b94d6e20e804900f514de3ba85368e631cc418d535985b24d5e07680f100414d560a1887f26a7455405046398e6a18e29a8c0ad04424d3c0088092a69f0884965534d8b6a10428b6c47122d94d2e05188092693213412f5347a55a49a29a2c3f926871b942cc53418092008299fc2f505652d1e0568b46a67b4bb403c4b4784422d1a99dc03922dd4ce61248290a66f0f3c05781a6a66b23744635333815e07bc148440b8b46128c205533189321b02997c86d122d4cb624780d691df13ac477532b8db217742b58598a6531dd43ea5327805e012420e807ca64b1ba415953238b4a101a967d2cf22b14be61dc92f8a643009404352b1821a4ac2944c44b25114c7e01483eea63b106c96a531b88de16d433c53198072028298bc219244d4c56083810f05b14c4e2378412a62316dc302530f8072014a971c039014549ce2259272a5af02fc06b52bf800e04a294ac5b703a549b604480010145499e020923b894e101290bc23d22b1474e0a791d3241b001c0505203a4ba48ba8ffc611047a198289dc5b5082907960f281eb05b13ebe0208404967b00e43fa91550145246e22591f89233231c46c873e921f009497144898cde1222482c45925ad240e22c847891ff085c95f48fd87be4a5242dc17110b523de016920291df11c490b48ed88e2499a475c6f123fd23a62688b3c91cf1bc489d45af8de216ba2d6c6f10b590fbe1ef83ee87e70f7c1f943ed87be0fb21f8c3df07e10c1e14c83068e071bb4381476d8dde1db23b7c6ef0edd1dae377876a88170f84205440387c2100a204c3e10811101e1f0840691c7173468042ad852e0ab2155c297055510161f08404917f3ebc22c926c917311bc906487d88e248ea436c87d10d920de43e8836912f23dc44b482d91ee20b2438c8f7117d1f9643887e4903321c440c480b90e2202a430c8ff10c1002e47f800a903b22e440e41ad91c606b2460c8e3118120f6471883c91bb241447347dd920a1f7246cc905120522f648288bc907f243c41f48b5916a246a437c8b510dd22b646e89188fbf23bc3ef48ab91de22aa446c8ef1119217e47e885e8fb723f43ed489b91fa236244cc8fd11591a9647686a4912f23a4352489591d61a92219c89b0865218e44c843290c3225c219485f912a10ca15dc863057520b643082ba9057217c15d41ad905a06b23eec82b0359002e3ee800a8fcb1f9400547df8fbe002a3edc7db001545662329158a3f300bc1fd51dd8dea4772388c7c90e2146ee37c91baa37b1be48de51b5891647e2606c6f718190c0618091b4a3471be48d1515b8f6e456a8c4c6f7231130c637a8c30a3031bd48c04c398dea30e25a0c6f51681460e37c918288330f9420c441187ca104289ec3e522791dfe37b877e8f0f1bdc3c347818dee1e02246c3e709191c3e37a870e8e171bd438547098dea1c221fcc3e307f11e1637b87848e1b1bd438645c58df217128a1c6f92285172637c85c88b831be42e051418df245022e1c6f90b85171e37c85c6882f0f9420b441387ca104a2bac3e90ae90fde1f183f687ff0f8c1ff43fd87c60ff21fdc3e307f544fe37d913e896b1bec25a44bd8df612f225bc6fb096d12ee37d84ba985f17dc6174c3787c630da986c48f0a0122ce46e88b2a617006c1028132a55f1bfc2ec47f781121fdc47f92aea61311bc224526f89c649ba983c6ff15d14c162b78020a60710d421f8500a6031cd428148df916a237a97fc58b0b261b0297ec7670cc148061f19200a5f704340d452dd821a4b7297cc3c925d94bde02083e10fde200c445805300aa0284051840501ca0de40dc92e2a5eb1c9c10752f38fde200c02980a101f2050c0d052ed808a4bb2900c42b24014bc6056845304420262977c0a925b54bb602382d8a5d7043457d52dda5ba035a974c0ad25cf114c04a52e58c221982971d21d00a60bac61a52e18e6a15dc31d48438576218447b884304854b7e23884df0ab614e28c9c4df0ab6464a96ec01500f14b6e22992d98056025296bc02525a54b561f192008fe721c43f9518d88964632969c0870fff1ffc43888a908f14b462a5847aa59f08d4105408383de0206040800d01054b3636f8762a5971894124820aa59300ec90e52c780764a92962c2fb01a949be27086c08fc300a43f04fafa4de1184231911e83e307c416c4f359f5e04f479a4faf9e8e04ec7d74865857621f4432481391fe204a934c62724d14b0e38287d8a583125c36052bf84323d5295ec7ef257723fc3fb52b987ce112295bc0252535452e150914aa56b27ac4fb879113e54ace39587829097212c13052b1805a01e2957c7ef00a54aae1c192ab02d50c6e150838906354ab6150831aa5570b0c1e844b98df612e2954c6c124ee0fa4224525b8a0a)) (q (ReplayFast.packedGroup 6 0x104203551b8426086ca7b906caa3354049135517914214262a284768a07140c21c8508aa2b00a41ef92bb110202241f883ef0426086c317848f20da218426b84d90a0e53dc7e05513826e08640455511862e0c643c0550fa5764554a7c8086aa1b03c4074807aa86f00aca1b550b8ece147aa84c1132701541e11495058c3e083aa81c10d005a0ee41e183c9276e4bb405e9380aa03009401c92e301424874029837901c6095c0dc890ea9ff044415780d4a9fb15148f75381815e4e02a7dc7fd10120224a7cc00101414c060148089257622843fc888308720fbc23f8479091e150c9809222a9ef10ec21c831129eb04cca79c01b041d53c609b94e71f8153be2298f5f08a2428421a843b0872535c83d80290112086c836821920ba084c2ad83c30a0653bc0a180a1014a00e411a8eeb041a04341a980d8a9df068c0d280f9015e4c3c77554ed80761012a75d1ed07dd53a60148086a9cf02fca72c311026550de22a9436a9c706ec2e781e08cab1e143bf82bf0d521c32300c60116811936326843b0ca9538639085252311537e29291890d6e44fa419c021241e072416c472590660eba391c7230e4a1122a6ec37b0ed5536e2e688e6a9b3107c024913aa9af0f8c2258448a9ab114c28054d38fae1f5436b8b408fc30f7c3f054d186fe4ab2a67c7150ed553363d4838f0ce23032a65c6e30e4e4ab415f82b2a9931e3c67ec371075533e635486ad0a4a12dc167878299eb19a43c24c2b86de0eaa613ccf51856309c2e68c2499eb33e42e985d119e933e667e85cf19f1531e22f8479291a028aa62c6190ca1530e3908782a8b7053c26c945b0141530626f8471089110be23c842f0c6952fe22e8478a97b240ca5dd48d22b1175e2d285d6a97300eca5bd4b526452246398922e8baf175c3f18890a96b51fc48154b387221e1a9fac61927ea1122a58c83510ad50eea1d918ea9570774a558580a95f111c32754ad89ca1402a55c8bd106152a6a0081a2a94f111c28054a58ab214daa51d48d08ed5286275918ea93f1fc4963549da90611daa4dc4e5026514de2388536a9334d4c3f654978dea1812a4ac7df0ff1454e2c89152a9271d542af8505088e192aa48c61d0c364cc624d9330a91f4d4c44f548988be522423b548d901622a2a45c0ad1879522644f91552631521e0a280a0a90b227c23a54838fe622a28b4d169080d52063aa84fea8ff2234451547da3ca021aa3dc63528f3234c48154778c6a2354a3ac8a708f151ce0129471920651be8f28088a2d3173c8b4546d82e60982a35d155109151a61f2856f0ad6008420b841508da46d2a33c5590a0949e61f29278a8cb16e416c546388da1052a30d15528a1517e275816aa8bb186433d545b90162272a2cc495096d515e37382b28c5310ac61b44e989d218a2a2ac4e909ce50caa29c86511f55146020846501414936013924d07dd513e2a4814d08d20104253851d116e513640593f6a7a310849e8541b80624b5424e941b229149e62379278a89708f405254278056509aa24c46f247945be235916ea88f0b8c38154458a0a140437087230d81510e3f482a8a8831404a1fc48f07dd50f6396838b0f0150ee1c48132a85f50bc04d543991b21cf2a1bc0ab045e025aa1ac4ef09da50ce2c685950d8118a63148448a863237c404542f844202daa16c4bf080950ae0a29318a853088404d5427815650961108096a847107496a5421805a127494480d701ba1b9c08882b2a83f16c49c6541d88a2193aa0dc07301ad07c607984ba83d307a40f8541989be45eaa0bc13709b2051c28e88af1162204c4468125000e1012a0ad3bf0119504e24b93ba8917122c25c5411817e04caa07c7ef25764c82a06c0c1281712b42465409828e1364092532388c64c8aa03d3bb0891501608892eca807123c8e244b189ca02fc0998c0707124fb41f2917b274206cc23686c102d6125c258848ca72b0f949ca5401828602829ffc183104e201a9fec7ed22aa4fda9fdc10905b14fe602682d8a7ef11a40a680a0a7eb0fa49c653f3808211940a2813727e302848ab8086a7df184431a53ed88a21d6c24f8506a2db18648b65397a72e1b029f5c01b04154fa620e8035093a035c06e80e927cf0bd408a53e5805215ec9f1d3bf010d18e62bb8638a7c318948b6513b88de44ea9ecc45527b14f7e018809aa7bb082c008809aa7b700ac0548094a7b308a404d53d7900201529eac5b9082d4f4e0d98574a7331b749cc53d1889a16448fc53cfa77a4562041c0af01054f0e25393c2a79b00b403d53cb848a082a9e4c469029e02929e3c0d50dd2035a9e2c55f0a094f0e23185a508054f0604493bfa3860fc29dec803257602229ddc61d0c361b029d1c45127454ee605f93b781aa4c9406b536591024d929dac1b30b394ece34893b18eaa19429d7c407046a168c33c53ad821a01e29d5c7e30bb14d26404823d26914ea693786c10c3a11229d3c59125114e961f1844d08914e8e32786530eaa1a6a9d0c4ef063204ca9cfc46925c54e76111864ea737173c203538988d24e229ccc2f70e194e5e060848c81bf02cc06f53958c324c229c5d38b2591037e0fb8a8481b3037c00780d8a727187c111820aa72311342c6859507ea49bc283863f08914e3e46388bd0b014e36228864b25731d6c3a4926f25721b029c5d2bd244d) (q (ReplayFast.packedGroup 6 0x19fa034c4e500d601a46758731078e1d641b380d3112133ae03484df09ca01ac8f98447041e006c0088891276d2cfe10d9052966f417c0ffc21520dd023e47f8f6080d3023c26f84e500d647cc59b806903fe1d442818b3f0db606a490487d904ee48bc343916a80d3137c272806b011e2cdc8f98439002233c4917816d049e092416582d703ea07cc9ed806903520f1c119875501ea1624688926e966f47cc221873107120d34102821f02da06a416980f101da07cc0348020811f01ac27284df0886023c59b8ceb071208149ab816c99d72cdc047806b03fe1d44675850283ff139426f84432a8e05b416b80f101da342c0ff802099d701ac0478b3709ea2cfc27284df087e1ba4688849b0db60d8407a87d30fb21ddc34586870cd205b411980f325de44f468c4b3f89ca137c21c844303220f1c1de83cf012a05b416b80f101da00840ff82331a16344407a4b37811e01ac27284df088e10fc4488731041e083400b82a3036609440b682d701e649bc3a8850309361b6c339913d2412064403c84251669224627284df08860f1c3ac836706c6140c14f86e9071205b416b80f101da4a0c937408f89ca01ac2238011011e083c39883c70eb2034c1b3408f802201ac272808f043e0924448408f811e0f1caa181a8811f023c59f806b09be13940088cf102da03cc21c8b37292608ca047cb3f19d601ac26f84e5002233c40b680f3087e4bbc0478225006606a43988b370f5a1ecc9178673227a181468cc42716692cfe03584df09ca0044678816d05ae0b2c223843f1a2249bc2b58b3f0d0e162433c82490402346401882329a330f1c3ac836101a7034c2814b3f89be01ac272801119e205b416b82cb1a2249bc2b5843f01e62cfc27084e3088e533c33c82491b5650ccaa181a91a322cd40168426a99f1a0c3458dab9b560f6a675c4df00d613940088cf102da0b5c1658447087e33ac688926f0ad619d4341868b1b561a1c1ed4dab9b5600cc01780b29b5706a41e383cf231a08ca688c7510dca140a675c06b09be13940088cf102da03cc16b82cb088e10e421f8ceb0cf6524c1248d1109ea1d646d594ceaa9300e404f54cf83521efc4744d11888e10fc33a84df09ca47cc28187cf0db634449374cf1871a0e249174ceb8d0e137c272806b23e62cdc1e387590a061f4c36d870e99cf1c54a67873f11b2244259bc6870d161a0c008806b09ca137c223843f0e6236ac91781a904a219b43e187c902da44f49e9850305960b5c937849b08462cd659a8ce7166e131459c4ce78992131c6784b3599ce2cd42688ceaaa8f0b441c68d0aaa8b117c0525543805a00c40595541808211940534b3f8b7644f2035cb3f0a06127c035553f829e43b2a9ec5452a77116c23e5537a3da11e2a23c1d91dd90f3610c953881eb111c21c86830c9501ae59f81a309ca138c1e394d1079e0ef41e681a1087203d434194c5045254d4685824f00d51af6364944680d702cc34195350872111c3258503093a01ac2c4926f054a00b49db406b81660acc21f81f52a6e01242ce86bd0ad60b6420a841900d603bc06a55398052473c1f755378b3a108c01686bd2a5554d6223843f19771be437b867481eb2cfc28181a309ca138c1e394d1079e0f340d08447087210fc65d8d1901ea1a1c3db867f049e1274a9a93db005a54da71ace851b6238d2a9bc23329e64edaa9ac3cf079a0f1c05981fb085a00c49db83db054a02f49088c271c2154ce2238439013600441074e278276022a6bfc4470426083c0d9926f1afe085c10d8f529aff389c10c8d7eaa63117c23c552d80961052a3ac039298d03d60d18cbb1a322cfc27284e3078e53441de83cd0342111c21f87cf0cf21bdc12780f52a5a083c3e786f703460f1c1e783bd079a068421f823325de023ca3a8419002a4edaa3ad4752a53110c165804f241d51d616c80bd276d36c6130927f109a51d207acd190f9e1bdc27284e3078e53441e784e109be111c22191b5096e0b2c07a926f0366083c0108dab811e08ca68cc447087e1ecc3e4867499772cfc0d184e509c60f1ca6883cd09c2137c37c8d0b0ce632ec25a85b50e1d32ee0d183cd167e139427183c729a21be468586732a5219b426f8d1924de1c3c2da8cbb1b6236b46d5952f894e151467355298bd21c3a68cc6f91a1619cc688c5b10e1d343e8aa9158997732ec5d0811b17c9342e9179269054649ba339c6730cda1f3a59fc1a3088e10fc27a87510f7e1eb43e186752a5223a659f88e91a16131c2618d109a17343c2668d1891d3133c47484c91a1554b6221801b002e004407b8832aa574bb403f4d01a5de023c1ff842499d330a467b85d31a01308e2e5842903f633ac67485d3184554a637c84e109be12dc165926f0b7612d2a8dc61108ba217aa8ad3530fe953c610c8636a9df050c29c520da41a0492980c8a108f113f621c845108a6112c84890a11ebe41ec01483df2a4e545423c930109fa228444f88a30436546c95d888122aa1fc48368fc129d20fc4a78862f201a2184a7784d92131549e22f9090aa4b11fc8f2d1e529d15456225907b08a63d7c01484512142424421c952308f24c04a7488a1113e228c10d88812a2a45543f8906d07de4264a78848f29de4032a91c7f92576220c45083ef08ee123c2a18502aa43117c98c551f83ba090c41f882eaa3b) (ReplayFast.packedGroup 6 0xe423c9587a9060152ac2c47929064872ac1c90329064b22ac0c3c3035155fe0618155025d55f61e38366aaf702f408480daaaf30f1c1e1869aaaef117422d90faa95f10e4a575575805e0ff2ab9c2e3055555c614c837510c955be0dd956d8ac616ba8b4c0271142227c451888111121fc48b483f0aad7117423d55698622083268cc4ef062a34627d7c4651f5d559e2a980ff1a01559630c845129824acc224553792261db28b5d53722d54ebe020915511124ebc051544da4ce0104a268892aabb009c1f754ef884247e27d7c88922aa01047d780a1094653baaadc451088e18f428344078076101aaaac7350c65554610c8088a307121407984b68bb7176c8c1554d818a12326a2c55301fe3512a40c4df0ab25202678c01b018633c40b55547804a34029eac04d27a94fe602593f8aa4b1b7417b82b2a8df113c1fc5463a3a61fd223ec55108f9495e1409256a7b704ec8e9534d80660ffa984c01b0022036a961d4b105554a0e23b821328dd49ae2ab9524a43709bc1055209a3ce021a8c3c3e52611200601c845f26322004ab04fff826e53a273ec46f269938d617d83d49aff03ac25c4d69859e0afc08a4d5188da15826a2c0570fe2228c23f4d19a4d604ca685c5b50c09340601c845f293a014a07ac03901e933ae22583fe99ab101ca3f847899a709ec1eb4c9988b2324e2a98476991f17fc0fb4c8d889600bc1ff4c5b894631562328fae98a7117c01492d2989f150c626c45f08ed308e89591331ffe117c60ec14f2631306622583f697071d843af859696f314b45bbc3910f092dd614380b51687114c04d4a858972518c25b48918dda0bbc071882c90f301dc2ff842a908b12dc47447f786720cfc1968c988b6f16dc2de8b75063e2de22dec5b706460ca462744f58072526402a43bd853e0ef427a8c5306622dd22dbcb77189a0cd462a44f5877a0cac1948b82877b0a8414f8c5b189a0d0c5bb410f85420a7caa8408faa8e023a083c751258503d601287f680d303d43ac8751021e041c3aa84e309ca137c2238233077a36ac16b82c505a254d40b6868700d1043e2728447087e09243458d1901a7452c33d406981ea1d5490d83db020e1d443ac85b700d2138c27284470466043c0d283bd035e36ac0fa80d31c22556c03980b2877b5594105410f8ea21d6427184e5088e1f0ca6895351b56083a083c0f50ea21d64034933f087203d49a892ef0ea21d6427a8755243635142db806901f2138426f843f02de041c0878031229244fc04d80dd032e062c00a801b0b7a08d4127955503e61be435995350832167c3438d01184e35a472e83bd1d0916f627184e509be1e2432b80d3245e55a493792ad0b7a22442b585bb06d207cc216884519d6308c60c8a850de62d0ca9781b905ca09640738d511839211621681f3150a323460c8b430372076c0ec83af0486211443c4c1999ae33542e98c18991b2d0ca978c8d04b2424484c854519a532367e7814f21912a166468c930982323a339c0e902d90ef6013955c81eb01a421c80f5077a065c61e43bd80d216dc28180f509ca138c06883bd27b6482424f8d18877b0f1cab340f58a06486c6a285b7088e03d41e387d90fa61a0c34386f70cd2127c93783db27a503d628185b72506351403484e309ca4f6c73e83bd0ce61a0c07a95350dca5534685467380d216dc94184e509c64f6c73e83bd1a8a492412786732a6a4c52339c6870b6e139427193db2506492433980691cfa065c1de83930a06486c6a2810d2492093c8c3842d150a10fc26f9195085a1044924824f046a127c98a8e351afe3a62ab3c22506cd54be5f18be7098a2f8290dc49d0a06554c6a2806908721d543a8952f243600cc1ff85990d6615acab3956989ca111c21f8d0b229619faab3c2512a9b093c98a521b9a8a1d44a9787552aa6138c2728447087210fc90d954d07fd54be22386872a9e54d4937521b8ea21d5427184e5088e10fc008952f0df25594685820b2296486aab2c24904a208cc956820eaa9b16640d9856b2a5f553433a8679229654baaa6c68b0f5208cc33f820f04a24ab273ec7d924121a0c9244d45854a0a7c6a28dad893a00d406e4d458d5e0a8468c823500d203e427284df1a8a51d472a8e7d1b5a009c01c954caac7116c2a283f123da11daab0c02700a5351635782a11a3208d403484e509be35126b2c029011135160868d651abe351422d814f0a8a528c052555f88be028aaaec45f23eb00e48fa80a2aab7309c3368ce8aaaf00e46a6554d80a620049e4535d853e0a949ae45b780d2139426f8447088610fc37a83032a9a36ac08681070e1e1a1caab8503019e032401080370b6e013c2da8679046a5554aacd4c71bfd16de223843f0b6e093c33c55578d0e1bd4223843f0f7e1e9c33d8675049e092412895550b6a05b4a94954303495556127825105b1554e3ac8502aaa30f1c3ac8360aa9f162caa740f58eaa03d2aa7c5b127a555363a8954b8db6140aaa3c219166d54be10782490465533e44f8478a3a720448aa846923a54f8e3ff8088a7b7452ca6887d2a5070f3c34587d8a2d715ec1f8513d8d06531278fc58924dd3c3e01493e2950b2b1454285d1159136ae15181b324dd34660698d0a99d710ac78b8f1f2a5e3c3a448c447087e1a1c2d886788e6316ec20c40d3888e10fc035c6f90dee)))) (q (q (ReplayFast.packedGroup 6 0x4d9e2309416a69b4fa496a532fa35e584a936c45f24d933c6232944c8fef33c40b245bd8fee16f2952c4512925499e01392a4a4ab0b8c0b447798aba1de28e6c46524cd389e10d8e26967f086459f51b5805a53fa0ffc21903fd39be164952880d3157c034429b80964d9a0d6c29b03591f7614d87dc9c9f0e0c9974e3f805a55ea71ec3712be1386e232951c9bbf173cab74dd58d9255ca398c46f0e61374e313954e9ba3157caa94dc786a6532a477c15911dd23ae2e788ea9ab7114c9ef4d5386b257fa6a5c03328dd34f6227934c95e7189c9e9481781d6471a40ac6fb23690c0636c8300902311043284807a3da54c23efc5430a090276014809d044e187c3b084510ca615dc6fe845f068d1f6e024925489632bc455f879915e50d1e14a8478853b1144aea4127815e0f0c149409d853a049c6f2809d00520d1c04492bb114212c470d94bf1bf90d1e10a8dde824f049c1a344b188a218646cc8df5086713948c34295a3da0fc2093c29d013a0a546fa8d991a7a02fc093429d813a00a41ef829d0536010423287df100a02840a192331b310d1e6fe87e51a95049e024802d07ca139401096650961027601483df053a0a6414d87db013a04ec0938e3f08d2053c26c8129102a205c3ef87fb100e10cc01c860f1aa600b4086906901124f2410982350416006c06b848f29f9049e04e813b08a21f6c26f855b23e214043aa848f1c9e41a4091c45f0aa247ba04ec3df053a0a64a4a94e90fea4aec40891d31142048c04e83472d0a114473d8d5b2ba6049a6adc3df2805049ea7487f5053a0a64408812709ae14021a3c29d053253a43fa8811024e135c091814323a61ff443783df292a00e402087db052e38f46ad8e6f08a2156c08681a30a0a0e4c39a83468fb70a7414c8dc70fb60514a7491cd02451f6e3ed8dd29b8f04dc09d8dc68fb71f6c14e829929d21fd440891d3024605146ea8dd12d0b11b41f29418ad07084c2bb8652ad031394282415782ae56bab3fc3a504c159f61c08252acf71d84b2c56798c3e1d8432947db853600a41ef829d0082002c44587db113e21fc23283ef285a3132b3bc3f123da52fab3ac4510ec259ce30f8650a37f0c44a79812c861f46fc28f4155817e0c3c1e194e70622087c2239617041e0d7c1068155002e00441578832ace31b9c2cb566f84920a3ab36c2492ad159ae016810d25ad525614e829b00525254a7451b1a36219d2b34c56b0bc24502b33c4df0ab61402b32c0bf0266463c1c4802d021a55fc9c052d388be4b4ab31c5070e6a18ea986d30d263d1f9622f83df053a0a6c01c802708f21f94454453f806614fab30c41d23f1597e014965d8112477695d96528f7b1ef48ee565b89c650caab0c03b2ac1101e22c8406acb313942835323843e0c341238208a4ab00b492a5171808211949919170acaf0c0c3865655808250b2b29c8a12a61594600f820aac9f11b4224564d805608840558092a5e700e4979564b88a21402b24c0c7004113ce2798448a83b187ca0e5647891e54e2b0fc45b2c3d591625184d2ac8700e49fb5641843223f2b1fc44924c30f9c93053fd80724ff4952563d88a600c405f84e52532035c283963b8dc64cfa926c0bf249958e60fb8a8aac6f1b6c38455dbabb61fb2b1ac6250d1245f2b19c8a1120558c62968782a32313ac8c8562f889a4a1ab16c4df0ab611c47d7562b807648eab14c03b0fea589e444923aac4b187c1055623805e10741fc562188a652b2b0fc54d08ed587605f8134ac3711a405053eb8c3e4faab0cc485096958062bb9288a65f063471a467d86ee1c7c184932f0ed519de33e84410ced05a6b0081690d79585e05f812ca477118491d56158b3a11342cc56138f0a467c1c28362ac231c6439f560f8da60aa2b06c6c70ba6582e1768702ac1303cc0b6560790ce465a406c80d0209180636d8600ac0b1b3c15456038bfa2d22b00c6c9055157fe17895fd8dc60acaafdc7bf05fa459aafcc6d70e1157de42a82a8abeb1c648ec55f3871e1e12af8c78f2bdf1c543b655ed82b605749c055eb8e7e236447955e9a2aa0024050559188d65642af3c55b034557962bb848f07e5578e3ac8504a81f009401c940f00a9577636e95dcabc300f401f882cabbf0e0c1ea472585ca1c940ee55dd85ee1c3aaedc465275d57661ae8506abaf1a443ab8650abab1d8432855d38a8611eaae8c3e507ce35faae7c935004157363d39166ab971b6c60d55c9839e094a3bcc77902ba14f2991d1c12645571e6188b49010122de40588b6ab8b0294a358260ab87489413055c184be0b9413050d5a1aa08547c055bf844a2d0aaded155113e240a03dc07b0bfe01e2addc45f00720764ac255b9a67656de8aa889f297d539627294e4ab6b0094ad9c089257656c645094be8ebf1d7c36053d7a7ae4ceaad7c4e5026155f63ac957ca6934d2499d55ada2aa533a60ec469183956ae1f2925ea4ef1b0493b83e9298156a622980312b4f089404d55a5888a19faad1c7450d81561e01d958712052a362e68a8cab23564405155a1809201f2acfc0412645567621d820eab3717c41ed5599888a00820a4c03d02920282a4cd49900a5565e01c802508f2227c45191550fe202840299595828603e40d1559389f20372ac8c80911be1982ac7c049082956362b585c0ab171bfc564558988be) (q (ReplayFast.packedGroup 6 0xa2434483c32a621f9445088a7113e228c44088df22aa1fc41f895010c5e5d1c7264d0b8b960954b2f8d0b0d123b9c01492271bfa380402990949a17041cb2f82551dce172c0148039244e4af43f095390fea1fe407c8dfd1c0215dc24788890fe2130c029805518aa42540ea80d921064e6468552bda44e4af498752298aa248a29e0c577278155262a88ad8a6ab16e430247d78dea1bdc3eb4e9b8092108a083d757020e3a6c9aa409faeaa084c149828f03aa08d404f5355ae5255243458ee700520fc4443924f0072489c109821b26a9552677380292e520fc444387f3249e21fc8aa83cf0072489c02a821321220754aa4828b0aba08d49cf908e80a711ac01c87f50ff245543f880a101465d44029576baed606a2aa4c57b00520fc444387f310fe455401c805300aa03e40ea81a32a920a2a04fc039243a1fb40d29155013d5d56014922700721fd43fc91550fe2014c02a80f903aa5d52bb5c0e903493a6e08383cf0052117c8b5965f1dd63a6c345975c9d3700a422f916b2a621f9445088a7113e228c44088df22aa1fc41f895010c5e5d1c74d5769885a33da3edc0af083e1f6a083c1072eaf0f3c057855f25f552a63b287d4820f52a40838ee6a87f49a4360513b8d2611bc2da913b2a5a5d5c0f34107a95200a422f81071dde56cc23c821b11423b84440943eaecf123c6e841078d260f3c2af81072cbe084c10d8ee104924b2c312820d0eb237440d987d5092e466aa1fd43f1ba144ee349913aaecb10d429c53358e3a4cd2bb1c48f29d753ac23c5761900a5d7e44691ccab43107cad0563580721844ac854a9a952086c109855f0d260f3c01480392eba41a49aa80690eb2092428287d9051610d42f59634aebb084c014975ba8ea08d4145975983aa56229aac55f079e41a484a87591ba25a54235848f01a20fbc9aa81a2a6a7050c9a9513b88de16d489d860b2a5a013438382d92eaf09343bb8676ae9f1834305856b0b3d52a601480890d261f84a9c8577091e3744a5480290ff21fc401c805503aa014c95d88a10fea2224ba780f9091e130c62a80d9210654946855755834e0a44aa4c143046a5522a54c7f90fe200a401c805301f24aec45087f522aa157c1e7974f212a11aca5457538286068aba8c0e306f208fc487574f899a3132ba6c46f0b6a58d2ba5c8812619027e0a1809eae93073441956a7826e051cb5357478dde1bc432e52a3842249a49515745aa9e3ed2a3ec13728f95d0e0149470ae83156c281573f896a1214b5c573daa9e3fcab9dd09129b2420ab9cc4cd2a715cde09b8182a88f511c8505735aaa608cab99c45b0a8a47aab98c02901125cbe95d9240ae5b04dcaa78fc2ae5704ec09b9024ae33423c84a97191f795ca62bd9090a81304dca0457278dbe167a8bfd17f2aa15c9622e9716ae471174b435721805245aab8fc2f105b15c762bb87e0ae370a84151922eae331844af8c4672be123b62ad84df11d95c5e308865eae2b48440d4571388ba5212b88c8d308e95c3e1ed8ae0ae1b1bec37b853aae17154463557098aa233bab83c8a32a795c162a28ad8ae07070c0fa570191a618eab7fc38107a55bf6a9e8f9eadf70e7c82056f98e6a140ab7bc14324655bd618986c0ade71f341eb56f1894e27eab77c3850f0949de3a2875124ed5bb60a384d90a3d527657986c0a58f527496356eb8b7e1062b74c9032da71164450889f1146220444487f12da655720fec81501ba035c17a81fca417356cb6c821324155b9e7dd96ad20cd5b960bd8b70adc7084c6ad56e183ae4e3ab6fc21304c1519e26f9466adbb16d420c56db8c2218dab6cc4530a0d4e3e2b1938f0b595b5eb0696d5919623e2b69d4ed09865582b68c42d158d527e0138903293e228ab67c8812ab95b363b2867ea463006c05d9230ad97129c50d56c98992286ab63c89f2a795b1646a863aad8715ec80656c1866e4952b5fc0c300415af6152829f01b55aee23c922504bd5ae60168109017a035ab5bc111055e0362b5ad2331e595ace30895f0ad63217441781e0a54f085c95356af821202f407b56ad828e49d2b1ec48f07d9519620f88f728ca1052aecc305025149d609c9274a46348c409453dd88a608949ee5299a532114c2728d5b2bb258f2b55c0e90186301ab54c1af25295a9e1d2854f03095a96008922eaa67546c44f54f7828e136428e5253844a0c44a7b953324a6026ab0ec4eb2c395a8e1888362ad435114224443388a610cab4fc89b11a15a7609e8184ad371394a08569987420612b4bc3e5084e24bab4ac3c306cd5a4e21c84470ca15a46228864d2ab6194ab47c45d08f9470e04691c307dd5a361e183cf20e507b61e481ed05255a2e11696898ec21932b43c02927c54e7630f939caa5311443b095292c2559e637c8418accb108c03e5613845a0a729d4c4512751204621a8810852b0a54b0f55ff88b657c626c885eabab0a7c1508364aaf70a941508132a5a3116c96855738aee0d1aab7c48f0a8647baaa7c4e529cd54a62238504870f083c1c3820aaa3b0fbc8f6d1ed08fd46fe30f91bea9ff1144b3c54cb8872111c32944d58dfe1352a4bc76718c9525635486b50b39524e2b08504a8df1be4a4b5469914e11d2a2dc4510ec247c297ec46725f9513636f859ca82f00a414a8902a80700c49db53e98d6651a29e9c46928b5) (ReplayFast.packedGroup 6 0x18941e293af1f8e227c91b44d388be04dcaa781ad03de084c01483df0c2254c445088a7113e228c440886111be22d48aa888911560fc41f781490c6215f42bc848f09065ae42698fbb22b2514470d823502ea05cc32d890f0f423f1a269c45f2a9e36746cd8d991b3e07bc016841f0092104c20a807f28ca128c2d180f906d2091c32e865f0aa6134c487871d047e3f1c352870110c9048610981ad010600a4804954f1f5a0484bbb90112eea4b4abbbc441087e10d40f786891c3e092423883c5041a0d3ca49577587be1844a98889f2eea57c4020900b08da401a090c1ad03de020c01482552eee404409092d2aeef117c34494d90c4a401c9d78c0f913e54c2090c45f1b7236f46dd8dbf00a200a41ef86112a62228444f888110c25dd41f883ef09b613740908037008200fc2be8579091e237480396b91062107ca3281df061a303a763c1372a9e3b1abbad1550c2211ac050811d10bd5dce8b3870d0db6141ab8fc29f2e3d5dc63f89266aedf092491754999f8a5d347dd41ad835a52649f288fd2cde04dcbb6c21b20d2553c7de41ada93206b4848573d826e5cf2a4cc1ad2eda526447e8eeaa933086c109808300520f7c7668eeb1dc252649f28625026e59b475e417781124aec45087f522aa117c95e931902ee3132922c24924894d969b288a0aedb06b4bae97698052559abaec08300524034babc45f22d55d5644487f4921f1a4c4875751a9ce111cab45719a34a021ab37c0832011526610d8ee12cde3bba487c3c5051506b64878ee7121e06b4a4c56c581fe4af2a4cc083293106b610d90690426172c0418255005240240d690952e9a1894841966d27e63ef2487c029121e5974041802907be086c1098ecd1dc259bc77786252e9a59b477293f31d7959be22f86112a62228495d8861010e135c09b9754921f00a422f890f257a58d6a9c9541899a47aa487c5cb010600a448795312a67117c450889f11464aec8aa87f126424c640b8930e921f117c6dc8dbd121d526601492bd01fe40225a0c2a1054608423c3d37729a62d043548786a8631ce4b6d540fae4a237c960c8a7297d4abe2da8e7d2a5a19d48d884b70d6e1e0a940c46910bd387e124821f051537a610f92ca9bcb5b143fe4d0b8092105a442c5b315e5041e01c94988107041c04188850fc2342cb9448859a16086c8348de51a165ca431583eb07b60f0c01483f1110a1f8c1098ae12122425c34a8249051207549574de58052342cb9483f1110e1fcc109862b07d60f6c0578e031bfe3b9c98780f91bca09cc34a86252596083400d801103660c4c9e392c101ad37961f5976882ab539c22181549a1700a41ef845f22d613f47078e0b2cba54c4450889f114622048aa87f107e20fbca80862f091e3bac42f84d70a02156c84c95ff2cd63f023b4c011002e006c086807903d64eda053d533297d020e0538083020e1da2487cd0b2a611da605785cb00521da422f890f1bca0f0cbae86892a621f9445088a7113e228c44088df22aa1fc41f895010c5e5d1c70f4de588be086c2e590731bd237949168d0b913e228c8aa87f12a01243e22f821b042600a41ef8ef11dc2048c23e848f1142227c95d8881010e0fc4317886109ae539c75e95ff023a3ba410197410ab608d4986843b041a082c1a988958036004406e47698436084c2e5825500520f7c7738dfd1c02425c834803907861da40d690950d125d3431292cb2cda0a2c84181ab1f7a075423292f7001613d408c940e835b086c8348e011bfa00a41ef861108d6014c04381b7110221841f883ef090615f42bc81ac836f1fbc4019500835b00e47008dfd10c2135ca738fbd023a047c26e84f5001622540db81ac8ed300e47008dfd04aa00a411a8249212a1844235963523ea4b8c3b480fd1012201446f87f10cbe48740dd890e814f020c0578d0a813f48cc7fb4083814e041c04f81ef0436084c94083c3024e0a2434482350106080c0a19339821a067a041c2350786380c84b8dff212a091412386110226020cac0819f083e156c0a19083211e5504a1892fca50341cc8348123091e00b496e4e4d853e0a841af420388be54c4a4680a4814f080c014965d013e07bc7269069005a4b7424783ef10fe455408681ef005a01e401b83c3033e050cad081a90ab622fc0538235043e0a22726c31d021a00b4ad08079002a006402284f084071a24101809e8e5f087c344966e89e3035414f80d7092e4f1c9db82c5057e0bc40d4819f0ab613c427b816d08e65a6c224872f2501080e016810d03de01e400a80d501ae011400c95a104060f0c093958106a20a440cf855b09e204cc1c6816c8407035406b93b705e207b414881a92672080c2ad84f109ee11cc224486388b211d204fc10700520f7c68582130436393484b8ee71c0641a401c975103aa503c90e87ef0fda1fc444083f10c5e027c34485ff212a24bc235815509ea218c08e8fbc813f0f0c70183df127a027c14781550ab60924b8c5751843641a41e18dff1c06084c14982890d1208d41238245212a58d498a87670352156c8474e4d8436084c01483df08be39347788ee10aa211f41e188a1113e4aec440808707e218bc43084d72ea25d56a738ebcaea3455422f83df2bfe047477480a50ab608d456c8ac30bfe0a22726c0292eb2117c10d82130b9600a4a3a8235051a))) (q (ReplayFast.packedGroup 6 0x201c01483f10aee37aa6e5c02d042604840148e991d2e412c057810d078639140d48543189a228444083ef091e5ae406b81e500364c8a149c2131c8241a4149821303de117c34784f11b92372c3478213293113c60168029015e04341468079046a00dc051880311020fbc24792dc852707bc01681211c96409472480af021a568403c801500324be402282930d1213c2720c1ef042604847208e4d0d1e049c8044e8982124cf2726c02d207a3a1c74480af021a0f0c1448079033e00540238045071a46d416c4e418cba3902722c0af1c8939060f78213024239048078e45821a0f0c0cf8289028608d41014e41824202bc8074d55a3da0fc208fc029023e355472690691df63904722845f29fe021c95d81b69c9b355408f909118a653fc7634d55823e3934834821300523bf43478d551e1e021c2bb92bb0c9a228462685571aaf1d548394d558d1e084c01494ff1aaa355c9bc54ff88be00a4a99817508ed3bf683481212ed23bf2964d2c91e1d5266014937988a24d969bc917da6ca4e72726c1211c9a19748494e4d88be3934109868f0ec21144a9496932ade141a726c12100520f7cbb48e4d010e471495d848f114231342a185572aa63ca2726c1372a9e3b220bac17502fa041a08fc11f20da047c801811f20d2084c0148e4d22fa35546ab912907e2501644188a326f31a3c228939d0b12163c71f52c98aee36728bec2130d1e117c014912907e221fc443888322aa1fcc45192e326f208d40ea828b08fa5a32894c5771b3d3936090906e9c7f187c228926f0ca21d243609261092e45ec28084572ba5367e3478d9d88a24e7208fc11f005236741f88807212136766cf8d9c9bd71d842288c090302111c24787df2a39367e2bb821329fd367609090a098131d842288652823f047c01483f10cba30226a8cee71c023ef40db919108d2423a604c88102422db6849845f16d912be25785388cbb1a3c30f9612823f084c2bb811f0cba092e090802925a6424a08fc24b023d20ee0a1948e823f084c2bb865d023d1cbe2358d50823f048480783c30242386412a81550e5e047c853424b8aee084c0908029010a02c441d84571812092c04392bb16db385c70981b71dd9092e1098577181215dc109812104aa2db408f824a98131a3c9b7483b9076084c2bb865d010a02c41e181211812084c2bb865d0052021c09082551c2e384c0298eec9b334554971483b90763662125c2130786393409080291c2e384c7769093214e00e422f8689036e22041f7848f1ba242a4125828b03aa01543f884db914611f2125c45f1c320f0c11a824b049a4b8c98a915501b2227c157847709b6150c2a581a302b6426a6ccc2130aee197404280b1078604846044d5188ca117c894974d221530267769093214e117c344974d0c4a387c84493af03aa1fb49644b6d82aa5d4437c86f504d609cc30248718c3e03646e3820f0acf006c2b3483b8aee084c09082552a9e197408f461788d613640a7950a8acf004406b411f88d600a41ef821d1c2e384c7e18eed107600e40db887111020fbc36885810ace185c005811f10c11976347968883031d84b48412196da060409080290cba3024834813d011a1fe4441972907e1302632e8b6d2e612dee016807d280a020232ec65d16db048410d90690436060409080292eae41b22dcd43111a65a3a1cdc4bf18a9077e16c84db052206b61c2867a830306b40908b6d16f606046a885cb005241a409e808d0fea4554b9d8d9f28a106060d6812116da2dec6a88d9903de00a404487e10ffa1fd42bb88d51112367430586070c1a168ca9281df030242520efce1b210506060d68b6d2a72123c71f802901121fec41387f522aa1f842be802d16f607bc2e5812100a2095402485b900fe23dc8348dff1c0237f407c813d08d60b640a483691b3e0604052839b047e0aec415883510a6077c1558c089b3f050c0a292331f793676349909520d250c484b4d998052107c84a908319e211ac9f980410112423c7de87f509d602fc9a9812e9aa359bc5bdcb6d2e622dea26dc24b09b52dee5b681ad010600a4044845f2a7256cc3fa91eb20222224a6c9655200d2db60418121043606b4834821b2006379c6f58c5308be04dc7db80bf09ca04cc09783170286154c62691ef113e123c8aa96b928a202840b59067006e243e23694648c171be437a860a8e03154c8f541218e02048401488fd2cba4242380c701043e048401480890fea45544878b6d21064fcc8ac8fbd046a5d425b6c1ad043e04841ef974d083e4254308846b10be135ca738fbd026e2dea487c1212e611c06090865d810600a4b2e900889bb18948be41218242172c26e93e5026e00a42bd83f11106228ca98976c89bb020cbae900889b7093416c412181060484806909118a604dcaa78fc089a71a24124828c824306b40f782550242136c09b976d035a084c04180292a9e134c21a843f2eee3f14a5f88a1114e227c44088b522aa222498683f107de150c318848f0a0e1d647e38d511f764564a288e1b02e6196c3d044db8052021c95d88a109b654c4bb6909527e65cea26dc029010e4aec45087f522aa3c3c2bc857d0c5e01441ef94bf1c0237f4bb6846b27e6051442f9083014a136c26e841f047e23745b6883103bd134eaa781ad03de04dcbb6845f09a652647e286891c3e) (q (ReplayFast.packedGroup 6 0x2fc18a8132a6471d6483453098b461744b2284188ae315c42e152f58dce1b0296ed43d0a794b4e10f9750a59351e4b6d52bd8aee4af2963d35f1dd94b062bb963c9c8704f4721808a9e3f163c78f52bd8c2251ea949d54f1f71490601a92d5093a4a2422585f10b16164c2fc926f0516141c1ac874d018203728f6c7612baa471622683e30ec24b5424e9289272222b621f8506914b1e9445688a498bf00c462f517da7de459646a92c0a04b1a4481251298ec239227fdc0251ff5437e2288e16a1bb15dcaaa50d989c2596a446c88d2c5540963aa864c9ff7154c9634fdb95da2de453c4fb385da0772787c3e3005e483a290c4630ece151c25385209dfb4aec450961e9df751f4b0f4ed7888210d49d9488d911a5c1a763c0eb09753a6e2b08d249d33086c8324e9791a64fba62fc22b012522be253814729ee136409c88af1162204c4468c5f02493a16359859c9d070fa421b84450ca251343274c7188ba116c7d04c6d9eee04e47a54bfb98da2fec2e88c708c371944326861b0b39392e1e7855f03513926014888118cd390630e87809c27137c22885591c2538fe2ce86e70dca4c2270bc7612d01384e3aa85049b970f1434a475f8a4e12da3a6c74d0ebd203e10f820a8d631ac44074da7887e10d498192350a0931f624b80c101ad31ee1d0929294ab5cac7ed813d1f6520e6a2f8132849720e412544d58aa2135241dc46b020d046608c800a907320e441d81210052403c6d3906e9077048441c802907be403c41d8087238a4aec24788a1212631342a185572aa642a241dc12110725cb48074839823e20e441d812100520434057802d0b960fac70c8e151c82540c52a81a890770484014909325a60484776906f212600e409d845f107520e608f8121005220e4057810d2b02043401685cb07d6020452ac5430b96156c2af8b4914aa220c4518c4d212529561f7848f2152035c37f881514aa130c56a4839823e0484776831d024209548498c7b1072087263dce171c2600e4014845f08f2562444f88a303b645543f880a11b96038c9874c6787e20fbc2bb848f2d21317e003923a98a7114458ed6930a091bae014917c831308d40ea8da4823f00a408f86eb18a638fc9e081891b3907ae97a8386831300a434286912cba449c0f5903b011254e43fe87fb116a209c30f82230aaa1144604865320d21cd409e83a10312133c3d241eb805259741f5810d015e3a147419127224a3904a8181eb04f24bec0cf91e10ab62de488d8767163a31ec62f8799099e31f427c8c669c7f047c01493c118a6047c37580291c7e392478b96c52075392639797311dad38fea9c848f07d610b422896671b3a459422880290d0a1a44aad827f2cba44943299127223646bca4b4deb845a06026e5c03925c602840dc837910b93696145819d0519367e22893ed0a0e1d249cb4d5184461942093c1ef0d1e08b40934c53823e314c3754d3f888e141a629c02901121fe4441912907e12db601680af25b91cbea9c8029257a117caa046eb823e092a278c1af0421092e01481212cba424a0dbcd532ea5047e278824b023e06dc77586eb18a64242375c13d201a02bc7068e11068a0ce409d950316da3f020dbd0910c3e13f47078213013a00a422f81b72576220499083f1027a0ce409d8577201a3f0432993692d36464491984e50eaa4c348519375213242940ca81930ece2afa278c24b023e1bac347872f0d1e4b24347831d042600a409d84f1201236ec6df8fad280a3692278c1ef005a02bc27895a124fd1cbe09e92c88dd7047c12586eb027a1cba375c11f04961bac397c68f25911bae09d868f013a00a46cf85770b12163c1f888831102228c3758d5120111bae109845f0dd606dc6a78d4d1c7d1bae3758d3f1c7d092e09090a1023e0484014872f0496369e09e808725764904849424b84960d1419c813b0242403c70c8fc31c2a02bca818b6dacd64bec27c8abc8e5f1cbc0908029010e4aec5b6472f823e04ec0908eed02421cbc01c883b9f86424c919883b2a61243e00d801101a91da623481068cbb02fc06a42938aee4e7208fc213023e0a4c32e876920d2048486e845108be00a44878fd9026e3c3c04385772576548c9b488a10eaa437cb479072921f117c01680bf0aa647bc24792d72cb2037408895fc8ed31da46f5821307be5cf48e28f0f091e15dc0c04769824200a4891845f2a9e3fec09b80872576548c4508759189a155c89b465d82421974834890f0ed1369605f802d07e20fbc2bb848f0c9a355e06e963b01ad243e347821300520f7c2288d57121e04dc8e28f0f010e123c2bb92bb295e228462785009aaf114434784e5273a15dc1f88883114631342a185571aae1412487c4510d1e084c0148da71b4a4d923b4c0290ed23f6c09b8dca8ed33924725845f02de00b4919969b02860e242a991ef08ee123c44f96b925ae45540b5811128a24bb448790d88cbb19743b44e4d86a603723b4c1210ed2424a722c41f0825390e95d88a119251da601487691b975cbc0434769aa9e048409b8fc28527047c09083eb0526372c81190dd021a02bc7218e47005a084c72081eb0ed24edc05e81e5048e5892720c0af0101372e109812107d6372c891903b015e020430f87612c263024b4a826d05624ed4b124081821a00b40408e9b00f1372e6e58deb8426) (ReplayFast.packedGroup 6 0x3d7c0128eeb093a4b54944942300e61634ae15645805208a47af54818a56520483d80291ab63d7aa40c52b004644a4a939265201a356c7af80251dd6127496a9423290201cc84390a521224b5c2ab8fc108ee227ca4ad1552c35499626f92648a5714ac92f8f5ea80f084c29f506d84622d0a70bd4950c9514ae26f84fd1c2238340439645201a04f409b906d1f824fb43b08131062a385c93096590a56125ca03564589fa59148f8876120d94f7e11893dea4bf00c49ec51ad88da464e02484152cd201f2894d1491ebe497c85184fd232641ec01490912d1a3f048d694e9011204ec09b821320da403489491f102421d8485051ada1224aec45091acad1b137c84891491ebe497c85195272322539c919900d20da050c09e950f297d464e84891490c4f3d7c3138fc12322403427594e720da04f405f80352a4e3844706855308ee228444f92bb22aa222404580870426086c00090a10c3e4e949b0950f014611b40a18235210e58741058405063206cc25186c109321232313c4fd0c4e10fc2369091210e5a3444f91552c36464ab46d52708ee150c931462789fa137c24e928929ae189c36f8506a327464c8065689a42e421a8d6d25f297e428a894d05d1ebe549ca5f93e3114246b410c91292141014e3fa915500a5189e30f86270b31014e99d8052acdf549c27e80a5014208f401c905d284e3baab2dc159180d591609d9644acab189489e5645a3223f02994c55d26514dc61f283e32687108c497525f89be497c9a184fd0c4a461c211525f87c611c492f534389be11c427e892f24794a2e945913ca4bf13f492f4717acc24d0cb11462d8aca18b438b9370a9031144a40563d839615cc2e2561b828a5142726c0bf1c9a5a6aae1c02d01ae5ae42458d9eaaf712745b6536388d2129c9b18c54aa4702a48c65507ae7e12eaa82c2a9027e207442c54b58f9217bc38554b183960082971c2fd0db21f2c3865291833638d41eb83811ad201cc14651c98f325b025ccc2a9296207825c6c2e105552e2e2f791808b7b415410a90648b6f16dc2de8b9917160c845c64b9986660c9c5cc4abd8f162af28b4c03b08b245a423c5175a866598229bc4df0a6e472443e513d87c6112ca604529a76645ba291c5290a461122750c4510eaa44f270ac13b042a02326fbc0392c3536de36d870c9b371abc72a4407a96a101a09ac6af1926020c15182a1054a117ca9888a1113e4aec8aa8def1b6e531c050823502862d0410484470426087c09a808b1bce04ec6cd4db7806e3c3caab4c939b6e324c6f74ddb88be4b8a6ecc02d22e936de6db8e151a9a009ca838d79150659726dbc02d1b6d375e30c8451298136de357829f054a45d2649ce15006a324c6a683e305920a8c16582a528f2541c010804f1a8238346f095bb1af1324e01a8c93268208d4a5e8df69a8311346a04d93a8f238526a0c59108360fea649c61f1681297611a971a8d5f1abc6a082a30542324c11a8a5d047a48bc6c94a5d992608d452e8d4105460a8411e8dd7245e3764b97951328be36da6ebc2a3054248bc7504c939a820954ae982131aea324a6c6c8a1113e4aec8aa926c9aeb531c000965c82f305e423d4c938d5e35d422f8d8d014a455444f8c929b1b05146c64a5d96d62972036c06d00c200826e4d27b030936ee01495230111365e22685910c95297652e8de69547570c23c4a81909a098252ecd4115020e7412a86af05420b1c15e83d1053e02d45518aa506522972541c21315052a065b58a809a93137c2834b6b844e2a0e15182a12a092a065408dcf15060af416592d5093a5af408a80631e1d2a063578d751a82372410a8a81073e376cb998e131bad2a0e3578d751a82372410a80351b9e00b43978d4895031abc6ba8d411b920854540808b0ffa213415182a10c3e4a441084a81854204ecb4d8d968d73273418f89dc8d5f350435795411bee010415182a1298e08d411e922f1c391abe35782250d711abe35786b99a820954ae946af9a8258f46a68255058e0af41e882c903e61ae435782291bce2a040ec8dbb1c1a0e74abd955715721d8ca638687047a3872540c2a1053e2a04541831f16d558f66a08255016d57561ce89a4aba70b2416382a305420824107862504a556060ec9586aaf70a8414f8aa3154a0cac55e556f847a531aa35d46b254d541e15182a12a0d2dae150829f16d5556e24e935c9a8337846a08dbaaaab00949f14d4188be3504aaa8145026e48fca87c8a12a1e227aaaad45f1b353616012956682ef00940bb4d71808237da6a0cd851a820a84b4d8d70aa8300ac9a05529a2aa227c91f4d419a82361615e82cb053e0a94018914901aa02ac08a4d41828a117ca858d932a5250aca288d4114be3612a94d1550aa65c4aa85c2a305425dbaa7fd4791bc1526601a849d2d7936360a182a1054a35c40a6813509d63632a2fc2c705960a84152812d28be55eaa30d4610fe9060e0a28182a92f131c23b547d8442356aa3cc2a30542088ca82544d846a48ba7fdc4591ff550163b095d4a76b11449ca534185460a941f29340a767455444f8c4c94bf0f9402493b294bb0a8414f8a5f14ba0c7c53053b3805a483a9d4c0d705ea03729cbc58f27514de6004951aa6cb086c9f1533d88ba11e445092bb1d3202222b6c49d2512112c26f940d29ae141c2b6874c862b))))) (q (q (q (ReplayFast.packedGroup 6 0x34d40d7964896df2dcc2e685d316dd2dce63c8b81066231625b4cb73065e0d145b485d317392dce60b832d16e6174c5df4c17999e173c60b4a898ba22a2241cc83902592e9e0e58ba69a6b007c2228d3504d2084269ac01f003234d40e9827117f934d60e78d31888a007c1084c418ba626725fecc411a6a34c25d7c37f05ea0acc353971f0d5206bca688d5301a20a7c5d7919109d604549769649086e141a5d7d71f035e354c5d7819b0a052ebe17a829f022a4bb4b24816b1753110c8c74ba783a259225b7cb6f17fa0d146214b5b96b62ea45d38519175d2ea6289851117512d6e5ae8b5b0a1e2d92bc1c72729a15e0625f8932a52b074c94a85bf2cc95dfe20684b8a1ab435410b82191ee507160e282150436432a0e2cf6b042e3e7a0e0c2f5053e0b640e281c12c930334b24576d838a5db2420c1c310815b160a79488a8ff240ca3f8c54a35b46b4b625533804a54cabbec6251c215d7e00096bc82c312cc0b09464ae27053cb894769829a1da29dec041296d22c601493bd27ed1486290975f11615dee01393bf244d5de638491810dae192a9a7c011269d5dde0a693ae875b219c1d6577588be21fc44191551112228ca288c550a2211dabb8d19f0ced5dbe12492a0aedb0704010560f8652583abb4c7290efd529e21d94a6aebb467c1c8816502d64acc0768132aea70bf4bb95439a87223cab9fc61f041922be23088aeae7b0f94214c3e308515cb6b96902e98431aa461056c38a4e07c2825c3eb2d865cb4825572f81d214b40b34d29a9a60a42620cd29187e17346204d298ba61744694572da01e15ec8025729859a0afc0f9439ba3964aec1cd9728ae575144a468862ae53228443155ab88da56aab1fc7490c7a1d6cb1f571b889a588a6a0c0351a815c4e2a29488a72304dc9c85707800245aa77dc0291df55c0ea8d9712a723474c3fa8ffe9d2f10fc9c844ef9d2e55aa1cdc39b0fe913b627784ed25fd4f7e22a93dea32f174c8e44d378372095c0ee480585e657f21d8c29f05e60b621d6c375232d0ad61d882b507591c6e4028d370e36338ab62c049083a00bc9ad807d232a59a468541bd805e06f2b60c03327b15af69fb948d2c3d5ac6017841d009201fab57c1d9029120163b28804a147112c851500d88a24032741c3e31d055aa612796a8a37f089c8df51ff88d647fab36c55b2cd952d617e94b4a87702fca1d4b8d8daa2e32a06c4e7281923b60ae88eca1330114b5750918c4a4242245c0f3213103be077848a9d0f324c74352f788ca4bda9fac45127e94e461f1939096eb06745ba5445888e5112b46c7290891325e64b95f31a495a268d294e8a6c7053c26c854526c559be2728035093a48cc931818f25ad59b626f94d4873722241cd564f80524fca850c45f21415196024946482c3058418b961cac8b088c30f845127614e5e2c49396ab871a44a96c7552d264032a41c47929064c3a89dc41b2275549e0ec8d44a9e31aec2cc54818cea46c4959544b874a41caa24c61129e15086220864aa78b4604b1b9286a75f11aca2545db8cda176a9a6d6f7020d45d6a009232a25354b49b550998a4e4daa848c21f2cd9421e22f916b0002531a83dc21921113f069cc80d49ebf470462a4eeb9f5e1fd2707c88918a9382e338838f0f0134ee16f8b98966f2cfc59b4673871a19ca5bbc62d20f9201669b871b100921061c682528e371e4c38d48058f16338238dc7991a751afe16586bf096d1c5e13482f92dfd15962b28f5e8c5b086482a45658af63d8227ec26d2e05129624e929889275dc440243a38a9e1d9c53b8b7715bd05260a4909086f7089429f431589de0c520ded661083a01249f4871682933bac83d83df0292426427e8fc109b2549c2a284771142218444f889922aa229c45a88811c16383c0a793c90142147c28e81bd06f61964000803d0e3612941f783f1092613042b2862d11ba2444420882b29ba090c1d187a49dd744a47758041210d3bae894942300723baa894c149213213f47e085452a4e053c9d980a0a14b49bc6cf505d817e4d3227ec1492132151427e8eeb08fe227c8aa96f71bed13f627e905d20f6428e01780bf093a5084726ce4d2cb141760a490990a8a549c23d889f22aa41748509086a0bb48cc0a184e52a4e4294851912928964172894c11f2cde3d7a852c3e509fa5122850c54508ee51fc8e6500d8eaa4f12313d4570c9514ae69e853f0c92141a098c4eb02610526848852b1ebe052482e811f20f6189c295c14920ba44a4a9380ab015a4244775900d2ace48fc013889f20f6455424e942b25323f020a5c0272acd052626f814b1ebe44a4a9384fd1c16383c84890a11dd602a48068479114e227c4269155214a14ac84383e5247a428c11e96e3029114ae8aa90a509be09542959527242e3ebc85185590c4a1a749d750a588da11c4b4490a2a14300e4028909109be0954894952709fa02dc2ad850108f2531c24788a1047a2204851955d08e21894a6b907a8943128469e4e1188e219fc33c87750d39052e29590a1043242446ba852b21420864848814b20f608f4b2a90a28297549cb4341498292028c052825f2b8200fc0a596b08c3b187422080492c4645d424284128a57424429592bb1142549c27e847d214a1d54a334e0d89d60f94b27452b8a5644a47088e0d09be5204b22907b0452) (ReplayFast.packedGroup 6 0xbd45328245018e03342ac939906b20344283843700ce0d5c4568ba106964884546860915ce0836106838110652a36037835706962a34106424580de0d64532819b01a2019c60b88ad174215843dc87cd076e1f2c04986f928de01dc301409380de0ac406380cd06960d6417a829f188251947638ae280cf01bc1ab80d106b22e841a594f305ea01bc1ac8a650336034403386fb2ba203341a58357182e2e8404982451d8e158402483b7176109160cd855918f1024e17a806f00ce1bec066834b182e0a7c1d9971f25da0912033c06f06b2299406888ad0696019c37b8bfd08722ebc5d380930a812ebe17a8a650dea0b5416886f9175d2ff617a806f06b2299406880670dea0b5416886f90a0e137c5d38baf975e07d45fe8148974f066c1e2856080cf01bc1a58a65033631641c28c1705ea1ee41ec829f03ca4bb4562835901a23234456806705ea0a7c9768b7b08460f945d3841898b301bc1588c5898f331141ec4c6d80562d0a033c06704893166037835901a2305c5d0835706960bd414f8a69019a3104622c381041931061f4829f2e3e4bb40d88020982f2994557c19b27cd29a69378ae294cb01bc1ac88e287975c3437a86fb079636cc74a8a6514d12ab6138939294cb2ab4557811b14ca1e5c5354aaf955e1e5c5544aad94ee1e5c53e4a6994d22ab408d8a7a977710dc2228652976320cc10643ff889a0ffa5d7c19b0f9a0f62037c2f52bfa01ba096c4cb127d01be17a806f025a0b341e8819b11c50c2e1ba830a96df144c1be95ee96b70cc4b08496b92d60082568c43d2b4929d62f381f491c7034428146dd80e20452355c2ed1a6d077e00d82108383066cb79412d85ea03445d7806f03be04b40cd83d70f9a1f1435587cb03820bd4a2b84531ad24b6403980710c1a33a40a446ab9742491ca2b937e83f307e483743cb95a20f2c53f850f14e91446839906b0a9641a21e5c5110a262b5a0e0c2f50381077e17a83810383305cb8f406f80de04b606882f50d55024e0c6883880df024c17a86dd15ce031c5d78a8900de0a7c15986a7048a0f2a049c12d086e0bd436e819b28ae2ebc544807711c610ec21a81c101264e6471a838507022ec494484fb16b64a440ef8c43177629a25adc27d041904b65d7812d04fa09c40688d5317f504b617a82b30d4e031c06686dd175e0a7c09683cf079604540318245848a06bcacc821084eb013423796ea825b393c17a82b30d5a0344a2b92871aa6033413a81c10dba024c4718b6f025a2eec62083b91ad201dc62195a11afe2d6c6a485609887440408f8fa698830704a928d5316de1b740968bbb1c9e0bd415986ad0d4e0344a2b9287018e033413a80931c6a5c7c0cd810d16b65744bbf842d2eda18125adcb5b0a763e8c08f90fc825b0bd415986a90d4e0344a2b92872a4a1b7414f8385158a1e0471a812d03ce4c425ddcbbb0f162ef25b7c6dd11c654940e08a6894ab23242d64275987a09ec066809a838307045d7969a83832ec452a82750dba024c5b783b9032e0334063810d2e7a31040e08e471b6a04ec6c841c185ea5c7c0e097490519310617a945704e2024c52a82750dba2ebc0688b6f025a4a1c21d820c94ab034417a8a5503361aaa52ac27514aa2ebc13880d11882529c1064c4194aa1a4c71a8385050e310472780cd01a20bd454485612b42137c1598d530d5a22b46bf8540982f1a9c1594a5598820bd4a2b8c1683f329540fc4c4181a20bd440281ef1512140a60bcc172a4a181260bc2750dba2a34471828c84eb1b7406882f504ea09f460b819b0772515c2819289025a0434afd946f084a4d54b8f4c17975e305c21c8c41018e04ca620cc17087610dc21a809301a20bd42298b6f03be1aaeafe850283bf09f413a827b0dba0bd414f8a8915ce00b4ad0964928ae0acca92946f0d5618140d781df0b91305e068963b0a0e110c13d963b188209f413a809301a20bd414f850309be2a2496c8b6f28ae51bca928561182e1812620c0d12cb1305e5d383ca8dbb0bd415980d10dc61b74138827d175e2fee1068ba1887634fa36ec093175e034417a933f0dc61b74373969b17622e84281819b16de18340f78114977f3cd48344bb1a29209ec6ad4b81886a1052568cadf15a2146453b4b7d9a16104c23785a096e71c34afd87cb0a052dbe5b78c6d1e712dbe5b78fd9027a3ec25b7c13b026e408a5b4cfe321a604ec7bf47cf8dea1bdc3e74839870620e2573c063151122b621a88ac95c7123439986c0958b1bdc1c2971e951b0e0437c81cf2e3d20e641c81629513066c08a48e380e6451a2e1cc41148507e679d81391e9904b6086842c81270bd415986ab0d4e354ca9294570b962ebc14f8b732e3e0f2c1c28093042604b40fc976f0b8507e65fe828703f2238c6658bb11a5634b4697832d0f1641ca471ca8915c507e65b4907303f2173c54641f995ce174c621878b188904b617a82b30d565494a2b85cb05060a040fc812d00ee33dc4718ac481270bd42e58093050609d40fc807718c504b68a085c508de4912049c0c7070604b41c282f505661aac0668d532a4a515c2e580930b8a170c237924504fa5dba049c3b917fa0a1c13e809317f62dbc5be90031eaa04dc7db4b7d970217345be4b7385ea031c066952528ae2ebc69a976d174e2ff413e827124fa0bd4a2b9525175e)) (q (ReplayFast.packedGroup 6 0x4596113861f22f6459460452d9aaa2455c8b752c380d21412948c44b09c2138c97f83f7093610fc223926f0b6615d400b8414a50f228493ec2131c91496eaca80a0a48f4d4c0d152358d0a53128e7c2c3057e05aa8d6c7611519393601a844b093a39328b2c4e1087e4e5a8b1c3e32b354536222801f06fe451e1c08210a2031d7432850fd804e0d1a811c42714053f663a1874f24c11d763a5875d24c13ec6391923483f70b3415f81fa9e6b00a43b0829d0c96084c9e04ed7837e196c4734e9586ea47640a9882110d5397e1c1816a8cc706e412c81dc8a371d9c97e86630862168c28d84a31a15393e26f95e29c8f0004a4748d78f124952468c21927de234446b9155249e45bc00095509c831394919943b02d5147e28f82350eca19ea71ac049083e01fa6f3c2231dae45ea6ecc02f235936d6ade94508f671ecc3c04db38e320c2a6d4c1d92b11364e43f88831f5e228c2a188629b2308f4a5e4d718432403c10a82131ae236448018dbf23d936462bb900500524024b3b941707e24044803888308de0f94451847908b650648054d71842608546b84d81aa1a05aa6bcc44727da504a6b8c61f1812400a0e4c1c904a535a60ec93489a9b1bfc6234d4983ee30a269fc04d0b7e105269bc68d276134d601c93d6913708f446888d711aa029444d884f114e47fc13087952ad508be1178d5a8b231864342961280ab00ecaed805487f700d430f9361089a16441fd83ff0c9e194c24c85e50e965272279c4fb09e534be3d394c29a5b0ba4615c173185534ae17e870a999f0bf43e58db699970e149594c7988a2375c720852296335b9458c4c59871a4d62622c6db2cad0ade173885910a61f9c43a82b70209310636992c303c12feebb491af0ca12c76118876116392ebe5d882090546373c15081372d3636a2151cbb104123784a7f8e5f05462ebc6c0489d8b96047a104c2091b2637822b9c61108d62272104c2091bfd0a8e9788de08413378435780831af22dcc6f082a30542088410482350ae52dce6f082a305422dcc1108bfa96e73784a3c8b73049635e25b9cbb11bc2366c0578b73229236025b9cbb11caa37840428b72982f5d849fb4bfda2ae37da5d8c3bd1bc12d1e8aa8c1c877b0ef409a8dfe877b37fc5a386ae86bf0d7c1de82132ba50d7ea3c835f17fa37fa1afc3bd1d0e2ec46ff86af0542084c14f83c306bd2ff697886ae97f75674a134bb19af2086c6f34baf810637ba5d3d1652db52cf62e7814895cf2cf491343bd9bfe0ef435792f115ce1abc1de8135168f2d1c6bc4ae7877a2b9c5b9c1351b012b9e64986af077a020c6bc4aaf8f1627da38ec23d08d64d2a30dc6450f1627d2052c45d0c22234444d974711ae213c8aa823d23fe45bc05282612b820dc49bc85172bc21c74a9b45b788ba1844ba39155047a47fc8b780a504c2570438a837126f2145caf09536877b37fc357861b192618ac34c855f021e0b2416383bd08a6094c64982a3054238741088611297e111c92d88a0877b186c649862b0d320a8414f82331bce16dc3e183bc854b0a7c1528dd8856b21d415a461b8c362abcaa08a5d1ae25562557cdff1af229746ba48e3992637fa2cdc39f0b35186e6ff8d4d05460a8401c944d298d15ceaab94c68873117caaa43f39b1a11f21e5c7fd0126235424796f90c750ed6299839101e61e0c35b84bc86b322e4006841b1cfa10ec31183f907f6121497f4115804e00e422f8479298e0914ac4889f03720bac8aa81151a6d0736a6382452b0e227c0dc82eb22aa077408ac0a1105e03361bc80e310b9031e01c845f0fde222c450930f292e1012037ccc702362fc2030c06f078e0ed40c6806106ae0d2c1ac80cd018e585c0e683ca812700a48e783f280db1ccc930406780de0d6403088e280c7186c1ed406180ce1b9c037835706960d6417a819b01a2024c0318115019a031c2b9806d155e01c403085070876311421b802107b215bc8b1859880db15cc0338063018e033417a811501a21b9c037844308725db41fc859f0d6615bcb8f806d07665ca22b9c06f06b20d5c0cd80d105ea019c0498063151a0a0c2f983d9059a07d2031c2f50336024c03183b701a201bc1ab834b06b22fea031c0930336034403386e700de0d5c1ac82f50ae62a240318ae70ac22e8445684df29ae167c1f4856f2c912b9eb4984510a0d15ce037835906ae019c373857301a22e8496a829d2e9e0f6a571c3e3086e19442cf4a8d97420a723dcc38104de0f621dbc38104e20f6208ac0771511024e03787b90f9a0edc0cd80d100ce1b9c1ab835905ea2e842ac8115053a024c3598599252e167a049c06f06b222b45d080c7019a019c37382f5053e310493780930b3129a62ce961507f115ce03780c7019a1bd41ab834b0ae64e62532c3850f05180e1c287b307b115ce1db81cd2e3d091622f9482839b09140d781cd04110f2e56283cb2e3d09160d79599041d08360a2950e80cf01bc1a5835905ea0a7c53280d11742305c033820d0886138427184df227e462406680c705622dcc12287cd076e180c03b8ae70c0a51bc010857314d1180e306914d0c050916532819b041a137c2b0420d80de0d2ca08806f06b229940cd80d10a0e10dc60b88ad17420d5c1a582f5048a03340638ae324422a34030820c951b29940cd8a8d15c70e0c0b14a8d80de) (q (ReplayFast.packedGroup 6 0x199c3388533078206d41c28907069a1bdc1af821109e2006c00b80b305b203dca6c84b48e7f13ac1a681b50a6601bc3378671033a1bdc1af877b0a721cfc242943e812302448fd473f8a660674275835b0a050eb627882d8855b191c8fd406f850e1edc27585332dde516c34c404d850e0e143db949d09d60c741ad8105036a14cc0ce8907009a2bec5ae8bad171e1ca41d68850809b13ac29983c1033a06d40828299050e0e143db890706b60d3418e949d0dee0d7c06c82ad16222f2c5f98b0905c21ca438c8bc710a2214c1b9886723b236dc03784c917da1f9c07082d917c6036424284b9009a1cfcbbf954324ba074a3f3c6ed10562f8c0dc873f17850ab614383850f6e241ca4e84eb0a6606740b7810506b60c7408d82ad169632c43f3881b027d1f9e17088550552583c3648d1f1716349a156c10502360a1c1c287b7120e52742758533033a0c746d9886910aa1f9c59286cf05591f9e42a81050e320dd414383850f6e5274275831d0a660f040ce816f0532038c74a850b14ca33d4b7786a90ce21ca46558c81037e22443868cae8e530b84b0246a3850e0e143db890729e514d608d890e8a6713ac1128287016906d60da83850f6e0a1ca4e84eb069a241c33896a5240514c63698b98836b0e1414387b7120e52743c094f3036904163db8385050e04140c883d9058214c433882528a6314c40828191070a0a1c3db83d90586241c275834d0a661cac29a96ef02ce04cc00d922e8a6b0a1c1c287b7020a14c448384eb069a14b43bd81b513b213444a545338f0614b42998535165a13145954535899213446604531870a0a1c3db810503220f6417e890709d60d3459885310f0614b42998cc7098e330a298c4eb070a0a1c3db810503220f6417e834d13be0b0c0da877b02d506d6394872b050e1edcb77853529fd0416275835b069a0c7414383850f6e52740da85310d46328c5ea8b9d19a20a5c170817101c6581442888590fce04140288b091916275c66686690d3208c40594b0989d61edc1438671044e1a624ebc6f117a51a8e2988287070a1edc275834d293a0bf48ed819d0d46275c36186a90db61b6470587810cae2c2458b8c9d099a326a58bc28705fa476c0ce84eb069a0c7458b8b1f1646214446288e7037e32142668c8296470b841544b1f8f6e172c61c4b1785c20a5c3788c87055206fca9b4b098db62f442668bce93af1edc35ec2fd0e191a8e17e87b7070a1c3435486db0f0219a466284cd197d14c63db84eb069a0a1c1c28907036a2cc43888b288a470bf46db41b5850e0e143db890709d60d6c1a6831d293a06d470587810cae19a4291819d0d462c8c5998b1f165e2cb41718797037e2ca439f8b170a62174435e46a3863a0bbc351873f29a1148e1c287b7050e241c0da87810cd2382c3c184eb06b60d3418e949d07b20b6c17c8c110d46525c29184c913ad1a8e3768b09180a2f246528c7f193e327407186c503720de42e885310f2e1a8c5e0d4530e052c2636482970dda0aa44288b0918262f046008bd3837e0332584c6c90552214414b86ed16122f4c64481b901992c2636482a910a20a5c37686fd161206ec06684d11909304633486571646252c5998b1f165e2c5c0dc85d10a462cb429887970d7b1a8435e96d50b59148e3338523012202d2483c19722bd06d6275834d050e0e143db949d036a0b8c1778b22836b13ac1a68287070a1edc0da819d120e252c2b08c790ef61a62483c4c90ac214943bd89d718f21a62298c4d118222cba0dac4eb069a0d6c14383850f6e52740da853119721cfe03a8c8e8a630c7438984d116462ccc36487970e7e241c42a9604836b1ca439586b50dda13ac1a6831d050e0e143db949d0a6233246628c9d17a22cb4a8282970d9206d40e782a9190a54de066885099931ca439586b50d521adc37b835f09a22cbca8281cf03964a8a298c7130dfa13ac1ad834d063a0a1c1c287b7293a2c242988c1189a22c5c5918b330ba21b243cb95eb0e0514c6394872b0dda13ac1ad834d063a0a1c1c287b7293a327460889d9165a332414b81bb2c0a13244288cc1019a321433896ef0d3214c43238448a9e7007400980d4a487191c282490f81c63a52275c287070a1edc487872b0e42334c0c884eb033a490ca798504a997038cab852438e5619c433794cb248554163348cf50b920f9423694ff889253ce3238698a9a3134465c4b0997aa2f442688b089bab214c6ea490f850e1edc1c28cd3032e382c3c0819109d6199c1c287b7293a243c10854cb8122191c92444eb8e5a467c8a58781245613ac00e91fb0122191c119549d85e20d5c1e954978a4a2992a47c6cf06865412a41c5f1084551e633a81cf0cf54a162749284a55358f42e283e900411a7e30c86810ce9161e24b849f2551160e2c1869f0b0d513654a94138af60522a08c249101d35e60149550951b1d8414e8d7915194fa67249632a7cf138c28353d79a42348c3cc8cdaa783157caf15359a01a1a349ac4add95ba2b6c3cc8ab6a76315148f353418896588c24a849b2cc2012420e802f087e138c208934127d21b029cbc45b0a96479a9bcc21927c54d868c0963719d5479e8f39550a6b33c7c9525355a2aa184442f800922dd4d4ea658504a697187c113829ca62349bcb5044118df61be420850d9a1b2532a987c08320dd) (ReplayFast.packedGroup 6 0x118e6398c770f2231aa1e0c3e92609077e0ef813286db086438e823d000245fa1aac41b1cf90cd675481211dd90c2639086d70f4e1d8a17fc2f90506476a170c78b0e2a4542167c5d30d550ade15182091762373a15ac19724b1029605296da854f112c24a8501091a588cb6142a1857e0b0415e82c50586542213cc9c30f322702118c7a91819087602296be81d303a41c8852d02ce467cb4d40eb81d603a42a041e3a466371a0e7c0f30ebd05a60c98aca8283581c47840cfabee21a2064c1e30192341c66c80cf1a1205046548d050f321b145d182e9039e1c0c0b48b3b099e13246728ced09162fac696887310ce36cc65e835120e60874161855926d5087610e945719f505a62e586c505ea087467d86e70c8605a4a2b859901a224041a886bb19ca219c65e82e1059e2faa10ed60d0b9a30b467f8279038e29d20e7c7990d8a2e8c17488f311f6236443d8c2b17d6073c59d818f16b632f41008c95043a09541188acb185a01c405b41cf8f320ba447d887b02f60a841d5416985ea515c1a88b5b197905066838cd9019e34243cc81e305d205a468381e31746033c6848d0519b21e6436282e90b9605045f581cf19f60aa44298875054e30b413c82b503ee2cec028817b056d0a9e17485d119fe176c64a82590439073e1538d0719b203240e78c2d056a2cec26784c909d6339215ac2ff07822b2a0a0cd0703c62e8c0678d0919b21e6436282e9234234b2067cd050192033c27c8ce4819f341c66c80c903c62e8c0a087c1019e32a436482e905520d5465e885110ce0dac1838355197a046c15a8bea85c3133c2608b3b19da149c89f42b5898233b426785271676063c2b041419a0e336406481e3019e32a436482e90552216440e86450f82084c83982e1039e30b413c9053074a05040428232819f19143e087350426150c3768a090dc60f441ae91f70ec630b427d80cf20de32f4389872309f215dc363829906d6115c6728c1920d211d445091df2db618dc309830910d2232444b88eb092233fc33590d683c7032466c831d03c634245d18323066a32f465487270dc634143e091a883c70cf45d140c99a0e03240f18ca885430db41b5846283c733cc2578cf30996034467240c99a0e33cc66c879d03c61b2417480c905522e8c429817f056903266838cd919e6078c36482e90552214c43a80c902fe2e8a064ccd909a22cec0f1879d05d20eac1b4836d06d6325465e82a101920bfc616820104b63192275c48b19d90f461ae8804859f0c741ae8ba31b663422118c25718ca096466c835705e23414565823119e6095427583d1059e13440338b3a89d7096466c8acb032e12be2688b3a85c333ec36f873518ca34143218a090a861f0406791f7063e32f2067c76309f641bc391863b08ae2354a3490688193282426584d1098a339459d8ced102e1bec0758485019e03249fc82d929622a1210ec36d0751073e6548d070ba61b1c17691971a12078c154925510ae1e2441a8d0505c2198c67f8c950cda073c63282670c8a1a620e7cd070ba632a492a8d05232e0b8467f82ed0d8e0aa442b88350cc63254336883d0f12096c0e7821d0c561a620e7c1cf19b232a468385d30d8e0bb40f182a910ae20d46828663192a09cc56541e3866a2e8a0e7cca91a0e174c17681cf192a06e427581dc839f32a41c08d070ba615dc0ea81490c1a18241af82710df2073c27884af2002078c59d44f189e24c5459d44f1959606742688cf283c7174c17680ff03c613ae6ea8830895f0bec92c83d9063a235a231ccbd040232521e0c0e903161b72180c3010c990eb636c94b485c30b942b181bb0da60aa44288857118a230441a88eb0b5e16040ee86630c22118c12d92e52d3e18da156c7ff011508c60ce87cd19a506d6afa8105827e2074435404d870a13ac02687b70e56382c2238287120e0d34a4e954303be0352048d3f9083101be61c8b34809b2c2414387b709d60e14a4e86a300de0134059406f8462024434c404d850e0e143db949d09d614cc351804d2af20ab434e404d8a660e14275806f009a0a1c3db8105036a067448383850f6e527418e834d06b605bc1e082e1069a0f041ad83850f6e490c37b835f0d32199c33794d924d20eb425786b70ef612d484c44af8dee1e0c25786c085c3172c02886f70d5a1b0c35487830f02142c32b86690cde536429c96a50972038417084f10d421344583873f164d1a8665a873f179913c61af96030bf654aa170c4f105c22032278c7e710560dcc27881bf05c60b7c42a811b0c8e054c3508a55103d215658a9603160520ae582873f16411f9e5a78b130e7f1c64323c11b1d2913c61b982990de206fc432882d119a21a42d686a1061101be0268287070a1edca4e84eb06b604140da85330d46067414c890700de19a433886670cde024427886ad0d861aa43c185390e7e1f9c5808af715fa47ec1b986f1037e02cc3238e110b96552ca6c8aff09720b8c3cb80e117811f9e3f386670ce219a41568e108fcf0b8433886690cae172caa584d1176e2e245b186f1037e532c46684cd11ce2e943728bb48e7f199c33886690cae2d5457c8b85172606fc8fd86f10c8e38442e5873f299613444668b9711ce17bc5c8473f85de0bac5cb960316cd13c614383850f6e5274351806f01221cfc15684eb0f6e0a1c34e8a650d6e)))) (q (q (ReplayFast.packedGroup 6 0x194c1f183e90b3a1b641f286850b82108c4434949935e26ac2e8898a8c1b11141f1801f07ca439487795310c1a227a443c993140a28042e8814890cb26443cc899e90ab28f43cc89ee903f27945028799140d10a612a83e309222152197c0610d1e0cbc2148b6b10a910a62228437045a194437a86f70852291c521879313e110a61a78428865f1a3c030844508860f8c21e832f058a0b4437a86f7197639845238a430ece1e443c98e59145227c4910819507a91f9e13d893c8fbf009491392bb25ed1d7e5228a430f3227c236ec6dd14510cbe3478445086e0cbc6a846dd948a1e5c521432f87c60954248832e8d77291c3c98a4289230a8c6cd432f865e10a6222801f0446083a197c68f086e0f9c39391b927390996523878f148901861f1832f04ca3e1436e806120660f942489073027a10a2248c3e304ca1b7419783e50d7610a624890f484cb1b743f3842904ca01844a4442990ca00a421486dd0fbe0cbc0308445103e1a3c05c875f125e17c4604481f90ca00a43ef8445086e193c2bb93bf10ca207c22287df086e194401480891c4638943ae848c903f10a444e886488531b7419784291d763e9c13291691f3510a6014842920c6207c0a4875f110e1a723afc06104ca12343af94712081221e36e835f005209943ef888717763bc43ae95811d25221e014857707e2221c3f9929b1de1207e21487e70fbe01842228437103e413474e8e9f226e44043af481f8dba10a4831802904ca1f7c2228437103e193c328857707e2221c92787f31aca4a6c2468d6f1ada1d7240fc6dd0852207a4a4d12b1e52527c8274429929210a450149498852047c1f286dd0fce09941f489490d0a170450085a5225a45a47954949a25645a4794442987ca1b7421447e787c6420443281210fcd24060a693f08fcf0cbc7b2906304321f7c36e832f00c202e449246dd87ca1b74846475f891a418c3ef806113ae41ca36ed09710ca1f9c01487df00c21abc22c875f20c624046b88219091a32642a988a123de220424783f10aee1f7c221843707d20f9c28381810db924064d389252c6a01cc4a4475f8fce018443280290d5e0f8c221843d07ca047c12585cb084624045028a0b1bba01043af94b707e241442bb868527e9282e22c80291932154c450889f23de220444484c107e2173420149d787ae57524a8ca05129713144fd490f929e13445024901802600646188b4900fd235e1f383e5127e1344262891d1afe24ca464c01f0026006400e95ce90cb0cbc7b247df865e1f7c7b24857886e0fa41f3874d2cb11f7e3f388650426110c21b83e907ce0f9442b8e771cf2443c22f874d0fbe47aa42bc85704261f9c6b287f522aa00a49f9945102862ea47e348578426018442b90409163174449f48afa382586a35dc3e3065e3e1473280612066398c21b8137115e3fa493086bb093e5962457c3e3065e3e140309033088a10dc21e81371a323fa244bc041116121ce01291f490cb084c84b832f10ae0f94432845f1f22390c8394865865e425c10988652e863d92432d09708b20cbc109885720e60f8c7218f8490af0cbc03083e307ca3d4481b974320650cbe1979096903f0f8c1ed906303ee052442b881f1331215e0ec8ef0903f504c854475f80c20f9481b8443087a5dd46c99048865f1d7c831881f015611141f1801f07ca0cbc43290eb1e1200ec42b48658ebe418c40f80ab065e111400f820b04e609bc77880272eb50cbe3af822120c50c861978321064a26c2197c9a5065e27d2280c4450a01207e3af881e90af082c11a94c68ebf01843af9012905713244f4475f84aa1d7c41586990cae1a7400988572b7e41ca42cc4370026025242bc25500c20c741ce83d713ca46ac2ff85e50bf627b44c889ef13e620f6b6b88ea9057004c9ec475f80c2404c3af84370026569a3afc25500c241cc1eb839d13e101863af8f6500c202a477882650fce5ba484b475f87ca423484b83e307ca01843af80af0fce047c2e5842704960104a5b91691e561a14501475f84ca1f9c84b875f08ca00a4a75475f8ebe004c00e932c87370e6ca74475f810a018408680b284cb0f94846406187c642040309063086e004ca128f65107a20ac030906307c60f941328c432a62227c444908d2b3e42aa132c83d00c2418c125875f087a111434283e907c6004c00c83e52cca46ec1324855888a10dc1169100907b01848318013003220340f793ac84cb19e41328e8290570f941f1882b0b964d0a415c82b1f36018408f90629057018440fd063086e004ca124061886e30f47b28061101b0f8c1f28425125d01869b8892f00c224fc2fd893c80c324bc9b887e7101a01dc49183e707ca35fc499810b0b96207c10a825b24aa24b40308928903f1304a9c480d8026006403d893c8fcf0f8c84047a787ca0f8c211475f87c65a5a39fc1d91a691c764fd95d1129d1b76751874c8d770fa41f183e71cc639943a646ab941a284c351c3e707ca134426289511afe282a096c12d2b9d1a8601482152a2a0222337c96913a60cc44fa429b82120a6a1e0c29f07825bd4a2b466b85864742333c0491c8918368aa92ce8c1313949da45db89be0f8c24d8495250916be2ad92fa8a03007c10744f18622089ca7a44eb8a9222ba257c7bf1a55031e44080c689233e14784890521d51236839821520c5) (q (ReplayFast.packedGroup 6 0x2c944d1899f0bfe28124d1c793134617fc5044b25888a10dc3278b2114851aee04b85f700c2190435d85f70c922c142c7844507d2007c1f38b23a336083a04bc097160a26444f885ff13c9262e32289f08bef025c58280610bee262c3af85ff103d2c7e525878f149117de04b8b0500c221944ce85fb13250eb604b8b050bee2644222801f0416084427e83ad0c8a26721d6c061075a452c4ce86812a2117de582844507d210f45a08b1f0dea17f42fb938c963f13f4222801f0422082c04b8b0500c22c7c30d914b2a221a044f8461b93e627dc30d89f0963f2c14222801f0416018458f8b211496290c3c7864514912c863cc8793149a19145234b1f89fa111400f8211087a452ca8886810cf217b4501499580c22c443cc878f16f2292a4c7c06113ea27cc3c5879713ee2de44f5498b888a10dc2fe85f70c9525f64be90ad074a40824bec39f07424052214c0b30851025e1908445003e025c17c8a0f160a025c4be8227088a10dc32885f3177525f604b82f90642111400f914d12c70f4c4a3c34f06b6083a3a0c0b31279025e19083e30e82025c4ce835f1be61d7456849099926395204bc741160a0c8403082c5057a0afc17e875d133e0f5c04b899c846301e42124097886e0f8c00986810c8a08c44c589a3141a1e4404b819d132d1d06582832100c226844ce86810e82267c3c587971346265c1c287810f0a2de4389872d0a1614944be898f132a039c48482fb0992251a484c38523b60f4c0b7831d0c8e258a3a0cb05064226744d0824f0c56111421b85e30bde0bf44cd86531332158c365857f11822424568831d069a263c38c8740962f13044f34b138f2e27aa588c7990f3628aa584c57f2886230a582c24f02912b46222801f141f5bfc19983d29397089c1e94887888a007c00e820b0422089c8a5965b233d13f6222801f044e082a199c37f0421093e19083e907ca172c12788870666272c3228ad1141e13f42e98a012376264a568c3e907c60f9451e89af0b8246ec336899f1382095c82a44fd910e272c322835f049e172c19083e907ca283c2e984fd0dee1d745688b038cd21702568c43707c6004c4cd89ab03ee283403a809689fb0d7c0308b050f262c0c584899b09fa2b4434d44fd85f213f2584c3e907ca1be42e2875d160f0b048c24b0587d20f9452091bb13452c0e1f483e513de46ec4c84a0f8c820d7c03083e907ca28c437c85c10b8a19a43ae82c1059a28e41e9879313d9272e1998887049e172c190806107d20f8c1f289cb03aa283c2e085c50cda19a45818839084e2c142e98a370f1628e2582c2cd058201841f1801f002600645248a4b0f1e1e344f98a2b07b2067494a4b03888a007c1f285cb07d2093c44383331396283c2e0866d0c86082a507c3e307ca28f42e98a31290628024e5c333110e093c2e5832100c2272c51e8855147e266c3c5879705f2290451291db033a24e24e5c3e907ca17041f483e5237619a44cf89a10f16268a199c5cb07d20f9419985c5058247821d6c9a10f1e268a199c5cb11ca1bd4443835f049e0f8c4e583ad0c8a1b5c3ae89ab095e0ccc4f743ad8b96093c0308a3f075a29043c78c3913dd0eb61278a3f110e172c2228437141e27bc1d68653009a24e2507c06107ce0f943cd8a25186258dc4ab8a0f0986286457ec52509692bee0cd80d4910f172c12783e907ca28ec2e282c1110e2bea4ebc9d71485093e12785cb088a10dcbbc8afc9603173c4ce4afd849e2bee52186ff00c12be637b872124c12ab64f985cd13d9295638b915b15a122c622284370eba089c329424f8642172c45881f7049e29545098075126e173449f4a75888a10f417f82f9076e19fa509ca1313fd2956b0188b1849e172c1f183e514a90cce1999064849f172c1278af71162093c2e58af707d20f8c009801d07ca167437386e5155a29d4213807301b52ab603086ff133d29d62e88a0494cb0f8c1f28075084d28362de8f568853250449f87991259093e19084290b960f8c1f4859d0dca1b9c3218445003e004c00e820b049e458406d4839940a281c3c58a088853172c190869a86830f8c1f28e530b4a3982197c279136d0c8600f8a0d14ea2be45068a650c82190c1f2832f07d220e42e0842900c20f8c57b8aad10ca2bec869832115fa0d044d2879913610d061f483e7068227844fa83330f2627445808a4c86830fa41f3834106761e2c4e289d313ee2c06373919a95fb2bf44d74afb92922bec2e88afc90cb21944d04afd94920cec4f948b19162248a556c01f15592bee1f183e521a2169486b4af9941a299432083e5065e0fa441c85c1003e2be49c94af787d20f8c57b4af980c20fa41f1827110aa2bde36c859c94cb0f9419783e9107217041f1814914ca108c5004a7584da4e4a532c445086e2994111865294cb0cbc506844507c6007c1f28645041609b452aca55084627fa52ac3e307ca173c2118992942717345024a0d865e088c7414a0b948628ec4ebc5d11339221e2228437233a1c2c36c864a90730cbc34283e307ca108c5014429865e018422283e3087a10a472e88391cc21a1465d483987c60f9472986f70dea0b5c37c8443087a00742d28a3d14821e2c3c98767147e27bc72c83c3069e20e49104429865e111400f8429110e09b4407485590aa28fa443c22d088a10dc214835f0eba) (ReplayFast.packedGroup 6 0x4c00e85c3032e354c06a45c384fa025c2e1801325ce08ca2e2c5c304fa084c11c809700c210dc00985c50b92013404a82328b8b0f8c83e8437002600641f2819d0382025403d89410e7243447b9906928e63bda2e1c27d02de025c0308357069a0d6c34c85c3033a065449f891f128224ac494892105c6046ca4745c3869a0d6c222801f0b9215fe338821089fb004c00e893f12821e2c4a183ad81aa0bec8ed43658a5a467a155cb771ead08e611c82ab064309f4222801f062709c410542d587d20f9458142ab812e1a7411cc93d012e0f8c1f282390556334c16a83130152408a189c3e907ca08e4155827b160e171404b83e305aa28ec4ba801d0886334c0c8812f088a007c5b483130e2e0ccc92b43139602275c51986d91a550b5613d869c8557025c15582870d390aae222801f243608e404b843707c6004c4d6809b21aa3d9c85b821b21590a065198631148908e60a480970026007411c82870502093c15588e51a561b6c06e42ab8b8628ca127c3e307b508e612782390292111400f82ab05aa0c4c3dc820a86270fa41f282c105f2171450542d5812e1a72155c8e505fa46741b2837f07b1094e0308445003e082c10787b90ce20d3c17e85c8849f025c13d801d06b60d5c00991a7148a03540308c31120e290c1c2878b148d08e6009801d032e478c0098445003e007429a80d483c30f8c8178e5b1cba04dc7f1831510ae127c93040978642093c0f0823904a60e0404b890705aa0c4c15583d886270f8c72d8e5d0eba110c21b819d0a090b5619081e104a60e0404b890700260074b7f82f101a9025e11c809703aa0b52129c1e10642094c1f1824f07ca08e487281e1012e0754221843d003a0b540c8819d025e3f8c8778903113e45547d791b728a10b561f1801300320f94b32969684a713f41eb423983c20c841f3823906be1a042bf83ad0cda0e0412982270c360b541898bba8cdb13f41d64313862646e230dc445003e089c10745c98b92186c517878b1459186e3c88797149917265248a4b0f1a28aa29ac34b041d0f464c1897113b214d44aa43ad83c20c84222801f075a0bc450743ad87a2163c11c85f10c8615fc1d68061088a0fa400f83e710b50f4619081e1088a007c009801d07a208441bf92c507a50f462bf8445086e194c10989a307a208d41f183e520ea41dc1309225120515fe11c835f088610dc1f1843d1be658fa1d6c1e1086e110cba9438f8bf624ba11cc1e1088a10dc11c864b0b1e1af422284370472192c2c7865103c20c841f3838f0afe0eb48dc82d113950eb603086dd075a0f5c159819b29e515fe31583e312110eb622284370ca20d341ab80610dba110c009801d0e660e1457d83d8871f078416dc2fb05570bc4a794239864210dc1f1801304720aac16282bd0eba26b404d8a0c855707844d1809706420f8c4d68257137e37bc6f9875d2dfd08e60f08321088a007c1ad823905fa283a11cc32103c20d6c583809703aa1924127862b07d210f41f2860505561724a2e83812dfe527416d89cd047228ca155c09703aa1924a3781e106b60c84222843707d210f41c283ad07a507860f0822703c2268c1e88097049e0c8403083e3134a095c4db89f106be0aac72e875d177627d457b89f30f162c144fb42ab93e20d7c22283e3003e083c1558df3116107860f083e306420f444d2925f14190aae1f483e70bde19042c789f313ea466c55741e183c20aaca92866d07a201844fa89f30f2e27ac362809705da1bb435d89ed0c361d7c127862b0402160c1c7867113a627bc3c2898f053206ec2b1852512fe15fc4f483751182039c15d466d87a201840f095250c3608a4190892d110e02d22c1c3e907ca19b48a142ab87a2262a0f0c3d1012e093c31589c505be078432489ed04731b4c2c188c30fd20aaa0f0c3d1138a0f444fa809705be08a44d1824f0c56111421b83e307ca1aec4f6864b029241d48328f570b061a041958343118641fc83b89d3120a20dc10081e1047226da35dc3d100c20fa41f186430ebe1b6435d859c9623046c7ea49a387c60c8482a485b964620e235dc9e50d7617d43af479b87c641521e8c3e306420f4482a46bb8be217bc40f43d180c20f8c1d290051346025c12d83d100c21e6c13286bb163e17ec503878f14111e6e4d183d10726018422284370f36192c3af85f514051e6e1e889a3012e1a043cd85ef177601841cf83e3044e41923cdc061074a0e7c12c839307d20f9419791451c1657cc42a87130e5a142c0dd879b10b62c443cc89950a4a277c4c28a1d01ce191c4bb485b949225044f08a2d032606644bc898710b625723cdc79b0f3a29224d1c061012e09641e883930642268c590832f160a1d7a592cb1114921e745164b2198622394b1b8b098026007406d4b058ce21a6a4d1c061012e096c1e88013003a1aec58f88e52c6e30c406d46bb8f262c844d943d187a20f8c6f78df30eb90f46190806107c60f44832832100c2111421b83e907c610f41cf8e2b257117de2608a1687a338a41cf8e3a812f17dc04b86f5088a10dc1f4843d22ce0eb615e92b8812f025c2fb83ad160a093c3158061088a10dc1f483e50d76268ca669145071e193c30294c304020f44584879d1452149450d84c109f22842584ca35147a277c4e7856305ba0c7c3698b089347018458280970d76))) (q (ReplayFast.packedGroup 6 0xe4c3af833d0f320fa41f3849f2336277c14c836b04ce03444ad82e702f606d408d8985132a122c3388a1d065e03940df882d10d24662133c33d002600744e780d505ba581442888671b6626140f0c391031e5cba0cbc3912c61025e26189fa812b025c04a8013003a037462280d4812f4e6404ac309032e025c03083e304ce15fc17a8429012a1ee43af8a4920fa07843f38a350c6226bc8d3893e83c32c944ef8323003a110c09983e307ca0d8445890d12d8614b450e84a720d5025642b842900c21e6417a8267032e0f8c1f2875f05aa215404a85cd146e520c40f409588520c242bf89e10646099c03081970ebe2c9404a801d088604cc1f18fe31efe434c08d81e1130e064c4a0442985ea007418484430afe04cc1338197012e01841f483e307ca27cc4e986ed05321aec3af89f50cde41f416a86c50e6e1e5c42a89eb085225fc4c78391076a14b432b867113d21e0c19786a9037e165c4f68aad0ac6239c87290f7118e12a446e46bb832e215c4f942f5832e1d7417a89f300c227dc3c589f50d76004c00e959285eb01840cb875d13e627dc3c582f513e9025604b84370026026c8d380948ebb0184184857f04ce0f8c472875d0f26278c523832306be1e0437f90d28f030fa41f183e70e9a2e0c37c8e5d14721734520475d80c223940cb86bb0026007442d457f832e025c0308013003a15fc35d87810eba23923c0c061032e15fc35d8097002600744f989f70f1627d43aec8872b251aee3ae92b48aff065c03083e907ce466c2bf86bb164a27cc58989f48d77025c009801d110e1aea2bfc013003a25848a5857f06a6564a2bfc9612296111400f872d07161e04a088267032e025c030869d0ebd099e0cb8061088a10dc00f87b90ebe099c4f989f50f161e5c4fb89eb12c215fc396914b233e382c105880f04f224b48f880b48aff0c240cb826700c21ee44fa89f30f2e27ac3c589f712c2025c1f1875f20fa1cdc39c8445003e10a44bf857f131d10a64e98443086e0f8c08d830b1faa21ac1b08507103a04fc0b880d11299099e04b8061032e1ee43af8445086e007c0098b2511ca2584133809b012a09fc34c8671042209e6112914a84cf01843dc8b2511ca258437b81970ebe0d7c1f483e307ce099c4b3838b0e5a452c8cd83651c160d9c10f8cf904f210a44b6886504b241524b6d09903d1259e13387b9032e0d844b3426780c21ee459288e512c2065c3af809712ca259c1b1826711ca25946984967861201843dc8b2511ca25840cb875f07c6004c00c88b116f21a244be818f032601ec21448b187c6259c3cc89df116226124b3c3e313c222c44c3496587d20f9c8a582b123352586221801d02660d9409748e5963e1e643c98a4c8f731ee442bc8e505eb025c443819700c20a7c3718af9003a111400f801305ea27dc3c889eb09f2035c42b933e90b3066449642f5853e1b8c57c801d00261d7427c80d705ea2162472c19700c2004c00e83e501ba0354370881709f223943ce875d1452251637b872106be4982472c9e9098a27aa458c32316211ee60cb8061002600744f987b910b713e406e8061032e27cc3dc84f9012e221c009801d10b6035a443c6e30e4e0d4c3b1485b85ea1b8c42cc2b3088a007c42bc35d041d1ee6009801d0eba28ac37b87210f720d7c93086e10dc603723f3c3e907c659c23dcc79d14851d763ae8a2f0f2628aa3aec79d0f2a292a3a0c9ff0e2f0f8c1f285fb08451b4e1f383e515f913f6373859e84cf099c27e46bd87c641f2184c19712d2018422183e907c60f9c00e85c5061225dc3ce879312e225ec4ba84f90dee453c390835f12da04bc4b0874d24c2452c371896712ca0c7c7ea84cf028a251448f819920410c260cb89690b8a025c03083e907ce1bd435e89710f2a25d44bd835f0e9a0c2235ec19712d217143de894509f225b4221843707ce0f94bb982c30972130c4b745c580c2110c21b8013003a25e4283879912ee0b6e6228fc08473290c523878b1489065e11c893d0b8a0b6c009801d032e03549e382f10565171616d82390d7a1b4c16d85c5078608e4009801d01aa04343a046d3888a007c29a46bd86ae0d6c336c0610026007406a80dd0336311436e42db888a007c336820b04720b6c137893c8cdb0b6c11c87e68667111400f8946835b111421e838103590b6e009801d07ae0b6c1ab834d0666170e96283d88667111400f914685b7111400f82db07b20e041054239886e004c199809b04720ccc42c8287044a0f5a199c23906660b6c1db44fd8ce21a62199c23906660c841eb80610c360d5c1ad80b509f90c4e13e8312866708e4222801f05fa0edc199827d04150cce11c82fd076e111400f833307b108e611c85c30bf617f436986bd10b208e42e185fb0bfa1b4c35e866d04fa178c17e8097088a10f402686990cfe0894b7f46d38026006403e819700fd1af633685c304fa08e42fd80b3125d19b6222801f0626025c11c85c30bf619b400f82fd088a5bfc105466d8b8a0f0c36989a68b87025c1af85c30b8a19b41e186d30d7a067449246d387c60aaa35ec06107d20f9c4d789a90f221e5c4d989b10dee1d3235dc6e101b919b62e18445003e0c4c2e185c5012e01841f18b070cda59f433882ab124a26bc4d9819d0f2226a2336c5c30c371114b2845c5886e004c04d45c38b8a) (q (ReplayFast.packedGroup 6 0x2532070c443086e1ba4283404d82e60134070813313d627c40c6830313ca17ec8f0418d93e225340c684cd13cd063618489e4826703840b9804d05b601b44fb86d313d221644f384c31299038602680cd05b60074009819b01ad033622184370a090136030804d01c204cc066879700da06344644133850e067436e40e1809a018406687970dda01b40b983e907c61d7c4fb89eb032a253417781b513a60a64099898f072214b40cb86570ce219a4344868512c205b4354832f10aa165c0708373037e27b415d88cb29b504ce0b980cd00c21e5c4f58195129a04cc0dac06d02e627dc8cf85251055065603080cd0f2e05cc4f5806d13ee01340b78445003e063c4b0810522965044a1e404d80c203343cb806d02e601344fb89eb032a467c29289e9099221644a6419580c203343cb8173009a27ac0ca819312590656026813382de04160b9897f13a61c644b4866f0616046c082404d80c203343cb816f00da110c00f801300320074099818d0b921b74ae78385009a064448389a9130604bc4aa834501d6276414c871906ea36cc1e888690a162244b778cf50ce228940df89ba831b01843cb813302de110c00e8195033a066c097893d1242250c48e818d01d624aa0c6c0e3070a24f414c871906620dd4185864710d2142c44896ef19ea19c449c81bf124d04ce4b8819d123d03ae075914a81cb0dfc178834b07a503360368173088a007c4f98a4b070a033417880e5293a14d41e940e582e627cc030831301ca1b72066c17313e6033418981730cda27ca066c9cf019a0d0c4bb40cd82e627cc4e780e5019a04cc394895a8267018436e817313e601b4525838502de0bec0c683d3130a25dc07589df06ea06d2075c445003e03aa066c06102e627cc0368a4b01ca1b741c28445003e214443380cd12b60bec0c683d3130a25dc6d989df01d71cb41a68e0b0415033607c94f280db05cc030876504ce172411c806d0f1627cc07580cd01cb067449f40cd80c21e2c18980cd06fe004c00e85c2819b01843c589cf0e2a1bbc2228443003e00744ef8377062625dc09980cd133e0be41db8210819b19ac19586cf05be0c7c4e081b9019a0f641c18985019f033c18540cd852e0afc17d895b2c0a214406680e510b90c7e16f832b052e0e042c183b7147a0bec0dd895b2c0a2144433885d061603960728985143a149c0b340eb84ce05cc030806d0f1627cc3b282390b92111400f82f101d60edc16a821086270a1c49f42d585e20dfc1a583d481d70bc4030878b088a007c0b78195033626144ad897701c603ac4ef837f06960c4c1e940eb8e2a0f9c1f283310c8e142c28c84b5143901b603082670eca17240b989f514920b540368a1501d6133c4ae40eb888610f40cd806701d61582036c26702e627d40308765047201b4143894080db1d94030826704720d7c0b989f505aa1ba403685c905e20c7c1ec406d888a110c168837f00d90c7e0ce894085ab099c030876504720b5418f85ff10710c7e03082670eca0c7a16ac26700c21d9416a831f8f4e20e216ac9a104ce29244e886c905c605cc4fa80610eca08e41f183e50b960b5451b88390bca28fc212856300a2538c4178831118a22f476b88eb0b02270c32b862b04e21a6216ac26700c21d9411c85f110710aa616682c1050e06741ec426780c2099413382d505b628449cc831f13a21b5461c92e30b960aa4503431f80c2099c16a82db14221b341328c3925c6172c50182a98a5e17a40308a450dde1c544e68a33133a28ec14b82df0ac60c7cae88a1b09021fac42888bb05521ce42c0431f891e2c2216aca450f1a28a2133c2650e22281c133874104ca1c4416a82f585b627e216ac0610f1a099417e86ef07ce0f944fe8c390b96178c2fe8a01132606ec9cc89c7052e0b7c16a89fb09725744b6180e1129e26045c6837d22b90b5616f81bb00c21e344fe86cb0e2a120416a87e9106e130c15481dd129e0c7412a81c085ab158c37788cd0d4a3b5c14b82991372271c4ea827106965bfa132c17313e21c5c4f2417380c205cc3b2878f11ca099438b8a0682e70e4c0308173149a0c7c3af8a4906de28dc17a85cb0b9a0b5442a42f582e62934030831f07262924174836f146e207c3af83e307ca0bd433883a7065e233441b84230bfe198c43242f582e62934030831f164a0e4c52482e906de28dc40f86d3143e1d7c1f183e5287a278426484c1084a108c4ae8a1500a217942ff80d110aa219417a89d0874f1d7c32b86710cd20cbc42a81bf11cd0dbe0308393063e207c18f806107261d7c1f183e529050c7e0b9831f140e17d43d3431f82e60c7c52242db8026007416d431f82e60c7c2fd8a06863f05cc526831f147e281c2978a37167a268218fc5e305a90c262fd963685eb173c0dd831f0a6105ce0b985c484cf17bc57b41e187d20f9450091bd132505ce03087990726004c00e833d06121d7c59288e512c205cc06a895b01ae25940bd89df06d606d44c283910a5a33d417a417380c20c2459288e512c20e4c3af833d0f320f940f0898502e610a41b780d1102e273c1338a1d052e0b74b0289df0de6039c42888530e5a217443a8e0b074e08dc197442982e60cf4009801d01ba25944ef836b036b046c0da4309802600741848c4527320372184c013003a3f0217ac8550de2018459288e512c2) (ReplayFast.packedGroup 6 0x1f409689310dc206b403083d3057a0bf457c893f0f22250a0e0c33300f906b603e81ad0f8624f20d6c25500fa025410481ad0dc22be44a18267038224d213ec6d715f109c627c807c838301f427c81ad825a24c20cdc6e115f104b600f801300320074096819b2b9e24f403e87210dee0fa41f3835f0d821b5c46b419b80fa04b4a708933127a09a4260893e825b250c49e807d07d20f8c09686df0c82165c2f8892e825b04b4133893504d224fc0d683e307ca24dc49785d30336249c0e08ed70a0224e20e0c19b124e09a449f81ad126e01f44668837059e133c492891d04fa0d6c0e0419b825a09a449f82710702066c267891c84d31c5c497426780c201f43c8893f127a0e3c133412d80fa007c0098019003a1f143df812c835b248c0d6826912790a0e3e287bf069509a603e82830f8624bc2ff869a835b248c03e844507d2007c1f281ad237a1f0c4a38a54835b248c222843d035a12a42578674835b06b413482f900fa111400f87ad12c509a622283e9087a0f9414182690cf246ec257c5ed125d0dbe32d8a3a819f28d42e88a3080fb2504067836f00260064406807900fa014449e95d10a5e13143e387c9095e17ecaee8c1b0d8614d4bc08997144627244f581bb0b9e14ca29ac36f00260064406807900fa24f426285fb2b9624c2299c3371a751316262893e8a5f24f41b780130032203403e89390a570f8c1f285018bca108a268c3e307ca1a3421144c589a20dbc406801f003a004c00c95cf00f25744262893289a30dbc0098019101a01e4ae880cf00fa24f41f183e50f9a108c2e584d1125a033c4a082ed127a24cc48f833d0f121b1438188f311b21ed44a182e1099224c448e925501a224a227ec99f0b9a2662278c445086e189a268c36f1245066e0cd915e897b00a4a0a44af8db2004c00c807d00f217d460d44a9888a004c00c843d003a0f94a3c92a90ce90ede026878907d20f944e68a4324aa172c8dd83b689230fa41f184fc89170fa41f3829f25e9120659b8f6088531bd437b87d087ab06d450d43d194860ede51d85cd14650dbe1b7893c85371aac14d84cf099a28aa14dc9550536256a1dac7c90f6e0eb61d38377875a0ddc50b84d114390eb64aa895b098a254a1d3c44307ce10f41f284b5097203cc29e437f87ce0f9407984bc86ef13242638a2a86df0dbc9b843758cb653721b9c01f0026006400e834a86df17fc497434b91ae573a0b9c173009a27d2036c04d00da2932197c28113590c8616f8c40863f0a94a81429b89961a8a05ec0bd05350c4e30f84f0861708b4aeb43098ab2393a181c04916f90bee17d8a8885531f3415442ff80520fc2177c78d16dd0b8e135884085b711348a942d584121242133c6d7095d09962378d3e809b1cd40264253804a4bda029c02500a508e6236856c846311bc95741d389c2524a0cbc43b0c39063621d944482cf1144ae1413388a254b208dc44b0a5504162ac853681d715bc71f40cf928201360678061020a03ac36e804d050e04ca026c11b00c2041407586dd0b92033c0268445003e0f5c0b38253287a083a0b3c061020a03ac099c01f0026006400e893f0f2e573a08dc0cf00c2041407585c9070a1b740268013003a09f4a4e83ac81d7065c067804d01d60bec1db813307ca21e400c801f07c6108c2f281d3084a01cc2b083e71afe0d7c03689430dee0e14296909905b103ae067804d0026007407582d501a903ae036804d019e03ac0b3895f032e08e428083d702860d345d4897b0236278a0b3c0eb028604cc0cb80cf009a059c1eb818d0a660d345d4891d1256046c48f418d809a033c0cb813302ce063430d416785fe0f8c009801907ca08c2075c0eb12c2059a118c2870461059e0cb8105019e01340368a4b12be262411c838307b209948e740eb832e0414067804d00da03ac525895f13120e0c11c866b02ce099629384c9144108e6143894281d704cc0cb80cf009a0f8c009801907ca0bfc11c80eb031a34c211cc28700f2109c490868916f1046e0b8811b1f59065e09983e307ca10940cb8959026601cc49e4197832e01b452386d32d9106d62648958832f04145214195888a007c13d820a8267280c08280cf009a018409982ff107106368ed82c10ce259f2099c06d141206340098019019e013409982fb00fe02dc497418d8642033a082c0cf009a01b417e81050e2e2824099d1db050e24ba082c0cf05fa0134036810507aa0e145234105819e0bf4026806d088a007c38686a9148e0e1430194110f65033e132806102e601344f9879713d6033c2b040e1829e3eb2067c17300c227cc3cb89eb01c22714171829700da27dc292852d13d225fc08289d30e320cac067410581ce05cc4f986ed00c21d7c03689f707d20f9c396919b287a382c32b8669065e21541bc81bf0576232ca6d84c113da1b944f340cf82e601b44fb806113e61e5c4f5852d02e625fc4f980e1138a0b8c36780cf12d10386036817313ee01841f483e7273227cc3cb89eb12d203848cd813313d20634296897f020a05c44a680d1162d06360b9806d13ee01349cc89f300c21e5c4f58961031a05944bf418d87ce0fa4036817313ee03848cd8969088610dc0a1810502e22534068850682670f9c1f4806d02e627dc070919b273227cc030879713d625a41f28525076a44fc4bf810502e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xea4173804d02e60aa43d88443087a050c25185410a860e3c0968437088a0a6c17a864b07ca00642f4867507a614648889131223a0dbca5d886287a70bd452343b585ce01340b983e707ca0ea41d6c55909690ea617a8a1a871f0e3c1d3c26700310e3e17a82e7025a01340b982a90e0a10a41f3843d07ca0e3c25a84b9059603cc930877324710e3e1d683a7071e06ec154812d05ea0ea451d43a785ea01344f8438f875a0b9c0268173025a0aa438282f5074e0e3a1d6c2f513390e3e17a829b12b20b9c197812d009a05cc154870700f600741c782551436131c514855f016a0894a01438f825a172c173804d02e61e24392817b071d0ea62f48018874f0fa41f3837106d6291c8cd89dc85530bd4173804d02e60aa43e8438f92ea0bd609682f50bf6006217ac3e307ca006421182e7088610dc17a850687030b9c026855f02e50dd60138244869711e472394ea85eb00641f282e7009a05cc17a87d30a86157c2ac849f0696423c1ba837f8082420a1bac3751126202c9fb900886eb0f9491d908286970074009807b04ce0354173804d02e61a4c247868707ca22fc21b80b501360bd4a8e800106964c948e78ba908ee227c8aa8373200214a48084373ad7a0d76a438fbe86970d7c222844306a21ccc9308dbf2d7a382219bd03d223a33c488542f585ce01340b98443086e1ed4282429b825a0a6c2f88018853704b414d82f505530b9c026817300321f6452182670da60f5214dc12d05ce01340b982f50fa104b61f183e508460062036c44507d20d5c571404d85ce033414d82e707ce0f94667801904ce0134524895d0992287c36984b50ab201b2026c29b199e006417383e307ca01ec211842500a201d40968a4300320f9c1f2804d0ab212d417383e300f6108c212805100ea04b413383d4825b172c03d819d050e1f3415485e50be219ac1eb804d00da28fc51b8ac5063a26840dd812d13a10a6e00c826705350cce161928c8537004c00e80d685070f9c1f282830d560a6c51584bf1afe287217cc9ef0646276a17ac5f50031033e06785d30b9e28f2167c6df059d0b9e00c8013003a099c06d86f501aa025c3a2939881b70b9c00c826701b60eb2177c35d2bf90b8e171807a85cf007400c8267002613e406b42e38bfe2992167c3e907c60b3a170c2c528ad0af64f9825b133d09f603d83e307ca108c21280750c0909c61ad8cd284df0fa41f1972684d327144c682591369066e009801d04ce035206dc01907ca036c0cd82cb057a471c13395cd09f20dda133c07b07c60f9413340db803201ec1f183e501b6099e039842481b7007437b8721012e036a0f0c8b50f41036e00980da83831f341da41ad847a065601493ce825b0b7c298409787d20f9c096407d84d6082a030c6c505d250e4381401994060d7c04b807d003201843d7827d02e5018603e806113f900664f289fd14120064030ca05121e27f41f284cb13f2205c4a540198f2a01843dd8a0700320c7419b9525138d00663ca80610f76281c0ca891710f6244446c8715003e004c00c801d22a227e40d694c902fe25aa0d6c2e505ce264c4a785fd2b95065671e82ef0a16143c4c0837f13f5025e03e807b012e06540d683850f5a241c501835f04ce2be20d6c09700fa27f45048a030f8601843c895fb1409065603d826f0329025e503804d012e1edc5014195832a01ea04bca07009a01f44fe83a712a21f24501407d940601f44c981e105c228140d687890f9a1f043da89e5140e282438a82710be6025c1ba8269137106b603e899305c228141af8061009a281c0d689e50f26282457c86e103810b863e39602812f01343c486c507d20f8c48888d9012e27e48c5862b0e7509a61b88715009a1e2403d83e707ca38f4134876a84e30dc438a82e9009a1e2437e807b07ce0f944ff8a13041223c4462890d1dae38f43b589b904d3142c32b84b505c627ec28c8980835b1f041f483e5237a01ec142819d07ae29d43b0869880fb01ec009807d140a09a412a81ad04e2281c3e0806105c227940ce83d706b62dd2170c79304b22824a6689b884e301f450289ff07ce0f9402687890f9a1ed4b0689e5141223c412c88c5121a26e471e85830a16280425a96f11bbd06b60d68a07009a1f344f2825904b626e44d385830c86280424885d12392271a134c07d140a0bb400f80130032007413481ad140e01343e687b513ca28244b583710e2a01343c486c507d20f8c19e83a910ee21d447a88d90e060b8439e85cb13f218ac8c541ad8dbe06b2134c07d140a27fc134827109f2281a138c2ed003e004c00c801d009a1e243e687b52c1a279450488fb06e221ec1d4833d12d509a603e8a05038327e404bc4c1099e1c7203ec3e707ca1f1c17a804d140e1ef48b3894f058612e404b407b927a09a403e807b125d01f6138807c80f724f41f183e50846004c00c842500f657440e042cf8c8217c42cb412d853e1b8c360407d927a04b4030807d0f760dca0e0c93f1262130449941ad87d20f8c320859e825b04b40e0892d035a24d20e0c07d0dae070449a428385361aacae884cb0bed099e37086d70535082636385cd0e050706096892d00fa1e5449e8945128506b63ce893e825b070403e812d126206b4009801f0032007427c95cf04ce082415f8ad084cf007c00e801300320a0c03e42098382) (ReplayFast.packedGroup 6 0x1341f1907d06be025403d844507d2007c1f38213075a28c4318820b1be628fc139874707a1010e1e387d8803b00641f183e5084a006403d807329e6007402683e320ed0076248801907c60f9413e84250df2007402683e307ca41d200ec459003201ec0398013003a150c23b889f111205cc201401d853e110c21b8283036a1412009c07d012e010c00c8445086e0fa41f18013068219442f886e70b39004e009804d012a00743468148803b004c04b8043009a0254222843707d20f9c32586e700da122c389806109e20bc43e8919b148a27c44ee8325003901860218437088a025c325806d09161c4c009831d06ae007604b801d009a02543c48a43148a01844f8406d886e111432586e7009a0254162842900da13c204bc043053e013404a807d0eae3f6416295fc80fb00741c74013819e004c2d1801900fa0b8c321894880fb172c00c807b06de275c13b807503ed010e0cd8018803b00641f183e5003a520c00e862b009a02543c48a430922273402189d704de495452289cd068625d2021c01907c617e41ed401d849e0f8c00c83e5084a013404a807d0d0e082406783e307ca010c85781c3019a227c8aa8889012e405400e961b1f91025e02683e507c642bc00c807b00e602542af8c5b06ed010e00c807b00e601f402680950d0e025c00983e524fe07cc30881c1047a010c15486610eca0a6c3e942a9809a0f8c1f288e111be202c45394bf242e438214dc3e5003201ec039804d07c60a6c1ce82a9019a227c8aa8381242e40a2154c04d012a0f8c2af902a853701341f183e513e625346d882610992438470788488087013404a807d0d0e07cc00980430f120f8c71c9069019a0a065d38269914e227c42688df0b6d070602681c1012907ce00c807b00e601f402680950d0e0b8c1f190f3019a227c8aa8269038207ca134c3e307ca01348ac90e880fb082400c82e3019e18ac00985a3009a0f8c1f290e5216a01f4877869724fe195c23c81f32975082603d80cf009a082413f860c812f033c0098735012e095412781c3174e0aa2104c0130b46013404a807b0d2626b413b8604812f010c06785a3009a025422283e3087a09a404b8e3b21a6435c34386750ea22be204bc2690e6a033c00985a30032013404a878907ca025c12782e30f521f0c14d81f324fe36c423c8399072a228445391df109a18dc31d825f0c2a23ac46288cb11e22454104876b1495025e0268095088a0f8c21e90ef1cae43cc34386750ee219e44d687ad0402025c35c89f084d31cd4009804d07c62e9c83b424f8b460af202ac02500a906d602680950dc206d2021c043009a1d6404a41f3819e07cc17a899e83e7013404a878903e627b441e899083e706fc02680950f120964174899904125b5447341c3809a02541f190ef0d2642c2066c04d07c60f94a5f847908b243a203ec04d012a1edc03d8287072618ac22283e3087a0f94872869721de42d433f8459046a2a8a021c31d019e168c00c807b088a007c021832f0292181413b807500fa0bcc1a881f30386084203ec04d012a1e241db8a4924aa2742021c0cf009a025402186930291010e00c82e3063a033c009804d012a11141f1801f07ca010c0a4907520ee4154343845908f241fc45085a923be4fbcb6d820b04221b2c1a683510b0a09a446180cd2885010e0678013046a1bc402680950f120f8c1f2814920ea37b483b90550d0e116483f84790b5216ac45088a7113e477c42688df11124fbcb6d82612b824b94365871506e2161445d890d10ba1db402184ab0809004e026807b088a0f8c00f80130426093c1a0807d071e0a04105827316860aaa1e8c04d07c60ed682a83a7842e41921c7c04d0d790af613e801880fb093c06782130682168c02683e302920af4302907d071e01ec1098445003e01f41da438f842e013404a83e907c60f9c6f790651be61d1a15ec24f019e052400c804d012a0b8c3e18693074e0ed415e825b071e27b21dac04d0f350e3e02680950f121b1cb068563071d0e9e12780cf009a02543c48999133e2644363856305d21c0c1c7c8f911821612067c5a300320f4406782e309f90d060268095088a10dc1f1862b0ca6193c48486830d1a3f641a08e5c849f084c00c804d012a111421b824f071e093c02680950e860064167821307c60f9c7418a831be646e21c7c4d10ca1093e1d6824f071e06ec02680950f120fa41f1859f09221b0c521960b11f220d41d38fb3042e41f21d3c04d012a1e24521925513990e3e1c783a7075b458c00c43a7803201ec4ce85f914c90e3e1c782130032013404a8445086e0f8c1d38651133a17e472d8e5d1fb10e9e00c804d09a202521c7c2130032013404a824f09a20dbe2e58e82849f172c1274337827a086c045401d88860074a288143025d0bd612c89f285bf184444d863485bb11647d794ce8553013404a83e30d261a2c87f429b809a02541f190b50d0e42e20dac74524c105ce0da8a42819b0b7416f8990809b013403d80cd00ea0062066c3e307ca109400c404d85ce03341b7838f025a0b9c0268173055210dc222829b05ea192c21e83e50a861ec41d3848f0ab2157c00c85e90cea22fc19b84771142227c440915529f20fba19bc3e5066d0e9e1d382f512b20bd450884c307690dbe1b783a985ce03321b7c2e7009a05cc1f383e5075a)) (q (ReplayFast.packedGroup 6 0x52fc44f915500825af46c8961b28a2050c1fd8489284e0f72244cd910c221164a5f88a711be5d1c01387e50399110e02684430912128485344a9844a31b2250d07d0aa60104294905f092300cc2299428891301342448d91293e122c2a9972b028605148a4923301563f42245c0412d7a3c842a984df2e56050c0a2918f1d91122602096bd2262137c2a9972b028605148c78ffc88934154a949216888b052483f93d11ddd110e02684431b220104b5e8c99113e4554b0d9451028608bc1fdc3fb1f69110e026843d80825af484e855309be5cac0a18145231e3f1221bd2d5274e10aa1dbc3b720c60e8482944078aae153484f440589ae539a201c0ab18bd0feea50905a87df02fc91590ca875f18942388325075d0fa60a295c487cf54a4b0d43e588e254d490f43e3a42e08f4a3543dd9dd2528475e434d88e20d341d743d58aee0f421e9c22707f50f4622a861f22ed0ede1ce944a875f11c465d917305b50af601b9388843b0de4121420988e20c92026c04d200d06fe342821c809b01340df82092caa0af21d6c2231d410876116874b2989004e009821c8757004c8b243a980264a121d1c01326210e660098fb0872b004c279438f80264d5a1c0c01318b10dde009976c86e3004cb24436f802650621b5c0132ac90d5e009923c86a7004c9f043518026483a1a6c0130e450d0600994c0865f004c4194325802613a217cc01322f50ba6009848885b7004c224402180260082026c04d037e4a5c76641bf85d206fc16d812120090bd63b082f285d3403c0df82e90ec24014179d3e904265d0a176c88105fd0ba680282db037e004c8079003023e11449de839b202204ec7d6916d05790b9e0098dd685c755cca0e41bf837e3d0216dc1bf20023d048028d712e8506fe0df914883b7126c2c98d3c837f076c05581be83b7076c800426984d211e20edc1db200d0b3e39c854b2e2218ea14fd1d30a9652120edc01303b6114c31294c1057909de2a5972a84df0c149504253a3a6227a107c57b2e0211e2104c04104dd076e6c890108393083c1c681c8837f013476641ab84564d3c5a14119802608249f0914a809b046413b8255200e00ec6dc8dbd02920b3c7a094b728ea560c20381bf03b6013208cc2cf0b960a7c13b8255200e00ec22c83e100a236e46de8f41004a02c412987df2576084c99082e320220b6c807821b2ede134c9659003062207540d58fad023213d2171c2cf1e82401c6de85cb1b7209dc12a8025039b00ec22c81cd297d0b3ea3e8276857b4284805400b80760f8448184072b0e091445081bb05d6002c0ee85690fba20c214fc29f200d0a6e22c834729d6240c8b484072b0e158c36888a303761fc4a5582eb2ac109de13b90008507137ca52427d816e452213bd00704fa3d048038277053e0a0c22c900f12061844450889f23be2224a7684a7093a482c26f900a8507401c481889f111209dc14f90110026112c807962b1ab64a2480582130aee5304307947a84ef400415e829b200e0af413b958105064e9c7a5427784ee240c14196d31e890af680386af053e36fc08dd2d5093a4a2474b811a85530d1ca7586d1271d0a7eb749004853700947a042839ae251c213ecd7128e509de01280271e8909be80894b70291099e1498346849f004c2278dd3247a138c270926f25fe1282104c4712489071e0e385e1234507ce0098de683a31d5462982131b75072e9a291f8838704a4003938883831b9494f41b59ab613940cdc013017e00c4097943b02d64c2c9ab4173a9360d4cb4041418f1e1e4c577412d8a1605341d140dba91a5dda067c4b328c90336009943d1bae467a04bc2f328ad025600981cb03a2008203ec01325665a343c1407b88b23352036c13726f6586a030c015236a4bb2026cdb528fe52f407383791085007eb5790c9003b076482d401984220d441054013802600640268095088a10dc1f183e707ca0b9c1d487c7084617d4325801f0a1612d400e96cb21cd007600f804d012a004c1d487c7088a1ec421e801907c60f9421185e90cea150c1ee801d094e43a48708a470a2a5c0a00fc04d012a004c1d487c700320f8c3e5826712b215642af902d13e205ec4ba401d809a025400983a90f6210f41f283e7003a5b0c91c84b4803b004c1d4804d012a1f1c50d40138032111421b83e307ca007406d8013003e192c2ef8422803f004c00e804d012a0fa41f286830d1a1702009c0db003e007400c804d012a004c26887d88027007400c804d012a1344009801904ce255c51e801f01b6013404a87d10da6132450c401f803a013404a87550032099c00e804d012a53cc00f868d0259007e1788445086e19441ab84f0803b006400e852b009a0f8c00e807b00260f9400f89ab04fe018485790b108b211e444f88891c350186030801d009a0254221843700da1f34282406d802628f40308a3f0d8a01ec00e801f135609fc00c82e31336013404a878913de09644de806d040219c44ed8697064a0dac2e581412c1501b600989ef147e28f400c82e313360bb402680950f120f8c1f28a4106e2099c4ab897302f60cf41d58877290623d4b068a3080c30074009801f135628f400c82e313360bb402680950f120b3c3d487c30f8228c45208a252c1a23ec43d897313de0dc402680950f1205fc67e83af05f2096410089bc803f) (q (ReplayFast.packedGroup 6 0x9dc0a4800b02e605bc35784590aa611dc44f9155111204c485094512c36315470d80bb0286128c2d192c727a238647e182f32c3904c6005855308b211dc44f915511424aec0b9833721425144b0d81430b063b8477481311d790bce18c84ed09324cc497f8af282e711642a98477113e4554a28961b028601569198fb88017052413b82550802013415b800b00aa428422294730426428410d9265004a09547038e091c0a41ac0b982f3213902ee77493d121350156200804d0292428493292971dd1002e13b81490802013412a805520fa1a3c850907909be156ca2d906503e642041cd8ee3004a2414005813b0176596c7dc439b815e552202ac39b1be237b40a4827704aa3a641e190a120f20f4c771802502e641fc344805487a709dc05785ae873737c46f68df304ee09543ef8ee3015e428483c82f5863e16ba02ac62508e2387c0ea805485e7092492042a9893a374213bc05d05523d4c15483d307c20e6c20082f305ea1d548299063027a04ec0268fb5232248cc82d814304ed0f861e982a920be5d0c59f82130736010422c83e1282e240ca63862f1142227c11a886122aa5d44a28811d1f69164e2af970485530aa402e8d911ec610041ee8903113e222462a84a322aa51440a1805d25be14ca2bfc28310fa31f40ad84b8855336441e9845900524de422c8903113e455444491591c3608dc15443d380ba0f4c2bf8f52880b10147da457f8afe0f4c20085930b2e416c76f8ffb0b3f499402645978b260f4c4468ede8b27160c2bfc3d320a914d62d688e70c2618d21e9c53507a6364483f43d38b2614d46c883d2888b4e9c932909a87a7052470e8e210afe429c2229473042a0f4c838457f8afe4a5c77745938a6a01746c88f628ac722342b14583a52e05222bfc4590adf00949bc4535829214d494b856f0afe14d494b90a10c5a1164200907909be160c02682ad027a04dc8328585a9ce3ee22c1c535252e428483c858188e20b7626f855b05b915fe29a840107ba4a5c02e8459214211e47be962d113d102e238804122aa22240519451046a050c33c840b25bd14d629a90552142158e312913d20b514d62b185348adf41f4850856d85ce41e22b1c5631dc6158c8508625227a3ba229ac5350896017485083fb1eb913b6210957509da553497f456992261dba2b1c02508b2560c48193e3113e095c687454184320ab229ac05d1ead14ce8508f5c895f16c457944a18e8a1412245c505092a568a213d28b2cd90f9e77792df1dd10736247806929a905cea5c81cc80bb12bc02e40aba4664a6405f84e51ab64524229803125de55fc0c5819301aa05cc985932500420b04027405d88a600c4a1480ab00ba031e8a48051016d017602e83e7018e122c850842689170a8c01892e91ab6084c229855b23e249942508735259242e2213c05d00624ba482d40c7806202ac974805d018e14ca1f3c453006250a405583e7084e497c02e90b725aa10040288540884f0214200916907b90f9e055805d24be00c49748fd1084e42dc93283e6884f00c402e925f25d2031c1f3d3632195031e013966d091e031caae40aba2920f9c055853500ba10040268903113e52547da43e7891614d421383e725aa10042a0c08507ba172c2154537a292114c018942e87cf100402683e71d81109e92f8d5b2292021420083eb016e09fc1ee85cb0af6109c1ed8cf68917100429a804d00ba497c8a4848b01560f9c7e8448ba4be122a29ac03125de4ba476f805d80ba12be91981431b69017629a803b00a2017412a914908b2100405b85371206531c450889f047a477c8aa888928a253b40a184a300a2356c109856325aa127494484af08564d742bb81db0b1617c431d87352db222b42a0926e8ac73ee483f8c1d25be41e229bc53500a2452412a80b700ba497c83e92651f864d8c84d45358a6e14d422c8479113e4554200804d2c3622848ef8041298e08f402e8fb906e63f14257913c8a6b017402094c7047a116423c889f22aa51440a1888918aa128c977853524ca4b7c783453780ba497c29b8401009a0f9c7e14537a5de3c1493285631e410176b74856908024bbc026925f22920fac12a8d5b0426114c018808507ba172c2b684e5036a5a6c05f929926160d4c2118201091e008434b853700ba016c6488259163115b69778459080211e444f9155009a01046c8961b06e610f47e2456988a636444818eef113e18948aa834128a23ba40a1814f24663af22b1d3631d910b86018906d22924b5424e9289023601cc17080d88a8332ec710453da0b60b9c83043ef87de3f4229bc45908f22284453889f29d62204426888900020fb49cd82628a6b42847744533a142416a298c3d7076e2ac2297c2d705a2058c910452b8896110a287c5590d3114060a196b487bb0f7402684fd8aa65cac279c143028a5ad2278d2331e7513a69198f2e89a748cc79e431389ca0c4a268cac3158e1a342b044c78aee12aa262c5570a9a3e8a255c61f044e30221eec4ab07b912be3078d5b093a4a245d082130c7112ae026843d00825af42a9972b028a06d47df44a188e2137c90f84530682188c2c394a6889318649be444389be0d5a21ec45307f718941a043dd809a110c1ee83fb087a51f4224443d9ab64a2410992bc87f701341ee907f247e227c8aa961b094a3f121eec453087a) (ReplayFast.packedGroup 6 0x1a14b09803b04aa0b5420082430016114425782dd008218641a08f93038e305c7a343c98a9e5a6216ec03b04aa0b54200824305ba002c83483c9027a40221e4c03b26be010416e84af0c32114427282db08ae0d04005908f20ee4024014890085bb00ec12a82d50802090c0efc4af038f00ec12a82d508021394806957f08a21a1430c8249044650749c981df246a163c2c481af062e0b7437c81c705b20f2414544af8076095416a8401048600ec20084ae85ab2ec416a44af88a21a1430c939d2a1609242d582230b1e16240f984af246912ee00585ad1f2512bebb782dd04925e0c0e3828a807700ec92f84fc81c3123c1f340cd829a038201dc03b0b2e10dc17384af019a100428e84e52afe403425d802d021a59bc96b92330846169cb1b8193166914760058401054a14742d68e81077243b22d6c0410b5914761528fdf1b5e0ee2066c0cd0016084c10a908f20d247343b08e491115033601484510c323594a9c87e1279e1fd42e1848f0aee08d48aa888909ca141c00c81df28a2386c06681430b46301c33b801b0c8a5892257c00b27a217148768461094e010431593d1121243b472b802d021a31f49ac90f50a8e14747ef84e52d364fb418c86c1237212ba28ed0ed2a7e13649c488b70a39171600580290c321a040eb93cf14ba08d420085ab005a043463e84b50b8916ae340843f2a6a16aa2e2cd650fea222400591cd2a721f8470d8e81091e15dc2d18af31b3d170e02087f522aa002c2e041d7842608540eb45c19f7a4e2484745ab8d02114430c83570cf23c7ca0f45a780161004211938321d910de00582e70b56423a204c561156d0ee6017810d18fa127494484b50771075e14e90688077165c0058ee708a2002c30c843703ae00ec0a492b706821fb4b13908e83af00ec228800b0c3218ac32b85cb0d023cd483482151aca4e2cbbd95390fea1fe40eb86d111121fc49c795610986102221bc401086e169a2d8c1e916f516b6bb093888b5733c480445a999e240622d3c00b20ed165e00590588b0310ac6a4450f8a1e3aa22bfc7ab2985158ea1a82da8a7b41a41db96fb203114ee77396af20b1143eb578f5289fb002c7ad44ed8426591a274c10d18f9128e086857e891308547214449828613a2222c0bf00410f9e228967a87a72b0c2878ac6869b10ac05c8ac680bb52349c4401988a21a0c224400b8016017400c84fc80171004005804c85eb4b44a468c1c8017017400c800b1ec642842c08f5c80174ef400542f38c3e0bca03ed1b100fa19d2179c2272ad1054e2af806924c504d643e82830286128c7af945080330064012800b2b0224145d784010b9604d44468153048611120a9c019001652e40129581026a22340a99060826b100400585cb0032014421582f31ff6223402681350496160496a9078826b0bcc00c802500165604a39845920be5c8409a42f38802002c2e5801900a210ac01295812972418496a83d2826b158c316407b815e0bd200cd0a10032002c09a85cb080201ec0a9824388a21864342824904464e74b1292351d421b7cb1e81b305b9054e00593bd08b2100484e84df044607cc855847d297a51fc44f823509464554b9f9451019a050c29d855b009a586c073d2331f8901ee1a690a1003201ec1799655213501ee850800b277a0064125834d2ca64aec0208255120636d4a63807b113e050c1bc85a722aa090c423882101ce586c0a984df0c4a44f48c78fb882a73ba4244907881cf002ca3f84a30082531c6da837901ce050c85093bd00321004026815325be0f9c71380af20d60f0c99c434d80164ef485080190496010422c8401213a3bbc83f8903113e45541a694870b3d0d368518fc480330064850800b277a0d3429e444585ce416a1a6c00b1206227c8aa9451028651fc25194bd046a42849de804108b210041a682e70016240c45387e3088a084c10a82571d4241ac84f84ab0dfe4a72222ce090c56324c22c9687055a41e491991c51f7e0dce09d906a869b427426f837304260854b9f90710622516c1a68fc486e738843158c932d0e41fc24e84ed25110066850800b277a116400c905f20c2416c3129721227a415200cd0a100164ef402085cb08b2100448194bd00f6228444f82350b464aec8aa94510286111400c82192efa426a00cc40108b2002c9de90a11206228495d889f22aa51440a18445008201ec2d194bd046a172cb43977d1dd2116400593e3004610049de890311424aec44f915528a2050c22294bd046a010484d90790c4a48cc24e83731f7e0134713810d20d6036406b801b00311116853909d2e42137c83f918f24ca11147e244ed8b1a367a244d0a31f7d1116a89804c86171d842268691078a0c2c8d6842929210f862af90de87bb3ee48c8907887a741fc09090a6877316542c690a4873708d4ba88fb8869b521c02642f3849641f216ec2492ede0d34bb8429b8d0a092411192cb2ede0a3cb1e83b9079e137433b84710e5a1e0a13bd0d90a0d002e1cd805d001609dc7b1847108020b741ee427784ee0bcc1e9802704aa122414d43d380ba002c7ab839b080249941ee439b80ba002c7ae888d05e7017400582771d52052420083dd21423d740f780af1afa095415192b125f216ba133d17903d505ce2288266826309249c2400b84ee047c00540bba9ce41ba005c00b1ff6)))) (q (q (ReplayFast.packedGroup 6 0x50455e8aba875f2bc453d851915a90eb601491c286df1becb3c4331873e336a191cd251a421e4c66d42f595ea2d642678b628023497c008411baab6046a177d207180d0b9e82d956320a9090e0138da8811b00e4b5e403b97fe30545b8832906460cc46058c1f18920bc4177401980624812008c011007618ac00c88e32106380c7ad8ee708de00943048fbd0072090c3b082e7011a04dc804945b0b82200c08c91c520ed046693e9226811b380c04694e920ee046417c42e78fea45541b785c08487004400c8ee70072090c7ad90590076420c3048fbd004a41a470a87f522aa0b9c2e04243803200ec1d790828233084c54190d88033004401d861900323d6477281190b961a0412193a720e9090e22f802508a2047c79a85c327c5046601d801100323b940a48f59048656ec82b40198c56324c30c846f0032182408c8f2d00223aa41d78f5303ee02cc1d6868305ce3d9417a8f5c823311bc3158c930c32006423780110c3204641e88edf0812147c7718d4f0c56324c944858d0b2a49bc17c440988b6102228fc0292d0e0d1c10982150aee302477043d1802211bc3158c930b22147c1e88ee28a3f00443048ebd0b223b8409d94e90fea474c204c2e71dd104660a486090232147c17384088a3f052422d8479113e4554add84dd983a3ed21d6d6af15150dae82d821520d50466237836b0426164434284512ede04641d6436b88de18643428cbb0c56324c91387f522aa13746ed82350cf216ec1b544dd89ba18247dc8c1d0ad91376342846f08a218641f58439042648d49b4875b0aee167417f856b10fe19e48aa82351bb512f60a6813d07910dae23784510c324e549c6859524dd090e3158c930485006634085b50d3e46c430c86811976114416d836b1e3e00621d7c2e7075d1116b578c28881356ec82d430f88b60c3c23b43d1889a18643428cbb248a088cbb7939d0ac6452a1ddc45f22aa226428f954484bb0e4c12e426f872652a2008d25f002106fe7ca86ff1f3503ae2678a4e80230b9c13780eb002218240df8fbd1eb64e4484743af88de0eb61d685c884df06fc1379076871753641dd40eb837e03ac804429b904a208c4099155241909960a2814d1f7d06fe09882e704ca06fc00886090536114430c838b08be0ebc0a281372a1e12f42038c4c875f117c7db8fbf027a0534a87961e853709940df80110c1203ac7d684510c320a6c1c5c7610bc10a6e80590030276518ca74426585ce03ac008860902ca3d041328591016a3d740a6854d14ee29e4341856084cb3d747968f552c3e04e412941bf85ce00440df826504de182422f90791f720534b0f81372a1d09be2d58010837f0b9c008826505360044304862b192606fc137429b8c120a6c2d58f3102723dca14dc6090b563cc47be8f73028a15348e9882324ea0f247b383ad1f0909960758011284640120e0c02d088906fe00894d908de0124075844d2c46598420e858d2626099420881c1037e02d49ad9161264d004601d80112105080e8e795de802303ac026820308aa18ac649801127a21a0401d83d10aee163c2c483af20ea4214baf8294840700ec07580111eb24f4483a845f009a1a042e586190e02084c08f829d016a080a126c145029a3fb2101c04d0c32114469b82e707ae154c1db8408802300ec8418011026300ac9ec40118076117c00890571bf603ac0268f590912419c113829b23da41d2008c6850492088cbb79393002258f40d984dd0cee11c4408936f0716467c3a7857f0f5a34bc2e2828b00e201d45349619166903ae9c38203026253642cb86190c120934a2d876120ee3d6c7de908f021a17441098c091c9203ac401820b046a4f222e8c4c70fc10936098860908a2080c2cb9069049a41dc7ad90591f7a085409d8d6523961fd424791d32cce423a101c1310c121144a6c85970c3217443b085df04061786014845f2cbe5a0c1a34203a8b641e47dc814f040608d40868227095603ac10545dfa8b61824137876128b6117c23c88a1113e22048aa8f2d1eba4e24000822718cd09be7be8f310a8a13640a7847f1142227c409915527924e2411a8007044e09bc09445d1826211bc12685df0c121144a6c85970c3217442f0802908be1144b2f8347042653ac2bb8653091e043443845e19eaa052422f84791142229c44f8813116a45547a98f2d1eca0e7c37f85510f4a1cd48f88f5d23a613640a7938906624afa2efc06905f117467ab82e720f217448328fb9053e42022e8c0692019093609882e70c12536423785c90d0a00642af8755079e09343ec82c30db21c3a126c0af0d0a00642af8755079e09343ec816d0db2306c99b45cd842a5a1a14fc13b053d172634282232ede467c92245c58d0a0924111828e8b87415c10a9066853f117c14f41318076420c01d81310b2e3d6483a829b805200ec30c905708be59741a38213042a15dc6049066826302bc14d80af0261165e2cb85aba6824ed22cbc03b0b2e169e7348e6d086d165e6fd862b192610da28ed19509fb5ac40fa82c3096d0eee20e935b264e09948b0424d849a1ddc1dd8d28897b00647508577042612f2257c6a71d09025e0869289093a55ec04b80d8886f49941dc42dd8f262ef20efc80501b1071e0168e88813311541148098807700ec12a82d50802090c0e393df03be10da0e3c03b0c32) (q (ReplayFast.packedGroup 6 0x153c3c481d3042635943fd8827065641a414ed6f72d39074e1d2878903a641a41eb821518b9074e228876107ce0a7432681d30dca4eea101d6a7234a3ffa04fc22f00220264098845500324d2c834809f0ece0e843c484d3044611440088bfb2dee080a269c011269641a404f87670f122efc0668165044611445fd8b64813f0e842a78f99027a53a43fd88272d3a050c0a3809e88ab1e2400c8561013204c43c4854f002243cc3b3845520d20e8431744559cae1152195c56121bd0c0604c907685c71e243178d25072646bcaf993d706020a2a098c09900321e24008903f0ece11440989019269641a41eb853d19c61e149ba9769065504c600c80990f12004481f87670a8e088c22886268133026409882e304aa152c00c8789097b158431a851a826304c43b380190132152c3c480110ac212f2233c8a7113e237c44c8466897b1e2411e8c96826300641718099002209543c484bd07ae409c1cf8ab9026202da198c331204d0b8e04c82550032152c3c485610b2d026600c82e309a6497c04c44bd8ac218d204cc78900223dc43b380991e8602d425e44d3845e0b8c00c84d28133152c3c480988c4f004431344d384461e242a5801109a61d9c228862689a7116c2a58f4f08f65af40a688a9007220a475c862d1ef20e841e48187027203e42698f3d005a473c9dc420397f2080c671463588a22c72316cd9508a9146e1eb83b719b51156116851a85c7006417184550ece114422d854b0f12004423d88a125763594109862797f63a6a30ec22d005211ec45088810c39115600c845505c512f60a68fda88ab116c2a5801900224d2c802847b113e22a444c88290ece1e2430b84bd1faa5a6ca1e8e9a85c7152c008845508b6152c171461dad1657948d642e38052016410982e288ab116c8188e6108f65af40a6950f000204f402c90d70426146a1eac4bd027a5a22195d1af057e189c195436ba69641a21a2cbfb18ed0b9e1a283390f4102663178d25072646bc32a93d680c7004483f4019a4be006404c806305ce08f49a59069073e3d6c177c2150c690b9e00c907685235bdc316406380c6006482c40998c2a006617380110522026484e93df20d60e7ca5f823d114e2134b6f801885cf018c82d809985220dac04c934b25de116c2a5823d05ce11ec453889f109a45549d793c902860f541cf82611d7a084c17743d5a5de3afc11482ee85cf528c99d409980c60a4404c92ef1dbe009c1ea82e68133018c3c4829125de0dac3b3854b08aa004477986091f9208a404c861d240e18e60c98c0686d70a4400892ef08b641fc777802707aa0d1a148c2911eba018c1488011213a416c11e9079269641ac1b5839f0c6b212c6b2462f9a4a5bbc66d461d9a4a46bcb4042918022018c148845b0a961874317823d08f6227c8aa93af27921402317c45b0a9611ec44f9155114e237c45092bb08a208f48b7926d25fa0004109860f053a193cab98a0c8c3b0a443b3845b0a9611443c490551ea600a402c847b0426227c5fd889915da349430b81930c2748cc7da42918a9641847b1907f0052016410982152cea41c2031c063015a0262031c06305223d6a149c143029e134a148c01100c611443c48f571ec63d743b3854b05220a4c30990a11a0a107c7ac42939d52009c1498d5485233d742a580111ec61d9c6be861b1eaa11443c4861d02924b4468288a7085a0c7c37f88b5177a338c19e879e80c70a4444e80628c5b2ff4913461984462fea031c0110f12114430e8063212a423c0a487670dfe34e48c0939c852341dc031c0630b96047c83c80110c360a442a5957720fe1d9c30c406380221144031862d0052427414996768c5b114437592d080c741e414880628c3b5da43bf91af1c2d0a46148907e80c7018c83c461b8f121d84b09822d07865a54bb493990e35018e031907f0ece116c2a58619a0ca3b8c01281e188f2482402c88a7068a0ce40f0406388a21e243b096132d1608b41e1976900c61b6438d42918ece02bc1488aec8c2b004484a4613adde57cc999460da35e3492148c0af0f125bbc3bf91af2be64ccc35483d123aa0a42304cc1d116e185a302d06b0ece41c2301d0fb1e0e30747f345fd816617e60fb853b15151466226801107a21c6c05987852ed21dfc16682bf0c961adc395937303ea4e94239841d2d6244fc68543299a4a2fbc28c8d16864f0c9c5bf8c510652315a193c327067e0cb4650432797360c9c5ca45f798e61e4c62e45f5872a17c619185f10f3a1e5469c45f18646338c3c88cde8bdf0ce41968cb685bb2ee416e8b9e8bdb2a2c55c8259154117a63c2877f057e1aa438545e5886a50821c2c3852985178621f94808bbf5abc777451ba80a2a32273c4e72815116622c924a869f0d3cbc143c18dce0f02233c4670a3504562bd81148bb7112c2ed45d180223842153c0112745063e27082a681d3063c07443ab96d60eaa2e4c41b252117161fa8dd88b57412cb964197883a065a1c7c38f02d9167601395888b2f02d456c4591809a40d2195c39f0655163e7c5811f21c916262a290b28aff3594045813b1fd115b6066902d028a3f822b1cbf517e61e2c5f844099a421024691451f95d22bb43c58aea89633494691878f19b510263c58d2486772984535833b14b50f465758ae90f322ae2195ccb7194e0cac67041418962) (ReplayFast.packedGroup 6 0x426a0b8c14524e9019e025832b2016019c05b96d082970f6c0fb837d187d019e0a5832b211e012c1b983db0aa60df468e8561065231bc5d9822520d60e7466e833325561f145fb8d3302e20d0c5a6806719650df62bd907886e7012c0a4432ba11e052c025832a868b07dc00e8a8a86570cac19fc033016e4b9a00ec01d1dd10cae22781bd03750736b578d448297426c0a5908f00960732134d4132e1d07367ae8219039a093eb209078839b410cb9890f68297423c0a5804b039a09a42a9824e84d3410cadd8ed4849f117c19541cd9e923e74a938eb28297423c02581cd0376107405a844b0296246a0e6c1bb08de012420e84150b7600bc22581ca838b127c24b83a28097416c127804b211e09a489990f90abe07149778f21100e56e4aae81cd2261071622f8f9f00524f8ca7581c505bb123c6e8906e84d3423c025826925de06ec16e8ee92b72427216ec45308de08bc84f4269a11e093c025826901660b747d18f7d1d66157c22f8375004e2b6426694ea85bb0864b2f84391e0509a616e94d904d10b8e0868e3484d33d7410c8268849f423c00582e3211e002c025833f263a4bbc73891151ce63c3401c956f049e444a19fd08f252e002c98e8f891e1a009493f93788663106c2da846f22520d52195d1e7004a3ba2191c36d03aa08f410c88d10aee181c2d1972511b6238495d880b24d9012e82d909b211e0c8c025827d06525364134d09d08be381413480a48653084c63643238376423a180c23d2e490bf62db96da8097416c025909a85c74c748884177a9de53640a5c5c52c45012e847804b016a0b7417181771e923df40a58eb282ef0864b2f902d02ee3c0a171c41f158d0b7600590e308b23e2414ec02926f1012e84780b50016012c16e829d08362b1a16ec44b005e1084a7783f90b8a4212025c00b08960b74171841b117239f4006804b28b20fe2171c00b009a3e246c28f0c85bb5364842429da2263e2478682192b6906ee0059084807b0864308823d08d623441b6916f23fe485c9d795c10cbe06ec6ef803d06fa4db2127c55f03b6112c6e9824f00d2122c981427b88de08be03483568407202c2b941e3805208646f2955083a707dc29d8c4a8133021c9d3809882371134b3085c52e35026608d808703a602640f186490a7d078e01984f907fd02660e987890ac2074c0088789023646bc04c876704f502660e9800b00221e2408d808703c602643ad84f90e125c6c98391168133078c0088789023602643ad8709260e07dc86785df1515078e0e980110f12046c8d78087033a078c3ad84f90e123234b8d863f08e617d20f1c0990165074e008854b02621d9c3c4811b0132074c3b0851b07ae0cc480f41d38022152c56c8789023646bc043875b0e1217c40c88d53065220546d6411b810e074c08d41858016415a08dc54b0f1200440c285610022021c2a581850f12080c019936103c61bdc08d42038022021c2a58099030a1e2411781e32dde14620f1c71b033a147a0c2c7891a4604c40c2878b187234820e9c61f1b2d0266043935f01321e240e985610a96078c69086ff0291078e3ad87890e11074e00880870132152c3c485610f1204c40c2876508120bf40f182028133021c9af80990ece152c0e9422f810e11343c480112c6e4604bbc91e10e124d8464685e507ee0b0c16086ad001a10ac25b8571083104c63c48d252dde46bc09841d38f1200440e9822f235e09ee576819916a61d6c27c87091a2a133c69c422f8022074c043844d0f1209ec30c822e84f758dc5d09778845f2bb40ce871a83a71e24171860d03c506163c481d281330614111809883c71e2456c827b03a712c4098c5e927ad026604380990a9611343c48011026208bc3ad829d0e124c1c0c9878917f606740e982dd20e217bc19c833f03c6329a14ec44d0f122fec117875b18d6349414e8d53195a2eac19f8604853b1e243848322845f1134b394131810e4d7c0a440998132021c2268789002208b45fd854b0ac204c2101cd2b233a165432641d38f1217dc1a24185a6be021a04cc0110c35021e04c908f030a021c3c48019013e155c25e418581320064805409f810e026400c8789013e40e486083a526960f5c0c2409f810e027c00c878926960f5c1db8185816a2ae20b9c13d24d5027e00c8087013200447a49047203640b46b89722810f08bc04c8019013e40e47c9934b20d60e840b98555010e43b20b9c099013e3e4c876801920724d2c835813d29d21fec4138ff118f6051481c409f813200643c48011013e05cc2ab832b20d60e840e98203030a04f405f8d9d2466050c2bb845d20d60e842ab9237115220a40c380f921fa3acc01691cf276d061604c8173013e1e2400c832b20d6155c1d09237115220a4b7b8184840741ac7d08087805204f404382030ff5074e1d085571efa48dc4548829053905ce04c801900223d24823902d005211740b9409f81320064008809f269641ac0e98301027a04e479b4301a0d60e849358f370aae05146e4923683a70e842ab8f7d246e22a4414856d2d3904c611687612d2611443c484ff0812148c258409f9e92411c8168fad08ba1544014861d06e6482204cd25f01320064098809f0602074c9a58789076e1d9c2a780110ac218ba0e9c01103a63e62101c8270539074e00890c704063fdc1d28e8d1d16))) (q (ReplayFast.packedGroup 6 0x4bbc0338c6f0466374424780931eb50d169d9933a81b7036c23f43338cfa04a2194c46f2db90c6eb8396bc84070f7c101933a85e3002c7bd42c1801641d2154c00320ed04ae22d854523ce0094771409588b600a49d8406982564d52001c095000601a40edc00b21110256a11809500063a1c034801d03b60cfc20d8c37089e352c24a82a91ad60e8c79442a98662106c2a28cef08fe157c44f91550581076e04a800300d2007413e854503b63ca42af82a883b711fc45187f1114e1f8c24e81f7288e0aa402b855f03b644da160d33b22710aa60fb94471875076e69e8c330aee133c2ec4095a8460252060c44b2c46125420e91f90dca4d04237841124f1025698e8095000602e40604095a63a01a4001801d0a8a07dca238095215107362af8ad8829759a490a40c183ee511c545403ba26e3ea4add8f28800700ec94b8069003a073401d800325de0134b0f889f1132229c42688a123be002c2a686af08b60dec8a48d5b2836129494492d5093a084c00d80c10aee308403980d9029618ecaee86e70566158439a82c5057e0bc495687d125461d9411a96ed254e3f5a0e6d4230077000c034801d007607340ed804d2c3e22a4414800b0a9a00ccadf90672d5a097e2528fba83b7116c2a2847b1142477c005853f0426076c019844f251215dc2c5863b0e6a4b541fa825f0a0e157c7378e7924dd073631482a9009a002c0e68ee4855315dc227845b0a7e084c0fb800b0a8a11ec27788a123be18ec39a82a91e263c442af92c28553002cb578c3b0abe423212fc53f04260fd423c88d3029500ee01d833f000508160b28a78833312740a5cd3d25c2140a01dd31d0006113c034801d08b607dc2a2847b1142229c44f91df109a237c8aa803b2d5e3bc42af827b144e177cb81812ba3fe145c9d7403b86f614fc1098033089e30ec5b8826304be157c11a907300764b5419e8207040a04acb6d90aa812b157c61d400380d2000c0a5810a800702541548069003a116c005814b009a1534b0f91e71142000c409940902ef428c7dd414b812a0aa4024841d016a4d6c1c583730b8a465418d96608217002c7ac4095803a01a4850801d00d20aa41608f590582042c47f8f65012a052c021410b812a53641608545083a116c23d88a7109a0ca40858cef033205dc1b9843526d6199a194c41d2d6233bc0ea825f047a157c7d5431b886a104a160c21900160b042a2908d0abe1274b9a8c6a85834c7404a42a980d20aa400582c11eb202e498e81f70a1e2a2a160c069055202e410c8a97003a116c160854508f6479c4508003102608cc766954f28123af2181d05d24650aa61548f6500d20aa400e845b0ade3bc2118c35904610aa6034801d0552002c7ac8303083602cc563430383ee143c2af854518750aa62a2855f043231ac15482328583116c2b7426f8a8a33ba100c73504dd07ee0248487090a0c0c01041d38abe0f1c0218dd12b9606a2034c069212502a60fd878680d30d14034853b03ee0ca405482c1089e00cca038bff081e0dec834803b0402081c1028c0306660c6c0e98c37025635a484a431b97fe35a4614812b2259074e1a28c21065201a429d81f701520b04227940717fe00741bd90690076081c10082050066157c2048c2902560fd49ba94ad03a60c6c2898bc486673c7411e83331e35103e8938f17269209ec89242c1868a01a42fe40a9868a01a429d858080d30d140348095883a012401781bd086a104c90a8815012a02a424283f72ae902a689f84fc80d30ca4a918329068a0074033840f2a0e02a41199097078e112c646855f021e010c9e0849b0fae1c3c223926f00d236ac16085c70ae9010e2af87590085103e96a8329068a0fd41fb84b500ce007405482331ba2425a054c0a918d10d3688484a7168a346c2678d0c86530d348a48329016d10260fb853b18750ca61a6844f068a06f41a6801d093a34f42bb844f065210242c885ad239a3eb444584e523be598a204ccf121050ffe0b28bee869b0d141a680b90bf10ff607f80f4869b508c1a64373ac4610d4017841d07fa0e2c8c9434d868a0dcc1a643f78d5a53c21b9c3731eb50f9e2eb93c286e700741b9854920110dce00e90092106129c9b390a31f790d1694b8345089e0dcc20d8c371a960cfc19884950a7e084c1f383f726923a3474583a322590fde20d81d50c16425c6ff83a287cf3c746b08d5f0747157c2e484a125fd0dce00e8373210616b4b378fbc86e70d1494b801d06e6420c054900908c258ac2a4888f11661294a7b8fbc86fb56fc83443739e3a35847858d5f1da6076c944849d094a162c761926f09d64c8cb6c4345a63a4a5c00e8ee721063d6cb1493168687011c0229210829710840a596b1068646543338d0b086a1774a774343805e588c1fe8435265648520a5c049084230bc2f58b8129dd02a6253908280cf08647ad404b88be5c8200ed05b0096423c03380a9003a44bc87c82431e41007605480670096052400e814a8153426c0548067009607dc0a4801d185210ac6148033089e0dec835821700762ffc1038201040a300c095823d213904ae23791870cf619e413c840f02560082199c069230d02a6033804b029202cc1a2406780ce012c1998343213602a413490788687426c0258333049f05241278f5c8667423c02581bb0657112c0de406780ce) (q (ReplayFast.packedGroup 6 0xc02d8013003a031400584530152034408785450689043e30191552d8d034613d90748153157c0058f011d8209ec26c80d11e0d029606292530006004c84080c508a6157cb4087350076000c02d801300160e9c05282c104f6157c27291490062463c0c58191015210b422240a59ab23c04052827b1e0d03160098003018a3d5a068c545144e5c0a062c003002600ec00e805b0255030e2af8759078e0694bb587d5072205b205dc84d11be455401e405b80b600acadf803b0016016c97784530026000c00e80bb02ca15b45b080c3018a4bbc22d854508f6227c454915510524ebc8188fe724ea435a062c62529b211bc8c383db09ae2fdc2d5854d2c3e0eec44f40c3809a434409c8fdc81770b9402dc03b0026000c00e80ed00b61abc05a8151152e0c7405d811709ca4c2cad7831129ca299c55580c5018605ac1688369071a0c1c93492a310da1d34361890b16b62baa05dc1650ada29e204ac3172b5d016e005809500b602ec84080718abe37443ac83c700861b6c3ea937506c2034417b81a307225824a59870f09c64f0421a866720e9016e04a800b017642042af8dd10eb20f1c021810f0db61f3c3ea877700b647cc38794d920e9016e0d281a31836016c08980712d5103b610c8f568177553c04ac233074e1514635855f210101f69ed87f51c4d00ee1548013812a00ec05b9149012a00ec0768013003a01f476c8eb727223b2427293911d92153422d91eb042a02ea03ec0392d7a403a01dc0ed00260254005801d007607a422982251e524464adc807d22710896076801d002602540f4855f1dda116c013847929d6227c24791552c42084660e8fc283d300740768013012a00ec2e5800b016607a479491192b7244e42da8807004e0fc4aae86d12b721674b708ae483d302cc2c9403b88b600ec0f48f29048644da0f4c45303b63bb401395b91b5209ec89a403b807602cc0e9906f03d2036c1218eb683d317347d240dbad0e00a410a82dd29d50256112801d01da004c04a80db083e08440da81e88423107c05a8ac681b700740768013012a002c22d804d0a9a053406d821108ee5af4450889f000e06d4409889906323fba18bc7f729c90896076801d0026000c1ed8095062e089218cc4d905360cccb76431788b6076c2a2847b113e403c0a680db214e11bc0da8fc30c4a13641dd42798a9a036a112c0b515c2412c2b2854d272200a47e1805909ca539c2404095812a42a2108c00b1f1a41ecb994095a5de116c7b080292d0e53acbb384808027025400e80ed002609f4005845308b60844112908d00fa3bc4adc90aa80fb11bc2da862500f90896a0990fd1de1084600e800301da0254009821108a6116c2af8225062e37443ac83c7091e5a043ea8d5b04f20d8406882c903450c5e229845b07be4524018827b0316151423a889f22aa09bcadc8c1d1f8909be75e96b31ddd062e2af84e5287648cc0c8818b26ee1c1c9dc4225884a09ba108c3db282609a405b855f0a8a3472009c013012a4bbc2b080ed003a404c108854d029a0ffa108c2e50129004e00e80ed012a0844b5e8001044a12a4108814d25b64bbc3578317083e004c0b28be4862f587c45488290a9a002cb7382e5a5de06d215ac00b21150896a09829484234b6c97786af0056116c026854508f6227c8aa82e50292107c0f48b43044a004a0f4c165019a2f92009c41f009200ac97784e516864c2c0108013102a031433393d51a16110437c85b303d2585c10891cf070107a6a6c8319062e4dd436081e90e0a1d4471a82b50fa10b9622d916b000204fe0da80cd0141025600e80ed027e025405a81511e82053453c954f02c90a5e20f826e852300049c4413f81da007409f80b302a20a441a8855f078e0694bb581a902da19ccb9485ec852302ccaa78151846623fc54b413f85220d446e8848f078e157c18e845b069605bc22d814302a2053c2a281a3034a11ec5d58cdb00e203448ca889f027e30ec6568d1722aa206c12c82e5052e1bccaf080a2852308cc47f837311fe157c148435186a20dceb998f6486a308647b242c982860d2a148c54518d503b6849801d05920d4405b9149016e0dcc03380b70522053422a95af074603b4a7243a382d6397cb9483a288ab41a4119839d151e4aac536429180ce3b4c1488f4686a3007400182c906a10a6e23484d902720a6a1a8c35100561154066816508c20df214dc29b24e911865b0900902723ef222ac1b506a10e8e1c685ec85af473ca1d816b038f0b5c0e34351816a0dcc1d180b509ca0d4420f8415805a463ca1d8d8086a3019c1a8440fa31e50ecb5c816a8747019c05a83db28260dcc54a954f04650dce0b280cd14f10d468048f5b112e420a164d09706e600741d184530abe3b9c01c82c904f642543088203047a564426b85150a2e1434a6a8bef2306345a164d0830b5a02ac7de404f85960b240278350874700741b98f5b00ce02cc234855f0052022495d92f31dcd0dce00e92ef06e63e6c7478e91005255443fe87f5109a237c8aa8889007a44b4b20912729b2473488743438abe4bec1a192b086e74bbc7ad92ef06e60e8ca6c802900ce02242048233083e318a204c7fd11be157c3ac83c70faa1d948ff909487474bbc00e8f5b25de00a403380890fea22248e6908287170f6c1198c6e86e7000c049d41307b6) (ReplayFast.packedGroup 6 0x15ec10783ed0e6a075a0c8c23318c6107c1c594131ead055e0ab8217027608cc5bf4157a3223cb410b855d021a142c1198c6b16361334a9c83dc8147085c049800b00e249fc0518d8308f2066445088a7113e3e3c8ef884d11be0bf2051c071012646440058217014649fc09d854081473f74b2f8f3281274bbc82c8f5b012601c40ab945b09be41a480680a282af024c008807128b611448348215032a44b411e815727a2449c8b8910f08da4854b308191059a4dca0abc011225a08f4b428156832b137c8064093a0b2024c7ad4191a42a57245c340a3827646447fc4093a12e424c038819503a20864051819106da0754016810d1c6a5ac4049907683233744184848f089654e487940a3843241a4100813b040a184411e846b0322028c000955105721ff419e8a80840b46447fb420183a208642ae808b0ffa235442688df040a08f4a2491ff04020982102c46d09be1de4745804908da0dbca1190f327ca4494067866683a3074483483c7043215743ac83090faa112c3b2810d2bce050c102846b23fe237ca7d4205843243cc2048d6483d354e40ebc48f0a05074e26f81592cb65a04077976483a308640e8813b24ca46440c541d18432157404587f522aa22240e884df03a6498c08b41d398aa54e426184bf25d507463fa91550ffa237c42681d0822f43cc08b90e083a344347338e6b00790656849807103a241a4038819911de074c0ca87fd1c4e508c7ef419580e206640e9821911de1dd42ae83e508e2213483b80491e1e06520e9c3eb29b2024a0e8c3c70eb24ca20ccc02d09450656a6c862501a651e411a825102265ac40ea825d29a5064611e8215100620248ef884d28920cf4130418b9fee3fac0d68fde82af43d488781951f35034e31280d3249101c6009938700e104ce086813280e301c400981570c56324c0059289021a1274a1183b901b20b1437a8e790086515a0b5ca5315a613242618ae90c022b320abc01300e24a24086849d284652642ca843701b20b1437a8e9300860aca099c44d27a21074b1196612d62012424c858d2282105c54282d30a3901c60388f5300e2004c008813302ae3e0c7be854508fe08f444f915527925514b7b8f3082af01c40998013002231c47b28f5d0a8a11dc45088810eaa157c28192c12549051e247834a82673d6c038c1330026051c83c80112a7a227c840800b08a2157c3aa968100e23ee49ed9064828f004c0a3909f0abe117c0e841478026116c2a2973308ee084c4508e490ec21d5424641338026425c0a390b10abe11443aa96811f9a140c099848f04260eb409d836a828f41dc30f937f03ae5c72095d1e5297d04a67fb93db223d045e90b90b0821f053c7e640c1a9d21fd48aa91d31f9a3fac90b8ff6814b518404540138006004c82f405b811a431200ec48f081d004e00980a500b6000c00e80c1021e09f4a11800b029a00ccadf9053094a05947e5813916c1043e2a282d5067e3714026844f2c4659849a08495093615dc93c901f280e13ba060c5a92176508c19f40a58006029400e801300b603048008545036a05947e484d9029a587cb5e830f1142227c003800916c2204ca8d810e814b0074001801300b6030480080a504fa0f7c2a2814d015206d40b28117083e2f9208bc14d1f9e587cb5e84d91142227c0039703061e204c8e9810f825204e433e40c1814a406485880c301823bd2061c02727f9030680c90b1029a0f7c01581b51f9a059426c80c129b2431c308857327a62064003812502720df2060c37d2162430c2bd813901730f6c5af40a5830a029426c81b51f99029680c944f2175016e009800320c6007482c805b0abe116c2a284771142477c29f82130331016e00e800320c6004c82c805b014a1624779845b08ee227c8aa8c1d1bee5bdc7e440a59dbe416422d85091142227c44091552aba123c26e855f2c41016e97780138006007402d845b014a004c7a1854d01723aac23b889f22aa590a05cc2d500163da405c80c11ecd02e60058f691e8602d456380a9083e3db2009c0a5003a016c0098003018602e408b9001029a043a08bc54508b6045ca9d889f22aa590c76f4117a02a370c6e08ecf08ee47ac450811505d9030e00e800300b60294061410f9c9a0812061c2d5016a0614800810f02ca3ed40a3813714b1029608b80a50026000c16a90630086374436d8759078e157c3ea84290166030c0e981a52ed6055c18a969b0e0e125ca59936b27f21cc48cd411780b6000c0c240a5803a016c009800320c6045c1e3855f1ba2010c052802d021a068c24f812a822f007400190630026016c08b800b1ed1045e16a855f078e1d643ea8429018a010c6e881170db600b408681a3072204aca3280f30ccd04aeaee870f0cba47ca08bcdd10016123c22d849d29fa42ba087c4e5005a48cc05f8415239e0b5c1bb841f03e9031621a843f2781004e0019063003a004c82c810f018a3d4c8298b3f08b65554156813d1d9d031682982d50016045c06080c51ed1030622596230182598405a85c4818b002c0629016822f3d9c0629014821f41647a9855f0a8a2cfc1198c6a81a31be420b40c59dfa0cda054c45b0635004e001801d00b6004c7a940a58abe0a5a02dc00320b100ee1e58d6480272cfcb9940038006004c83e803b018a016c13e403b8006004c84080a50076))))) (q (q (q (ReplayFast.packedGroup 6 0x10c02fd54f25de3d6c977801100ce35943fa80ef0ab611c426f8faf2105010e01e92ef002208cc047906900224bbc02f80430d0e03bc2ad847109be024c7cb910b1dd63592049c0511eb6024c84b40ef9f7a03bc25d8f8681df35943fa915501dd010e21183db00861594630405f805a043463e835f23224ee491980bf0cba541c1628193278e4e84a9286c10366070402f8b34832353641604075843201d40444151a2ae4eba0a5d66b2466123c1644147842a56ca099c23307b65132091d25120de08647ba411788da563a05ed58f0bce02ee01682e281471a74008869a80eb1ff405d87f480cf019c84940439aca1fe4441804305fd012e84a804b029101c684181ad2129010ea099092807b01d4038803d00865a1400c407580e200f422696610022043409996b108da052a038c07120ae002c82c8071807a0044021807100164e1c9a58f5908be002c845823d017901c601e934b20d2010c01e801100ea425411e92ef00e221248aa92170b4d01d601e80110086006403a945b0146002c9778f59047a117c00580bd8b860fca051c00b25de516c7c790db21d20854b2f4075808600f400c945b20d20e7c97780110c2a08f4038884922aa045c90b82ef1f0d01c61cf8261042a3d6a025d171210500f601e94230096076c01e9523007a508c03a8071030901d682c8071807a508c038810b009501c60258043007a00bc3c4855125aa108423f814926c2228437f92bb15d23484aa88075033a00046238cdf04b2531a025c10d007a012c210802f0086107424e878926c2112c67583f72cce12d403886ff16a2344c2618d1a80e30d3488d404ba5aa00f6977807120be01c482a80711ea600f40218071009600a46f0845f001648a41a38b3f0aee18c46f19057005a043463e8885083e1d34681407180e200f40218f6120fa028c05e841f29b2117c2a8847b214e5c2411e855b08ce426a05ec7890aa248a409181ff091e0524016810d18fa5adcb5c86ff23c234845a8855b098612dc68d40a3801641ec91490e680e301c40518f5680e3028c01e80710582536420f832320fd01c601e845f0432028c03880430582051c2a8965d245a0004011956f1aea227c83f823522aa18942e880a10286156c96f80bd19de13a4bbf414788be093c2a8939708f6000444f915527124a4a051c03d0086028c085815129b2117c20f814708da563c2d1847d114e3d8c0acc8df0601051ea6c841f028d054601e804328260f6c0a4826919ee154484380751a3a30fc0ce825919b9051e6388f5d1ec6152c11e846708f5028e01e8043043248a2038c07120ca00f403890d500860e7c05140d38aa21bfc452922c814708cc0a88c5d033a5c2a038c03d01a623fc02192291eaa010c39c839f0f1208cc0a8807118ea317405195fb070a067423140d3807a010c0698217167e3ddc91690870af61bfc4538257275501c61198c7518ba354c1a78326807b416497790931eb6051c39a9077008600b4086807102b2100410c8d650fea45543fe88df109a23f46fe8e012e7600f484a4159843235943fa915501de591cba04147808600b4086807120ee086401481e31aca0ae491187f50c1e18448aa9413212a536407790950816420a077c37f0b81028e2ad84e502b2585c05194d908da4b72051c1592c2e596c272855b03a603bc3938da70a71024e39c8217073e0bbc0f18d65046e15ec3fe884d10de098c190834902763ef2038c78923225a6c32e919f2732221c072871a80874bbc04980710086028c0a3844d001618ac649908d009211b4b30836f28aa065c9d24147a0c600440a38f8508be3eacab7800129d6123c26f855b2c95051eb42800b21d600a422f93e328b61232051c071032a010e038926500e2010c83180930146051c7b790b70052055e22f97631ba1051e086855d078e068c0a18157028e3d9a0abc10d0aba0f1c0d1815d02b61f5c0c290551bc211b4a32804b80960522051c0431bc2418c0389191021a024c82980a31ede42dc71b8fd10016117c26f813b217a53a423687f925761de444188a1263e11dc24784cd09965ae406c8aff28ca5772051c0710086024c8318f5320a62cfc051919108be055c7e487ff1c4d055e22f804908da0dbc2ae8de1021a00b4a9c87e123d6123c2658577099a140cb33940d09be1d143a8843b0ef25ae406c80d70d825194aee801b0aea23a42068b388147002c8578029033256cc85f404380e24994049804321523d9422f829d2101010e04980a3021a01c42ae83c70346050c0ab8043028e3e02021c55d078e1f5c0c8810d03460574152815b08da51946e88043091e5774abe82132a7241f20c8c00b021a15741e381a30286051c873415782ae15741e3810d0346050c22f8dd1091e0d2c7ab41479ba2117c0a341578aba0f1c08681a30432050c22f94fb11be1d646e893290faa123c3b291ff2a7241fa051c07124ca028c04981571f52440c246965e82af024c051800b20e6085c0ab81911f21055e0519073042e024c038919123ba15fa051c07124ca028a069d4130715028e038855d2322043404980a31eaa41bc005821902ae43442368d75046a08f406990d682af41bc10c823302ad028e03880a31ec208548c8823303ae3f9409d8b7e83af1574086815798d65ce458d40a380e2085c05181570321074623c88a11102) (ReplayFast.packedGroup 6 0x127494490dd0a0d06260e1845f03a242740c494bf2a66402a0c4c1e320d60f0c30880250c5652fc9f181892b2e229c44f88a30abe237c8aa87f10d2a5d1c2e58e052a01078e012936483a300e40e881e32d7a40420f1d4bf113e45546fb96f70329074622f81d103c6117c01293e3043641c20e8c1d103c74c740ebc3c30c56075c34a8189804a4f8c109818883af157cacb41d1a63a04c60e8862b0d2a00e401293e32b0a531c109821b03aa08d428890731b4a1d9c09841d18abe0f3cacb41c388be3d7423c889f22aa37dc0a18c1d2d6904c634a8130831300e40129589298e0624acb40d18df603420c5c761045a0c2c2b0844d03c64d4a048c18b043e39340e181d703a202c498e809103cf15142a99044812300d424e928903fa024434a856115b1024610f8759078a0d8c1b388ad061a0ac415785990d6615ac04841d1a63a0f0c0e8854308be11e444f9155093a4a246e89181265e1a542f88c2283a30f0c22f849d1ba21a5423d889f22aa009401c955f03a20624ac441d79e763e7c60e9155113e5bf20e1c1d70385078e22685050a0610fc86c83f50821075e0128761006a127493981d3002a035c07c85431a01074e3b091c5093a22b41b741d18072496caa341c38ec2070c2a19272838711fc8e2889f1ae62d1c6c74195819a37da0c5c19508be070c01281a320de062c904813b1f85070e0e181a302c1070e0d18f3b2d8a3e7a0d1c2230333187c226849d01b6006c1c381eb27cd0656b3783028327101c809854b201506462628f490a963d420c5c545213505862a28f9e82af11e444f915509ba416a0a9c2352d99052e0058f108267002c7724129843e4244bb78ea5060a053c0e141178c3e354206dc0352c5e4ea4a2b80dc819f1ad49a34099a0e6026483540cb804a002c10d906707865d6470f40c5819611bc20d84110189032e344847108360d542da8411096612b41ac867523621dec0f392ff0c0d0316344841b227608c2060c3a101a502b60568c5e817b0094ab390048173088cb9f4093a82602e2038c7890d0e004a033c46d02c2199a025c215042e3e5a021c2272d4500f623683248077008494b8021007a00ec34b80a30eaa157c939403b807a028c0a9802181264bbc0388021007a012c01d80110d1a418c021945b00ce117c7b88f6b0aa211d444f814b1132185c7974067809600ec3b0802100e2010c01e868d20c600a4b2e8551250e11fa021c021007a01c401d804b0182004471880ca807700847a98043009601c4010803d030a536434c8dd109da00ea025c0211ea6010c038803d0052002c033804a80e301c401092ef1ea501c6010807120a9024e010905480e3010c014803d0146055c014965d166e187c049404b8b865972021c02120b100ee2af841f018a37441e387590cce563c242836306ce178c2d986e923361f4a010c03d0086012c160802100760304021804b007a0b040338020807700f401d804300960b04010841f00e21a62010c03d25de00ec021804b0582028c34b855f0eaa1144b429681004202f47ab40218092008205ec5bd2aee0ab4832813b1f71012e021803b007a012c05e80db019e00ec021804b017a00f405187550abe4bbc22f8503091e53ac00080efaade3d8a06dc04300964bbc08540bda5de00f434b86990216107c038c0bd00cf107c05d80db0bce045a025c03d00ce01c407780c1007a019c077804b00e103be033861f0086024e014845f2cba0d1c1098577054d01c6033861f0086002c01d8071012637ec06540938016170cb2f4071801600a4b2f82130b860a9ca2d857708b20d1a033c043007600f434b869900ce107c05e804325de023cb2f40678016024a021c04320ed012eb4280da8087012c01e80430076019c03880cfad0a036c060c4ab0be602ea038c0430076019c03890691c06032a038c0430076019c038821508a2591cb334071842a11cc06082f9027613940c54067a5de019c01e869900e2033c20f80bd818a02f2067c41f009200f434c855f06be03bc23684df243e104c3bc80ce81df00f406dc41f009200b408688f701764edc2f388151a15032ea2d84730755030610a8d650fea11cc17c84e5018204a40d69106808700ec01e80a30d2e010c025d2ef1eb5010e3aa855f00960124010804320d1008622887550abe12ac11393c11ba20f1c2578d1106ce36ac065802d0041010e10a81e8807700ec021819125de00ec7ab803d002200ec02192ef0146157c155845f01b60f1cb2e95310002227c086924681b70044977907d0556117c83284790a82597444f813b0002455402fd1751f71010e83b803b80224bbc01e805f29b2028c01d80db212500ee008805f29b2010c977803b026600f40518dd1091e068a01dd2ef1eb64bbc008806700be5364a09803d0146157c01d405f80224bbc02f90930016064a02fc0ef25de3d6c977804300be0044033823324fe0654549855b005255443fa8889210647348474195805255443fa888921060104a1695388267023c0994043807a4bbc0088043032a536405181991ba2123c0d180db9ec2117c06d41a3a826201c1f641998022023c0cc965f1ec10666008808f0abe052422f81d0832b03bc021419381263e32077c00b00224bbc0858093805241ecb2e4043808600f4a6c80a30abe0044977909300ce504c01d8f5a8087)) (q (ReplayFast.packedGroup 6 0x15dc44f91552632557c0a1823508a20044111861f2726194c00d85a12bf2301c613813083c7114404841d387d61a3c04f81d31f46010c0a1814f24663cfa0e9c68f2c8906de00f8129036e058622f802702c245ac09896f7008506de094845f003e06dc118801f2e9a07467d08293008506de07181619f3e0584a448143029e13c2094c01f0252092c0db8d852d0a01320dbc45f0496114426f855b2e964c02094c129003e06640058f592d0a009cab38f4c8333007c2ad81988087117ca44880100864c620ccc45f004e0dd4a7580f9091e133406c8503036e52220c4d5671e8104a600f802708be45ac0c48149001604840948f628313007c071c61108ba52fc45388df2e8e227c8aa802722d600e42ce83750fca531c98c80e305d6090411f8c3482af117c01388831102228c62792f2806300c49264129ae9a3d62092c14301f22002021c4cd2d9e200a00fc043003e3b7a08ec45306821884237966d0ab647c40c68399095a0a0a00fc01f00864152065d227257622843fe88d5251215dc217401f8086007c00590570196189422f8433227a055a065c0cb017a4182065d6c120bd007e02180cb030a0b5400680111ea6083c012803908be4f8c23c9589298e084c59b889f003e08d48aa975109b9003622588b906aa106c00686fb07f24a2c19840cb8196010c092811d08be417c82d80252a7a151444f91e922aa084c98c8c1d273e050c7da823527d6301a092c0431ea5047600590571ea6009431580b320c2184498e81f70d2e2a2ca5f95b31276007c44f8b372be25d12065c043001602cc065811d03fa415a08ecf692d0a3dba065c45f001618ac06581250d2e24ec82b80250072137c225846d05b64f8c23c94c70c1e084c59f88a1113e08d442f9751257645547da9321023a4c62092c00b05aa062482b40cb83c63dc2062d6bd00020162021c0c500863b8a062c0430266124402182d501960314092830308be54c476680db1d79049622f8ea708de112c1818ea5247e0514450889f10264554a43862506ae001c89e84d7024a3acc09c81291d590316062801125123084237844b0492189413d835700d605240cc854324e61b7c3b18dab1bd1066622f8477114622ac44f9155114e1f8c4508813089611bc1ab84d7049209ec944857724ca59bc24e80351dd23af4778814f271248c437f803701ae17642ea80f92611032e16a80430195062e0a784d90a8a117ca9e97032bd2227a06dc1370419032e0e880db0606032c0e981e904460c0c0c58198819b033477441e99e4e3b647648f21297e04dc12941d38606117c23684df2d0a14bc11c8f271db23b240fc820d297d074606d83030162032c9448d431d6e3a9c75285950b1a154c0a2926f2d0a07cc0b2856114ed036e06580db24ca59bc24e81d1043e37446079155113207a48f681d31ace0af46a341e99e4e3b247908f290a8a185a0e8d2652cde117c0e88f271d923c84837814f297e04eca8741d1acde068a06dd265251212746a18eb703d216542c680db24de20546cf40cb83a20c0c065846d09be535c30795311142477c0e141d1a4ca59bc065c45f2a62227c77491551d7a09bc0049388817b4a246ad8577042645f2021d47d0086086c06580bc8087010c10d80cb03a2004483e41d183a210e474c90792a62424444f8b471f7107462ad845f040a5552065c21b0086082c0658d850099032e021821b04164804021821b0416002c00880cb2caa4444a9e889f22aa30740e840cb8d12032c21c420b88de112c1ab84e10492189403580252cba084cbb7820b002e006c01a849d251222549d483c08437010c7ab821b021508c60058f890a8a313444f9155263230740a192331e65086e10d820f08be11e444f9155044b4c640a19233019a3cdca158f488437083cb37845f08f2227c8aa8f5d183a3cb2098c1311e725b147ce420f889656aa048c7550d22045a021c0911eae02f4048804320fd017e01c845d004a52fc1229597113e03e4143915528020682021c21b01223d5c107805f045a516c3b083c302ce41e484080430a8a18247dc405f844a00e422e906520f252fc44f915527b6017a112c231041f52fc44f9155004a11749f182132b1207546ed8235041e0f0cacb828b0abe1a5210dc2d5012241fc10d868f044a08c404f908084635a1416042258d1e157c9ac83cf0fad086e7ab85cb20fa117401286112b6652fc453889f1146237c8aa87f12e8e37b4a80420fa67a41f2102d59707863a62100d21908fd07a6225822d0ec209da098c5451f390246048813102160094ab3859e826302440f4813103fb0b54b428d85201e137c225846d0ab6487c2ed966683d7487c2ed41e982620b540129265016207a4ab3901083d3062401c862b004a52fcad99589298e54cc109821b03aa08d414682891b96400a098c1311ec6078ea5f88a123be184426f81c2831311b420d8411001f106c225846d0bb60c941fc8c19001e139c97f4131ad0a3d82048c0910312078c0059085004a117c0f4800b211604c42e5854500160094ab58059113e228c8aa87f11bea37e4a8041d78436419a098c1d70261078e0c481bb004a078c0f4d5670099078e2a2845f08f6227c8aa8c1d001648049af81d1acde3fba0c4c00b1f1200e4b5e804d001654f444f966f22aa3074799409185aa062404841c38896) (q (ReplayFast.packedGroup 6 0x49601494bf250e56ca090c0ad1d52017c0568ee1019b00a40a340ada4be02b406680e3ab7200c2066c0111ec502c63b085c2815b00c4041c72f08be54c42ce889f04ae366202fc05f00b6010c018801f019a0cd40418ea71d665af400084c70529027672495b081071d841168083011b004472488a12c3e52fc79140838ec208b476a845b1c92545a02fc05b008602b402d80430062007c04680e300be020c6a181548107020c6b5815480bf08b43b083e128b6117c02f88a11c923aa2046c01f0062010c02d80e3066a1d84a2d822d02ce117c75e805f1142227c4408e4922aa319c1488eb280bf52fc23b8f230a963caa02dc04328fa0234005805b0062007c02f8ef900163abc02681250295017e0188ee100623aa400f8031019a010c02d805f09ca048412584e5044607cc05881311d723acc75d8191029a1d9c91b809d114e22d48c7975d05ce2a6a098c1251e460f547954125827a04aa090cea71daa00a40908ed91db6117476881f31dba152c3b381e0819b010c018801f2d0a0cd204ed23724f60f2202fc04328fa017c046c0430062038c00f405f801600c4772801f0062010c02d83352d0a017c0668ed080bf017c7528ea70272023202fc13b29d21fd4092805f1d960274762405fa9d21fd4095805e824b3eb48e98ed481c7004419a40cd9d7e3ab477d906a813b153422e802902764822046c0b102ca033452c405b80864bc400f803100860274071833509ca403402d845f1d5200a4272900d1de2172c22883eb27da10b438481252b15016e1f5811f011a016a092c0bf2ec604c204ec04325e2038c0218031003e049404e80111dfe3afc83584d90446053c0b390730a221d9c187413b82763af2046c68f0119049600f80310086038c754824b0446059c7748ebd053e3bc2071d19101c50476ba595b081c7010c978801f0086038c01880831d51038e02192f1008600c400f80e304963ada071c03105aa010c111968501c6045630f845109be599c9f691f1092e1d2413340e38016357204ed30f1d59023604f8eba80bf474c791405b823e3ad2021cedf0063007c02f809d00b6117c0219063004e0234018916b08f2227c8aa803901c60472018d0cb0072152c62694891142228c0a788810fe200c47e8408d803e017c04e805b08be010c01380b3011a195c82f916b022904762ce83752632531c0dc82eb06f2547a046c45f004e1a640ca84792cba227c451821322aa1fc482f916b167e4cbc57686ef0fca540202dc05f033202dc8a4801f00be02740cc808d00be010c00f8657016e0fac02d85cb08be045601c859d06ea11e4a6381b905d6227c0ee9155105e4c6441f821c811b117c0ca90fd2d0e36146e08dc3022a407202dc0a32da1010e02f811d016e452402f801f013a047405b8789004e010c22f8013011a53ac23c90fd2d0e123c45092bb29d2055c3ac85030a861f1c02d863115de133caa3405ba03a016c8654043824a21f40a18043003d049608e805f003e0274013845f032a0494247955d2396220c451847702ea407c071901c82af414c59f813d203904962ac801f00be02740ca811d004e140c3ac965d1b0a2cfc80e411d8f12017c00f809d004e0b542af8125023a117c00994eb08f243f4247889f0aee5884a6a850322aa1d440ab926f034a01c4a09905e834b0694442869682af38cc60e8da2823b114c2af82d52cda0c248f8811d0ea2069426f845308da487c24b83a8824b157c3c4805f003e027401380b302ae117c00994eb091e140c3e18125003d055e00f805f016606a424781572ab906a600f805f016606a40db87c30abe04920dbc55f0a0506a602f80b305aa06a443e815b0abe0f943ba88ed08e2599c21d9479262a5c520d4c01f00be0274ba080b3004e06543a28dd120a6137cb339191086a1de49568a672cba0cb455541a5801642f407190be832b3dc40718f6e826318e4a56409da4be017c00881950262007c013809d011a11e4a7590fd2cba2284247857704264aec0c094e920a604f4800408d9ed602347a1409d802204c41f581a520c6027c34d84790b96227c8aa809d1ed630742249318813b11e445187f1113e455445092bb21fa15dc01394eb091e114404e965d29d2084c0c09053027606a4a5692330a86050ca4441a99b4254020d2c0110262009c2af87552ec6140a0cac195003e017c13e84df2cda4034247845f20c6557444184da832b065402f968500163da40268e132a6648dc831419580be007ca2d905309be114400896672322123c806955d20c6220c451968f1ee23f4c09d91ca8263117422d90cc824b069409281a882530f7ca5f8611113e3d74aff8f2c80bf017c1108d5b00bd047622991f12cda156c26f8471243e0e6408e810480bf007c094813108be017cad69319028606dc9198194836f361480540d38672034a02fc11f036e5c4c125801108be56b498c81431bb6172c1f5842d01ce10e410985cb0022009c1ef9677297e017c450889f0b3a157c72485d3235e57e468385170cb24a020dbc11f036e092a02fc439042611440139677297e15dc450974b00be52ba0dbc5cb00220fac216909d0872084c2e580272cee52fc2bb88a10b3a409495d8e4903aa174ca7487612bf241ac6748ac906720a1c66b41318252007c0db81d30072117c1f5842d03c6167487e847903aa) (ReplayFast.packedGroup 6 0x7c12a805d0c56020c04dc55100264c7434b40838066003c22f8031003e017423d88a7113e237cadf80831dde01a68aa8068810722848ef800f00ba00c400f8d631e4641ac10b805a80bf003c754844f08da01740a884df23e20b6c29f87350c1e084c31b88d5114e54c202dd4310501015e0078ee0809f003c7544043801e15142a98ed4801f00c400f814b0086016c018801f00ae56ec027800e80af013c021810a801f010c0078031003e002c02e80ed1f15013e018801f00ba013c10c80ca809f015c0218031003e0954059800f00ba18ac22f8479113e4554225804f0449015e0218031003e0954059800f00ba18ac07396550d2d013e12a813b01cd010e02180310016015c83a40438066015c02f804f0086002c22f84791bf6227c21391550106421202fc0570016029c2c840578062007c071845302a2117c05e81d91b5211e401188a7113e228c04d884d22aa1fc410982632a42015c1c9814301f2579c02f4153845e028a0a8c031003e095413e40e3806600c400f800f2d5e09540fb844f0086017431580bd0a6e189413d834126c2028c6a68012814f029c05e404381c6010c018801f001e5abc12a81f7006601743158697017a0544009878926c235320a8c00f0062007c02e862b04aa1a5c0739265016d02f60078148814f00c4a93801e811b0d5435f800c801f0544007800b1eb2029c007c0bd011a02f4007805f80be00c483c953d113e18948aa8433183a3ee205ec00f263a11640dd8479113e4554041c00b183a097a007c153010602f4018801f04aa02cc236841b08222b1c1af800e82a7054c26f80bd08da114c16d862500bd059e0e7818c82a74c7405e405f8062017c00f40bd82a200c400f800b02a602f4adc8f8e817b00c4005907502a6017405e82b482a7137c238843d251e020a0a8c031003e052e02e80ed843210e2053d31d010700c400f805d01da10e47ab405d8016020c02e8ee4810701740ed925f0022002c02e908b00ba020c64980a7001603be6fd91c4814f0174018801f00163d6422e800b04aa170caaa408d80620b02041c031001641d402ec08300ba3bb2041d25f00ba00447778c9300ba020c0468d4f23890236018801f047a5a147548ee91dc208546c6953c810700c4771405d811a017404180a70062007c64982552d5e07dc07780392136151423f8529113e429c8aa862502a104ee34b813184f6028a077c44f0062007c12a846d09be0d5c34b8a8b016e156c0f5966c80bb0174053d25f011b02340538f60811b020c018808d003d039e12a96af2c71029e0418031003e0234008803901dd0236add8148810700c400f8083263a41f2041cd410022017eadc907e80bb00c483e405b80623d5a021d07f006300c40058ee50106016c02f845f008656fc011916b0291010e073808300b6117c01880430c4a10cc046916b08f23ba475e800100b9023602f81488087017c021825508be00c4053808d1e4a1a5c77f8f230af6000c10b82ce81cf016c22984df08da0d5c073405f801600c4772805b2b52039c2da846f00860954046805f00e2020c22f803108f23bc47748ee11142229c2a28217019b477c42688b50261017e02d845307f6039a02dc0430106117c018847911424aec6bc8ea8808700c4046804300b6033402f800b0275017e066805b008606ac02f413b849606ac75740cd80b6010c01880a700163c44066805e81cf00c40538eee810700c40468eec806300c412a80e7016e452404180270311039e01888072aba009c6d4803908be023412a80a70276167423c889f22aa557c12c814b02a6117c23c889f22aa00e4aaf8235114e22d41ba800b01ce058631293dd029242248338071099a133c84687390f49054e22f8479113e455401c955f046a201c01383f101ce054c23784530c4a09eca09931b0b6a19fc8cf82e9245e005c19441538c4a426c0a8c4330421039e22f8479113e455422f93190286427460e80e6829700c422f808d0276020c05382310106201caae825503a211bc1ba845f08f2227c8aa80f9091e05842da80710072557c11a86250cfe467c2b3922e828f4c4c194842c827700c4403955d091e117c12a837508f203e444f91552632050c2ad966d01660682098c739073e18dc13087a10c1e054a056c45306ad029e098823d028e02b407183df297e029ca0788a7113e1bc446f9155007e47fc9d785171ac502b6098813b01c602340a58ec9253202b20a5c0e3011a04c411e81471e4256dc9e4414782620954056827d015a04c4b36813b891e1174ab7800129d504c602d80ad008603361158d5a815b038c05680cc807f08f4843800b08ba0f7ca5f956f014e503c4538001007e237c1a394eb23fe15f42bc956d09064cd2090c39d05dd03867ff814502a1033600580e300be3b92056cea90052117404693791dd9023600880ad011a052c06693df001602340568eaf02620336046800b015a033492f8eae819b02b4005808d00b6033477c408da4be02b400880e102423ae476d813b1dfe1d84b428f2308b6153401480ad2506023209dc011015a048475c805f042a038400880ad02423ae46b292bb114248fc76d412180be0384056813b1d4e5a1413c8eb281c300440568eef015a0484a2d813b1d66017c22e94bf113e455411e956f2792000475280e129d504ee09081318ec2)))) (q (q (ReplayFast.packedGroup 6 0x19c00280af000a151423a88a1114e22043f183ed0292123c5b6810d03aa392c2ec86ff1ec9032e02d8f5c8173016c065809b01c6001401580b901ce56fc007906481cf54f445488290a8a001412a803b001e5ab40da8fb88173001412a80b881c7003c83c40cb8136028405ed64d000902e601d80ad801e4012037c00f0581018612a8b73005a018202dc4df00b611c4056806e80ff0f6c2b28a9480df001402d806f0136042ca6c80ca80cf3d0402ec45f0179016e037806700fe016c02e86af20c20ad422f8005005656fc05c845309be11b416d860f00920dbc0718667095a0ea423c88a123be127c90540e3a82651da05cc21720e1017622980050056137c00790312172002c874846d05b6154c307845f08f622848ef95bf21ae0e9c31b87350e72519c882405b800a00acadf805b00ba11b405c80cf047a421c002802b0292107cac785a301b6084c5a140cf9b7a36e401f40b980ba1abc8299001000a5b8c024846d06de184422e845309be154c23a85b909de228483185772826477c2ac8885038a482a02ec00b009a01740c280db0de2002c6fa803e80b7001405c805b08da107cac785a3019e028206dc45d047a0c0447088df109e202c453826102f24eba067c23d281d016e005800f00ba4344005800f1ca242bc026855308fe226c02d40b98142003c1d380b9047a117400794bf22fa5aeca0788a70b9e213495390d28173003c2d58dcd05bd0286007905480ff019c037810b00fe3d8c05c846d000a107cac785a300de003c90c8f67014211fa03fc00f0d2e01fc7ab40b99ea635ec6bb803e81430564453407f801e02d41344067800a019c2018f63000a019c03786af00fe042c024846d083e199c1b7958f095a12cc2d9874d000a01241b786af043e51941d9830d06c501fe22f806f013615941a394bf0002227c0508f4080cf0014b26800508be02e4024846d06de01bc357809b1e82032c20f81ef005a019c03f80f908f222a47aa8f2d1052154c09c818281973d0422f8565017b11e41a3889f000202868aa80a1290e140205cc0052c9a042a053c00f0016434204dc00f1ead01be002800f004201bc024846d06de01ea044c00f05e101be002800f00424bbc0058d8700f501ae002810d001e00842ad807b0b5e108c37d8e4b00dd01a601d900e80870014019c03b2001003e019806b006601a42a9800f0016117c021847b11424aeca8981770009010e005804320ad003e019800f06f6042a007c10b25aa01a422f855308ee227c8aa80050842113c005800f0022452403980892512127485180d928ae1b9c15f8599019e08d4126954481130fec0074069800a010c01d80330099018605783c3267204340ae80612bd9010e0078011000a01a4021406b801e00440ed40438016003c02180112111017e0a297368087010c04d8149001e37a40d78017011200141de842103de1a2430587531c3e0efc9fd40438086001400780110b960caa021c05f001e026c848806b009a002c22f804280d7002c2e5800f013637a40d9801b043e5dbc1248005077a004401780af078601ac144828f0d16580c225919f039601dc0cf8dfb211a063c3a6814081370014007809b29b20044195409b80be026c026800b001e075c312913d08b2002c156813d20cd026e04b8004810702240f2406b84921894238806b0105022610f830d2edd020e23883c3015e189410f82491bd25dbc144801b002e58f40d7830d03ca19fc089815b01ee14940d3405f801e0044002805f00d35364195405f88960014005805e801f00cc15a800b08ba0014007862b192600cc03482e1010618ac64980ee8107001401d804d20ae3d64244906680d3003c00290a303464a242ca800521461274019862b19264f442258761045a5adc9398507061646b4b5c870f09c2137c86c91fd1cf212e42b08e7305a239d437f80af02da0eba02ed057042e419a007c05d006601a434b81db000a00ec30892890aee52fc45091df0c661cd493981c309be003a034d2970009003e007856080bb00cc844803300ba013400290a324ca3eec0c5908480bb00cc002844b00ba017ea138f5880bb117400290a3008754c406d8fba8067508c0024031a8024ce200fc41d089a47e42ca858d02365c6c02480d1032e4f44017822303f6007c3608d0b232a1d4c135828501721c9c08b401f8b424f2c9b9400f8f12004a002c0050062003c7714005803e116c0078ee90896007c22b84430009007e007800b1dca0014018801f04aa0174315846f0066010c225805f0aa202340a98012808700cc002846f0a56010a019c00508de00cc0428031003e0954059805d0c56479c0118069089614ac046822f0c4a0d5c051936109c6004c56c83950a3e46241e8406988f6228495d800f1d9a00c400f805d0066003ca8983031d79017e10780058016003c7728031003e0954002805d0c56026c002854309be498a002c03300ba11fc45091df00d2003c02e8031003e11fc10c88a125760224002805e80d310c426b81c280bf5c0c77740338066003c0994057aa7a013e453889f11be01a2019c05f009e113c018801f04aa01743158083011a00cc02185510262004a019c083011a00cc227800f08be11ec44f88a9105256fc774805708de0d5c27284d70c4a003c018801f04aa3af40a796ad077604c476640838062) (q (ReplayFast.packedGroup 6 0x240029437001e0074347808900623e14b428086803b00140009437001e00c47c285571efe05bc008801d0dfe229c44f88b51132008404f85611efa04b43b3861704e609fc3d18f312ea20e847b94021802e022200ec00f040100260048021003a117c01990011ae25a1a019c0210012227400e8009004200a422f965d29d6123c0008011202205240958213005259dc2bb809d204a37ac39a901301a6400a010c0ad003b003c0028021001200742e5811f001e001401081ef001602ec83a403183c6000200ec009003a0004a9888a12576117c011802929d60d1c6b2848f0aee084cb4881810061008e007806300010076004801d0046117c014800f000a00840009677297e53acb2e85771142123c1098e491bd600c60078005004202bc08681df0101008e0008451001e001401080af002241e40a485452a7a229c44f88a3116a2264455802321021d9c37f86170f3e1e8c7dc873507261394b408507091e58dc26a8af101f22de40cf40238d22073200ec0090002137c2ad801d2d0a0004228800f000a0084057800b010a108cae3811d1592163c37f90ea803b003c0028021015e0f3c2d740098012006692f8000801300247a08005003a003c01087db000a00040078021286e00447b1800108a2003c0028021012250dc00e8049015e3d747b2953d0a8a006444f8899005a04340408617054209b479680e3277100760028001001e0084a1b85331eb100260048017ad0a0002004c04d0012003c002802103de02bc8c892b1002e011c022800f000a0084000868f024e02bc30f8223270a07b41c382470d6100260078005004202bc0354001808600c400080050012007412a803b004600cc01f939104f23f0c04a90a68087137c019802300620004004953111424aec7ff94e71f8500ce22f80230062002400e81ff0e0100c60188005005656fc019403f8002426a019c00120de00cc22f8023000a007412a803b007e010c0f3847b115220a40b88005003a095401d8001036a3f0a021c03308da00fc011845309be0b6c00e800120de0e7491f8d5b114e084c42682610c4a08f4853403f800a002400e82550076003c05a808f046601fc20f8a90806700040ed40238002001400e825500d1007600480010066117c011801d0e0248fc59b88a12a9e4aec7ff8fd080670024125801d8002007482f40238012008c125801d004500c60008f6080470004002803b2039007600080052c9a3d82004c00f000241f2003d2770b0e13fa000c009000e117c14e8005000e095401d845f00120864007801d000240142a996bd08f641e445084df2576016ca898584803b001412a803b08be479c2a980ac800f00240038023000a007422f972102925364021841f0052021401d80b50062416c9c8854d1f6a0164aa78b3e8063154c1e940238142001e004824b000e00cc0048023001e41e42a680c4804700240028b73003a00cc0038005015a02bc01183c308be003c00290790a8a54f402c889f000245540184023800a012400780051be6419483c807d0a8a3ee402c84e5004655fc086943b2701001e0198009001e084c74c9079001e001c802854d2d7a000401f4007801e54f4450889f102645540278fb909b2053c0c5938920fe001caec976e809f003c6f981548067015c019800900b6087c027405b88be003c721906480af0074002804908da0dbc056807b000900ce00e8009001e084c74c8033200a013e2a9845f001e48fc44f9155007e0004a43839b2abd00fe22f800f241204dc9494033800a0124236836f00c1007600590570012092c037400980120014254801c80130014033804f29b2016c00e809b007e117c01d80330a9a053423d88a910520024830907124ea06d47e2400980b6026c22f8033007e153423d889f000a019c00e800907be00ec30882792bfe06d47da4033800a019c02794d9013600ec808800500ce016c00e809b007e002401d80cf000a026c019404f800a026c01d804d007e053402d845f0a9a11ec44f91552a8a08d44548829114e22d40058067003a00242e5804f211601c41db818702c20d2a027c00b08be013c82b4009800a029ca6c845f007600ac00780570a9a5af423d8009115220a405490b921ae5ab405c8fe68153003c002889f0a9a117c01d802b0c22013cb8195ff09ae02a47e4405788be001401d800f202a015c81840a788be001401d802b001e01342a680a708f6002c45490af10525ab47ee80b989ca02a60cd8b42807f007401f84a9000900fe02d809b00ce02a400280b929b2416c7038e05007e427205cc05b037502a6835845f000a00ec00790b3205a0ed41ce800b21c60124a6c841f21f608f406d95c50b46050c2b6841709ca2054097409b817a007602d8067003a3d7405c809b04f23d4a04dc00500763d0200ec0a90196019c02d801d0135038e9698f2c803b15340b783df01725c0cb5e84d7003902e6002810b29b23d8a00ec001000a547400e812881533d0402d8f5d00ce00140f78005017642847ac406780b602e40338149015202f422d8005007645ac23c8001113e455409f40a98292001405e80a90076117cbab84790002227c0da915506b902a6002803b2015020600780810009019e00280b900b6019c12a803b1eba05240548f4080cf032c05c80050aca019c01d805d1e85019e05c856508be) (ReplayFast.packedGroup 6 0x9c03d800508d608f4030800e80f70014013801f0135009e035803924ce1fbc95d802708d603fc083814502861fcc061804b003e001403d8091800a007c063407b87be0024a74922702ae0fbc202857280d701ac0a94075803e0112035c0250072007c00280750136027c96c873f01a64e9c0354075804a007c23580ff10e6041c11e8143028a184a030cd7115cd007e02a801f01fe054c012846b00c2052c083406180aa007c07f8153004a11ac9a6401f803e054c08f804d003e0182038c0e727e6023a030c5830015007e03a8061003e5a140f1815300aa0134021804707aa4e4409683130111018603a801f00e204b43b0822d02a601340308e491116567a038c15300aa04f40a9804d00c20554a74401f80ea01c4005844d04aa2ec432b971b083a0124b30849901a250cc22682551762007a038c5cb25aa01c4215407582a6092c02680752846002a03ac00b00e3428c02a8061027e022202ac017000b05bc0028085001d00160b7800480a70044038403d8596071a001c255000500ce22385e08063013c077960111a1007e01e801e80430dc41c7819e803300940834005802e001400c800f004205d401285cb08d60114018811d024a00cc026823d267601d44398803101203b40298d351102046445a9359244e4c7c39a804304b6133c26687a4804300142e5801902ba003a002c019001e00140288025085a056415b80550042005a02ac13101bd0086028842d0cae00c4026824b08a2088c048804300aa011c3b385470c120224b4d84e524664dd40b4802080ab516c8c88114800b005c0ba86570292002c0ad8031005a0434002807b063e31f47258047033e010c5bc81cf0dfe1d9c56b8a5715e2130cb1b8ace803305cc0b0844b093a003c235801900a20094098815909ea026cb33966f021e027200cc16102ea015400c806a82eb00ec005416182c205ce98e801708961274b338171acde05b602380890b5a01820b0c00f02c2005c012966f093a112cb338035008e02240a7883b01f2035c06c88152bba23a42a1855f0c12010a0b0d2890aee05240058031002e508cabd807b00c207541f3804682bb047c026415b815e005a0acd6af1a69006632b809b016a45c400c859082ab5d54acf4153801e00240a8c15102de14da0a8d64d005611acadf812d02a2356c1098229019e08f41ce8153011e48cc0a195c482a7033c1ce823d08d60fa20a8c02b2b7e04b4b26845302a22d0c022821308d608f41ce83e32b8a050c0a69617040e0184706804682a300acadf812d008a11ac11e839d042e57140a5c145011104fe457959e827756fc0964133808a45c4030404b8072124c99d401d89ca103a00cc11b0655003e00b800f003a002492f8453001604cc025813b2676202446f823d01da011c00c861125fa157c021413b88a6156c00cc0ed00320132025d265263a018402580468267114ca45804480975d8490b40018002012a087c001021d04c6000853a825f00040df412d800241a2095c0011f2d04a60008e7e824f000473d4125800237f208ec0011c01045e0008eb0822700047cd410b80023a4a07bc001224503be0008f1881db000484940e78002442a071c0012239036e000912a81a7000481e40cf80024312065c0012161031600090c68183000471740bd800238b205dc0011f2502e600091208163000478a40ad800243c2054c00121c1029e00090ec8143000487a409f800240aa04ec0012181026e0009018813300047f9409580023f7a047c0011fe902260008fbc810f00047f8408180023fe203fc0011d8501f60008fea80df00047e6406b800240ea034c001224d019e000910680c7000478540618002420a02ec0011f0d016e00090ba80b30004887405780023c7202ac0011da5013e0008ef4809b000483b40478002423a022c00120b1010e0009096807f000484a4033800237fa018c0011c05008e0008d8a804314148d78cf2803b00ec0f780bb000200ec05781ef25de36246c58f87021a01ec1a1831f033e3e4c7cd81430a410066013933b1006220410184d72881003e007801780024022007c0090292000497784532916356c109800b1ad24162005c0011dcd00260008f5a800b0c7c97d400180020014004845f0066002a000c0050002004492f8f628017008c002c01d001205bc00c8085016a003c22f80050016005c018841f0aa60082018c029000252fcb3b93e3114215dc10992bb1c920a9ca7487550ec218f409e8098802f117c004801d001e006400b800b8016000438080b102490086268800080330074010801900123d4c13c8f5c8043005c00e80090016117c00080050216415c015906d0aa611d411e9067114e0e746ad884d2dbd003e00e800900160004007907520aa09e4b429078803b0084018801d0012117c019c029000200442a987012a3a0d1c9048213091e15dc09e818120e100c600084510122088c00e8021005200240b7845f00625a142b0819308f64824450813d026e22040008451013a4c343b084e51f6d00c600084510122088c005908d02e602743b09066804300740028001286e002402e85770002114400294370c3e088c048941d0956194c7b2868f1eaa1cd40608148803b0004008800f20fe0074004923f0012117c000800f0042543c09e813720ca0c4c7dc40218286051402a401d8002))) (q (ReplayFast.packedGroup 6 0x3c40798147084a00c402a8a51158203fc26183cd022d000e00a844b07f64a5ca119289093a4b5400f801d04ca0594011914928365ae403983f7102a0364aee884505ea01842b0817b0f12000c3e68bd9099e2f7a011c01f04aa02d403585490176038c0438067043201b200ac01508a6008c1fd84531ab6452400f8005036a09940b280290ac200b41d2855517b609c428185051996148c2b1402d817233c402c402984aa1e24029800308462d5c0148be302fe00b40be8b0a805b2f8c7638be12a5e12fcae587c917b100a63c487c70f821f343da8be701922fa402f8bd680470054229846f0886005401194d9003e095413281650052158405180030aaa2fba014c01500460994016801f0f12000c01480e3011e152414d813a805300b40148c7d2a820124011816504ca5364229803d102a12dc16195bf276d00f6237836f08321cc4332918724de127c3a880d90a06577415886e70f9a0bd4030812d02f604e45ee80950af60262014c04908de114c8a4810900e6563c9898665096e13848c3402388a60d4c0da4015809e008c00a812b015a00a40384015803e00f402780230082095405a807700de00241d2802d043201ec6bc87fd109a098c0ea8079002a4cb4a9c407b812a01b4054404b80de0e942858255016a00140a1816300960da41c6838307121df407d8101153a2a9455f823705321c7c377882d0ad10106141887d01e6010203bc03d0046013c00f80f9021201040a5804b0aaa01be04080590142593c089404b80960e940c3882510464aec8aa9451015235e402e404b8102016408981370095010612a8559020a21f4aa98163071a0e249244023809e00f400f8255016a00b405f945f0062008c2aa804101ae123c0828076808302fc0378042806348cc0a1812b015a039c23280410d4200c2011d69b246602fc01682550046035c06a848f020a4e64072888700ee05041b28adc80ef02841e68112804748cc0af84df28765a6c05f8255022201bc1ec807500ee16c435386f50dee008c0858141043247dc548407780ea48cc02183a5156e2ae429380e90bf62ad40a08abb09f21304559407584aa028c03d83a5157101be088802d0ab20414aa9850301ba1d44159404f807a007c0768255016a01bc238804906de5364027855500f60a0c259807680df11c4024836f005a01bc03a807880f7021408940778aaa150c12a8005050621f43ba84ad02c60b1c1c683830712001c2e88069881a2a9c56580771561001e26f84710876188c003404f88e201241b794d904aa02d4016800500d24f3403c807500f6028c5a4804f043202141d28ab902d62b6454b83d706b6149428f407b850612cc03d407589be02fc919943b01aa0ddc0af83b080d353640248255016a0014084806f00ea4c4c03d80a31862013c10c8069074a2ae456c8a9707ae0d6ca6f851e80d3028447e806880f71e242ac887d0eea058c56f838307122adc5548077873a19f203ac255016a01dc03a80a31862013c03d808514f22ba40a286ff01310216050964100d101ee0b1838d070617b203ac55910fa2a1c0b1838d07062a7c12c8ab680df0444084847100920dbca6c84df005a02fc919943b0382297c16c832f0b7e09d40d885d1095a059a01ec075007a038c67880e6807b007c12a80b5007a099403585490176021c0338219026e029201ec02d04aa48ccb4d8e41239e07c41c481092a1a00f403785ff02d501d600f8255016a5364037806b0a92093c071406fa4665a6c72091cf07120b4c0fa803c80d70594132801f000a29dc2b0878900061e24132816514ee1f1c3e087cd0f6a29ec53e8a6f14fe017e362839d072e339a02ac0a719e202a2027c255014604bc574402b84320ff200fc00500d60314015843d003d00ae015801f00d6013c04e833f0186032a015c01f08a60fec00f806b013a00ac065805f00a900ae035809d003e06d40378165019e0fac0a6802b19e2016ca6c8093027204ea01bc471006d01aea3e801e80c32c5458684c1161d017e22794d90379007e00f800880974ffca284037841213942c394ac804f04dc07f80252e32017a00fc027003d00c6aa7812c804f092c022401f804e007c026800f21460cac22583fb02d9009e00f92970099007e026800b01fe00940078625227a1da4023400f807e0016002801702a2007c013800f00120384044401f8062007c32b80370012003c013823d024204b201bc61f044e0c4417981c9237d003e0188027003e0024007954f006d003e00480270062007c0078037805201bc9c893f3013a5a1402d400f8012009c00f9053027a53a43fd88270fea4554014800f0062001423580b509ca48cc0a193f128a231ec01b805b20c60704b42875526164aac19d400f803e003c027403181da00c401380750c2208f42358009005235e4468821906da048415c81ad00961ff42be971723fe21346ef87152cfe246202accf100b5009e0188027009a007c00280b5001e195c00593d10236052400f81328097236c47088df2576213ca7d946d0115009e0138031810a054a013c075009a007c00280b5001e009c0048657252e4a24a1186970aee56344688ae501ce169407b40278062045a007c05500d600e493387ef11024aec07f804b001e007c01380910011009e07a94e905fe4c7c109813d0aee123c0c09052801f) (q (ReplayFast.packedGroup 5 0x1141bd800d011a05b2006c12d0c4a127494492d503ee04c42158c2104f6461c96691ab278a00cc9398013081a06742cd400b80061244004c003001a0024003800b00a656a40968d5b0426011c0228089008605b460e854708de16d440180cd1011003600180010c4a10cc0554009800e014421680090006002e9a8800080130f6c0fb8131184a504c026400780060004977800a8007001cb2a8002800f03b40038009002a00342e5800f002e0014033809d0252049c2328219262e03d457387fd0fea040c07e823b046e235444482bb1c36232c29a400f803200240018007002a003400793170fea4554444962b183a0004b37807c801f172c234805b017a03040074019800e05d40004017800200ec058401580060234006c001000e00ec0048045001600e498b87f90fe204c490e40078012000412a82a30006001c0068170801f58ac445889325761fcc4059518800f000c0078007008e0144900846f08d2112c12483570112135c01a814f183a006440180f9102648c424e80d6800f001c001400f8006002c0038001015e00bc96a849d012e04345b6800f01ae03641e1806505a2006c010400f80020954151849d012e2db4b5c808280070134076800f0012000c02880b3004a011410c95512a7203d43fa848f099e133407c915501b20054119952515310056000954f1ba202249cc8c1d15b6156c023400f800205d4001c00904960132000c017001e0044007801f04aa000c05b91490002112c00383fb003e095405b806b0a9202c4071802b0175001e2258035093a02fc7268d572cb1000600f8255000602dc8a480150002001c212804100460e942aa8ab10cd6009c2128255016e4524025802914e1001e0008015003e095400180b72292001c0118555003a009e095808f004e03ba00ec01f0006095405b9149002a000400380230aaa0e9426f8471003a00a453b8a6f14f20d5c27b866b014629cc53885fb05f603ac53d4029828a13cc015807e803b007c0018255016e452400a8001000e008c2aa83a509be11c48eb835723662adc03a8ab909f6149c29681410bf639f2003c4df08e214bc12a80b7000a1e242ac828310fa1dd425984ad02c60b1c1c683830712001c034867e8003005400f8255000602dc8a48001084a0074aa78530803b156408281352aa60174031812307f90006a2f8015003e095400180b72292007401183a52a9e04b41eb800124e1008e06d80570056044a00ed23309be11c42ac921f006e484c2168a63158605f40bf8a51119e2ac200ac01f04aa000c05b9149002a01ac2a4855501c6093c02980b8802b007c12a8003016e45249198e412d56) (ReplayFast.packedGroup 1 0xa00fc00880ed000210f400140018002000c00380510012002c252918d089e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39355 : (runProg 6 (evenMask 217) (s39355,get4 s39355 0) p39355).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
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
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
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
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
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
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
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
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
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
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5898 := (m.poolC false [17] [24, 58] 0 1 (by decide))
  have Z5899 := (m.poolC false [17] [24, 58] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6239 := (m.poolC false [12, 17] [58] 0 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 29] [58] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 29] [58] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [58] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 46] [58] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 54] [58] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 51] [58] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 54] [58] 0 0 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6695 := (m.poolC false [51, 54] [58] 0 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h7 h8 h18 h36 h38 h44 h56 h71 h74 h78 h82 h85 h104 h108 h110
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u7 (R u1 Z207 1) 7) 37)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s39355 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3382,(R (R Z7399 u18 18) u82 82),(R u1 Z3 1)⟩,⟨(R u85 Z1070 85),(R Z4572 u36 36),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1765,Z5328,Z1765,Z1765⟩,⟨Z2693,(R (R (R Z6371 u18 18) u82 82) u104 104),Z2693,Z2693⟩⟩,⟨⟨Z192,Z3633,(R (R Z7530 u18 18) u82 82),Z192⟩,⟨Z1244,(R Z4786 u8 8),Z1244,Z1244⟩,⟨(R u57 Z2067 57),Z5514,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2886,(R Z6612 u104 104),Z2886,Z2886⟩⟩,⟨⟨(R u44 Z584 44),Z3873,Z7765,(R u44 Z584 44)⟩,⟨(R u91 Z1429 91),(R Z4919 u78 78),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u110 (R Z2377 u78 78) 110),(R (R Z5783 u36 36) u56 56),(R u110 (R Z2377 u78 78) 110),(R u110 (R Z2377 u78 78) 110)⟩,⟨(R u44 Z3071 44),Z6839,(R u44 Z3071 44),(R u44 Z3071 44)⟩⟩,⟨⟨(R Z798 u8 8),(R Z4216 u36 36),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u91 Z1584 91),(R Z5099 u78 78),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2563 u18 18),Z6062,(R Z2563 u18 18),(R Z2563 u18 18)⟩,⟨Z3259,Z6998,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3465,Z7434,(R (R u65 Z34 65) u69 69)⟩,⟨(R u85 Z1124 85),Z4648,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1860,Z5370,Z1860,Z1860⟩,⟨(R u101 Z2738 101),(R (R Z6396 u18 18) u82 82),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R (R u7 (R Z322 u5 5) 7) u8 8),Z3690,(R (R Z7561 u18 18) u82 82),(R (R u7 (R Z322 u5 5) 7) u8 8)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z4822 u8 8) u56 56),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u74 Z2163 74),(R Z5594 u56 56),(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨(R u57 Z2923 57),Z6702,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z628,(R Z3984 u8 8),(R Z7811 u104 104),Z628⟩,⟨Z1502,Z4977,Z1502,Z1502⟩,⟨Z2407,(R Z5847 u56 56),Z2407,Z2407⟩,⟨(R u121 Z3132 121),Z6875,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R Z825 u78 78),Z4308,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1622,(R (R (R Z5153 u36 36) u56 56) u78 78),Z1622,Z1622⟩,⟨(R Z2593 u82 82),Z6247,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨(R Z3288 u56 56),Z7029,(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3538,(R Z7467 u104 104),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1168 7),Z4708,(R u7 Z1168 7),(R u7 Z1168 7)⟩,⟨(R u101 Z1896 101),(R Z5408 u56 56),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2790,Z6517,Z2790,Z2790⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3780,(R Z7662 u104 104),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u91 Z1380 91),(R (R Z4860 u8 8) u36 36),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u44 Z2226 44),Z5680,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2945 121),Z6769,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R (R Z697 u10 10) u46 46),(R Z4044 u8 8),(R (R Z697 u10 10) u46 46),(R (R Z697 u10 10) u46 46)⟩,⟨Z1518,Z5026,Z1518,Z1518⟩,⟨Z2434,Z5954,Z2434,Z2434⟩,⟨(R Z3183 u46 46),(R (R Z6932 u18 18) u82 82),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u91 Z964 91),Z4412,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1644,Z5196,Z1644,Z1644⟩,⟨Z2641,Z6301,Z2641,Z2641⟩,⟨Z3304,(R (R Z7316 u18 18) u82 82),Z3304,Z3304⟩⟩⟩,⟨⟨⟨Z175,Z3575,(R (R Z7510 u18 18) u82 82),Z175⟩,⟨(R (R Z1225 u8 8) u56 56),(R (R Z4757 u8 8) u78 78),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u37 Z1969 37),(R Z5467 u36 36),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R Z2830 u56 56),Z6564,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z512,Z3825,(R Z7733 u104 104),Z512⟩,⟨(R u27 Z1397 27),(R (R Z4890 u8 8) u56 56),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u110 (R u101 Z2307 101) 110),(R Z5748 u56 56),(R u110 (R u101 Z2307 101) 110),(R u110 (R u101 Z2307 101) 110)⟩,⟨(R u121 Z2978 121),(R (R Z6795 u18 18) u82 82),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z766,(R Z4124 u78 78),Z766,Z766⟩,⟨(R Z1549 u78 78),(R (R Z5069 u56 56) u78 78),(R Z1549 u78 78),(R Z1549 u78 78)⟩,⟨(R (R Z2486 u104 104) u108 108),(R Z6000 u104 104),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨(R u110 Z3204 110),(R (R Z6956 u18 18) u82 82),(R u110 Z3204 110),(R u110 Z3204 110)⟩⟩,⟨⟨(R Z1013 u18 18),Z4508,(R Z1013 u18 18),(R Z1013 u18 18)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5269 u36 36),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2677,(R (R Z6354 u18 18) u82 82),Z2677,Z2677⟩,⟨Z3322,Z7357,Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3388,(R (R (R Z7403 u18 18) u82 82) u104 104),(R u1 Z11 1)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z4588 u36 36),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R Z1789 u36 36),(R Z5342 u36 36),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2697,(R (R Z6384 u18 18) u82 82),Z2697,Z2697⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3642,(R (R Z7536 u18 18) u82 82),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1248,(R Z4793 u8 8),Z1248,Z1248⟩,⟨(R u121 Z2102 121),Z5527,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2892,(R Z6620 u104 104),Z2892,Z2892⟩⟩,⟨⟨(R u74 Z593 74),Z3877,(R Z7772 u104 104),(R u74 Z593 74)⟩,⟨(R Z1469 u21 21),Z4925,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u110 (R Z2381 u78 78) 110),(R Z5788 u36 36),(R u110 (R Z2381 u78 78) 110),(R u110 (R Z2381 u78 78) 110)⟩,⟨(R Z3099 u108 108),Z6847,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R Z803 u8 8),Z4252,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u91 Z1591 91),(R Z5112 u78 78),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2568,(R Z6070 u104 104),Z2568,Z2568⟩,⟨Z3264,Z7004,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3475,Z7444,(R u1 Z42 1)⟩,⟨(R u85 Z1131 85),(R Z4660 u56 56),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R Z1868 u108 108),(R (R Z5378 u36 36) u56 56),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u101 (R u85 Z2746 85) 101),Z6454,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨Z390,Z3696,(R (R Z7565 u18 18) u82 82),Z390⟩,⟨(R Z1330 u10 10),(R Z4842 u8 8),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2181,(R Z5616 u36 36),Z2181,Z2181⟩,⟨(R u121 Z2931 121),(R (R Z6717 u18 18) u82 82),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z644 u5 5),(R Z4000 u8 8),(R Z7815 u104 104),(R Z644 u5 5)⟩,⟨Z1506,(R Z4992 u36 36),Z1506,Z1506⟩,⟨Z2416,(R Z5853 u56 56),Z2416,Z2416⟩,⟨(R u121 Z3142 121),Z6882,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R Z829 u78 78),Z4344,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1628,(R Z5171 u78 78),Z1628,Z1628⟩,⟨Z2606,Z6254,Z2606,Z2606⟩,⟨Z3292,Z7035,Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3545,Z7482,(R u65 Z118 65)⟩,⟨(R u85 Z1178 85),Z4724,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u101 (R Z1904 u69 69) 101),(R Z5413 u56 56),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2797,Z6522,Z2797,Z2797⟩⟩,⟨⟨(R u74 Z489 74),Z3787,Z7678,(R u74 Z489 74)⟩,⟨(R u91 Z1384 91),(R (R Z4865 u8 8) u36 36),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u44 Z2233 44),Z5691,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u57 Z2950 57),Z6776,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u7 Z729 7),Z4064,(R u7 Z729 7),(R u7 Z729 7)⟩,⟨Z1526,Z5039,Z1526,Z1526⟩,⟨(R u44 Z2442 44),Z5970,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨(R u110 Z3192 110),Z6941,(R u110 Z3192 110),(R u110 Z3192 110)⟩⟩,⟨⟨(R u91 Z973 91),Z4444,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1649,Z5235,Z1649,Z1649⟩,⟨Z2646,Z6306,Z2646,Z2646⟩,⟨Z3308,Z7333,Z3308,Z3308⟩⟩⟩,⟨⟨⟨Z179,Z3593,(R (R (R Z7514 u18 18) u82 82) u104 104),Z179⟩,⟨Z1232,(R (R Z4765 u8 8) u78 78),Z1232,Z1232⟩,⟨(R u37 (R u7 Z1973 7) 37),(R Z5484 u56 56),(R u37 (R u7 Z1973 7) 37),(R u37 (R u7 Z1973 7) 37)⟩,⟨Z2837,(R Z6570 u104 104),Z2837,Z2837⟩⟩,⟨⟨(R u91 Z544 91),Z3837,Z7739,(R u91 Z544 91)⟩,⟨(R u27 Z1401 27),(R (R Z4898 u8 8) u56 56),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2316 101),(R Z5762 u36 36),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2982 121),(R (R Z6801 u18 18) u82 82),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z774 u71 71),(R Z4148 u78 78),(R Z774 u71 71),(R Z774 u71 71)⟩,⟨Z1553,(R Z5076 u78 78),Z1553,Z1553⟩,⟨(R u57 Z2503 57),Z6016,(R u57 Z2503 57),(R u57 Z2503 57)⟩,⟨Z3220,Z6973,Z3220,Z3220⟩⟩,⟨⟨Z1025,Z4524,Z1025,Z1025⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5275 u36 36),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2681,(R (R Z6359 u18 18) u82 82),Z2681,Z2681⟩,⟨Z3339,Z7361,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3441,(R (R Z7409 u18 18) u82 82),(R u65 Z22 65)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R Z4608 u56 56),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨Z1812,Z5356,Z1812,Z1812⟩,⟨(R u37 Z2703 37),(R (R Z6388 u18 18) u82 82),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z289,Z3649,(R (R (R Z7542 u18 18) u82 82) u104 104),Z289⟩,⟨Z1252,(R (R Z4803 u8 8) u36 36),Z1252,Z1252⟩,⟨(R u44 Z2119 44),(R (R Z5547 u36 36) u56 56),(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨Z2900,(R Z6627 u104 104),Z2900,Z2900⟩⟩,⟨⟨(R u74 Z605 74),Z3882,Z7788,(R u74 Z605 74)⟩,⟨(R u85 Z1481 85),Z4930,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2389,Z5799,Z2389,Z2389⟩,⟨(R Z3103 u108 108),Z6854,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z811,Z4272,Z811,Z811⟩,⟨(R u91 Z1598 91),(R Z5121 u78 78),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2579,Z6088,Z2579,Z2579⟩,⟨Z3270,Z7008,Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3509,Z7451,(R u74 (R u65 Z66 65) 74)⟩,⟨Z1141,Z4676,Z1141,Z1141⟩,⟨(R u37 Z1885 37),Z5383,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2771,(R Z6464 u104 104),Z2771,Z2771⟩⟩,⟨⟨(R (R Z401 u71 71) u104 104),Z3753,(R Z7644 u104 104),(R (R Z401 u71 71) u104 104)⟩,⟨(R u74 Z1352 74),(R (R Z4849 u8 8) u36 36),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2211,Z5636,Z2211,Z2211⟩,⟨(R u121 Z2935 121),(R Z6723 u104 104),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R Z668 u69 69) u78 78),(R Z4016 u8 8),Z7846,(R (R Z668 u69 69) u78 78)⟩,⟨Z1510,Z4999,Z1510,Z1510⟩,⟨Z2425,(R Z5857 u56 56),Z2425,Z2425⟩,⟨(R u121 Z3150 121),Z6922,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u65 Z872 65),Z4364,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1632,(R Z5178 u78 78),Z1632,Z1632⟩,⟨Z2621,Z6274,Z2621,Z2621⟩,⟨Z3296,Z7303,Z3296,Z3296⟩⟩⟩,⟨⟨⟨Z141,Z3563,Z7488,Z141⟩,⟨(R u85 Z1189 85),(R (R Z4741 u8 8) u36 36),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u110 (R u101 Z1939 101) 110),(R Z5439 u56 56),(R u110 (R u101 Z1939 101) 110),(R u110 (R u101 Z1939 101) 110)⟩,⟨Z2803,Z6533,Z2803,Z2803⟩⟩,⟨⟨(R u74 Z501 74),Z3810,Z7688,(R u74 Z501 74)⟩,⟨(R u91 Z1389 91),(R Z4876 u8 8),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u44 Z2242 44),Z5705,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u57 Z2954 57),Z6782,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u7 Z744 7),Z4088,(R u7 Z744 7),(R u7 Z744 7)⟩,⟨Z1531,(R Z5051 u56 56),Z1531,Z1531⟩,⟨(R u44 Z2452 44),Z5981,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨(R u110 Z3196 110),Z6945,(R u110 Z3196 110),(R u110 Z3196 110)⟩⟩,⟨⟨(R u91 Z982 91),Z4464,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1653,Z5251,Z1653,Z1653⟩,⟨Z2656,Z6313,Z2656,Z2656⟩,⟨Z3312,Z7340,Z3312,Z3312⟩⟩⟩,⟨⟨⟨Z184,Z3613,(R (R Z7520 u18 18) u82 82),Z184⟩,⟨Z1236,(R (R Z4774 u8 8) u36 36),Z1236,Z1236⟩,⟨(R u101 Z1998 101),Z5496,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2841,Z6582,Z2841,Z2841⟩⟩,⟨⟨(R u91 Z555 91),Z3858,(R Z7745 u104 104),(R u91 Z555 91)⟩,⟨(R u91 Z1421 91),(R Z4902 u8 8),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u110 Z2356 110),(R Z5771 u36 36),(R u110 Z2356 110),(R u110 Z2356 110)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z6805 u18 18) u82 82),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z778,(R Z4164 u78 78),Z778,Z778⟩,⟨(R u27 Z1560 27),(R (R Z5084 u56 56) u78 78),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u121 Z2525 121),Z6038,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3239,Z6980,Z3239,Z3239⟩⟩,⟨⟨Z1035,(R Z4540 u56 56),Z1035,Z1035⟩,⟨(R (R Z1735 u36 36) u38 38),Z5295,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2685,(R (R Z6363 u18 18) u82 82),Z2685,Z2685⟩,⟨Z3353,(R Z7372 u104 104),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3449,(R Z7426 u104 104),(R u65 Z27 65)⟩,⟨Z1111,Z4632,Z1111,Z1111⟩,⟨Z1817,(R Z5363 u36 36),Z1817,Z1817⟩,⟨(R u101 Z2729 101),(R (R Z6392 u18 18) u82 82),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R (R Z297 u69 69) u78 78),Z3665,(R (R Z7557 u18 18) u82 82),(R (R Z297 u69 69) u78 78)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z4810 u8 8),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u74 Z2152 74),Z5587,(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨(R Z2909 u104 104),Z6692,(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨Z619,Z3890,Z7795,Z619⟩,⟨(R u85 Z1493 85),(R Z4948 u56 56),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2401,Z5820,Z2401,Z2401⟩,⟨(R u57 Z3112 57),(R Z6860 u104 104),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z821,Z4292,Z821,Z821⟩,⟨Z1617,(R Z5127 u78 78),Z1617,Z1617⟩,⟨(R Z2589 u82 82),(R (R Z6237 u18 18) u82 82),(R Z2589 u82 82),(R Z2589 u82 82)⟩,⟨Z3277,(R Z7014 u104 104),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3527,(R Z7463 u104 104),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1155,Z4692,Z1155,Z1155⟩,⟨(R u101 Z1891 101),Z5394,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R Z2778 u38 38),Z6493,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R Z405 u104 104),Z3763,Z7650,(R Z405 u104 104)⟩,⟨(R u27 Z1372 27),(R (R Z4855 u8 8) u56 56),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R Z2220 u108 108),(R Z5665 u36 36),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2941 121),Z6729,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z674,(R Z4032 u8 8),Z7852,Z674⟩,⟨Z1514,(R Z5018 u36 36),Z1514,Z1514⟩,⟨Z2430,(R Z5870 u56 56),Z2430,Z2430⟩,⟨Z3173,Z6928,Z3173,Z3173⟩⟩,⟨⟨(R u27 Z941 27),(R Z4384 u36 36),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1640,(R (R Z5187 u56 56) u78 78),Z1640,Z1640⟩,⟨Z2630,(R (R Z6293 u18 18) u82 82),Z2630,Z2630⟩,⟨Z3300,(R (R Z7310 u18 18) u82 82),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3569,(R (R (R Z7504 u18 18) u82 82) u104 104),(R (R Z167 u8 8) u36 36)⟩,⟨Z1206,(R (R Z4751 u8 8) u78 78),Z1206,Z1206⟩,⟨(R u37 Z1959 37),Z5451,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2821,Z6552,Z2821,Z2821⟩⟩,⟨⟨(R (R u74 Z508 74) u78 78),Z3818,Z7702,(R (R u74 Z508 74) u78 78)⟩,⟨(R u91 Z1393 91),(R (R Z4885 u8 8) u56 56),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u37 Z2291 37),(R Z5716 u36 36),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2974 121),Z6790,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z754,(R Z4108 u56 56),Z754,Z754⟩,⟨Z1539,(R Z5064 u78 78),Z1539,Z1539⟩,⟨(R u110 Z2464 110),Z5989,(R u110 Z2464 110),(R u110 Z2464 110)⟩,⟨(R u110 Z3200 110),(R (R Z6950 u18 18) u82 82),(R u110 Z3200 110),(R u110 Z3200 110)⟩⟩,⟨⟨Z1008,Z4488,Z1008,Z1008⟩,⟨Z1657,Z5259,Z1657,Z1657⟩,⟨(R (R Z2673 u36 36) u56 56),Z6342,(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩,⟨Z3316,Z7349,Z3316,Z3316⟩⟩⟩,⟨⟨⟨Z188,Z3617,(R (R Z7526 u18 18) u82 82),Z188⟩,⟨Z1240,(R (R Z4780 u8 8) u56 56),Z1240,Z1240⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z5506,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2855,Z6600,Z2855,Z2855⟩⟩,⟨⟨Z565,Z3862,Z7760,Z565⟩,⟨(R u91 Z1425 91),(R Z4908 u78 78),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u110 Z2367 110),(R Z5776 u36 36),(R u110 Z2367 110),(R u110 Z2367 110)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6830,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z787,(R Z4184 u78 78),Z787,Z787⟩,⟨(R u27 Z1570 27),(R Z5091 u78 78),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2547,(R (R Z6046 u18 18) u82 82),Z2547,Z2547⟩,⟨Z3247,Z6990,Z3247,Z3247⟩⟩,⟨⟨(R Z1039 u82 82),(R Z4556 u36 36),(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨Z1760,(R Z5309 u56 56),Z1760,Z1760⟩,⟨Z2689,(R (R Z6367 u18 18) u82 82),Z2689,Z2689⟩,⟨Z3375,(R Z7376 u104 104),Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3384,(R (R Z7400 u18 18) u82 82),(R u1 Z5 1)⟩,⟨(R u85 Z1072 85),(R (R Z4576 u36 36) u56 56),(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R Z1786 u36 36),(R Z5336 u56 56),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2694,(R (R (R Z6372 u18 18) u82 82) u104 104),Z2694,Z2694⟩⟩,⟨⟨Z193,Z3635,(R (R (R Z7531 u18 18) u82 82) u104 104),Z193⟩,⟨Z1245,(R Z4787 u8 8),Z1245,Z1245⟩,⟨(R u57 Z2070 57),Z5523,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2887,(R Z6614 u104 104),Z2887,Z2887⟩⟩,⟨⟨(R u44 Z585 44),Z3874,Z7767,(R u44 Z585 44)⟩,⟨(R u91 Z1430 91),Z4921,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u110 (R Z2378 u78 78) 110),(R (R Z5784 u36 36) u56 56),(R u110 (R Z2378 u78 78) 110),(R u110 (R Z2378 u78 78) 110)⟩,⟨Z3074,Z6843,Z3074,Z3074⟩⟩,⟨⟨(R Z799 u8 8),Z4228,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u91 Z1585 91),(R Z5100 u78 78),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2564 u18 18),Z6065,(R Z2564 u18 18),(R Z2564 u18 18)⟩,⟨Z3260,Z6999,Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z35,Z3469,Z7440,Z35⟩,⟨(R u85 Z1125 85),Z4652,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R (R Z1865 u104 104) u108 108),(R Z5374 u36 36),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R u101 Z2740 101),(R (R Z6398 u18 18) u82 82),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R (R u7 (R Z323 u5 5) 7) u8 8),Z3691,(R (R Z7562 u18 18) u82 82),(R (R u7 (R Z323 u5 5) 7) u8 8)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z4827 u8 8),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2170,Z5595,Z2170,Z2170⟩,⟨(R u57 Z2925 57),Z6708,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R Z639 u5 5),(R Z3988 u8 8),(R Z7812 u104 104),(R Z639 u5 5)⟩,⟨Z1503,Z4979,Z1503,Z1503⟩,⟨Z2411,(R Z5848 u56 56),Z2411,Z2411⟩,⟨(R u121 Z3136 121),Z6876,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R Z826 u78 78),Z4312,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1624,(R (R Z5156 u36 36) u78 78),Z1624,Z1624⟩,⟨Z2594,Z6248,Z2594,Z2594⟩,⟨(R Z3289 u56 56),Z7030,(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3539,Z7479,(R u1 Z103 1)⟩,⟨(R Z1170 u21 21),(R Z4712 u56 56),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u101 Z1898 101),Z5410,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2792,Z6518,Z2792,Z2792⟩⟩,⟨⟨(R u65 Z443 65),Z3783,(R Z7663 u104 104),(R u65 Z443 65)⟩,⟨(R u91 Z1381 91),(R (R Z4861 u8 8) u36 36),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u44 Z2227 44),Z5684,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨Z2946,(R Z6771 u104 104),Z2946,Z2946⟩⟩,⟨⟨Z724,(R Z4048 u8 8),Z724,Z724⟩,⟨Z1519,Z5029,Z1519,Z1519⟩,⟨Z2435,Z5956,Z2435,Z2435⟩,⟨Z3186,Z6934,Z3186,Z3186⟩⟩,⟨⟨(R u91 Z967 91),Z4416,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1646,Z5201,Z1646,Z1646⟩,⟨Z2642,Z6303,Z2642,Z2642⟩,⟨Z3305,(R (R Z7317 u18 18) u82 82),Z3305,Z3305⟩⟩⟩,⟨⟨⟨Z176,Z3577,(R (R Z7511 u18 18) u82 82),Z176⟩,⟨(R (R Z1227 u8 8) u56 56),(R (R (R Z4758 u8 8) u36 36) u78 78),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u37 Z1970 37),(R (R Z5469 u36 36) u56 56),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R Z2831 u56 56),Z6566,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R u27 Z518 27),Z3830,Z7736,(R u27 Z518 27)⟩,⟨(R u27 Z1398 27),(R Z4891 u8 8),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u110 (R u101 Z2310 101) 110),(R Z5749 u56 56),(R u110 (R u101 Z2310 101) 110),(R u110 (R u101 Z2310 101) 110)⟩,⟨(R u121 Z2979 121),(R (R Z6796 u18 18) u82 82),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z771 u71 71),(R Z4128 u78 78),(R Z771 u71 71),(R Z771 u71 71)⟩,⟨(R Z1550 u78 78),(R Z5070 u78 78),(R Z1550 u78 78),(R Z1550 u78 78)⟩,⟨(R u57 Z2490 57),Z6009,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3206,(R (R Z6957 u18 18) u82 82),Z3206,Z3206⟩⟩,⟨⟨(R Z1015 u18 18),Z4512,(R Z1015 u18 18),(R Z1015 u18 18)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5270 u36 36),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2678,(R (R Z6356 u18 18) u82 82),Z2678,Z2678⟩,⟨Z3326,Z7358,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3390,(R (R Z7406 u18 18) u82 82),(R (R u1 Z18 1) u5 5)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z4592,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨Z1791,(R Z5348 u56 56),Z1791,Z1791⟩,⟨Z2698,(R (R Z6385 u18 18) u82 82),Z2698,Z2698⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3644,(R (R Z7537 u18 18) u82 82),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1249,(R (R Z4795 u8 8) u56 56),Z1249,Z1249⟩,⟨(R u121 Z2106 121),Z5529,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2894,(R Z6622 u104 104),Z2894,Z2894⟩⟩,⟨⟨Z596,Z3879,(R Z7773 u104 104),Z596⟩,⟨Z1470,(R Z4927 u36 36),Z1470,Z1470⟩,⟨Z2382,Z5789,Z2382,Z2382⟩,⟨Z3100,(R Z6848 u104 104),Z3100,Z3100⟩⟩,⟨⟨Z808,Z4256,Z808,Z808⟩,⟨(R u91 Z1592 91),(R Z5115 u78 78),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2570,(R Z6072 u104 104),Z2570,Z2570⟩,⟨Z3265,Z7005,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3479,(R Z7445 u104 104),(R u65 Z62 65)⟩,⟨Z1135,Z4664,Z1135,Z1135⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z5379 u36 36),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2753,Z6456,Z2753,Z2753⟩⟩,⟨⟨Z391,Z3727,(R (R Z7566 u18 18) u82 82),Z391⟩,⟨(R (R Z1331 u10 10) u18 18),(R (R Z4845 u8 8) u56 56),(R (R Z1331 u10 10) u18 18),(R (R Z1331 u10 10) u18 18)⟩,⟨Z2188,Z5633,Z2188,Z2188⟩,⟨(R u121 Z2932 121),Z6719,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z663,(R Z4004 u8 8),(R Z7816 u104 104),Z663⟩,⟨Z1507,Z4994,Z1507,Z1507⟩,⟨Z2417,Z5854,Z2417,Z2417⟩,⟨(R u121 Z3143 121),Z6883,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z830,Z4352,Z830,Z830⟩,⟨Z1629,(R (R Z5174 u56 56) u78 78),Z1629,Z1629⟩,⟨Z2613,Z6258,Z2613,Z2613⟩,⟨Z3293,Z7036,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3546,Z7483,(R u65 Z129 65)⟩,⟨Z1181,Z4728,Z1181,Z1181⟩,⟨(R u110 (R u101 Z1936 101) 110),(R Z5414 u56 56),(R u110 (R u101 Z1936 101) 110),(R u110 (R u101 Z1936 101) 110)⟩,⟨Z2800,Z6524,Z2800,Z2800⟩⟩,⟨⟨(R u74 Z495 74),Z3789,Z7679,(R u74 Z495 74)⟩,⟨(R u91 Z1385 91),(R (R Z4867 u8 8) u36 36),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u44 Z2235 44),Z5693,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u57 Z2951 57),Z6777,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u7 Z732 7),Z4076,(R u7 Z732 7),(R u7 Z732 7)⟩,⟨Z1527,Z5040,Z1527,Z1527⟩,⟨Z2443,(R (R Z5973 u18 18) u82 82),Z2443,Z2443⟩,⟨Z3193,Z6942,Z3193,Z3193⟩⟩,⟨⟨(R u91 Z977 91),Z4452,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1650,Z5240,Z1650,Z1650⟩,⟨Z2647,Z6308,Z2647,Z2647⟩,⟨Z3309,Z7334,Z3309,Z3309⟩⟩⟩,⟨⟨⟨Z180,Z3595,(R (R Z7517 u18 18) u82 82),Z180⟩,⟨Z1233,(R (R Z4766 u8 8) u78 78),Z1233,Z1233⟩,⟨(R u37 (R u7 Z1974 7) 37),(R Z5490 u56 56),(R u37 (R u7 Z1974 7) 37),(R u37 (R u7 Z1974 7) 37)⟩,⟨Z2838,(R Z6571 u104 104),Z2838,Z2838⟩⟩,⟨⟨(R u91 Z548 91),Z3839,Z7740,(R u91 Z548 91)⟩,⟨(R u27 Z1402 27),(R (R Z4899 u8 8) u56 56),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u101 Z2317 101),(R Z5765 u36 36),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z2999,(R (R Z6802 u18 18) u82 82),Z2999,Z2999⟩⟩,⟨⟨(R Z775 u71 71),(R (R Z4152 u36 36) u78 78),(R Z775 u71 71),(R Z775 u71 71)⟩,⟨(R u27 Z1554 27),(R Z5077 u78 78),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u121 Z2516 121),Z6020,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3233,Z6977,Z3233,Z3233⟩⟩,⟨⟨Z1032,Z4528,Z1032,Z1032⟩,⟨Z1712,(R Z5276 u36 36),Z1712,Z1712⟩,⟨Z2682,(R (R Z6360 u18 18) u82 82),Z2682,Z2682⟩,⟨Z3341,(R Z7362 u104 104),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3443,(R (R Z7410 u18 18) u82 82),(R u65 Z23 65)⟩,⟨Z1095,Z4612,Z1095,Z1095⟩,⟨Z1813,Z5358,Z1813,Z1813⟩,⟨(R u37 Z2706 37),(R (R Z6389 u18 18) u82 82),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R (R Z294 u69 69) u78 78),Z3651,(R (R (R Z7543 u18 18) u82 82) u104 104),(R (R Z294 u69 69) u78 78)⟩,⟨Z1253,(R Z4806 u8 8),Z1253,Z1253⟩,⟨(R u44 Z2131 44),(R Z5548 u36 36),(R u44 Z2131 44),(R u44 Z2131 44)⟩,⟨Z2903,(R Z6628 u104 104),Z2903,Z2903⟩⟩,⟨⟨Z608,Z3883,Z7789,Z608⟩,⟨(R u85 Z1482 85),Z4932,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2392,(R Z5811 u56 56),Z2392,Z2392⟩,⟨Z3105,Z6855,Z3105,Z3105⟩⟩,⟨⟨Z812,(R Z4276 u36 36),Z812,Z812⟩,⟨Z1606,(R Z5122 u78 78),Z1606,Z1606⟩,⟨Z2581,Z6094,Z2581,Z2581⟩,⟨Z3271,(R Z7011 u104 104),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3510,Z7452,(R u65 Z68 65)⟩,⟨(R Z1147 u82 82),(R Z4680 u56 56),(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z5386 u56 56),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R (R Z2774 u38 38) u56 56),Z6476,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R (R Z402 u71 71) u104 104),Z3754,Z7647,(R (R Z402 u71 71) u104 104)⟩,⟨(R Z1355 u82 82),(R Z4850 u8 8),(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨Z2214,(R Z5639 u56 56),Z2214,Z2214⟩,⟨(R u121 Z2936 121),Z6726,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R Z669 u69 69) u78 78),(R Z4020 u8 8),Z7847,(R (R Z669 u69 69) u78 78)⟩,⟨Z1511,Z5000,Z1511,Z1511⟩,⟨Z2427,(R Z5858 u56 56),Z2427,Z2427⟩,⟨Z3155,Z6923,Z3155,Z3155⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4368,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1634,(R (R Z5179 u56 56) u78 78),Z1634,Z1634⟩,⟨Z2623,Z6276,Z2623,Z2623⟩,⟨Z3297,Z7304,Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3564,(R (R Z7501 u18 18) u82 82),(R (R Z163 u8 8) u36 36)⟩,⟨(R Z1199 u71 71),(R (R Z4747 u8 8) u56 56),(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R u110 (R u101 Z1940 101) 110),Z5441,(R u110 (R u101 Z1940 101) 110),(R u110 (R u101 Z1940 101) 110)⟩,⟨Z2804,Z6536,Z2804,Z2804⟩⟩,⟨⟨(R u74 Z505 74),Z3811,Z7693,(R u74 Z505 74)⟩,⟨(R u91 Z1390 91),(R (R Z4879 u8 8) u56 56),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u44 (R Z2248 u36 36) 44),(R Z5710 u36 36),(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨(R u57 Z2955 57),(R Z6785 u104 104),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z747,Z4092,Z747,Z747⟩,⟨Z1533,(R Z5053 u56 56),Z1533,Z1533⟩,⟨(R u44 Z2453 44),Z5985,(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3197,(R (R Z6947 u18 18) u82 82),Z3197,Z3197⟩⟩,⟨⟨Z985,Z4472,Z985,Z985⟩,⟨Z1654,Z5253,Z1654,Z1654⟩,⟨Z2662,(R Z6317 u104 104),Z2662,Z2662⟩,⟨Z3313,Z7341,Z3313,Z3313⟩⟩⟩,⟨⟨⟨Z185,Z3614,(R (R Z7521 u18 18) u82 82),Z185⟩,⟨Z1237,(R Z4775 u8 8),Z1237,Z1237⟩,⟨(R (R Z2009 u71 71) u104 104),(R Z5503 u56 56),(R (R Z2009 u71 71) u104 104),(R (R Z2009 u71 71) u104 104)⟩,⟨Z2850,Z6584,Z2850,Z2850⟩⟩,⟨⟨(R u91 Z557 91),Z3859,(R Z7746 u104 104),(R u91 Z557 91)⟩,⟨(R u91 Z1422 91),(R Z4903 u8 8),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u110 Z2358 110),(R Z5773 u36 36),(R u110 Z2358 110),(R u110 Z2358 110)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6819,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z780,(R Z4172 u78 78),Z780,Z780⟩,⟨(R u27 Z1564 27),(R Z5086 u78 78),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u121 Z2529 121),Z6040,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3240,Z6982,Z3240,Z3240⟩⟩,⟨⟨(R Z1036 u82 82),Z4544,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R Z1737 u38 38),Z5296,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2686,(R (R Z6364 u18 18) u82 82),Z2686,Z2686⟩,⟨Z3359,(R Z7373 u104 104),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3454,Z7429,(R u65 Z31 65)⟩,⟨Z1115,(R Z4636 u56 56),Z1115,Z1115⟩,⟨Z1847,Z5364,Z1847,Z1847⟩,⟨(R u101 Z2732 101),(R (R Z6393 u18 18) u82 82),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z3666,(R (R Z7558 u18 18) u82 82),(R (R Z298 u69 69) u78 78)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z4812 u8 8),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u110 Z2160 110),Z5589,(R u110 Z2160 110),(R u110 Z2160 110)⟩,⟨(R Z2910 u104 104),Z6695,(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨Z621,Z3891,(R Z7808 u104 104),Z621⟩,⟨Z1496,(R Z4962 u56 56),Z1496,Z1496⟩,⟨Z2403,(R Z5832 u56 56),Z2403,Z2403⟩,⟨(R u57 Z3116 57),(R Z6861 u104 104),(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨Z822,Z4296,Z822,Z822⟩,⟨Z1618,(R (R Z5134 u56 56) u78 78),Z1618,Z1618⟩,⟨(R Z2590 u82 82),(R (R Z6238 u18 18) u82 82),(R Z2590 u82 82),(R Z2590 u82 82)⟩,⟨Z3280,(R Z7015 u104 104),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3530,(R Z7464 u104 104),(R u1 Z92 1)⟩,⟨(R u7 Z1156 7),(R Z4696 u56 56),(R u7 Z1156 7),(R u7 Z1156 7)⟩,⟨(R u101 Z1892 101),(R Z5399 u56 56),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R (R Z2779 u38 38) u56 56),Z6494,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨Z406,Z3775,(R Z7652 u104 104),Z406⟩,⟨(R u27 Z1377 27),(R Z4856 u8 8),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2221 u108 108),(R (R Z5668 u36 36) u56 56),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2942 121),Z6730,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z679,(R (R Z4035 u8 8) u56 56),Z679,Z679⟩,⟨Z1515,(R Z5020 u36 36),Z1515,Z1515⟩,⟨Z2431,(R Z5871 u56 56),Z2431,Z2431⟩,⟨(R Z3179 u46 46),Z6929,(R Z3179 u46 46),(R Z3179 u46 46)⟩⟩,⟨⟨(R u27 Z945 27),Z4396,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1641,(R (R Z5188 u56 56) u78 78),Z1641,Z1641⟩,⟨Z2632,(R (R Z6294 u18 18) u82 82),Z2632,Z2632⟩,⟨Z3301,(R (R Z7311 u18 18) u82 82),Z3301,Z3301⟩⟩⟩,⟨⟨⟨Z172,Z3570,(R (R Z7507 u18 18) u82 82),Z172⟩,⟨Z1212,(R (R Z4753 u8 8) u78 78),Z1212,Z1212⟩,⟨(R u37 Z1960 37),Z5452,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2824,Z6554,Z2824,Z2824⟩⟩,⟨⟨(R u74 Z509 74),Z3820,Z7703,(R u74 Z509 74)⟩,⟨Z1394,(R Z4886 u8 8),Z1394,Z1394⟩,⟨(R u37 Z2294 37),(R Z5734 u56 56),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u121 Z2975 121),Z6791,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z757,Z4112,Z757,Z757⟩,⟨Z1541,(R Z5065 u78 78),Z1541,Z1541⟩,⟨(R u110 Z2465 110),Z5993,(R u110 Z2465 110),(R u110 Z2465 110)⟩,⟨(R u110 Z3201 110),(R (R (R Z6951 u18 18) u82 82) u104 104),(R u110 Z3201 110),(R u110 Z3201 110)⟩⟩,⟨⟨Z1009,Z4496,Z1009,Z1009⟩,⟨Z1658,Z5261,Z1658,Z1658⟩,⟨Z2674,Z6346,Z2674,Z2674⟩,⟨Z3317,Z7350,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z189,Z3619,(R (R Z7527 u18 18) u82 82),Z189⟩,⟨Z1241,(R Z4781 u8 8),Z1241,Z1241⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z5507,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨Z2856,(R Z6609 u104 104),Z2856,Z2856⟩⟩,⟨⟨(R u44 Z572 44),Z3864,Z7761,(R u44 Z572 44)⟩,⟨(R u91 Z1426 91),(R Z4914 u78 78),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u110 Z2369 110),(R Z5778 u36 36),(R u110 Z2369 110),(R u110 Z2369 110)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6835,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z789,(R Z4188 u78 78),Z789,Z789⟩,⟨(R u27 Z1571 27),(R (R Z5092 u36 36) u78 78),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2553,(R (R Z6047 u18 18) u82 82),Z2553,Z2553⟩,⟨Z3251,Z6992,Z3251,Z3251⟩⟩,⟨⟨Z1040,(R Z4560 u36 36),Z1040,Z1040⟩,⟨Z1761,Z5321,Z1761,Z1761⟩,⟨Z2690,(R (R Z6368 u18 18) u82 82),Z2690,Z2690⟩,⟨Z3376,Z7392,Z3376,Z3376⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3385,(R (R Z7401 u18 18) u82 82),(R u1 Z7 1)⟩,⟨(R u85 Z1073 85),(R Z4580 u36 36),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R Z1787 u36 36),Z5340,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2695,(R (R Z6381 u18 18) u82 82),Z2695,Z2695⟩⟩,⟨⟨Z247,Z3639,(R (R Z7534 u18 18) u82 82),Z247⟩,⟨Z1246,(R (R Z4789 u8 8) u36 36),Z1246,Z1246⟩,⟨(R u121 Z2093 121),Z5525,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2889,(R Z6616 u104 104),Z2889,Z2889⟩⟩,⟨⟨(R Z586 u10 10),Z3875,Z7768,(R Z586 u10 10)⟩,⟨Z1447,Z4923,Z1447,Z1447⟩,⟨(R u110 (R Z2379 u78 78) 110),(R (R Z5785 u36 36) u56 56),(R u110 (R Z2379 u78 78) 110),(R u110 (R Z2379 u78 78) 110)⟩,⟨Z3089,Z6845,Z3089,Z3089⟩⟩,⟨⟨(R Z801 u8 8),Z4244,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u91 Z1586 91),(R Z5102 u78 78),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2565 u18 18),Z6066,(R Z2565 u18 18),(R Z2565 u18 18)⟩,⟨Z3262,Z7000,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3470,Z7441,(R u1 Z36 1)⟩,⟨(R u85 Z1129 85),Z4656,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z5376 u36 36),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u101 (R u85 Z2742 85) 101),(R (R Z6400 u18 18) u82 82),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨(R (R u7 (R Z324 u5 5) 7) u8 8),Z3692,(R (R Z7563 u18 18) u82 82),(R (R u7 (R Z324 u5 5) 7) u8 8)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z4838 u8 8),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u44 Z2171 44),Z5596,(R u44 Z2171 44),(R u44 Z2171 44)⟩,⟨(R u57 Z2929 57),Z6715,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z640 u5 5),(R Z3992 u8 8),(R Z7813 u104 104),(R Z640 u5 5)⟩,⟨Z1504,Z4984,Z1504,Z1504⟩,⟨Z2414,(R Z5849 u56 56),Z2414,Z2414⟩,⟨(R u121 Z3137 121),Z6879,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R Z827 u78 78),Z4328,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1626,(R Z5162 u78 78),Z1626,Z1626⟩,⟨Z2600,Z6250,Z2600,Z2600⟩,⟨(R Z3290 u56 56),Z7031,(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3540,Z7480,(R u65 Z116 65)⟩,⟨(R u85 Z1175 85),(R Z4716 u56 56),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u101 Z1899 101),Z5411,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2794,Z6519,Z2794,Z2794⟩⟩,⟨⟨(R u65 Z450 65),Z3784,(R Z7664 u104 104),(R u65 Z450 65)⟩,⟨(R u91 Z1382 91),(R (R Z4863 u8 8) u36 36),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u44 Z2229 44),Z5688,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u57 Z2947 57),Z6774,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z726 7),(R Z4052 u78 78),(R u7 Z726 7),(R u7 Z726 7)⟩,⟨Z1520,(R Z5032 u56 56),Z1520,Z1520⟩,⟨(R u44 Z2440 44),Z5966,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨(R u110 Z3187 110),Z6936,(R u110 Z3187 110),(R u110 Z3187 110)⟩⟩,⟨⟨(R u91 Z970 91),Z4428,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1647,(R Z5204 u56 56),Z1647,Z1647⟩,⟨Z2644,Z6304,Z2644,Z2644⟩,⟨Z3306,(R (R Z7318 u18 18) u82 82),Z3306,Z3306⟩⟩⟩,⟨⟨⟨Z177,Z3579,(R (R Z7512 u18 18) u82 82),Z177⟩,⟨Z1228,(R (R Z4761 u8 8) u78 78),Z1228,Z1228⟩,⟨(R u37 (R u7 Z1971 7) 37),(R Z5472 u36 36),(R u37 (R u7 Z1971 7) 37),(R u37 (R u7 Z1971 7) 37)⟩,⟨Z2833,Z6568,Z2833,Z2833⟩⟩,⟨⟨(R u27 Z522 27),Z3833,Z7737,(R u27 Z522 27)⟩,⟨(R u27 Z1399 27),(R (R Z4894 u8 8) u56 56),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u110 (R u101 Z2311 101) 110),(R Z5760 u36 36),(R u110 (R u101 Z2311 101) 110),(R u110 (R u101 Z2311 101) 110)⟩,⟨(R u121 Z2980 121),(R (R Z6797 u18 18) u82 82),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z772 u71 71),(R Z4140 u78 78),(R Z772 u71 71),(R Z772 u71 71)⟩,⟨(R Z1551 u78 78),(R Z5072 u78 78),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u57 Z2493 57),Z6010,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3211,(R (R Z6958 u18 18) u82 82),Z3211,Z3211⟩⟩,⟨⟨Z1021,(R Z4516 u36 36),Z1021,Z1021⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z5273 u36 36) u56 56),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2679,(R (R Z6357 u18 18) u82 82),Z2679,Z2679⟩,⟨Z3327,Z7359,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3433,(R (R Z7407 u18 18) u82 82),(R u65 Z19 65)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z4596,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨Z1799,Z5352,Z1799,Z1799⟩,⟨Z2699,(R (R Z6386 u18 18) u82 82),Z2699,Z2699⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z3645,(R (R Z7538 u18 18) u82 82),(R (R Z272 u5 5) u38 38)⟩,⟨Z1250,(R Z4796 u8 8),Z1250,Z1250⟩,⟨Z2112,(R Z5542 u36 36),Z2112,Z2112⟩,⟨Z2896,(R Z6624 u104 104),Z2896,Z2896⟩⟩,⟨⟨(R u74 Z602 74),Z3880,(R Z7774 u104 104),(R u74 Z602 74)⟩,⟨(R u85 Z1475 85),Z4928,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2385,(R Z5792 u56 56),Z2385,Z2385⟩,⟨(R Z3101 u108 108),Z6851,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z809,Z4264,Z809,Z809⟩,⟨(R u91 Z1596 91),(R Z5116 u78 78),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2573,Z6082,Z2573,Z2573⟩,⟨Z3267,Z7006,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3483,Z7448,(R u74 (R u65 Z63 65) 74)⟩,⟨Z1136,Z4668,Z1136,Z1136⟩,⟨(R (R Z1870 u104 104) u108 108),(R Z5381 u36 36),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨Z2758,(R Z6461 u104 104),Z2758,Z2758⟩⟩,⟨⟨Z393,Z3750,Z7633,Z393⟩,⟨(R (R Z1332 u10 10) u18 18),(R Z4846 u8 8),(R (R Z1332 u10 10) u18 18),(R (R Z1332 u10 10) u18 18)⟩,⟨Z2207,(R Z5634 u56 56),Z2207,Z2207⟩,⟨(R u121 Z2933 121),Z6720,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z665 u69 69) u78 78),(R Z4008 u8 8),(R Z7817 u104 104),(R (R Z665 u69 69) u78 78)⟩,⟨Z1508,Z4995,Z1508,Z1508⟩,⟨Z2418,Z5855,Z2418,Z2418⟩,⟨(R u121 Z3144 121),(R (R Z6918 u18 18) u82 82),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R (R Z852 u18 18) u21 21),(R Z4356 u56 56),(R (R Z852 u18 18) u21 21),(R (R Z852 u18 18) u21 21)⟩,⟨Z1630,(R Z5176 u78 78),Z1630,Z1630⟩,⟨Z2616,(R Z6262 u104 104),Z2616,Z2616⟩,⟨Z3294,(R (R Z7293 u18 18) u82 82),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3550,Z7485,(R u65 Z130 65)⟩,⟨Z1183,Z4732,Z1183,Z1183⟩,⟨(R u101 Z1937 101),Z5431,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2801,Z6527,Z2801,Z2801⟩⟩,⟨⟨(R u74 Z499 74),Z3792,Z7680,(R u74 Z499 74)⟩,⟨(R u91 Z1387 91),(R (R Z4872 u8 8) u56 56),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u44 Z2236 44),Z5699,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u57 Z2952 57),(R (R Z6779 u18 18) u82 82),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u7 Z733 7),Z4080,(R u7 Z733 7),(R u7 Z733 7)⟩,⟨Z1528,(R Z5043 u56 56),Z1528,Z1528⟩,⟨Z2444,(R (R Z5974 u18 18) u82 82),Z2444,Z2444⟩,⟨(R u110 Z3194 110),Z6943,(R u110 Z3194 110),(R u110 Z3194 110)⟩⟩,⟨⟨(R u91 Z979 91),(R Z4456 u56 56),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1651,Z5244,Z1651,Z1651⟩,⟨Z2649,Z6309,Z2649,Z2649⟩,⟨Z3310,(R Z7335 u104 104),Z3310,Z3310⟩⟩⟩,⟨⟨⟨Z181,Z3596,(R (R Z7518 u18 18) u82 82),Z181⟩,⟨Z1234,(R Z4769 u8 8),Z1234,Z1234⟩,⟨(R u101 Z1995 101),Z5494,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2839,(R Z6572 u104 104),Z2839,Z2839⟩⟩,⟨⟨(R u91 Z550 91),Z3841,(R Z7743 u104 104),(R u91 Z550 91)⟩,⟨(R u27 Z1403 27),(R (R Z4900 u8 8) u56 56),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u101 Z2320 101),(R Z5767 u36 36),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z6803 u18 18) u82 82),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z776 u71 71),(R Z4156 u78 78),(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R u27 Z1558 27),(R (R Z5078 u36 36) u78 78),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u121 Z2519 121),Z6026,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3234,Z6978,Z3234,Z3234⟩⟩,⟨⟨Z1033,Z4532,Z1033,Z1033⟩,⟨(R (R Z1733 u36 36) u38 38),Z5285,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2683,(R (R Z6361 u18 18) u82 82),Z2683,Z2683⟩,⟨Z3351,Z7365,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3445,Z7424,(R u65 Z25 65)⟩,⟨Z1109,Z4616,Z1109,Z1109⟩,⟨Z1814,(R Z5359 u56 56),Z1814,Z1814⟩,⟨(R u37 Z2708 37),(R (R Z6390 u18 18) u82 82),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R (R Z295 u69 69) u78 78),Z3661,(R (R (R Z7544 u18 18) u82 82) u104 104),(R (R Z295 u69 69) u78 78)⟩,⟨Z1254,(R Z4807 u8 8),Z1254,Z1254⟩,⟨(R u110 Z2148 110),(R Z5550 u36 36),(R u110 Z2148 110),(R u110 Z2148 110)⟩,⟨(R Z2906 u104 104),Z6688,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R Z616 u108 108),Z3884,Z7790,(R Z616 u108 108)⟩,⟨Z1483,Z4934,Z1483,Z1483⟩,⟨Z2394,(R Z5813 u56 56),Z2394,Z2394⟩,⟨(R u57 Z3106 57),(R Z6858 u104 104),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z813,Z4284,Z813,Z813⟩,⟨Z1608,(R (R Z5123 u56 56) u78 78),Z1608,Z1608⟩,⟨Z2584,Z6096,Z2584,Z2584⟩,⟨Z3274,(R Z7012 u104 104),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3512,(R Z7453 u104 104),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1148,Z4684,Z1148,Z1148⟩,⟨(R u101 Z1889 101),Z5387,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R (R Z2776 u38 38) u56 56),Z6480,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨(R (R Z403 u71 71) u104 104),Z3756,Z7648,(R (R Z403 u71 71) u104 104)⟩,⟨(R u27 Z1363 27),(R Z4851 u8 8),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R Z2217 u108 108),Z5650,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2939 121),Z6727,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z670 u69 69),(R Z4024 u8 8),Z7849,(R Z670 u69 69)⟩,⟨Z1512,(R Z5013 u36 36),Z1512,Z1512⟩,⟨Z2428,(R Z5863 u56 56),Z2428,Z2428⟩,⟨Z3158,(R Z6924 u104 104),Z3158,Z3158⟩⟩,⟨⟨Z936,Z4372,Z936,Z936⟩,⟨Z1635,(R Z5180 u78 78),Z1635,Z1635⟩,⟨Z2626,Z6280,Z2626,Z2626⟩,⟨Z3298,(R (R Z7308 u18 18) u82 82),Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3566,(R (R Z7502 u18 18) u82 82),(R (R Z164 u8 8) u36 36)⟩,⟨Z1201,(R Z4748 u8 8),Z1201,Z1201⟩,⟨(R u101 Z1941 101),Z5443,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2805,(R Z6538 u104 104),Z2805,Z2805⟩⟩,⟨⟨(R (R u74 Z506 74) u78 78),Z3816,Z7694,(R (R u74 Z506 74) u78 78)⟩,⟨(R u91 Z1391 91),(R Z4880 u8 8),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u44 (R Z2249 u36 36) 44),(R Z5711 u36 36),(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R u57 Z2956 57),Z6788,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z751,Z4096,Z751,Z751⟩,⟨Z1535,(R Z5060 u78 78),Z1535,Z1535⟩,⟨(R u44 Z2454 44),Z5986,(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨(R u110 Z3198 110),(R (R Z6948 u18 18) u82 82),(R u110 Z3198 110),(R u110 Z3198 110)⟩⟩,⟨⟨Z989,(R Z4476 u36 36),Z989,Z989⟩,⟨Z1655,Z5255,Z1655,Z1655⟩,⟨(R (R Z2668 u36 36) u56 56),Z6329,(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩,⟨Z3314,Z7343,Z3314,Z3314⟩⟩⟩,⟨⟨⟨Z186,Z3615,(R (R Z7522 u18 18) u82 82),Z186⟩,⟨Z1238,(R Z4776 u8 8),Z1238,Z1238⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),(R Z5504 u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨Z2853,Z6588,Z2853,Z2853⟩⟩,⟨⟨(R u91 Z558 91),Z3860,(R Z7747 u104 104),(R u91 Z558 91)⟩,⟨(R u91 Z1423 91),(R Z4904 u78 78),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u110 Z2361 110),(R Z5774 u36 36),(R u110 Z2361 110),(R u110 Z2361 110)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z6821 u104 104),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z781,(R (R Z4176 u56 56) u78 78),Z781,Z781⟩,⟨(R u27 Z1565 27),(R Z5089 u78 78),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2537,Z6042,Z2537,Z2537⟩,⟨Z3245,Z6983,Z3245,Z3245⟩⟩,⟨⟨(R Z1037 u82 82),Z4548,(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨Z1752,Z5297,Z1752,Z1752⟩,⟨Z2687,(R (R Z6365 u18 18) u82 82),Z2687,Z2687⟩,⟨Z3372,(R Z7374 u104 104),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3456,Z7431,(R u65 Z32 65)⟩,⟨(R (R Z1117 u18 18) u21 21),Z4640,(R (R Z1117 u18 18) u21 21),(R (R Z1117 u18 18) u21 21)⟩,⟨Z1848,Z5365,Z1848,Z1848⟩,⟨(R u101 Z2734 101),(R (R Z6394 u18 18) u82 82),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u7 Z318 7),Z3670,(R (R Z7559 u18 18) u82 82),(R u7 Z318 7)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z4815 u8 8),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u110 (R u74 Z2161 74) 110),Z5591,(R u110 (R u74 Z2161 74) 110),(R u110 (R u74 Z2161 74) 110)⟩,⟨(R Z2911 u104 104),Z6698,(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨Z622,(R Z3976 u8 8),(R Z7809 u104 104),Z622⟩,⟨Z1500,Z4965,Z1500,Z1500⟩,⟨Z2404,(R Z5839 u56 56),Z2404,Z2404⟩,⟨(R u57 Z3117 57),(R Z6862 u104 104),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z823,(R Z4300 u56 56),Z823,Z823⟩,⟨Z1620,(R Z5135 u78 78),Z1620,Z1620⟩,⟨(R Z2591 u82 82),(R (R Z6239 u18 18) u82 82),(R Z2591 u82 82),(R Z2591 u82 82)⟩,⟨Z3283,Z7027,Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3531,(R Z7465 u104 104),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1158 7),Z4700,(R u7 Z1158 7),(R u7 Z1158 7)⟩,⟨(R u101 Z1894 101),Z5400,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2781,Z6497,Z2781,Z2781⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3776,Z7657,(R u74 (R u65 Z434 65) 74)⟩,⟨(R u91 Z1378 91),(R Z4857 u8 8),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2222,(R Z5671 u36 36),Z2222,Z2222⟩,⟨(R u121 Z2943 121),(R (R Z6765 u18 18) u82 82),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z685,(R (R Z4036 u8 8) u56 56),Z685,Z685⟩,⟨Z1516,Z5021,Z1516,Z1516⟩,⟨Z2432,(R (R Z5898 u18 18) u82 82),Z2432,Z2432⟩,⟨Z3180,Z6930,Z3180,Z3180⟩⟩,⟨⟨(R u27 Z953 27),Z4404,(R u27 Z953 27),(R u27 Z953 27)⟩,⟨Z1642,(R (R Z5189 u56 56) u78 78),Z1642,Z1642⟩,⟨Z2633,(R (R Z6295 u18 18) u82 82),Z2633,Z2633⟩,⟨Z3302,(R (R (R Z7312 u18 18) u82 82) u104 104),Z3302,Z3302⟩⟩⟩,⟨⟨⟨Z173,Z3572,(R (R Z7508 u18 18) u82 82),Z173⟩,⟨(R Z1222 u8 8),(R (R Z4755 u8 8) u78 78),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u37 Z1961 37),(R Z5460 u56 56),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R Z2827 u56 56),Z6556,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R (R u74 Z510 74) u78 78),Z3823,Z7727,(R (R u74 Z510 74) u78 78)⟩,⟨(R u27 Z1395 27),(R Z4887 u8 8),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u37 Z2296 37),(R Z5739 u56 56),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 Z2976 121),Z6792,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z760,Z4116,Z760,Z760⟩,⟨Z1544,(R Z5066 u78 78),Z1544,Z1544⟩,⟨Z2471,Z5996,Z2471,Z2471⟩,⟨Z3202,(R (R Z6954 u18 18) u82 82),Z3202,Z3202⟩⟩,⟨⟨(R Z1011 u18 18),(R Z4500 u56 56),(R Z1011 u18 18),(R Z1011 u18 18)⟩,⟨Z1659,Z5262,Z1659,Z1659⟩,⟨Z2675,Z6348,Z2675,Z2675⟩,⟨Z3319,Z7353,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z190,Z3620,(R (R Z7528 u18 18) u82 82),Z190⟩,⟨Z1242,(R Z4782 u8 8),Z1242,Z1242⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),Z5508,(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,⟨Z2857,(R Z6610 u104 104),Z2857,Z2857⟩⟩,⟨⟨(R u44 Z574 44),Z3866,Z7762,(R u44 Z574 44)⟩,⟨(R u91 Z1427 91),(R Z4916 u78 78),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u110 Z2372 110),(R Z5780 u36 36),(R u110 Z2372 110),(R u110 Z2372 110)⟩,⟨Z3052,Z6836,Z3052,Z3052⟩⟩,⟨⟨Z790,Z4192,Z790,Z790⟩,⟨(R u27 Z1572 27),(R Z5097 u78 78),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2558,(R (R Z6048 u18 18) u82 82),Z2558,Z2558⟩,⟨Z3257,Z6996,Z3257,Z3257⟩⟩,⟨⟨(R Z1041 u82 82),(R Z4564 u36 36),(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨Z1762,Z5322,Z1762,Z1762⟩,⟨Z2691,(R (R (R Z6369 u18 18) u82 82) u104 104),Z2691,Z2691⟩,⟨Z3378,Z7395,Z3378,Z3378⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3386,(R (R Z7402 u18 18) u82 82),(R u1 Z9 1)⟩,⟨(R u85 Z1077 85),(R Z4584 u36 36),(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R Z1788 u36 36),Z5341,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2696,(R (R Z6383 u18 18) u82 82),Z2696,Z2696⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3641,(R (R Z7535 u18 18) u82 82),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1247,(R Z4792 u8 8),Z1247,Z1247⟩,⟨(R u121 Z2100 121),Z5526,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2890,(R Z6618 u104 104),Z2890,Z2890⟩⟩,⟨⟨(R u74 Z592 74),Z3876,(R Z7771 u104 104),(R u74 Z592 74)⟩,⟨(R Z1468 u21 21),Z4924,(R Z1468 u21 21),(R Z1468 u21 21)⟩,⟨(R u110 (R Z2380 u78 78) 110),(R Z5787 u36 36),(R u110 (R Z2380 u78 78) 110),(R u110 (R Z2380 u78 78) 110)⟩,⟨Z3096,Z6846,Z3096,Z3096⟩⟩,⟨⟨(R Z802 u8 8),Z4248,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u91 Z1590 91),(R (R Z5111 u56 56) u78 78),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2567 u18 18),Z6068,(R Z2567 u18 18),(R Z2567 u18 18)⟩,⟨Z3263,(R Z7001 u104 104),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3472,Z7442,(R u1 Z39 1)⟩,⟨(R u85 Z1130 85),(R Z4659 u56 56),(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R Z1867 u104 104),(R Z5377 u36 36),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u101 (R u85 Z2745 85) 101),Z6452,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R u7 (R Z326 u5 5) 7),Z3694,(R (R Z7564 u18 18) u82 82),(R u7 (R Z326 u5 5) 7)⟩,⟨Z1307,(R (R Z4839 u8 8) u36 36),Z1307,Z1307⟩,⟨(R u44 Z2175 44),(R Z5604 u56 56),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u121 Z2930 121),Z6716,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z643 u5 5),(R Z3996 u8 8),(R Z7814 u104 104),(R Z643 u5 5)⟩,⟨Z1505,Z4989,Z1505,Z1505⟩,⟨Z2415,Z5850,Z2415,Z2415⟩,⟨(R u121 Z3138 121),Z6881,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z828,(R Z4332 u36 36),Z828,Z828⟩,⟨Z1627,(R Z5165 u78 78),Z1627,Z1627⟩,⟨Z2604,Z6252,Z2604,Z2604⟩,⟨Z3291,Z7033,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3542,Z7481,(R u65 Z117 65)⟩,⟨(R u85 Z1176 85),(R Z4720 u56 56),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u101 Z1901 101),(R Z5412 u56 56),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2795,Z6520,Z2795,Z2795⟩⟩,⟨⟨(R u74 Z488 74),Z3786,(R Z7665 u104 104),(R u74 Z488 74)⟩,⟨(R u91 Z1383 91),(R (R (R Z4864 u8 8) u36 36) u56 56),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u44 Z2230 44),Z5690,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u57 Z2948 57),Z6775,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z728,Z4060,Z728,Z728⟩,⟨Z1523,Z5033,Z1523,Z1523⟩,⟨(R u44 Z2441 44),Z5968,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3188,(R Z6938 u104 104),Z3188,Z3188⟩⟩,⟨⟨(R u91 Z971 91),(R Z4432 u36 36),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1648,Z5228,Z1648,Z1648⟩,⟨Z2645,Z6305,Z2645,Z2645⟩,⟨Z3307,(R (R Z7319 u18 18) u82 82),Z3307,Z3307⟩⟩⟩,⟨⟨⟨Z178,Z3589,(R (R Z7513 u18 18) u82 82),Z178⟩,⟨Z1231,(R (R (R Z4764 u8 8) u56 56) u78 78),Z1231,Z1231⟩,⟨(R u37 Z1972 37),Z5480,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2834,(R Z6569 u104 104),Z2834,Z2834⟩⟩,⟨⟨(R u27 Z531 27),Z3835,Z7738,(R u27 Z531 27)⟩,⟨(R u27 Z1400 27),(R Z4895 u8 8),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2313 101),(R Z5761 u36 36),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2981 121),(R (R (R Z6798 u18 18) u82 82) u104 104),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z773,(R Z4144 u78 78),Z773,Z773⟩,⟨(R Z1552 u78 78),(R Z5075 u78 78),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u57 Z2497 57),Z6012,(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3219,Z6972,Z3219,Z3219⟩⟩,⟨⟨Z1022,Z4520,Z1022,Z1022⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5274 u36 36),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2680,(R (R Z6358 u18 18) u82 82),Z2680,Z2680⟩,⟨Z3337,Z7360,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3437,(R (R Z7408 u18 18) u82 82),(R u65 Z21 65)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z4604,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨Z1801,(R Z5353 u36 36),Z1801,Z1801⟩,⟨Z2700,(R (R Z6387 u18 18) u82 82),Z2700,Z2700⟩⟩,⟨⟨Z285,Z3647,(R (R (R Z7541 u18 18) u82 82) u104 104),Z285⟩,⟨Z1251,(R Z4802 u8 8),Z1251,Z1251⟩,⟨Z2117,(R Z5543 u36 36),Z2117,Z2117⟩,⟨Z2898,(R Z6625 u104 104),Z2898,Z2898⟩⟩,⟨⟨(R u74 Z603 74),Z3881,(R Z7775 u104 104),(R u74 Z603 74)⟩,⟨Z1476,Z4929,Z1476,Z1476⟩,⟨Z2388,Z5793,Z2388,Z2388⟩,⟨(R Z3102 u108 108),Z6852,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z810,Z4268,Z810,Z810⟩,⟨(R u91 Z1597 91),(R Z5120 u78 78),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2578,Z6084,Z2578,Z2578⟩,⟨Z3268,Z7007,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3508,Z7449,(R u65 Z65 65)⟩,⟨Z1137,Z4672,Z1137,Z1137⟩,⟨(R u37 Z1880 37),Z5382,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2760,(R Z6463 u104 104),Z2760,Z2760⟩⟩,⟨⟨Z396,Z3752,Z7643,Z396⟩,⟨(R u74 Z1345 74),(R Z4847 u8 8),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨Z2209,Z5635,Z2209,Z2209⟩,⟨(R u121 Z2934 121),Z6722,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R Z666 u69 69) u78 78),(R (R Z4012 u8 8) u36 36),Z7843,(R (R Z666 u69 69) u78 78)⟩,⟨Z1509,Z4997,Z1509,Z1509⟩,⟨Z2420,Z5856,Z2420,Z2420⟩,⟨(R u121 Z3149 121),Z6920,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4360,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1631,(R Z5177 u78 78),Z1631,Z1631⟩,⟨Z2618,(R Z6264 u104 104),Z2618,Z2618⟩,⟨Z3295,(R Z7299 u104 104),Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3551,Z7487,(R Z139 u71 71)⟩,⟨(R u85 Z1187 85),(R Z4734 u8 8),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u101 Z1938 101),Z5432,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2802,Z6529,Z2802,Z2802⟩⟩,⟨⟨(R u74 Z500 74),Z3799,Z7683,(R u74 Z500 74)⟩,⟨(R u91 Z1388 91),(R Z4875 u8 8),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u44 Z2239 44),Z5700,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u57 Z2953 57),Z6781,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u7 Z739 7),(R Z4084 u36 36),(R u7 Z739 7),(R u7 Z739 7)⟩,⟨Z1530,Z5049,Z1530,Z1530⟩,⟨Z2445,(R (R Z5976 u18 18) u82 82),Z2445,Z2445⟩,⟨Z3195,Z6944,Z3195,Z3195⟩⟩,⟨⟨(R u91 Z980 91),Z4460,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1652,Z5249,Z1652,Z1652⟩,⟨Z2651,Z6310,Z2651,Z2651⟩,⟨Z3311,Z7339,Z3311,Z3311⟩⟩⟩,⟨⟨⟨Z182,Z3603,(R (R Z7519 u18 18) u82 82),Z182⟩,⟨Z1235,(R Z4773 u8 8),Z1235,Z1235⟩,⟨(R u101 Z1996 101),(R Z5495 u56 56),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2840,Z6581,Z2840,Z2840⟩⟩,⟨⟨(R u91 Z554 91),Z3854,(R Z7744 u104 104),(R u91 Z554 91)⟩,⟨(R u27 Z1404 27),(R Z4901 u8 8),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u101 Z2322 101),(R (R Z5770 u36 36) u56 56),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z6804 u18 18) u82 82),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z777,(R Z4160 u78 78),Z777,Z777⟩,⟨(R u27 Z1559 27),(R Z5083 u78 78),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u121 Z2523 121),Z6028,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3237,Z6979,Z3237,Z3237⟩⟩,⟨⟨Z1034,Z4536,Z1034,Z1034⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5294 u56 56),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2684,(R (R Z6362 u18 18) u82 82),Z2684,Z2684⟩,⟨Z3352,Z7367,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3446,Z7425,(R u65 Z26 65)⟩,⟨Z1110,Z4624,Z1110,Z1110⟩,⟨Z1815,Z5361,Z1815,Z1815⟩,⟨(R u37 Z2712 37),(R (R Z6391 u18 18) u82 82),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R Z296 u69 69),Z3663,(R (R (R Z7545 u18 18) u82 82) u104 104),(R Z296 u69 69)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z4809 u8 8) u56 56),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u110 (R u74 Z2150 74) 110),(R Z5568 u56 56),(R u110 (R u74 Z2150 74) 110),(R u110 (R u74 Z2150 74) 110)⟩,⟨(R Z2908 u104 104),Z6690,(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨Z618,Z3886,Z7792,Z618⟩,⟨(R u85 Z1487 85),Z4940,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2398,(R Z5819 u56 56),Z2398,Z2398⟩,⟨(R u57 Z3110 57),(R Z6859 u104 104),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z820,Z4288,Z820,Z820⟩,⟨Z1614,(R Z5124 u78 78),Z1614,Z1614⟩,⟨Z2588,Z6234,Z2588,Z2588⟩,⟨Z3276,(R Z7013 u104 104),Z3276,Z3276⟩⟩⟩,⟨⟨⟨Z88,Z3515,Z7460,Z88⟩,⟨(R u7 Z1154 7),Z4688,(R u7 Z1154 7),(R u7 Z1154 7)⟩,⟨(R u101 Z1890 101),Z5390,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R (R Z2777 u38 38) u56 56),Z6484,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨(R (R Z404 u71 71) u104 104),Z3757,Z7649,(R (R Z404 u71 71) u104 104)⟩,⟨(R u27 Z1365 27),(R Z4852 u8 8),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R Z2219 u108 108),(R Z5659 u56 56),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2940 121),Z6728,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z673,(R Z4028 u8 8),Z7850,Z673⟩,⟨Z1513,(R Z5014 u36 36),Z1513,Z1513⟩,⟨Z2429,(R Z5869 u56 56),Z2429,Z2429⟩,⟨Z3160,Z6927,Z3160,Z3160⟩⟩,⟨⟨(R u27 Z938 27),Z4380,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z1636,(R Z5184 u78 78),Z1636,Z1636⟩,⟨Z2627,Z6286,Z2627,Z2627⟩,⟨Z3299,(R (R Z7309 u18 18) u82 82),Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3568,(R (R Z7503 u18 18) u82 82),(R (R Z166 u8 8) u36 36)⟩,⟨Z1202,(R Z4750 u8 8),Z1202,Z1202⟩,⟨Z1958,(R Z5450 u56 56),Z1958,Z1958⟩,⟨Z2806,(R Z6540 u104 104),Z2806,Z2806⟩⟩,⟨⟨(R (R u74 Z507 74) u78 78),Z3817,Z7695,(R (R u74 Z507 74) u78 78)⟩,⟨(R u91 Z1392 91),(R Z4882 u8 8),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2276,(R Z5714 u36 36),Z2276,Z2276⟩,⟨(R u121 Z2973 121),Z6789,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z753,Z4104,Z753,Z753⟩,⟨Z1537,(R (R Z5063 u36 36) u78 78),Z1537,Z1537⟩,⟨Z2455,Z5988,Z2455,Z2455⟩,⟨Z3199,(R (R Z6949 u18 18) u82 82),Z3199,Z3199⟩⟩,⟨⟨Z995,Z4484,Z995,Z995⟩,⟨Z1656,(R Z5258 u36 36),Z1656,Z1656⟩,⟨(R (R Z2670 u36 36) u56 56),Z6330,(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,⟨Z3315,Z7344,Z3315,Z3315⟩⟩⟩,⟨⟨⟨Z187,Z3616,(R (R (R Z7523 u18 18) u82 82) u104 104),Z187⟩,⟨Z1239,(R Z4777 u8 8),Z1239,Z1239⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R Z5505 u56 56),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨Z2854,Z6598,Z2854,Z2854⟩⟩,⟨⟨Z560,Z3861,Z7759,Z560⟩,⟨(R u91 Z1424 91),(R Z4907 u78 78),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u110 Z2366 110),(R (R Z5775 u36 36) u56 56),(R u110 Z2366 110),(R u110 Z2366 110)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6829,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z784,(R Z4180 u78 78),Z784,Z784⟩,⟨(R u27 Z1566 27),(R Z5090 u78 78),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2541,(R (R Z6045 u18 18) u82 82),Z2541,Z2541⟩,⟨Z3246,Z6988,Z3246,Z3246⟩⟩,⟨⟨(R Z1038 u82 82),Z4552,(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨Z1759,(R Z5299 u56 56),Z1759,Z1759⟩,⟨Z2688,(R (R Z6366 u18 18) u82 82),Z2688,Z2688⟩,⟨Z3373,(R Z7375 u104 104),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3463,Z7432,(R u65 Z33 65)⟩,⟨(R u85 Z1123 85),Z4644,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨Z1854,(R Z5369 u56 56),Z1854,Z1854⟩,⟨(R u101 (R u85 Z2736 85) 101),(R (R Z6395 u18 18) u82 82),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨(R (R u7 (R Z321 u5 5) 7) u8 8),Z3689,(R (R Z7560 u18 18) u82 82),(R (R u7 (R Z321 u5 5) 7) u8 8)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4819 u8 8),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u110 (R u74 Z2162 74) 110),Z5593,(R u110 (R u74 Z2162 74) 110),(R u110 (R u74 Z2162 74) 110)⟩,⟨(R u57 Z2916 57),Z6700,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z625,(R (R Z3980 u8 8) u78 78),(R Z7810 u104 104),Z625⟩,⟨Z1501,Z4967,Z1501,Z1501⟩,⟨Z2406,Z5841,Z2406,Z2406⟩,⟨(R u57 Z3118 57),Z6874,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z824 u78 78),Z4304,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1621,(R (R Z5144 u56 56) u78 78),Z1621,Z1621⟩,⟨(R Z2592 u82 82),(R (R Z6240 u18 18) u82 82),(R Z2592 u82 82),(R Z2592 u82 82)⟩,⟨(R Z3285 u56 56),Z7028,(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3536,(R Z7466 u104 104),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1167 7),Z4704,(R u7 Z1167 7),(R u7 Z1167 7)⟩,⟨(R u101 Z1895 101),(R Z5404 u56 56),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2784,Z6513,Z2784,Z2784⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3778,Z7658,(R u74 (R u65 Z437 65) 74)⟩,⟨(R u91 Z1379 91),(R Z4858 u8 8),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u44 Z2224 44),Z5675,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z2944 121),Z6768,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R Z694 u10 10) u46 46),(R Z4040 u8 8),(R (R Z694 u10 10) u46 46),(R (R Z694 u10 10) u46 46)⟩,⟨Z1517,Z5022,Z1517,Z1517⟩,⟨Z2433,(R (R Z5899 u18 18) u82 82),Z2433,Z2433⟩,⟨(R Z3181 u46 46),Z6931,(R Z3181 u46 46),(R Z3181 u46 46)⟩⟩,⟨⟨(R u27 Z954 27),(R Z4408 u56 56),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1643,(R Z5190 u78 78),Z1643,Z1643⟩,⟨Z2639,(R (R Z6296 u18 18) u82 82),Z2639,Z2639⟩,⟨Z3303,(R (R Z7315 u18 18) u82 82),Z3303,Z3303⟩⟩⟩,⟨⟨⟨Z174,Z3574,(R (R Z7509 u18 18) u82 82),Z174⟩,⟨(R (R Z1224 u8 8) u56 56),(R (R Z4756 u8 8) u78 78),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u37 (R u7 Z1962 7) 37),Z5463,(R u37 (R u7 Z1962 7) 37),(R u37 (R u7 Z1962 7) 37)⟩,⟨(R Z2829 u56 56),Z6558,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R (R u74 Z511 74) u78 78),Z3824,Z7728,(R (R u74 Z511 74) u78 78)⟩,⟨(R u27 Z1396 27),(R Z4888 u8 8),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u110 (R u101 Z2304 101) 110),(R Z5747 u56 56),(R u110 (R u101 Z2304 101) 110),(R u110 (R u101 Z2304 101) 110)⟩,⟨(R u121 Z2977 121),(R (R Z6794 u18 18) u82 82),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z763,Z4120,Z763,Z763⟩,⟨(R Z1547 u78 78),(R Z5067 u78 78),(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨(R u110 Z2477 110),(R Z5998 u104 104),(R u110 Z2477 110),(R u110 Z2477 110)⟩,⟨(R u110 Z3203 110),(R (R Z6955 u18 18) u82 82),(R u110 Z3203 110),(R u110 Z3203 110)⟩⟩,⟨⟨(R Z1012 u18 18),Z4504,(R Z1012 u18 18),(R Z1012 u18 18)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5265,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2676,(R (R Z6353 u18 18) u82 82),Z2676,Z2676⟩,⟨Z3321,(R Z7354 u104 104),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z191,Z3632,(R (R Z7529 u18 18) u82 82),Z191⟩,⟨Z1243,(R Z4783 u8 8),Z1243,Z1243⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),Z5509,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2858,(R Z6611 u104 104),Z2858,Z2858⟩⟩,⟨⟨(R u44 Z583 44),Z3868,Z7764,(R u44 Z583 44)⟩,⟨(R u91 Z1428 91),(R Z4918 u78 78),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u110 Z2376 110),(R Z5782 u36 36),(R u110 Z2376 110),(R u110 Z2376 110)⟩,⟨(R u44 Z3069 44),Z6837,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z793,Z4212,Z793,Z793⟩,⟨(R u91 Z1580 91),(R (R Z5098 u56 56) u78 78),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2562,Z6060,Z2562,Z2562⟩,⟨Z3258,Z6997,Z3258,Z3258⟩⟩,⟨⟨(R u85 Z1069 85),(R Z4568 u36 36),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨Z1763,(R Z5323 u56 56),Z1763,Z1763⟩,⟨Z2692,(R (R (R Z6370 u18 18) u82 82) u104 104),Z2692,Z2692⟩,⟨Z3380,Z7396,Z3380,Z3380⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39355 ok39355)
