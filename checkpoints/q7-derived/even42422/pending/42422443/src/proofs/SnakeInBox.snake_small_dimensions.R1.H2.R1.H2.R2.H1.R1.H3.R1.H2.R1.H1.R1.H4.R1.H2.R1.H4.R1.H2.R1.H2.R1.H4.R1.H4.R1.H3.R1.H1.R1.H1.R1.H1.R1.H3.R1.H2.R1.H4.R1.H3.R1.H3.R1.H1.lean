import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1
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
private def s33617 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3342661) (lf 155655) (lf 155655)) (node (lf 6912598055) (lf 7895963151853741735960) (lf 6912598055) (lf 6912598055)) (node (lf 128106595147913) (lf 135798813392904) (lf 128106595147913) (lf 128106595147913)) (node (lf 1049465172316979368) (lf 1071941381092048922) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10671480967) (lf 864774700667502616) (lf 10671480967) (lf 10671480967)) (node (lf 130854635823270) (lf 6641602571436743295004) (lf 130854635823270) (lf 130854635823270)) (node (lf 14765695186) (lf 1112510067527876678) (lf 14765695186) (lf 14765695186)) (node (lf 2007267) (lf 8560280130087163756576) (lf 2007267) (lf 2007267))) (node (node (lf 8043618172539944263818) (lf 1144021519011135528) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 16711622825) (lf 900825489865179176) (lf 16711622825) (lf 16711622825)) (node (lf 1008927827197329564) (lf 8781496930589865377800) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 2072701) (lf 999920069864292394) (lf 2072701) (lf 2072701))) (node (node (lf 35736342749209) (lf 1135012668542779456) (lf 35736342749209) (lf 35736342749209)) (node (lf 9298010295745849426076) (lf 1008916279371497518) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 15504023779) (lf 8560136005003482988558) (lf 15504023779) (lf 15504023779)) (node (lf 3211529) (lf 8560280150977884684358) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1335443) (lf 3227993) (lf 1335443) (lf 1335443)) (node (lf 7046766601) (lf 7822203197156533583896) (lf 7046766601) (lf 7046766601)) (node (lf 1925315) (lf 98416626008090) (lf 1925315) (lf 1925315)) (node (lf 139104127639781) (lf 1044919784536080410) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 221203) (lf 878296495806578716) (lf 221203) (lf 221203)) (node (lf 483379) (lf 9150395794262824747036) (lf 483379) (lf 483379)) (node (lf 8120885333) (lf 120958292590684) (lf 8120885333) (lf 8120885333)) (node (lf 8121131109) (lf 1044925280483098660) (lf 8121131109) (lf 8121131109))) (node (node (lf 4093911069) (lf 810743599766863918) (lf 4093911069) (lf 4093911069)) (node (lf 1548349) (lf 9150548923247225389096) (lf 1548349) (lf 1548349)) (node (lf 123710025162911) (lf 8707800026287440527368) (lf 123710025162911) (lf 123710025162911)) (node (lf 139104664395965) (lf 1071960072789721148) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 123705863954585) (lf 1026937272601968724) (lf 123705863954585) (lf 123705863954585)) (node (lf 12819325087) (lf 1144024268998164538) (lf 12819325087) (lf 12819325087)) (node (lf 128108474425509) (lf 8707754993589701623822) (lf 128108474425509) (lf 128108474425509)) (node (lf 3326223) (lf 8560289163674697580624) (lf 3326223) (lf 3326223)))) (node (node (node (lf 13355786375) (lf 3285391) (lf 13355786375) (lf 13355786375)) (node (lf 10994736874783114616866) (lf 1135017067461705752) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 14027448519) (lf 936847139790258212) (lf 14027448519) (lf 14027448519)) (node (lf 131407411994799) (lf 1044923081459843104) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10268893319) (lf 1116978478823964700) (lf 10268893319) (lf 10268893319)) (node (lf 1098981675319574692) (lf 963880281889751068) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 6241869851) (lf 639585922467348488) (lf 6241869851) (lf 6241869851)) (node (lf 9298276040562678857908) (lf 8191291207615796346916) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 18144022454287) (lf 878307492533633076) (lf 18144022454287) (lf 18144022454287)) (node (lf 68723839311901) (lf 8264952087519248678956) (lf 68723839311901) (lf 68723839311901)) (node (lf 53332690051153) (lf 693632410759413774) (lf 53332690051153) (lf 53332690051153)) (node (lf 140204578824383) (lf 1044943972181000260) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 15235063971) (lf 1144037459983581280) (lf 15235063971) (lf 15235063971)) (node (lf 106115624304824) (lf 9372062987713613070400) (lf 106115624304824) (lf 106115624304824)) (node (lf 128108608643271) (lf 1071934785230585870) (lf 128108608643271) (lf 128108608643271)) (node (lf 3162407) (lf 1071977666184069212) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13490004101) (lf 3375485) (lf 13490004101) (lf 13490004101)) (node (lf 4094009381) (lf 7895918118056491204636) (lf 4094009381) (lf 4094009381)) (node (lf 102157552558725185994768402) (lf 108863664209988) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 909393) (lf 1062937480237973536) (lf 909393) (lf 909393))) (node (node (lf 101165808427158) (lf 878300894658461736) (lf 101165808427158) (lf 101165808427158)) (node (lf 9076653869361316282518) (lf 6420223629252828135454) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 68725718556701) (lf 8117306057544056471560) (lf 68725718556701) (lf 68725718556701)) (node (lf 1121531563521933496) (lf 114354578554922) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 122608365609119) (lf 1026922978950807610) (lf 122608365609119) (lf 122608365609119)) (node (lf 139100906021037) (lf 1117002670294368300) (lf 139100906021037) (lf 139100906021037)) (node (lf 6510223393) (lf 8707583856803861233678) (lf 6510223393) (lf 6510223393)) (node (lf 70927023611969) (lf 1062971565098647620) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 95119098552453) (lf 6198808653873847435288) (lf 95119098552453) (lf 95119098552453)) (node (lf 12027664488512300269574) (lf 1135043458961997944) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 8121032805) (lf 84666959085594) (lf 8121032805) (lf 8121032805)) (lf 3522871)))) (node (node (node (node (lf 1106053) (lf 3260743) (lf 1106053) (lf 1106053)) (node (lf 15503532199) (lf 6641602569237720039448) (lf 15503532199) (lf 15503532199)) (node (lf 1044949476249747592) (lf 135798813884424) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7315742763) (lf 891797397205205018) (lf 7315742763) (lf 7315742763))) (node (node (lf 13892968591) (lf 963877532842246168) (lf 13892968591) (lf 13892968591)) (node (lf 3154485289) (lf 8264916049926136627228) (lf 3154485289) (lf 3154485289)) (node (lf 16376365269) (lf 990906279244038224) (lf 16376365269) (lf 16376365269)) (node (lf 2023651) (lf 8707863089876363362336) (lf 2023651) (lf 2023651))) (node (node (lf 2214830107) (lf 864785695783780396) (lf 2214830107) (lf 2214830107)) (node (lf 33539064422427) (lf 9371810772940340330536) (lf 33539064422427) (lf 33539064422427)) (node (lf 1826911) (lf 990866690986770440) (lf 1826911) (lf 1826911)) (node (lf 70926889361469) (lf 120954869743658) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 53328528777241) (lf 117661167542358) (lf 53328528777241) (lf 53328528777241)) (node (lf 4362592303) (lf 9371954891426951331886) (lf 4362592303) (lf 4362592303)) (node (lf 1876069) (lf 891790796243107854) (lf 1876069) (lf 1876069)) (node (lf 3326217) (lf 8560289158177139441734) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11074084997) (lf 3342685) (lf 11074084997) (lf 11074084997)) (node (lf 128104447402121) (lf 7822257240352062128152) (lf 128104447402121) (lf 128104447402121)) (node (lf 1053962173398139018) (lf 135800021843994) (lf 1053962173398139018) (lf 1053962173398139018)) (node (lf 138554371817700) (lf 738678302637850656) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 945853788618670227) (lf 864776899690758172) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1466515) (lf 8264979100320919928860) (lf 1466515) (lf 1466515)) (node (lf 8120885273) (lf 130853897240686) (lf 8120885273) (lf 8120885273)) (node (lf 7852564565) (lf 891802890871013412) (lf 7852564565) (lf 7852564565))) (node (node (lf 6241624093) (lf 109964250431534) (lf 6241624093) (lf 6241624093)) (node (lf 68723839311931) (lf 8486529186987256873000) (lf 68723839311931) (lf 68723839311931)) (node (lf 140202699612375) (lf 8560280116893024223240) (lf 140202699612375) (lf 140202699612375)) (node (lf 1139548161054572732) (lf 936852085176664124) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 10805813401) (lf 1144030866671910996) (lf 10805813401) (lf 10805813401)) (node (lf 17114325151) (lf 1117002671636545600) (lf 17114325151) (lf 17114325151)) (node (lf 134706081079461) (lf 8707800029585975410702) (lf 134706081079461) (lf 134706081079461)) (node (lf 3326229) (lf 8781695128555888640080) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13355901063) (lf 3359091) (lf 13355901063) (lf 13355901063)) (node (lf 3020251173) (lf 9150539907251877609496) (lf 3020251173) (lf 3020251173)) (node (lf 14966972615) (lf 135800692932644) (lf 14966972615) (lf 14966972615)) (node (lf 1144045712696983758) (lf 846764695439769632) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 14429708439) (lf 1144021518205829148) (lf 14429708439) (lf 14429708439)) (node (lf 1515687) (lf 1144024266984898588) (lf 1515687) (lf 1515687)) (node (lf 16846135515) (lf 7674539163777948139528) (lf 16846135515) (lf 16846135515)) (node (lf 2040055) (lf 8781641061171104284708) (lf 2040055) (lf 2040055))) (node (node (lf 52229017165839) (lf 963877534721294388) (lf 52229017165839) (lf 52229017165839)) (node (lf 68723570745373) (lf 8264979109117012951084) (lf 68723570745373) (lf 68723570745373)) (node (lf 8657838175) (lf 8117261024846317568014) (lf 8657838175) (lf 8657838175)) (node (lf 1148555360443547838) (lf 990906273405468740) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 55528357437477) (lf 1135032459752079460) (lf 55528357437477) (lf 55528357437477)) (node (lf 106115490054304) (lf 1144030867007455316) (lf 106115490054304) (lf 106115490054304)) (node (lf 131407143526599) (lf 720660607338283034) (lf 131407143526599) (lf 131407143526599)) (node (lf 3195179) (lf 1062977063999078504) (lf 3195179) (lf 3195179)))) (node (node (node (lf 110512261243017) (lf 3359103) (lf 110512261243017) (lf 110512261243017)) (node (lf 12617883812) (lf 9371657643955939688476) (lf 12617883812) (lf 12617883812)) (node (lf 14698602707) (lf 120958292295748) (lf 14698602707) (lf 14698602707)) (node (lf 893009) (lf 8117459193125526880288) (lf 893009) (lf 893009))) (node (node (lf 1269787) (lf 109964250382376) (lf 1269787) (lf 1269787)) (node (lf 8120639541) (lf 9371720695450234617886) (lf 8120639541) (lf 8120639541)) (node (lf 12839492372788973043740) (lf 74771354435592) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 8523833403) (lf 129749620391978) (lf 8523833403) (lf 8523833403))) (node (node (lf 122606218043535) (lf 1144021520219095098) (lf 122606218043535) (lf 122606218043535)) (node (lf 139101174472885) (lf 9150539918246993887276) (lf 139101174472885) (lf 139101174472885)) (node (lf 123710025212113) (lf 7674584203072756809742) (lf 123710025212113) (lf 123710025212113)) (node (lf 8658067553) (lf 1071984262045827140) (lf 8658067553) (lf 8658067553))) (node (node (lf 99517413499013) (lf 900805697581842456) (lf 99517413499013) (lf 99517413499013)) (node (lf 127008023060679) (lf 9150548947436481200212) (lf 127008023060679) (lf 127008023060679)) (node (lf 136904835916005) (lf 84670985617434) (lf 136904835916005) (lf 136904835916005)) (lf 3277117)))) (node (node (node (node (lf 1597573) (lf 3342667) (lf 1597573) (lf 1597573)) (node (lf 15503581351) (lf 7895981166252251250712) (lf 15503581351) (lf 15503581351)) (node (lf 876623) (lf 1112477078420455438) (lf 876623) (lf 876623)) (node (lf 16846266603) (lf 8707800036183045177370) (lf 16846266603) (lf 16846266603))) (node (node (lf 14027071631) (lf 1026927927625547800) (lf 14027071631) (lf 14027071631)) (node (lf 385065) (lf 7084333436405832597532) (lf 385065) (lf 385065)) (node (lf 118211661586583) (lf 1071971067906097203) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056403) (lf 8781695102167609573408) (lf 2056403) (lf 2056403))) (node (node (lf 237595) (lf 1008900883859898412) (lf 237595) (lf 237595)) (node (lf 138001528627387) (lf 1035937876733116456) (lf 138001528627387) (lf 138001528627387)) (node (lf 69825364418591) (lf 1071931485487398920) (lf 69825364418591) (lf 69825364418591)) (node (lf 114852675792889672121417788) (lf 129750962896938) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10625756950164884652056) (lf 136352865214584) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 8523341883) (lf 7822284277342989189172) (lf 8523341883) (lf 8523341883)) (node (lf 59930430971941) (lf 1044913185855406094) (lf 59930430971941) (lf 59930430971941)) (node (lf 3260685) (lf 1044943973791891526) (lf 3260685) (lf 3260685)))) (node (node (node (lf 4764803079) (lf 3277151) (lf 4764803079) (lf 4764803079)) (node (lf 128105521160329) (lf 9150449835259330035736) (lf 128105521160329) (lf 128105521160329)) (node (lf 7449747535) (lf 98417028661280) (lf 7449747535) (lf 7449747535)) (node (lf 138554371768492) (lf 8191093047033168429088) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 5704687645) (lf 954848892238331932) (lf 5704687645) (lf 5704687645)) (node (lf 7852171301) (lf 900825489059872796) (lf 7852171301) (lf 7852171301)) (node (lf 8120967193) (lf 639585918440816648) (lf 8120967193) (lf 8120967193)) (node (lf 16712114389) (lf 1044925280483311652) (lf 16712114389) (lf 16712114389))) (node (node (lf 121508719730843) (lf 1116988374428614702) (lf 121508719730843) (lf 121508719730843)) (node (lf 33539064438813) (lf 9372062974519473537064) (lf 33539064438813) (lf 33539064438813)) (node (lf 9371954918371161194702) (lf 8781650052977196253192) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 2089087) (lf 999902479959965756) (lf 2089087) (lf 2089087))) (node (node (lf 123708011454621) (lf 1135024766928781398) (lf 123708011454621) (lf 123708011454621)) (node (lf 8657575997) (lf 9298113881832055013440) (lf 8657575997) (lf 8657575997)) (node (lf 1099005867797004452) (lf 8707854072781503954958) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3359007) (lf 1071971069114302544) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1188972293469052934) (lf 3375481) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 3020251173) (lf 9150593950447406153752) (lf 3020251173) (lf 3020251173)) (node (lf 14966972559) (lf 114361222430762) (lf 14966972559) (lf 14966972559)) (node (lf 1144045712428351662) (lf 8560136014899087638560) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 2214797321) (lf 109961767116830) (lf 2214797321) (lf 2214797321)) (node (lf 1466535) (lf 9150593952646429409308) (lf 1466535) (lf 1466535)) (node (lf 14967070875) (lf 8707556831907562078216) (lf 14967070875) (lf 14967070875)) (node (lf 2039929) (lf 103358656905258) (lf 2039929) (lf 2039929))) (node (node (lf 88521357615255) (lf 1116999922052169780) (lf 88521357615255) (lf 88521357615255)) (node (lf 106115557187765) (lf 7896071249239915102252) (lf 106115557187765) (lf 106115557187765)) (node (lf 70925010329633) (lf 6051252710184853962766) (lf 70925010329633) (lf 70925010329633)) (node (lf 8658083965) (lf 1071971067906097220) (lf 8658083965) (lf 8658083965))) (node (node (lf 10773348923201055662114) (lf 1117019164512288870) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 1630403) (lf 1026943873765376096) (lf 1630403) (lf 1630403)) (node (lf 9076870068535266394278) (lf 8191075029336124031002) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3309873))) (node (node (node (lf 2195484) (lf 702645114081869848) (lf 2195484) (lf 2195484)) (node (lf 3154468879) (lf 900812294920142876) (lf 3154468879) (lf 3154468879)) (node (lf 1744981) (lf 129754385449028) (lf 1744981) (lf 1744981)) (node (lf 1056849) (lf 8781541979780278698016) (lf 1056849) (lf 1056849))) (node (node (lf 10404369013426501156891) (lf 1008898684836642856) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 12953526453) (lf 1144024267119116318) (lf 12953526453) (lf 12953526453)) (node (lf 123709890977949) (lf 999873890375516168) (lf 123709890977949) (lf 123709890977949)) (node (lf 16980599003) (lf 990900775847247914) (lf 16980599003) (lf 16980599003))) (node (node (lf 8191210140627843104918) (lf 963877535526600768) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 103915996946589) (lf 9371909854331165917228) (lf 103915996946589) (lf 103915996946589)) (node (lf 123709958095056) (lf 78069889318926) (lf 123709958095056) (lf 123709958095056)) (node (lf 8658034753) (lf 130850474541124) (lf 8658034753) (lf 8658034753))) (node (node (lf 6641602578041397330052) (lf 6346391613663047041048) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 127008023044231) (lf 9298276029010826690656) (lf 127008023044231) (lf 127008023044231)) (node (lf 136904835915945) (lf 8781496940485470027802) (lf 136904835915945) (lf 136904835915945)) (lf 3440961)))) (node (node (node (node (lf 1597575) (lf 3342673) (lf 1597575) (lf 1597575)) (node (lf 2751782921) (lf 9297933715856727310360) (lf 2751782921) (lf 2751782921)) (node (lf 1794255) (lf 936826795805245454) (lf 1794255) (lf 1794255)) (node (lf 1941613) (lf 8560280126788628873242) (lf 1941613) (lf 1941613))) (node (node (lf 13959954574) (lf 878288799225069596) (lf 13959954574) (lf 13959954574)) (node (lf 532525) (lf 6862999529118679597084) (lf 532525) (lf 532525)) (node (lf 1108003719927611542) (lf 114361222824016) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1728691) (lf 1071944680835235872) (lf 1728691) (lf 1728691))) (node (node (lf 6241361947) (lf 1116987274916986924) (lf 6241361947) (lf 6241361947)) (node (lf 1126004373065261234) (lf 8265096200508301541416) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 123710025195735) (lf 891787501600555016) (lf 123710025195735) (lf 123710025195735)) (node (lf 139105067180221) (lf 990895278289092668) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10805829789) (lf 139651400097918) (lf 10805829789) (lf 10805829789)) (node (lf 12953575599) (lf 1144024268595511348) (lf 12953575599) (lf 12953575599)) (node (lf 107598678076773038304280612) (lf 7674737325460087685134) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3211535) (lf 8191345275000580702288) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4765048839) (lf 3457381) (lf 4765048839) (lf 4765048839)) (node (lf 8560118005452542083208) (lf 963880281621315608) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 5302181903) (lf 98417029152800) (lf 5302181903) (lf 5302181903)) (node (lf 8523735087) (lf 891800691847544864) (lf 8523735087) (lf 8523735087))) (node (node (lf 1243039680132513816) (lf 1008892087766876188) (lf 1243039680132513816) (lf 1243039680132513816)) (node (lf 846777897163571364) (lf 9150449837458353291292) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1794139) (lf 8190993954647226564616) (lf 1794139) (lf 1794139)) (node (lf 16980549813) (lf 7674737337554715590692) (lf 16980549813) (lf 16980549813))) (node (node (lf 990895282853224602) (lf 1144021519413788718) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 35738221977629) (lf 8264925065921484406828) (lf 35738221977629) (lf 35738221977629)) (node (lf 9371954918370892693662) (lf 8781713103371979554824) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 115457138711704186634616894) (lf 1071960073998024764) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 15101075617) (lf 1117015862219309152) (lf 15101075617) (lf 15101075617)) (node (lf 96718788228421268288241696) (lf 9371954901322555981888) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 61029942616135) (lf 8707908115977032499214) (lf 61029942616135) (lf 61029942616135)) (node (lf 3244321) (lf 8707908158857985982556) (lf 3244321) (lf 3244321)))) (node (node (node (lf 145138219417609) (lf 3473785) (lf 145138219417609) (lf 145138219417609)) (node (lf 7315234853) (lf 9298275989428408090648) (lf 7315234853) (lf 7315234853)) (node (lf 184724396580942) (lf 12013535274) (lf 184724396580942) (lf 184724396580942)) (node (lf 7449944145) (lf 936836688792551456) (lf 7449944145) (lf 7449944145))) (node (node (lf 88520954929289) (lf 1144021518340046878) (lf 88520954929289) (lf 88520954929289)) (node (lf 2023615) (lf 9150620974244193681436) (lf 2023615) (lf 2023615)) (node (lf 1810525) (lf 720650715760164872) (lf 1810525) (lf 1810525)) (node (lf 136905641238713) (lf 1062952873400696874) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 88521357582479) (lf 878307492936286266) (lf 88521357582479) (lf 88521357582479)) (node (lf 103916399665325) (lf 9371810775139363586092) (lf 103916399665325) (lf 103916399665325)) (node (lf 70925010313297) (lf 7305631307199385174030) (lf 70925010313297) (lf 70925010313297)) (node (lf 70927023808609) (lf 1062970465587003460) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 99517413499043) (lf 1144050654123114616) (lf 99517413499043) (lf 99517413499043)) (node (lf 178126521409602) (lf 1117018065336205412) (lf 178126521409602) (lf 178126521409602)) (node (lf 7047274597) (lf 738675005847797786) (lf 7047274597) (lf 7047274597)) (lf 3473717))) (node (node (node (lf 1171471) (lf 878296495538143256) (lf 1171471) (lf 1171471)) (node (lf 61026049810447) (lf 8486258964412544385052) (lf 61026049810447) (lf 61026049810447)) (node (lf 7852433477) (lf 12013535300) (lf 7852433477) (lf 7852433477)) (node (lf 1007715) (lf 8560226086891635212320) (lf 1007715) (lf 1007715))) (node (node (lf 102814874558611) (lf 1035935127954047016) (lf 102814874558611) (lf 102814874558611)) (node (lf 12953526441) (lf 8264916056523206393896) (lf 12953526441) (lf 12953526441)) (node (lf 123709890928797) (lf 846751501300236296) (lf 123709890928797) (lf 123709890928797)) (node (lf 17114816699) (lf 1044949469739221034) (lf 17114816699) (lf 17114816699))) (node (node (lf 1318945) (lf 1026927930309902400) (lf 1318945) (lf 1318945)) (node (lf 7084401006900703232156) (lf 9372062976718496792620) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 123709957996704) (lf 1071934784022069262) (lf 123709957996704) (lf 123709957996704)) (node (lf 3318163) (lf 8707800060372300988486) (lf 3318163) (lf 3318163))) (node (node (lf 8412526040113556504708) (lf 8264852997332330070040) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8486466154191170060422) (lf 9372081032898448162936) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128108474212521) (lf 990876586591420442) (lf 128108474212521) (lf 128108474212521)) (lf 3195205))))) (node (node (node (node (node (lf 286727) (lf 3162439) (lf 286727) (lf 286727)) (node (lf 88859811084653856798556166) (lf 8264898033328603856920) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 128107132035209) (lf 936847137911209992) (lf 128107132035209) (lf 128107132035209)) (node (lf 1117020816129196200) (lf 84670985830426) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 11745222791) (lf 878307490654584856) (lf 11745222791) (lf 11745222791)) (node (lf 130853629116558) (lf 6862963500321660567580) (lf 130853629116558) (lf 130853629116558)) (node (lf 134155184283858) (lf 1112511167039520838) (lf 134155184283858) (lf 134155184283858)) (node (lf 2007251) (lf 8707854082677108604960) (lf 2007251) (lf 2007251))) (node (node (lf 8043618171440365453450) (lf 878297596391964716) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 16711622809) (lf 7822284270745919422504) (lf 16711622809) (lf 16711622809)) (node (lf 1135030266232520860) (lf 846751505326768136) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 68727732019261) (lf 1044956066809085994) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 53328528793625) (lf 1135014321366990912) (lf 53328528793625) (lf 53328528793625)) (node (lf 9298023808193998979228) (lf 1144024268192858158) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15772475619) (lf 8707709957593427836942) (lf 15772475619) (lf 15772475619)) (node (lf 3227913) (lf 8707854103567829532742) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1597587) (lf 3277145) (lf 1597587) (lf 1597587)) (node (lf 89464347826474012186542088) (lf 7084360455804573614104) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 1925339) (lf 135800021352474) (lf 1925339) (lf 1925339)) (node (lf 130307900350637) (lf 8781713113267584204826) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 10403111059) (lf 810733704162213916) (lf 10403111059) (lf 10403111059)) (node (lf 1482931) (lf 9297969746852769595420) (lf 1482931) (lf 1482931)) (node (lf 5839167513) (lf 1112519965414375528) (lf 5839167513) (lf 5839167513)) (node (lf 8121131061) (lf 1062939679261016100) (lf 8121131061) (lf 8121131061))) (node (node (lf 6241394717) (lf 878300895061114926) (lf 6241394717) (lf 6241394717)) (node (lf 35738222026805) (lf 9150593959243499175976) (lf 35738222026805) (lf 35738222026805)) (node (lf 140202833862863) (lf 8781587002582412951560) (lf 140202833862863) (lf 140202833862863)) (node (lf 139104127525053) (lf 103362683502652) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 12953329823) (lf 1026937276360065108) (lf 12953329823) (lf 12953329823)) (node (lf 17114325179) (lf 9298167921729048674362) (lf 17114325179) (lf 17114325179)) (node (lf 130307497681061) (lf 891790800135438350) (lf 130307497681061) (lf 130307497681061)) (node (lf 3195157) (lf 8781650092559614853200) (lf 3195157) (lf 3195157)))) (node (node (node (lf 10134610055) (lf 3309935) (lf 10134610055) (lf 10134610055)) (node (lf 10994736881380318609451) (lf 1144024266716463128) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 14966989007) (lf 1112503468176310308) (lf 14966989007) (lf 14966989007)) (node (lf 140203773485231) (lf 1062937480237760544) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14429659287) (lf 1116999920441557020) (lf 14429659287) (lf 14429659287)) (node (lf 93696104730989123072213014) (lf 1008916278163537948) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 6376087579) (lf 5903651732698609958920) (lf 6376087579) (lf 6376087579)) (node (lf 991351) (lf 8781587017975575740452) (lf 991351) (lf 991351))) (node (node (lf 52229017165851) (lf 109963243511860) (lf 52229017165851) (lf 52229017165851)) (node (lf 33538661785629) (lf 9150395803058917769260) (lf 33538661785629) (lf 33538661785629)) (node (lf 70925010329693) (lf 693632412504244238) (lf 70925010329693) (lf 70925010329693)) (node (lf 140203773386943) (lf 1062958370958917700) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1017911383462019235) (lf 1144037463741677664) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 869299194305118368) (lf 9372081002112122585152) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 131407277777095) (lf 6051252716781923729434) (lf 131407277777095) (lf 131407277777095)) (node (lf 3457321) (lf 1044957167931424862) (lf 3457321) (lf 3457321)))) (node (node (node (lf 11342651529) (lf 3391869) (lf 11342651529) (lf 11342651529)) (node (lf 7315234853) (lf 8264852999531353325596) (lf 7315234853) (lf 7315234853)) (node (lf 14430150867) (lf 135802974158916) (lf 14430150867) (lf 14430150867)) (node (lf 7315726417) (lf 1071944679626932256) (lf 7315726417) (lf 7315726417))) (node (node (lf 101165338640520) (lf 878304193193394216) (lf 101165338640520) (lf 101165338640520)) (node (lf 1515577) (lf 7084306415907579953182) (lf 1515577) (lf 1515577)) (node (lf 12839492374438441861204) (lf 8781388844198808289288) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 136905708339384) (lf 120952453627946) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 87421577519247) (lf 1026927929907249210) (lf 87421577519247) (lf 87421577519247)) (node (lf 139100906021021) (lf 1144024268058640428) (lf 139100906021021) (lf 139100906021021)) (node (lf 8657838113) (lf 720654014295048206) (lf 8657838113) (lf 8657838113)) (node (lf 8658067577) (lf 1071978764487606340) (lf 8658067577) (lf 8658067577))) (node (node (lf 125905692598437) (lf 6346382606463792283672) (lf 125905692598437) (lf 125905692598437)) (node (lf 12027736546106338197510) (lf 1144050658216755320) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7047258153) (lf 936833390257455130) (lf 7047258153) (lf 7047258153)) (lf 3359035)))) (node (node (node (node (lf 1138821) (lf 3342663) (lf 1138821) (lf 1138821)) (node (lf 11745419427) (lf 7084324427007554584600) (lf 11745419427) (lf 11745419427)) (node (lf 127556839325832) (lf 720654009127665678) (lf 127556839325832) (lf 127556839325832)) (node (lf 7449960491) (lf 8117504225823265783834) (lf 7449960491) (lf 7449960491))) (node (node (lf 7600842271574514024582) (lf 1008889888743620632) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 4362461229) (lf 9150359765465805717532) (lf 4362461229) (lf 4362461229)) (node (lf 1761367) (lf 999913478498795600) (lf 1761367) (lf 1761367)) (node (lf 2023635) (lf 8781650066171335786528) (lf 2023635) (lf 2023635))) (node (node (lf 2214830107) (lf 878307491996762156) (lf 2214830107) (lf 2214830107)) (node (lf 94905178124558541550665770) (lf 954873083440300072) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 69825498701911) (lf 999873890375729160) (lf 69825498701911) (lf 69825498701911)) (node (lf 114852675792889672658419804) (lf 1071978764487606314) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 53330676293661) (lf 123158725681248) (lf 53330676293661) (lf 53330676293661)) (node (lf 4362592287) (lf 7084387492795500675124) (lf 4362592287) (lf 4362592287)) (node (lf 59930162520133) (lf 936826793187901454) (lf 59930162520133) (lf 59930162520133)) (node (lf 3178765) (lf 8781650087062056714310) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11006967941) (lf 3162463) (lf 11006967941) (lf 11006967941)) (node (lf 101716168319113) (lf 900825488791437336) (lf 101716168319113) (lf 101716168319113)) (node (lf 1695823) (lf 806234503990509600) (lf 1695823) (lf 1695823)) (node (lf 130307833233580) (lf 738678304382681120) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 3557007385) (lf 878307490923020316) (lf 3557007385) (lf 3557007385)) (node (lf 1482805) (lf 9150422815860589019164) (lf 1482805) (lf 1482805)) (node (lf 8120967253) (lf 135805658988654) (lf 8120967253) (lf 8120967253)) (node (lf 7852564533) (lf 936838887815807012) (lf 7852564533) (lf 7852564533))) (node (node (lf 6241624093) (lf 954870335063883822) (lf 6241624093) (lf 6241624093)) (node (lf 33539064504365) (lf 9150611973642008690728) (lf 33539064504365) (lf 33539064504365)) (node (lf 122610245099679) (lf 8781641045777941495816) (lf 122610245099679) (lf 122610245099679)) (node (lf 1139548160517701820) (lf 8560280145480326545468) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 123705863938201) (lf 1008923977362178134) (lf 123705863938201) (lf 123705863938201)) (node (lf 1581121) (lf 1135017070146060352) (lf 1581121) (lf 1581121)) (node (lf 1099008067021611234) (lf 8781587005880947834894) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 3162395) (lf 1044949471350030416) (lf 3162395) (lf 3162395)))) (node (node (node (lf 13356032135) (lf 3424627) (lf 13356032135) (lf 13356032135)) (node (lf 4094009387) (lf 9371900836136794882072) (lf 4094009387) (lf 4094009387)) (node (lf 16040714439) (lf 103366105989162) (lf 16040714439) (lf 16040714439)) (node (lf 1144045712696983726) (lf 7305757417884556427296) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 14429642887) (lf 783713205909569566) (lf 14429642887) (lf 14429642887)) (node (lf 1515671) (lf 8265105201110486532124) (lf 1515671) (lf 1515671)) (node (lf 14832853147) (lf 8117261021547782684680) (lf 14832853147) (lf 14832853147)) (node (lf 2089207) (lf 990882086565675044) (lf 2089207) (lf 2089207))) (node (node (lf 52228882915343) (lf 1008913530995081268) (lf 52228882915343) (lf 52228882915343)) (node (lf 95507501207548606221221916) (lf 9297996777246626889772) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 6510338081) (lf 8559982882616152113166) (lf 6510338081) (lf 6510338081)) (node (lf 1148553160883421374) (lf 999913472794427460) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 55528894308389) (lf 1135032463510175844) (lf 55528894308389) (lf 55528894308389)) (node (lf 565315) (lf 1008923977697722454) (lf 565315) (lf 565315)) (node (lf 127008828350631) (lf 7305631313796454940698) (lf 127008828350631) (lf 127008828350631)) (node (lf 3244331) (lf 1071984263253835880) (lf 3244331) (lf 3244331)))) (node (node (node (lf 7379454317793297612932) (lf 3383707) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 15839109284) (lf 6346436651858344083484) (lf 15839109284) (lf 15839109284)) (node (lf 14430134419) (lf 122057803939908) (lf 14430134419) (lf 14430134419)) (node (lf 8657903697) (lf 8191246169420499304480) (lf 8657903697) (lf 8657903697))) (node (node (lf 32437673631771) (lf 954855489308098600) (lf 32437673631771) (lf 32437673631771)) (node (lf 8120705081) (lf 7084333437505344225310) (lf 8120705081) (lf 8120705081)) (node (lf 12839492374438441811996) (lf 891787497708011528) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 8255266875) (lf 130849266237482) (lf 8255266875) (lf 8255266875))) (node (node (lf 122608365592719) (lf 109964048818240) (lf 122608365592719) (lf 122608365592719)) (node (lf 106115557073053) (lf 9371900847131911159852) (lf 106115557073053) (lf 106115557073053)) (node (lf 123710025212065) (lf 8117306060842591354894) (lf 123710025212065) (lf 123710025212065)) (node (lf 8658067521) (lf 127551939608644) (lf 8658067521) (lf 8658067521))) (node (node (lf 125906229502117) (lf 7822122132363240767512) (lf 125906229502117) (lf 125906229502117)) (node (lf 118210990497927) (lf 9150593983432754987092) (lf 118210990497927) (lf 118210990497927)) (node (lf 128108608659657) (lf 846761396904886298) (lf 128108608659657) (lf 128108608659657)) (lf 3309885)))) (node (node (node (node (lf 1138823) (lf 3178833) (lf 1138823) (lf 1138823)) (node (lf 8486285992611741450374) (lf 8264916047727113371672) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 876635) (lf 98415820701710) (lf 876635) (lf 876635)) (node (lf 16040943843) (lf 8781587012478017601562) (lf 16040943843) (lf 16040943843))) (node (node (lf 14027071625) (lf 1116999920173121560) (lf 14027071625) (lf 14027071625)) (node (lf 532527) (lf 8264925057125391384604) (lf 532527) (lf 532527)) (node (lf 122609976533143) (lf 1071971072536854608) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056371) (lf 1044923083070963744) (lf 2056371) (lf 2056371))) (node (node (lf 4093878299) (lf 1008913530458210348) (lf 4093878299) (lf 4093878299)) (node (lf 138001394393243) (lf 1117002670025932840) (lf 138001394393243) (lf 138001394393243)) (node (lf 105785658228184424664186958) (lf 74775381180424) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 114852565098911132447113276) (lf 130850474541098) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10625756967207516225564) (lf 138551888011388) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 8523341871) (lf 8265006135112823734324) (lf 8523341871) (lf 8523341871)) (node (lf 57731139018789) (lf 1062927584633323534) (lf 57731139018789) (lf 57731139018789)) (node (lf 3293453) (lf 8781713137456840015942) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1543626759) (lf 3318163) (lf 1543626759) (lf 1543626759)) (node (lf 828755251310133384) (lf 9298023787849274884120) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 5436465167) (lf 135800424005664) (lf 5436465167) (lf 5436465167)) (node (lf 1957999) (lf 738678308409212960) (lf 1957999) (lf 1957999))) (node (node (lf 1243022086335823890) (lf 954870333855924252) (lf 1243022086335823890) (lf 1243022086335823890)) (node (lf 93091568025198314593337380) (lf 7822284264148849655836) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1549304248956272724) (lf 7305550239107557474312) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 16712114357) (lf 1062939679261229092) (lf 16712114357) (lf 16712114357))) (node (node (lf 121508719763613) (lf 1116999921649516590) (lf 121508719763613) (lf 121508719763613)) (node (lf 68723570860077) (lf 9372080988917983051816) (lf 68723570860077) (lf 68723570860077)) (node (lf 8265145767599913156766) (lf 999873892657643528) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 70927023726687) (lf 8781695117560772362300) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 12953329817) (lf 1144031966183538774) (lf 12953329817) (lf 12953329817)) (node (lf 70922862567457) (lf 9371900858127027437632) (lf 70922862567457) (lf 70922862567457)) (node (lf 1099008066820260004) (lf 990869991937769486) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3440927) (lf 8560289170271767347292) (lf 3440927) (lf 3440927)))) (node (node (node (lf 145137145552902) (lf 3408249) (lf 145137145552902) (lf 145137145552902)) (node (lf 4094009387) (lf 9298167903037351002136) (lf 4094009387) (lf 4094009387)) (node (lf 16040714383) (lf 135803645329450) (lf 16040714383) (lf 16040714383)) (node (lf 9372022478413690945710) (lf 8707709967489032486944) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 270361) (lf 109964250300446) (lf 270361) (lf 270361)) (node (lf 1466519) (lf 9298167905236374257692) (lf 1466519) (lf 1466519)) (node (lf 14698569883) (lf 693629117995892744) (lf 14698569883) (lf 14698569883)) (node (lf 8658034793) (lf 891816085010481194) (lf 8658034793) (lf 8658034793))) (node (node (lf 88521357615247) (lf 1135014320561684532) (lf 88521357615247) (lf 88521357615247)) (node (lf 106115557187757) (lf 8265006130714777223212) (lf 106115557187757) (lf 106115557187757)) (node (lf 6510321745) (lf 720654008523685902) (lf 6510321745) (lf 6510321745)) (node (lf 70927023841377) (lf 114357799878724) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 95119098552483) (lf 1144040762276560998) (lf 95119098552483) (lf 95119098552483)) (node (lf 1728707) (lf 1117015866312949856) (lf 1728707) (lf 1728707)) (node (lf 9076843046387410583718) (lf 8560009910810986151962) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3375413))) (node (node (node (lf 2195500) (lf 702645109250031640) (lf 2195500) (lf 2195500)) (node (lf 7449468971) (lf 7822176177757792567324) (lf 7449468971) (lf 7449468971)) (node (lf 5704933445) (lf 130853897093188) (lf 5704933445) (lf 5704933445)) (node (lf 13577380159482921549904) (lf 891800695740088352) (lf 13577380159482921549904) (lf 13577380159482921549904))) (node (node (lf 10404369013426366930962) (lf 1008913530189774888) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 12416622761) (lf 6420241649148895789096) (lf 12416622761) (lf 12416622761)) (node (lf 139103053766869) (lf 1044909887320309768) (lf 139103053766869) (lf 139103053766869)) (node (lf 16980598971) (lf 108860241657898) (lf 16980598971) (lf 16980598971))) (node (node (lf 8191210140627843104910) (lf 1008911878976176192) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 139100905971885) (lf 9150593961442522431532) (lf 139100905971885) (lf 139100905971885)) (node (lf 1013431976714698912) (lf 936826793187688462) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 70926620958785) (lf 8117504250012521594950) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 8412526040113757855906) (lf 6420178589958019465240) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8486466157489772093634) (lf 9372063005305799114848) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 128108608430249) (lf 846761400931418138) (lf 128108608430249) (lf 128108608430249)) (lf 3522881)))) (node (node (node (node (lf 1204363) (lf 3162451) (lf 1204363) (lf 1204363)) (node (lf 2751766537) (lf 9371720692151699734552) (lf 2751766537) (lf 2751766537)) (node (lf 1925327) (lf 1112503466699915278) (lf 1925327) (lf 1925327)) (node (lf 8389501029) (lf 990876589007536154) (lf 8389501029) (lf 8389501029))) (node (node (lf 13959954568) (lf 756690508633669660) (lf 13959954568) (lf 13959954568)) (node (lf 532521) (lf 7084360458003596869660) (lf 532521) (lf 532521)) (node (lf 1108007568553853078) (lf 135803645722704) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9224480056518695862450) (lf 90164517224484) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 270365) (lf 1116999921515298860) (lf 270365) (lf 270365)) (node (lf 9224227824150620029082) (lf 9150539916047970631720) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 140202833862875) (lf 8117504215927661133832) (lf 140202833862875) (lf 140202833862875)) (node (lf 139105067049149) (lf 999902477678051388) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 106113677910173) (lf 963886881576763476) (lf 106113677910173) (lf 106113677910173)) (node (lf 12953575583) (lf 9298167918430513791028) (lf 12953575583) (lf 12953575583)) (node (lf 107598382910851810972958756) (lf 8117459183229922230286) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3244303) (lf 8560280156475442823248) (lf 3244303) (lf 3244303)))) (node (node (node (lf 9597689991) (lf 3539301) (lf 9597689991) (lf 9597689991)) (node (lf 1044936279962468488) (lf 1008916277895102488) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 7449862223) (lf 135800424497184) (lf 7449862223) (lf 7449862223)) (node (lf 69826438291503) (lf 936836688792338464) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 2080579607) (lf 1008913529384468508) (lf 2080579607) (lf 2080579607)) (node (lf 9002857885867424759972) (lf 9298023790048298139676) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6376104027) (lf 8559928836122088685576) (lf 6376104027) (lf 6376104027)) (node (lf 16443547861) (lf 8117459195324550135844) (lf 16443547861) (lf 16443547861))) (node (node (lf 120958896808090) (lf 837768496066019380) (lf 120958896808090) (lf 120958896808090)) (node (lf 68723839311925) (lf 6862999537914772619308) (lf 68723839311925) (lf 68723839311925)) (node (lf 9371950412022486253726) (lf 1062924287440945160) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 115457138711701987074490430) (lf 936857579513495620) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 8265006124671624773784) (lf 1117015865977405536) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 106115691421857) (lf 9298185939426093072448) (lf 106115691421857) (lf 106115691421857)) (node (lf 61029808365607) (lf 1044913187466313742) (lf 61029808365607) (lf 61029808365607)) (node (lf 3277089) (lf 8781695135152958406748) (lf 3277089) (lf 3277089)))) (node (node (node (lf 11342520455) (lf 3539321) (lf 11342520455) (lf 11342520455)) (node (lf 499757) (lf 6346391615862070296604) (lf 499757) (lf 499757)) (node (lf 15101206735) (lf 16576938026) (lf 15101206735) (lf 15101206735)) (node (lf 909417) (lf 990879885126303776) (lf 909417) (lf 909417))) (node (node (lf 101715631349897) (lf 774711504212951080) (lf 101715631349897) (lf 101715631349897)) (node (lf 1368215) (lf 9298275991627431346204) (lf 1368215) (lf 1368215)) (node (lf 68725987057749) (lf 738665108498317320) (lf 68725987057749) (lf 68725987057749)) (node (lf 136905708437736) (lf 1071960072789655594) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 122606352326807) (lf 109963646165050) (lf 122606352326807) (lf 122606352326807)) (node (lf 103916399665309) (lf 954873083708735532) (lf 103916399665309) (lf 103916399665309)) (node (lf 53332555735073) (lf 7674566188674247294990) (lf 53332555735073) (lf 53332555735073)) (node (lf 70927023808577) (lf 1071977664975962180) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 125905692565667) (lf 1144050657881211000) (lf 125905692565667) (lf 125905692565667)) (node (lf 178127595151426) (lf 1144039663100477540) (lf 178127595151426) (lf 178127595151426)) (node (lf 57731273498665) (lf 7674584209669826576410) (lf 57731273498665) (lf 57731273498665)) (lf 3522869))) (node (node (node (lf 1216014782356905990) (lf 878297595049787416) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 131403384938639) (lf 9150341751067296202780) (lf 131403384938639) (lf 131403384938639)) (node (lf 696389) (lf 16576938052) (lf 696389) (lf 696389)) (node (lf 111830139851395718072385586) (lf 8781587015776552484896) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 120407060603027) (lf 1116985075893731368) (lf 120407060603027) (lf 120407060603027)) (node (lf 12953526425) (lf 9150359772062875484200) (lf 12953526425) (lf 12953526425)) (node (lf 139103322218653) (lf 8191201120230085984264) (lf 139103322218653) (lf 139103322218653)) (node (lf 16846250171) (lf 1062963868517138474) (lf 16846250171) (lf 16846250171))) (node (node (lf 18144022470681) (lf 1035935129564659776) (lf 18144022470681) (lf 18144022470681)) (node (lf 9298023808194401697964) (lf 900825490267832366) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 123709823778976) (lf 78073915850766) (lf 123709823778976) (lf 123709823778976)) (node (lf 3547567) (lf 8781587036667273412678) (lf 3547567) (lf 3547567))) (node (node (lf 8412526040113757855876) (lf 6346436649659320827928) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8486466157489704943750) (lf 639585917299965960) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136904835670185) (lf 999883785980379162) (lf 136904835670185) (lf 136904835670185)) (lf 3227973))))) (node (node (node (node (node (lf 286739) (lf 3211591) (lf 286739) (lf 286739)) (node (lf 11342766243) (lf 8486258962213521129496) (lf 11342766243) (lf 11342766243)) (node (lf 127557309112518) (lf 1112503466297262088) (lf 127557309112518) (lf 127557309112518)) (node (lf 1117020815994978472) (lf 7674737332057157451802) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 11745353871) (lf 109964250251288) (lf 11745353871) (lf 11745353871)) (node (lf 130854635823246) (lf 7084324429206577840156) (lf 130854635823246) (lf 130854635823246)) (node (lf 16376307922) (lf 108863664685126) (lf 16376307922) (lf 16376307922)) (node (lf 2007219) (lf 990879887542419488) (lf 2007219) (lf 2007219))) (node (node (lf 8043618172539877081226) (lf 878300894926897196) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 9150449853405299277976) (lf 8265006128515753967656) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1135028616763703452) (lf 891787497708224520) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 70926889492573) (lf 1062970465587003434) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 53330676293663) (lf 1144021520621748288) (lf 53330676293663) (lf 53330676293663)) (node (lf 1564735) (lf 9150593962542034059310) (lf 1564735) (lf 1564735)) (node (lf 15504007331) (lf 8781496933888400261134) (lf 15504007331) (lf 15504007331)) (node (lf 3260681) (lf 8781641079862801956934) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597603) (lf 3244381) (lf 1597603) (lf 1597603)) (node (lf 92919941079177) (lf 900818891721572376) (lf 92919941079177) (lf 92919941079177)) (node (lf 1794187) (lf 936847139119169562) (lf 1794187) (lf 1794187)) (node (lf 139104127639725) (lf 1062934183045595162) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 14161207443) (lf 878300893853155356) (lf 14161207443) (lf 14161207443)) (node (lf 1532083) (lf 7084387479601361141788) (lf 1532083) (lf 1532083)) (node (lf 8120967255) (lf 127555362357352) (lf 8120967255) (lf 8120967255)) (node (lf 8389566565) (lf 846766894463025188) (lf 8389566565) (lf 8389566565))) (node (node (lf 499741) (lf 878304193596047406) (lf 499741) (lf 499741)) (node (lf 35738222026797) (lf 9298167911833444024360) (lf 35738222026797) (lf 35738222026797)) (node (lf 123710025097375) (lf 936823497874341896) (lf 123710025097375) (lf 123710025097375)) (node (lf 1139548161054703836) (lf 8117459208518689669180) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 15100813471) (lf 1117009268907638868) (lf 15100813471) (lf 15100813471)) (node (lf 12819226783) (lf 963880284305670208) (lf 12819226783) (lf 12819226783)) (node (lf 134706081112293) (lf 8117504219226196017166) (lf 134706081112293) (lf 134706081112293)) (node (lf 3227925) (lf 999913475076243536) (lf 3227925) (lf 3227925)))) (node (node (node (lf 11208351879) (lf 3457393) (lf 11208351879) (lf 11208351879)) (node (lf 10994736881380184383522) (lf 7896161310237346398232) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 16040730831) (lf 990890335318802468) (lf 16040730831) (lf 16040730831)) (node (lf 140203773452463) (lf 1071944679626719264) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10671546515) (lf 1134992877333479452) (lf 10671546515) (lf 10671546515)) (node (lf 1515699) (lf 1026930676673052700) (lf 1515699) (lf 1515699)) (node (lf 14967087323) (lf 6936669400828223897608) (lf 14967087323) (lf 14967087323)) (node (lf 1040503) (lf 936838891037130788) (lf 1040503) (lf 1040503))) (node (node (lf 18144022421519) (lf 109964250480692) (lf 18144022421519) (lf 18144022421519)) (node (lf 68723570810925) (lf 9297969755648862617644) (lf 68723570810925) (lf 68723570810925)) (node (lf 53332690051105) (lf 7305604285601620901902) (lf 53332690051105) (lf 53332690051105)) (node (lf 1148555360443678942) (lf 1071965570347876420) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1351717) (lf 1117018061242564708) (lf 1351717) (lf 1351717)) (node (lf 106115624304800) (lf 1008922878186094676) (lf 106115624304800) (lf 106115624304800)) (node (lf 131407277777063) (lf 720660605593452570) (lf 131407277777063) (lf 131407277777063)) (node (lf 3522857) (lf 8781713150650979549278) (lf 3522857) (lf 3522857)))) (node (node (node (lf 13490135177) (lf 3416479) (lf 13490135177) (lf 13490135177)) (node (lf 7315365933) (lf 9150296715071022415900) (lf 7315365933) (lf 7315365933)) (node (lf 14698586323) (lf 114361222430788) (lf 14698586323) (lf 14698586323)) (node (lf 893033) (lf 87969520713760) (lf 893033) (lf 893033))) (node (node (lf 828750302635278472) (lf 864783496760524840) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 4362543157) (lf 7895981169550786134046) (lf 4362543157) (lf 4362543157)) (node (lf 12839366271999406669852) (lf 738665114269679624) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 8523849851) (lf 122052099473450) (lf 8523849851) (lf 8523849851))) (node (node (lf 105014032031887) (lf 1116994971498381370) (lf 105014032031887) (lf 105014032031887)) (node (lf 106115557138605) (lf 7896161321232462676012) (lf 106115557138605) (lf 106115557138605)) (node (lf 70925010214945) (lf 738668407033200654) (lf 70925010214945) (lf 70925010214945)) (node (lf 70926889590881) (lf 122054381387844) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 125906229469349) (lf 6420169582758764707864) (lf 125906229469349) (lf 125906229469349)) (node (lf 12027736550504384708614) (lf 1144052857240010876) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 66527500738601) (lf 990876586591207450) (lf 66527500738601) (lf 66527500738601)) (lf 3391803)))) (node (node (node (node (lf 1204357) (lf 3162443) (lf 1204357) (lf 1204357)) (node (lf 15503515811) (lf 900814493674995736) (lf 15503515811) (lf 15503515811)) (node (lf 127557309112456) (lf 806232303759261710) (lf 127557309112456) (lf 127557309112456)) (node (lf 16040960235) (lf 8191291202118238208026) (lf 16040960235) (lf 16040960235))) (node (node (lf 10805698697) (lf 1008913529116033048) (lf 10805698697) (lf 10805698697)) (node (lf 385069) (lf 9297933718055750565916) (lf 385069) (lf 385069)) (node (lf 6376054855) (lf 1044949474772582480) (lf 6376054855) (lf 6376054855)) (node (lf 2023603) (lf 999887086797176864) (lf 2023603) (lf 2023603))) (node (node (lf 33537319477275) (lf 109964250415148) (lf 33537319477275) (lf 33537319477275)) (node (lf 94905178124558541550665754) (lf 1008916278968844328) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332690001951) (lf 1044909887320522760) (lf 53332690001951) (lf 53332690001951)) (node (lf 114852675792889672658419772) (lf 1062977062656868394) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 53330676293657) (lf 125357748936804) (lf 53330676293657) (lf 53330676293657)) (node (lf 8523358271) (lf 8264979113515059462196) (lf 8523358271) (lf 8523358271)) (node (lf 55531981545509) (lf 990869989521653774) (lf 55531981545509) (lf 55531981545509)) (node (lf 3195149) (lf 999907977518104646) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1105927) (lf 3211615) (lf 1105927) (lf 1105927)) (node (lf 128105521160357) (lf 7822284261949826400280) (lf 128105521160357) (lf 128105521160357)) (node (lf 5436465223) (lf 98417028448288) (lf 5436465223) (lf 5436465223)) (node (lf 138554371817644) (lf 7674584212968361459744) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 5704491033) (lf 109961632899100) (lf 5704491033) (lf 5704491033)) (node (lf 33538930286629) (lf 9297996768450533867548) (lf 33538930286629) (lf 33538930286629)) (node (lf 6510256153) (lf 5903597689503081414664) (lf 6510256153) (lf 6510256153)) (node (lf 16980582645) (lf 990882084149559332) (lf 16980582645) (lf 16980582645))) (node (node (lf 103914654638235) (lf 1026916381881040942) (lf 103914654638235) (lf 103914654638235)) (node (lf 33539064504349) (lf 9150620980841263448104) (lf 33539064504349) (lf 33539064504349)) (node (lf 140202699612319) (lf 990866693402886152) (lf 140202699612319) (lf 140202699612319)) (node (lf 9335178535360133824700) (lf 8781641074365243818044) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 12953329821) (lf 1026938375871692886) (lf 12953329821) (lf 12953329821)) (node (lf 4362575929) (lf 1144024269400817728) (lf 4362575929) (lf 4362575929)) (node (lf 9003074085041039229092) (lf 936826796409225230) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3195163) (lf 8781713142954398154832) (lf 3195163) (lf 3195163)))) (node (node (node (lf 7305658333200028598407) (lf 3539315) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 368683) (lf 8265105198911463276568) (lf 368683) (lf 368683)) (node (lf 13893165199) (lf 12013043754) (lf 13893165199) (lf 13893165199)) (node (lf 1076488969238724782) (lf 8117414157129253093408) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 7895918115861830975622) (lf 878300893987373086) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 2023609) (lf 9371909845535072895004) (lf 2023609) (lf 2023609)) (node (lf 14967070931) (lf 8191047997842755108872) (lf 14967070931) (lf 14967070931)) (node (lf 2023655) (lf 8781713118765142343716) (lf 2023655) (lf 2023655))) (node (node (lf 86440483642843358226989070) (lf 1026919680415924276) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 95509714830349899919622172) (lf 900825490133614636) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 70925010329681) (lf 8781343811501069385742) (lf 70925010329681) (lf 70925010329681)) (node (lf 9408965512754617893054) (lf 1044949469739221060) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 55528894341157) (lf 1144039659006836836) (lf 55528894341157) (lf 55528894341157)) (node (lf 581699) (lf 1117010368754810966) (lf 581699) (lf 581699)) (node (lf 131407143297191) (lf 7674566195271317061658) (lf 131407143297191) (lf 131407143297191)) (node (lf 3309867) (lf 1071986462277091436) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1171595) (lf 3408255) (lf 1171595) (lf 1171595)) (node (lf 15839232173) (lf 6420223628153316507676) (lf 15839232173) (lf 15839232173)) (node (lf 14698569875) (lf 127555362160708) (lf 14698569875) (lf 14698569875)) (node (lf 1056873) (lf 8560181050895361425440) (lf 1056873) (lf 1056873))) (node (node (lf 10404224882845128286226) (lf 954870334661230632) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 8120639529) (lf 8265006123018195828766) (lf 8120639529) (lf 8120639529)) (node (lf 123709890978005) (lf 936823494652805128) (lf 123709890978005) (lf 123709890978005)) (node (lf 17114833147) (lf 8590491690) (lf 17114833147) (lf 17114833147))) (node (node (lf 7010483411371519295630) (lf 109964250579008) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 139101174472877) (lf 8265105209906579554348) (lf 139101174472877) (lf 139101174472877)) (node (lf 123710025113761) (lf 738668412804562958) (lf 123710025113761) (lf 123710025113761)) (node (lf 70926889394241) (lf 1071986461069115460) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 125905692565637) (lf 8264843990133075312664) (lf 125905692565637) (lf 125905692565637)) (node (lf 127007083520135) (lf 9372081013107238862932) (lf 127007083520135) (lf 127007083520135)) (node (lf 128108608659625) (lf 8117414153830718210074) (lf 128108608659625) (lf 128108608659625)) (lf 3350935)))) (node (node (node (node (lf 1204359) (lf 3211601) (lf 1204359) (lf 1204359)) (node (lf 1384489) (lf 8412490000317058220056) (lf 1384489) (lf 1384489)) (node (lf 1486246157188972610) (lf 936826793187762190) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 16846282987) (lf 936833393478991898) (lf 16846282987) (lf 16846282987))) (node (node (lf 10738581640) (lf 1135014318682636312) (lf 10738581640) (lf 10738581640)) (node (lf 4362444841) (lf 9150368772665060474908) (lf 4362444841) (lf 4362444841)) (node (lf 1108007568553951430) (lf 1071971068510322768) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1859795) (lf 8781713116566119088160) (lf 1859795) (lf 1859795))) (node (node (lf 6241361947) (lf 1026915282369413164) (lf 6241361947) (lf 6241361947)) (node (lf 138001528610971) (lf 1144024267790204968) (lf 138001528610971) (lf 138001528610971)) (node (lf 105784551419033653416149022) (lf 7674737322161552801800) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 114852675792886373586534460) (lf 891816085010546748) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10625756967207516209176) (lf 138551888470140) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 8523341855) (lf 9298023803242437673012) (lf 8523341855) (lf 8523341855)) (node (lf 59930162274341) (lf 1071934784022282254) (lf 59930162274341) (lf 59930162274341)) (node (lf 3326221) (lf 1062958372301406278) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4764852231) (lf 3473761) (lf 4764852231) (lf 4764852231)) (node (lf 1044936279962468516) (lf 9371810764144247308312) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 6375989319) (lf 1112497970349654048) (lf 6375989319) (lf 6375989319)) (node (lf 8523735143) (lf 846764694902751264) (lf 8523735143) (lf 8523735143))) (node (node (lf 1243039678521868306) (lf 963856091493089308) (lf 1243039678521868306) (lf 1243039678521868306)) (node (lf 103916265447589) (lf 7896071240443822080028) (lf 103916265447589) (lf 103916265447589)) (node (lf 1549291054145634328) (lf 7674485120582419595272) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 16980549861) (lf 1071946878650187812) (lf 16980549861) (lf 16980549861))) (node (node (lf 103364831715482) (lf 1135002772938129454) (lf 103364831715482) (lf 103364831715482)) (node (lf 68723570860061) (lf 7084333445201925619756) (lf 68723570860061) (lf 68723570860061)) (node (lf 9371954918371161194654) (lf 8707908112678497615880) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 115457138711704186634747998) (lf 1044938476233752636) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 15100813465) (lf 1026943869671735392) (lf 15100813465) (lf 15100813465)) (node (lf 4362543137) (lf 9150593972437638709312) (lf 4362543137) (lf 4362543137)) (node (lf 1099008067021611172) (lf 8781650056275731136526) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3178785) (lf 8781650099156684619868) (lf 3178785) (lf 3178785)))) (node (node (node (lf 145138219294726) (lf 3424633) (lf 145138219294726) (lf 145138219294726)) (node (lf 7315234859) (lf 9371954879332323426328) (lf 7315234859) (lf 7315234859)) (node (lf 8781650092566125265038) (lf 120958292295722) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 909421) (lf 846764699466301472) (lf 909421) (lf 909421))) (node (node (lf 204809) (lf 954870333990141982) (lf 204809) (lf 204809)) (node (lf 1564839) (lf 9371954881531346681884) (lf 1564839) (lf 1564839)) (node (lf 16846119067) (lf 720650711733633032) (lf 16846119067) (lf 16846119067)) (node (lf 8121032761) (lf 936852081955274794) (lf 8121032761) (lf 8121032761))) (node (node (lf 105014166282395) (lf 1144021519816441908) (lf 105014166282395) (lf 105014166282395)) (node (lf 106115557187741) (lf 9150449846254446313516) (lf 106115557187741) (lf 106115557187741)) (node (lf 8657838173) (lf 6936696425724523053070) (lf 8657838173) (lf 8657838173)) (node (lf 70927023841345) (lf 999920069864292420) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 99517145063587) (lf 1135043454868357240) (lf 99517145063587) (lf 99517145063587)) (node (lf 1859779) (lf 1144037464077221984) (lf 1859779) (lf 1859779)) (node (lf 9076870067985174806694) (lf 8781370839695903424538) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3391797))) (node (node (node (lf 17985536028) (lf 878287699444989976) (lf 17985536028) (lf 17985536028)) (node (lf 7449468943) (lf 8264898035527627112476) (lf 7449468943) (lf 7449468943)) (node (lf 6241820741) (lf 130849870561348) (lf 6241820741) (lf 6241820741)) (node (lf 1007733) (lf 8117504229121800667168) (lf 1007733) (lf 1007733))) (node (node (lf 10404369013426501148690) (lf 1026913083346157608) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 12416622745) (lf 7084324435803647606824) (lf 12416622745) (lf 12416622745)) (node (lf 139103053766813) (lf 1062924286098227208) (lf 139103053766813) (lf 139103053766813)) (node (lf 17114816747) (lf 990906273405468714) (lf 17114816747) (lf 17114816747))) (node (node (lf 8191210140627843072142) (lf 1008913531800387648) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 139100905971869) (lf 9298167914032467279916) (lf 139100905971869) (lf 139100905971869)) (node (lf 123709958095008) (lf 990869989521440782) (lf 123709958095008) (lf 123709958095008)) (node (lf 8657838145) (lf 8191291226307494019142) (lf 8657838145) (lf 8657838145))) (node (node (lf 8412490009117514285188) (lf 7084261376612771282968) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7896134315035445444742) (lf 9372081019704308629600) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136904835899593) (lf 891797393312874522) (lf 136904835899593) (lf 136904835899593)) (lf 3547567)))) (node (node (node (node (lf 1335435) (lf 3342675) (lf 1335435) (lf 1335435)) (node (lf 7046766629) (lf 7084333434206809341976) (lf 7046766629) (lf 7046766629)) (node (lf 1695883) (lf 98415821193230) (lf 1695883) (lf 1695883)) (node (lf 7315693613) (lf 8560289133987883630618) (lf 7315693613) (lf 7315693613))) (node (node (lf 1204243) (lf 878294296783290396) (lf 1204243) (lf 1204243)) (node (lf 1369129474180087848) (lf 900818891990007836) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 9076798001593970114710) (lf 1044956071842349148) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2007157) (lf 936838887815594020) (lf 2007157) (lf 2007157))) (node (node (lf 4093911069) (lf 1135014320024813612) (lf 4093911069) (lf 4093911069)) (node (lf 1126003273486450842) (lf 9298113868637915480104) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 123710025195679) (lf 8191291192222633558024) (lf 123710025195679) (lf 123710025195679)) (node (lf 139104664527069) (lf 1044938474622844988) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10805829785) (lf 1008922874092453972) (lf 10805829785) (lf 10805829785)) (node (lf 17114341567) (lf 8265006138411358617658) (lf 17114341567) (lf 17114341567)) (node (lf 107598678076773038304034852) (lf 8191246159524894654478) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3260687) (lf 8781641085360360095824) (lf 3260687) (lf 3260687)))) (node (node (node (lf 10134560903) (lf 3359079) (lf 10134560903) (lf 10134560903)) (node (lf 1044936279962452104) (lf 1026930676404617240) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 6375989263) (lf 98417297096740) (lf 6375989263) (lf 6375989263)) (node (lf 110621361574202983892762670) (lf 990879885126090784) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 10268893331) (lf 1026906486276390940) (lf 10268893331) (lf 10268893331)) (node (lf 1098981675520925874) (lf 9371810766343270563868) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 6241869907) (lf 8707502788712033533960) (lf 6241869907) (lf 6241869907)) (node (lf 16443547829) (lf 891802894763343908) (lf 16443547829) (lf 16443547829))) (node (node (lf 120958896832669) (lf 878304193998700596) (lf 120958896832669) (lf 120958896832669)) (node (lf 35738221912093) (lf 7084360466799689891884) (lf 35738221912093) (lf 35738221912093)) (node (lf 1843297) (lf 1071931486695702536) (lf 1843297) (lf 1843297)) (node (lf 115457101795695841518534718) (lf 990900775847247940) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 2885984291) (lf 1135030260728823904) (lf 2885984291) (lf 2885984291)) (node (lf 106115557171361) (lf 9298194946625347829824) (lf 106115557171361) (lf 106115557171361)) (node (lf 108203214782563847118798886) (lf 8781713106670514438158) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3227941) (lf 1044956068419797084) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13490004103) (lf 3187075) (lf 13490004103) (lf 13490004103)) (node (lf 7315365933) (lf 7084261378811794538524) (lf 7315365933) (lf 7315365933)) (node (lf 15101206729) (lf 103366106054716) (lf 15101206729) (lf 15101206729)) (node (lf 8657952849) (lf 999887084515262496) (lf 8657952849) (lf 8657952849))) (node (node (lf 828750302635278472) (lf 878296496611885096) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 2023591) (lf 9372062967922403770396) (lf 2023591) (lf 2023591)) (node (lf 53332555767837) (lf 738665110243147784) (lf 53332555767837) (lf 53332555767837)) (node (lf 1121531563521933496) (lf 103362683437098) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 105014166282383) (lf 109964250529850) (lf 105014166282383) (lf 105014166282383)) (node (lf 139100906021045) (lf 963880282963492908) (lf 139100906021045) (lf 139100906021045)) (node (lf 70925010313249) (lf 8117288046444081840142) (lf 70925010313249) (lf 70925010313249)) (node (lf 8658083937) (lf 120954869743684) (lf 8658083937) (lf 8658083937))) (node (node (lf 125906229436579) (lf 1144052856904466556) (lf 125906229436579) (lf 125906229436579)) (node (lf 1630279) (lf 1117019164847833190) (lf 1630279) (lf 1630279)) (node (lf 8121032807) (lf 8191093043734633545754) (lf 8121032807) (lf 8121032807)) (lf 3359031))) (node (node (node (lf 1216014783430647814) (lf 878300893584719896) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 131404458745999) (lf 9297915703657241051164) (lf 131404458745999) (lf 131404458745999)) (node (lf 6241820741) (lf 936857586157355078) (lf 6241820741) (lf 6241820741)) (node (lf 2023669) (lf 936836692013875232) (lf 2023669) (lf 2023669))) (node (node (lf 6862900449933387776138) (lf 1116999921246863400) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 16711688377) (lf 900815594260381736) (lf 16711688377) (lf 16711688377)) (node (lf 139103053717661) (lf 8560136001704948105224) (lf 139103053717661) (lf 139103053717661)) (node (lf 16846119099) (lf 1071971067906097194) (lf 16846119099) (lf 16846119099))) (node (node (lf 35736342749213) (lf 1116998270033264704) (lf 35736342749213) (lf 35736342749213)) (node (lf 9298023808194401697948) (lf 7822284274044454305838) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 6913040483) (lf 846754799835119630) (lf 6913040483) (lf 6913040483)) (node (lf 3383707) (lf 936857582734803014) (lf 3383707) (lf 3383707))) (node (node (lf 3154452519) (lf 6420223625954293252120) (lf 3154452519) (lf 3154452519)) (node (lf 128107132035271) (lf 639585921863368712) (lf 128107132035271) (lf 128107132035271)) (node (lf 1117020816129425608) (lf 1044919782925172762) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3260741))))) (node (node (node (node (node (lf 548899) (lf 3227975) (lf 548899) (lf 548899)) (node (lf 11745435815) (lf 9150341748868272947224) (lf 11745435815) (lf 11745435815)) (node (lf 114362699792520) (lf 98415418540040) (lf 114362699792520) (lf 114362699792520)) (node (lf 1925227) (lf 8781541976481743814682) (lf 1925227) (lf 1925227))) (node (node (lf 13892837519) (lf 954870333587488792) (lf 13892837519) (lf 13892837519)) (node (lf 1071961176664227982) (lf 900814493943431196) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134155184283858) (lf 135802974634054) (lf 134155184283858) (lf 134155184283858)) (node (lf 2056439) (lf 8560289137286418513952) (lf 2056439) (lf 2056439))) (node (node (lf 1286173) (lf 837764098019508268) (lf 1286173) (lf 1286173)) (node (lf 1531963) (lf 9298023796645367906344) (lf 1531963) (lf 1531963)) (node (lf 1135030266232471708) (lf 936823494653018120) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 70926889492541) (lf 1071977664975962154) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 35736342732825) (lf 116561655914580) (lf 35736342732825) (lf 35736342732825)) (node (lf 4362592315) (lf 9298167915131978907694) (lf 4362592315) (lf 4362592315)) (node (lf 8634112179769926238370) (lf 846754803861651470) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3293449) (lf 990900778263347270) (lf 3293449) (lf 3293449)))) (node (node (node (lf 7158066364012550996100) (lf 3277149) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 128104447402149) (lf 7084387477402337886232) (lf 128104447402149) (lf 128104447402149)) (node (lf 1925259) (lf 1112503467505221658) (lf 1925259) (lf 1925259)) (node (lf 139104127590573) (lf 1071941382300352538) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14161240211) (lf 837755301926486044) (lf 14161240211) (lf 14161240211)) (node (lf 1466531) (lf 900822190524940316) (lf 1466531) (lf 1466531)) (node (lf 6510272537) (lf 135805256335464) (lf 6510272537) (lf 6510272537)) (node (lf 8389566517) (lf 7305757420083579682852) (lf 8389566517) (lf 8389566517))) (node (node (lf 761885) (lf 878307492130979886) (lf 761885) (lf 761885)) (node (lf 35738222026781) (lf 9371954888128416448552) (lf 35738222026781) (lf 35738222026781)) (node (lf 140202833862815) (lf 8191345235418162102280) (lf 140202833862815) (lf 140202833862815)) (node (lf 1139548161054703804) (lf 891816088902877244) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 123708011454623) (lf 1135023667417153620) (lf 123708011454623) (lf 123708011454623)) (node (lf 17114325167) (lf 1008916280579457088) (lf 17114325167) (lf 17114325167)) (node (lf 130307766132901) (lf 8560226076996030562318) (lf 130307766132901) (lf 130307766132901)) (node (lf 3277077) (lf 8707908152260916215888) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13355835527) (lf 3482023) (lf 13355835527) (lf 13355835527)) (node (lf 1417261) (lf 8265096191712208519192) (lf 1417261) (lf 1417261)) (node (lf 14027448463) (lf 98417297588260) (lf 14027448463) (lf 14027448463)) (node (lf 140203773255855) (lf 87969520500768) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 14429642899) (lf 1135014318951071772) (lf 14429642899) (lf 14429642899)) (node (lf 1564857) (lf 1117002669220626460) (lf 1564857) (lf 1564857)) (node (lf 14832853203) (lf 693629113969360904) (lf 14832853203) (lf 14832853203)) (node (lf 974951) (lf 8191345250811324891172) (lf 974951) (lf 974951))) (node (node (lf 34636831121423) (lf 954870335466537012) (lf 34636831121423) (lf 34636831121423)) (node (lf 68723570810909) (lf 7084387488397454164012) (lf 68723570810909) (lf 68723570810909)) (node (lf 6510338129) (lf 7674539167076483022862) (lf 6510338129) (lf 6510338129)) (node (lf 1148555360443678910) (lf 108860241657924) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 29140078370853) (lf 1117018065000661092) (lf 29140078370853) (lf 29140078370853)) (node (lf 106115624272032) (lf 1117009269243183188) (lf 106115624272032) (lf 106115624272032)) (node (lf 128108608413863) (lf 6936696432321592819738) (lf 128108608413863) (lf 128108608413863)) (node (lf 3162411) (lf 1071978765695696990) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13490266249) (lf 3539325) (lf 13490266249) (lf 13490266249)) (node (lf 130304812884133) (lf 9297870667660967264284) (lf 130304812884133) (lf 130304812884133)) (node (lf 14295916691) (lf 135803645329476) (lf 14295916691) (lf 14295916691)) (node (lf 1056877) (lf 7674737335355692335136) (lf 1056877) (lf 1056877))) (node (node (lf 101165808427144) (lf 878307491728326696) (lf 101165808427144) (lf 101165808427144)) (node (lf 3825639465) (lf 8264916051025648255006) (lf 3825639465) (lf 3825639465)) (node (lf 12839492374438441861148) (lf 846751500763217928) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 8389615675) (lf 127550328700970) (lf 8389615675) (lf 8389615675))) (node (node (lf 122606218076303) (lf 1135009370007896122) (lf 122606218076303) (lf 122606218076303)) (node (lf 106115557138589) (lf 8265096202707324796972) (lf 106115557138589) (lf 106115557138589)) (node (lf 106390194929471084095471648) (lf 7305649321597894688782) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 70926889590849) (lf 1062977062656868420) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 125905424130181) (lf 7084252369413516525592) (lf 125905424130181) (lf 125905424130181)) (node (lf 127007486189767) (lf 8265105231896812109908) (lf 127007486189767) (lf 127007486189767)) (node (lf 8121032745) (lf 1062934181702877210) (lf 8121032745) (lf 8121032745)) (lf 3440955)))) (node (node (node (node (lf 1335429) (lf 3195211) (lf 1335429) (lf 1335429)) (node (lf 11745419399) (lf 7822194189957278826520) (lf 11745419399) (lf 11745419399)) (node (lf 745551) (lf 720654013691068430) (lf 745551) (lf 745551)) (node (lf 15906726115) (lf 8560226083593100328986) (lf 15906726115) (lf 15906726115))) (node (node (lf 14026924169) (lf 1026904287253135384) (lf 14026924169) (lf 14026924169)) (node (lf 4362461225) (lf 9371720694350722990108) (lf 4362461225) (lf 4362461225)) (node (lf 122609976631495) (lf 1112516665268830288) (lf 122609976631495) (lf 122609976631495)) (node (lf 2056419) (lf 8707908125872637149216) (lf 2056419) (lf 2056419))) (node (node (lf 51129505521691) (lf 954870334929666092) (lf 51129505521691) (lf 51129505521691)) (node (lf 105016045559963) (lf 1026930677478359080) (lf 105016045559963) (lf 105016045559963)) (node (lf 69825498701855) (lf 1062924286098440200) (lf 69825498701855) (lf 69825498701855)) (node (lf 114852675792889672658288700) (lf 127551939608618) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10625612834976808796184) (lf 136352864755832) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 4228341791) (lf 9297996781644673400884) (lf 4228341791) (lf 4228341791)) (node (lf 59930430971973) (lf 999877188910612494) (lf 59930430971973) (lf 59930430971973)) (node (lf 3244301) (lf 8781695123058330501190) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1006706695) (lf 3244383) (lf 1006706695) (lf 1006706695)) (node (lf 128104447385737) (lf 8265006119719660945432) (lf 128104447385737) (lf 128104447385737)) (node (lf 6376005711) (lf 1112492472791433248) (lf 6376005711) (lf 6376005711)) (node (lf 1135037413930598572) (lf 8117306070738196004896) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 5704687641) (lf 109964250284060) (lf 5704687641) (lf 5704687641)) (node (lf 4094074917) (lf 9371783744745506291740) (lf 4094074917) (lf 4094074917)) (node (lf 8120868889) (lf 6936615357632695353352) (lf 8120868889) (lf 8120868889)) (node (lf 16712114405) (lf 999889283538518052) (lf 16712114405) (lf 16712114405))) (node (node (lf 121506840682651) (lf 1035935128356700206) (lf 121506840682651) (lf 121506840682651)) (node (lf 68723570860085) (lf 9298275998224501112872) (lf 68723570860085) (lf 68723570860085)) (node (lf 140202699579551) (lf 8560289124092278980616) (lf 140202699579551) (lf 140202699579551)) (node (lf 1139544861982818492) (lf 990895280705208380) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 15100813469) (lf 1117010368419266646) (lf 15100813469) (lf 15100813469)) (node (lf 4362575905) (lf 8265096213702441074752) (lf 4362575905) (lf 4362575905)) (node (lf 1062977070778040484) (lf 8560280120191559106574) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3277083) (lf 1062963869859545168) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1122313) (lf 3252619) (lf 1122313) (lf 1122313)) (node (lf 7315234859) (lf 9150548914451132366872) (lf 7315234859) (lf 7315234859)) (node (lf 16040845519) (lf 16576446506) (lf 16040845519) (lf 16040845519)) (node (lf 1144045712696787118) (lf 8191201133424225517600) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 1253401) (lf 878307491057238046) (lf 1253401) (lf 1253401)) (node (lf 1564851) (lf 8412724189696705167388) (lf 1564851) (lf 1564851)) (node (lf 16846151899) (lf 8559982879317617229832) (lf 16846151899) (lf 16846151899)) (node (lf 2023639) (lf 1071946879858491428) (lf 2023639) (lf 2023639))) (node (node (lf 86441664369572064459407374) (lf 1026927929504596020) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 95509714830349899516968988) (lf 7822284272944942678060) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 53332689952801) (lf 693632416530776078) (lf 53332689952801) (lf 53332689952801)) (node (lf 70927023841401) (lf 1062963868517138500) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 10773132750418941878306) (lf 1144039662764933220) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 680003) (lf 1144031966519083094) (lf 680003) (lf 680003)) (node (lf 9076870068535266394310) (lf 8117288053041151606810) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3211569))) (node (node (node (lf 1269899) (lf 3441023) (lf 1269899) (lf 1269899)) (node (lf 1433647) (lf 7084306414808068325404) (lf 1433647) (lf 1433647)) (node (lf 8043744303020015894674) (lf 135805256138820) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 860241) (lf 8707755003485306273824) (lf 860241) (lf 860241))) (node (node (lf 10404368998033204142098) (lf 963877533915988008) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 8120639513) (lf 9298023791147809767454) (lf 8120639513) (lf 8120639513)) (node (lf 139103322218715) (lf 990866690986557448) (lf 139103322218715) (lf 139103322218715)) (node (lf 16980599019) (lf 936857579513495594) (lf 16980599019) (lf 16980599019))) (node (node (lf 8191075032088930599054) (lf 954870336271843392) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 139101174472861) (lf 9150548925446248644652) (lf 139101174472861) (lf 139101174472861)) (node (lf 123709890896033) (lf 846754799298101262) (lf 123709890896033) (lf 123709890896033)) (node (lf 8658034785) (lf 129750962896964) (lf 8658034785) (lf 8658034785))) (node (node (lf 125906229436549) (lf 9150287705672744402968) (lf 125906229436549) (lf 125906229436549)) (node (lf 127008023109831) (lf 9150593984532266614870) (lf 127008023109831) (lf 127008023109831)) (node (lf 136904835915977) (lf 8560136011600552755226) (lf 136904835915977) (lf 136904835915977)) (lf 3408193)))) (node (node (node (node (lf 1335431) (lf 3244369) (lf 1335431) (lf 1335431)) (node (lf 2751782949) (lf 9150359763266782461976) (lf 2751782949) (lf 2751782949)) (node (lf 1695939) (lf 936847138313863182) (lf 1695939) (lf 1695939)) (node (lf 1126030764565946594) (lf 8191345245313766752282) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 13959807112) (lf 711654512359882780) (lf 13959807112) (lf 13959807112)) (node (lf 368681) (lf 9297942725255005323292) (lf 368681) (lf 368681)) (node (lf 1108007568553951382) (lf 1112519963803762768) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1859763) (lf 1062937481580478496) (lf 1859763) (lf 1859763))) (node (node (lf 4093878299) (lf 1026927928967725100) (lf 4093878299) (lf 4093878299)) (node (lf 855787295844221082) (lf 7896161319033439420456) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 105785658228184424395685918) (lf 8117459179931387346952) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 139105067180253) (lf 936852081955340348) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 88521357631641) (lf 139651399639166) (lf 88521357631641) (lf 88521357631641)) (node (lf 12953575611) (lf 1008916279774150708) (lf 12953575611) (lf 12953575611)) (node (lf 64328208785445) (lf 78073916063758) (lf 64328208785445) (lf 64328208785445)) (node (lf 3162383) (lf 1071965571556163654) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4764917767) (lf 3375461) (lf 4764917767) (lf 4764917767)) (node (lf 1044928033423917192) (lf 954873082366558232) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 7449731143) (lf 1112511164489383968) (lf 7449731143) (lf 7449731143)) (node (lf 7449927727) (lf 87965493968928) (lf 7449927727) (lf 7449927727))) (node (node (lf 1243039680132513810) (lf 963877533110681628) (lf 1243039680132513810) (lf 1243039680132513810)) (node (lf 134702859460773) (lf 8265006121918684200988) (lf 134702859460773) (lf 134702859460773)) (node (lf 12691900407449786155032) (lf 8117206978352254140424) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 16980549845) (lf 90168543969316) (lf 16980549845) (lf 16980549845))) (node (node (lf 120957017759898) (lf 1135014320159031342) (lf 120957017759898) (lf 120957017759898)) (node (lf 35738221977645) (lf 900815594528817196) (lf 35738221977645) (lf 35738221977645)) (node (lf 9371954918371161129118) (lf 1044909888931430408) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 115457138711704186634747966) (lf 1062952874743267388) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 123708011454617) (lf 1026943873429831776) (lf 123708011454617) (lf 123708011454617)) (node (lf 8657575969) (lf 9298167925027583557696) (lf 8657575969) (lf 8657575969)) (node (lf 1892455) (lf 999877191192526862) (lf 1892455) (lf 1892455)) (node (lf 3211553) (lf 999920072146010204) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1188972293469052934) (lf 3449251) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 368677) (lf 9150620972045170425880) (lf 368677) (lf 368677)) (node (lf 1712209) (lf 130853897093162) (lf 1712209) (lf 1712209)) (node (lf 8657952873) (lf 891800691847757856) (lf 8657952873) (lf 8657952873))) (node (node (lf 2214797321) (lf 1026907585788018718) (lf 2214797321) (lf 2214797321)) (node (lf 1564823) (lf 9150611967044938924060) (lf 1564823) (lf 1564823)) (node (lf 9224371956933029675162) (lf 8560009900915381501960) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 113643749955258445950943288) (lf 990895278289027114) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 122606352326811) (lf 864793392365174842) (lf 122606352326811) (lf 122606352326811)) (node (lf 139101174472891) (lf 9298023798844391161900) (lf 139101174472891) (lf 139101174472891)) (node (lf 6510321697) (lf 720654010268516366) (lf 6510321697) (lf 6510321697)) (node (lf 8658083961) (lf 1044956066809086020) (lf 8658083961) (lf 8658083961))) (node (node (lf 125905424130211) (lf 1135043458626453624) (lf 125905424130211) (lf 125905424130211)) (node (lf 1459221260487139394) (lf 1035953272043389028) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1908841) (lf 720660611364814874) (lf 1908841) (lf 1908841)) (lf 3424565))) (node (node (node (lf 17985536028) (lf 878294296514854936) (lf 17985536028) (lf 17985536028)) (node (lf 25841409253391) (lf 8412471988117571960860) (lf 25841409253391) (lf 25841409253391)) (node (lf 761941) (lf 135805658841156) (lf 761941) (lf 761941)) (node (lf 958563) (lf 8191291205416773091360) (lf 958563) (lf 958563))) (node (node (lf 102815008792731) (lf 1026927928699289640) (lf 102815008792731) (lf 102815008792731)) (node (lf 16711622837) (lf 7822194198753371848744) (lf 16711622837) (lf 16711622837)) (node (lf 139103322218709) (lf 74775380967432) (lf 139103322218709) (lf 139103322218709)) (node (lf 17114816731) (lf 999913472794427434) (lf 17114816731) (lf 17114816731))) (node (node (lf 8191210140077751713934) (lf 1026926277485690944) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 139100905906333) (lf 9371954890327439704108) (lf 139100905906333) (lf 139100905906333)) (node (lf 1013431976714698912) (lf 1062927584633110542) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3252619) (lf 8560226107782356140102) (lf 3252619) (lf 3252619))) (node (node (lf 8412526037914533249156) (lf 7822131139562495524888) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8486430125394151096454) (lf 9150621013826612281444) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136904835899561) (lf 936833390257668122) (lf 136904835899561) (lf 136904835899561)) (lf 3178821)))) (node (node (node (node (lf 1597579) (lf 3211609) (lf 1597579) (lf 1597579)) (node (lf 57727112224777) (lf 900815593186639896) (lf 57727112224777) (lf 57727112224777)) (node (lf 1794243) (lf 135799216537614) (lf 1794243) (lf 1794243)) (node (lf 68726792429613) (lf 8781650062872800903194) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 188435) (lf 774704907143184412) (lf 188435) (lf 188435)) (node (lf 434227) (lf 8264952078723155656732) (lf 434227) (lf 434227)) (node (lf 6510272597) (lf 1112516666074136668) (lf 6510272597) (lf 6510272597)) (node (lf 8389599349) (lf 990882084149346340) (lf 8389599349) (lf 8389599349))) (node (node (lf 6241394717) (lf 1144021519279570988) (lf 6241394717) (lf 6241394717)) (node (lf 1126004372998078618) (lf 8265105207707556298792) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 140202833862871) (lf 8560226073697495678984) (lf 140202833862871) (lf 140202833862871)) (node (lf 139104664527037) (lf 1062952873400762428) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 106113677910169) (lf 1008922877850550356) (lf 106113677910169) (lf 106113677910169)) (node (lf 12819325103) (lf 9298023806540972556346) (lf 12819325103) (lf 12819325103)) (node (lf 130307766132963) (lf 8560181040999756775438) (lf 130307766132963) (lf 130307766132963)) (node (lf 3293455) (lf 990906275821486160) (lf 3293455) (lf 3293455)))) (node (node (node (lf 11208302727) (lf 3539303) (lf 11208302727) (lf 11208302727)) (node (lf 10994520702001000833058) (lf 1117002668952191000) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 7449731087) (lf 135800692441124) (lf 7449731087) (lf 7449731087)) (node (lf 140203773485287) (lf 999887084515049504) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 10671562903) (lf 1026927927893983260) (lf 10671562903) (lf 10671562903)) (node (lf 1098979476296319140) (lf 954873082634993692) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 8255152219) (lf 8781289765007005958152) (lf 8255152219) (lf 8255152219)) (node (lf 16443416757) (lf 8117504231320823922724) (lf 16443416757) (lf 16443416757))) (node (node (lf 1302559) (lf 864790093830291508) (lf 1302559) (lf 1302559)) (node (lf 68723839311917) (lf 7822230229749414133804) (lf 68723839311917) (lf 68723839311917)) (node (lf 6510338141) (lf 5903651735997144842254) (lf 6510338141) (lf 6510338141)) (node (lf 140204578824415) (lf 999907975236206660) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 11208532131) (lf 1135030264486920288) (lf 11208532131) (lf 11208532131)) (node (lf 869299194305118368) (lf 9298276011418640646208) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 131407277777123) (lf 1062927585975828494) (lf 131407277777123) (lf 131407277777123)) (node (lf 3309861) (lf 8781713149551467921500) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11342520453) (lf 3219847) (lf 11342520453) (lf 11342520453)) (node (lf 892973) (lf 7822131141761518780444) (lf 892973) (lf 892973)) (node (lf 123159329751240) (lf 135802303053884) (lf 123159329751240) (lf 123159329751240)) (node (lf 1056879) (lf 1044923081460056096) (lf 1056879) (lf 1056879))) (node (node (lf 87971199107208) (lf 878297596123529256) (lf 87971199107208) (lf 87971199107208)) (node (lf 2023575) (lf 9372080982320913285148) (lf 2023575) (lf 2023575)) (node (lf 68725987057693) (lf 7674584199774221926408) (lf 68725987057693) (lf 68725987057693)) (node (lf 136905708437688) (lf 108856349327402) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 122606352326799) (lf 1008913531397734458) (lf 122606352326799) (lf 122606352326799)) (node (lf 103916399599773) (lf 1008916279237279788) (lf 103916399599773) (lf 103916399599773)) (node (lf 8657838161) (lf 8560009904213916385294) (lf 8657838161) (lf 8657838161)) (node (lf 8658083905) (lf 1044957166320730180) (lf 8658083905) (lf 8658083905))) (node (node (lf 99517413531813) (lf 5829873772398985314328) (lf 99517413531813) (lf 99517413531813)) (node (lf 12027736550504854511682) (lf 1144040762612105318) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7047274537) (lf 846761396367867930) (lf 7047274537) (lf 7047274537)) (lf 3424567))) (node (node (node (lf 1216014783430770703) (lf 878304192119652376) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 104465350049934) (lf 9371702679952213475356) (lf 104465350049934) (lf 104465350049934)) (node (lf 134155184283858) (lf 1112503470458011718) (lf 134155184283858) (lf 134155184283858)) (node (lf 2056437) (lf 8191345248612301635616) (lf 2056437) (lf 2056437))) (node (node (lf 8043492070650799079562) (lf 1135014319756378152) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12416524441) (lf 8264925063722461151272) (lf 12416524441) (lf 12416524441)) (node (lf 1135030266232520916) (lf 8707709954294892953608) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 9372081034554964132026) (lf 114357799878698) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 53328528793629) (lf 1116999922857476160) (lf 53328528793629) (lf 53328528793629)) (node (lf 9298023808194401632412) (lf 8265006131814288850990) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 7181492323) (lf 8191201123528620867598) (lf 7181492323) (lf 7181492323)) (node (lf 3178761) (lf 8191345269503022563398) (lf 3178761) (lf 3178761))) (node (node (lf 6912548903) (lf 7084306412609045069848) (lf 6912548903) (lf 6912548903)) (node (lf 114912455614601) (lf 98415418048520) (lf 114912455614601) (lf 114912455614601)) (node (lf 1117020816129425576) (lf 1062934181703090202) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3293509))))))
set_option maxRecDepth 524288 in
private def p33617 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x289a888c2070501443e110910d81aa016218cc2a506311eae3d5885d0f69432e26290caa2174424214508b8d9e422a884c6150c261a6a883c3af032544168818f7b08763dd2881c431085e3e2a880c023085143fe16582cd093143f63a18536a1f71bcc18c50f987aa1a6a87bc2fb077d43d62a184e6a1e70be41e047e990821fa23cac7ed0f291eee42087baa1e303440c750ef88ae026a876c6cf093143ae2628536a1d300ec04d50e7824201d2872c6cf0d9614ea871c6cf0d9614c284cc10b213205723d7c8410f5d43861848e36a1bf154c2b08e5aa1bb09fc32950db948612c45f150d984220a0286bc2a9054e009a86ac55f1eb91f4641987d0a1a7057c2994819903220a422c840f09c9434686890d30a8e154c7db50d3a1a23e7c29f8fa4a1a315242af85551f31057608d807082b305640ae82e0a19f07fc2de453985fe039229ac539083214d2866c41b084614ca81cc0c7092d275636583a320711d26365874893030a8c17a82bc862f0a9418b497d930225f43b589d4a14b06f47f3502d80a61e5e3cb885d0efd05ce8528173205a26e2865c56b0a0543260178073218f1e3442f878100a520464088414a18b0f2c22c83d921871fe440a50c180e642fe22c90bd8f2a1fb440c431787420c5a36fc6c90dbd42ee1848117114d12263648488a17301cc3c78055216f213c3c146e38d921b8a85ac27f042219227ffc6c91ffd420e037806d210542ce1818ffea163107422f806d00ca0252857c0bf01c142b6314826aa0c301b41cc9060861b0a84075830ca1570a84186509180de01b484850a9858e0382434c86b10d1429e0368098a14b05cc4be50a38d920c0436e50a18986052c077509f85ae0f1a84ec1b10789426e0d683c4a1331e2c42e87ab212f02840775095a10a01ca3fcc85f0ff1424e35888faa1230e6c1e382cb02d9423e0778feb0f1542361e59087a10e01c2244c5fb0911422e2318498a1130f2c039908787b242163ca87ed1001420e1d2827f05b605b2840c807109e1e6a6f4cd4f04e237a23f9c7f30fea219a3ebc8570fad1f8e43587e2a0ff081c13f82c7046941f61d2827ea0f708242e9506f873241ba83cc59f0d3540de3648301206d41de3b788c0a0eb1b242fb86dc9f5b19c4333865f1f5941ce364903693b327643ae89b8a0e30e6c1e3506f840e09fa836c6910e5141ae1d3864ca06340c43b8876f12e541a61ce83c093831dbc4e0505d8d720afa3edc3a320b91dee3bd87daa0cf1b2c3768744a0cb1dc4454506385460da417886b9057926063b1877113011f0e42387c2a0c30f1c82fc2c904fd417603782a50df20c7a82dc1f704d1215642b8854a0b31ad439449c18eae2702160c2a3058140fe03782a5207d415e3768726a0ab09a431381f6a0a70a8c17882bc937b1f54429417382e626f43b3897282e71d943b9898082df05bc16b8172a0a30644827c78d10be1eda826c68f0e4937466e883091c7d412e35c8728a0931ae4823c6ed0e5141163bd87f2a0870e741e350419c32042c740503f872e0c5a81ec6c90d5e40ec16486dc90931b2435982f70db91df63be88490cf540ee2c085d28fab21943ea50398df21d2241ec86b107940de35686dc908b211c42250358d260b82819c6bd057d40c64be877513713f861528fe0a05f0a9436586f90d350aee15182ba857f0a8c15f430b8dce0a841854fe18df23f82816c76d13a90a16376874685070a0c16a8284a0530bfc814502b942e12ac50750298186038a813c7fd0f4f21043d348fb88c61212478c4cb01fd1cbe0aa815102060a9418c868705c10ae615182b88e571cbc33f872a91d70a94379831c8dc30a9418b45b591e223ec25588ea8b5f1b2437043c98d9a08342c285d081cf16bc34085b481bf039c16580de878b0f2416383c4a04b2d4c3ad8b76a0470bfc11d47fb909e1fea590c2f904762c7e16a83c096370bf4371481f8ff2217c40f43f787a20fda527c6c909130c04371423d847a0b5c3a5448189021a0c2444a498cfe1a4423f40c5855203147f1423d8d96125c3488744846f08dc164823c948f291c5248a4f093e294258bc3030dc51b8618186e0949b29345908b23093e2c6a526ca4d163e128458c4a4d894a12ac58b4a47948a29342508a46948b12942558a44a04315b429c501f8d5e1b6a297c0c90a5e0ea424b86910e911f3e3c6885f0f9d1f1e42e87c68eef01cc3c787770ff60f6a80ec2f10785406e03a84e720331e4480bc841104d40561e5859507b51f3635a869a8ef31de43e65013804a007422290118c1a10a2807c7ff0f7f20cc3df500d899a1a6a805c60d0c551f2642f87c8a01309d403e500789a210a27f3cfe700e5401610d900380620152800c60b04e609027ffc6ad0dbd3ff610e859303a13fee17d83c69ff3217440147dd85861f4c43587dc9fef03440c84ff58f8e21743c54ff3806a01f27f2c3a90dda3f927f8c07d082209027f7c78b1fdb21743cb40d981b20b827f5c85d0f553fa63d6885f0f313f9e0e8878f0f7b213c3de4fe58d96149c3a44fe38d9a08241704fe187460c7a7efc45301153f760eb81e7004d3f6e17f80c309323f440718449008201a41fb4fd98d9619147ebc2110ba92cb62ec85e316593f5610485d08afb17642be85989fa706a409e4fd18186125a2dec57d0b793f3e0e981e1004d) (ReplayFast.packedGroup 6 0x45a434d8611085148560368453240b18342d39204882b182c20a52138b120f6a908c695092d483e21e9020a36b11d48da51e9879647a2906c60d2209479621e91e4a4170bdc36f5209804207d28f5d1eb2005481e17b82bc9e2f0f8c8408ff29dab3c5c76a91d5a3aa01ca902c5a123ed47d612b91f48f1b1e3403952038ff245f2900c24700e547fe10f91ab22ee01528ddd1bb00e547f60a9808aa3f7188421451f989a61a6a8fbc629229b1c7438b9169229a1a6a8fac21b217147ce1cf880ca12f044484b51f18062431e09380d5218e01c28f7d15300e147b612b900523d7454c03951e9824e479e23e9086a3cb052c03d51e381aa014c3bf91e19fda46528efd1d11009211e3c9878b0ef23fb442351dd800601f28edc1bd00ee47667fa9000a3af01dc8eac78f0ff645f28e9c79923a3454403a40578436035402b51cf88f6421a8e6c4a307c9472e03b878b1fda470a8e4c19901151d361d186f90e9946de30691b6a0f3169483c51b7a36e0f6a8e3c5810ba1471603c8096a38709c47f951c1883618aa8dfcff5048146f6110807723771e3c85b910ca373118c24b5195887e46528dbc5890c5546d6110805522ee0f628d9c6bf130146c625d84e481b3036c06c40cd892603328cec4bb233946be3ca8070a35b3fe43fb51ab8b260f6a418c78f216e400a404c5151062202276ac24d1da946a635b8728a34f1de412051a582aa040c18c880d0d2219fc2428504a34706f412051a18d2a16ca8cfc5c307e5467629f84e4a00f113c803519b8082009a8ccc27123321e6403e51998f9218241388415000e09028cbc77f1ff20f828cac02f201116860e085a0a327013c04b519184f209028c7c78b00e9463623a83d8a31706fc013518988fa0f5a2d6c5810b59461e0938074a30b11dc27551838982028407951818b720f8a8bfc02f00a545f623d83d8a257123442651058896170c32651038986423a87ec02f00f543ee12f8072a19f112c1fa45a18b4216fc2c35021805e01f27edc44d008e022a522c06507e921ae3cc8865a2a201ca431c6f907460c6242fc2751fe521760a590a1000201ea42bc47b2119213e2e183f6909b00d41f0484b805e1e2c7f6807c908f01f400182408e5f01bc397484188c63f6a41cc3cb2255098e1e582629067113c87e482b8d8e433a39cc443204108f6365823c8daf12c452245bd8d8e16f21ecc3cb07b10f5e1e583d687b70f2c1ed46c38d861b5a362c6c50e711cee362873a8e6b1b1439a473d8d8a1cf239bc6c50e6d0f7e1e683de87cb0f341f243e3879a0f8a159c29f05650f861e683e0901b0a9487d47f5a20a10b488147c58fea1f123f6c85710190b0e42b82c28f531fb43d447a18fda1e8220ac85f0829208e42388389043219443147e590ca1f923d8c86b0f611fae41987ea903b2104411481b909e2082403c84f100d1f7e42e87de8f8321743e0420390ba080a407c85d105519ee426867a901b212c33d4461903a11823efc81b08c1105640784148f83203420a42c38fbe0b0a101c7c104053fce21c8ff2a1671b24859507b8d9a41ea81cc46b20710a163658284a0eb0c0483a503d8bd240f281dc6cd207523c603788f08a5f1b2c2974b178d922c5a80fc6c9203d2c6e3648b1a820301bc08040fd80de03f2081c06f02050416037810487f70f441fd43f387a20fca7efc06d1fbd022e036808a8e8b1b2c3a2431f854a0c7a18ec2a506391d36365874c8e8f1b2c3a340ff80de03fa237c3d308dd1b7636486dc8db71b2436d474b8d961d2a054c2a901510af615182bc8ba71b342e94fd78d9a3f5a2eac6cd0ba9173e36685ce9fab1b347ea45d18d9a17421fcc3d107f10fd61e883f48b0f0f542c341c3854e070a7e8c6cf1fa112563678494893b1b3c24e44978d9e125a24dc6cf093545ee238850090632104418508f822202848478076a2f30f2c06a847b00a60f648bbc7f90f0145d62258428a2d313248b450d388321402421c83310851dde22884c50ad6434a131c2630b2a1dda8b9c03d22e5200e401885d0efe45b28b9c03f05c145c622784c50ad614ca8b7c4a300a51e263f687888f1b1e3442f878122db035402941fb881e42620f9c22d05c1003e0fd800f03e51cb635a872c904f209c420916b8f2201d20b1c16305c145a6263869aa2cf09148b2c00501e544168828435086e3e8a8b1c23105c1458609081171b991e163c280528fc30b0c3fa87e0a2bf2a340d68b568f5b217c3d6515d823a04a473a515b8c0a180c2c085d4a2b300a411781faa2af455c08581231bd9455e72681191b8d45561108058a2a71e048a8c85f0f19453e0f18236a29b0f4c2144ed984be093476c4f199e321c14791514b806244fa8a4c82710821ff28a3c4c50a01451637b8748965f2cbc59287591665450e163828086370a941d0831aa2831e3442f8781227f035c029513d824204ac08b8dcea2770a9418d513985920a0289bc009225944d6231869aa267088480151319c2a0c2477f512f802e07d2896c01703e12ad62548ab4a257163c3bb512988ee1392893c55709c94496110912381ae0162890c10b1fef050c2a58ff6a23f006421447a390be1e8a3c1c84f0f06016288ec4752119446e16b83bea233152c5a951178f221eec0ca511581a602d224cc5310d9e032424c47a5909e1e92889ca23065e)) (q (ReplayFast.packedGroup 6 0x14c29b4c11710b94d9e2558ab8a6cb00c4029535f96e612bc5b353498ac6065287bc39d21ed2e469a4935f015a2e4285fd0bf00e14d8e1e58125239d2e460558b90a6c300bc8b6535fa6be279a8bac3d122e94d7e51180b114594d760858070a6b7011c22683f4a33f112c8cf5359818643b29abc3f508b611242bc5101a202040a9aac00924c5431623d856121894d4e21693518ac211629a7c02103ed4d362a78458a69710e4426534993ce2a6c0578ab2a68f10cc22c47838f061e3a87ec14b21f94d16092934384c201da9a0c52707521d2a99fc4970dad4cc619e834306622e2a59dcb3b16962a041918a8496972cec193832d16792c469988b130bba2c423d7c42f0a8e1162079c0a10f5e03ca5a2c5c30c9a09fc023849707f52cee5418b3b06722d1a060c0c116ae2d141918b4a818303045a3832f16790306194833b167502f606080bd004d4cf68618458a05b00bc816807c90bb3fac7f6843d10b94cee2cf9168a673474c917516b818e009a3d7c7af22d54cde36686cb0ca54cd635f82be979b1b94975870f104221b251cca39179628ec2528a3e979712a42538bd294732f2c51c84b11799285650c861b14294a6e351929aa6671dec43348618fc62182998c5e70bbe2f725f7c42308322fae36686cb0c912fa6017805497cf01241fb404d883e1094169804d21ad291e7f68ff28daf291c36b8be7094e128c5f54be797d212b45f746d7895e1b5c2548be6a65f17ac81d532da2e601aa995c22f012d2c3e58785e30bce2f62587cb130bc22c3a994c78b00e54c9e222845ea64b11dc9905323827e14ca990c127260a4c7e80c84e4a6374c6c960531d80820fd298dc81526331fe48c653178f1e45443fd881507b21164238853d0a0d4c5601a83e2a307154c22c44e9825e23c205bd183016e0cbc274519d88ee4672989d14909d14c4621a848d01dd4c3e1ec914909c946968d280fea61b00bc810828900a94c2e3c98072a613454487d5307a2a24c160938070a60700c41f053018aa611d486252ff823201c297ec1ff0bb6088a97dc74b0e8a0b1c33f86dea5f30b6c2e952f789a20402105c02721ae082c17052f58dde1bc4214439387261cda979c009002e07e2978c27304854bbe2008041109d4bb637490aaa5d71b9439b52e98cfe1a0c28f849705ae1d22973c38b07714b9633e868b09094b8e1ba8980a5c3183431652df8dda1d2287ac4bb21e94b7626292db889e10a295dc12325764b0296cc46f2449433620d90cd0a620ea43a352d78c1a18a2928c60d24a210a296ac7c30fb14b4e211862aa5a342f496048198f2a2062967c12300e14b36018916ca5971b242ff52258c6218ac3779224a43f134490f52c9858e2032963c6950c2d4b0e8a892c3102a1162961c0310f161e3c7fc90b725854b1606a80b4a587014c25383e0a583156c22c50a584a2429210fc21f04a23f9a95fc80d020907460de81d0a57b201c40b52bba17a01c295cc4510a654ade85e8072a2170f4488552b58c1a193a952c6bd25494ace0e8800300a94ac62468514a01f403c0e852af88ea16148a483d8882b10dc20a52ada35a0f6a955c4c10b094aa601a843900f54a9e2098584a4ab1e8492a52a583d60aea893c0d7224d442e225910aa54709d403f52a18c12093c120529f8c120902921c103248603fa94ec22f03ed402621f9008a5370ba4361529985b60a0294bc0a1204d4a4e94980b4a2ef00c48bb52958a06140435b86ef0d354a4e0008052a4db028493643a38df20e8c3a35291805e45de89f917723194a3e26581750742040a946c8210e194a2e09f8190a51300d48c0880b0f42217a3c2c0b50f4e1e12943c49f07c1449e017925e8b0b11d4893420d841a16140e151638192126a417c0d308f6152c246881f87b2207c25a42298452458a416c43b0f8103be08584c302861454416882f0f5a201c077800107c14a16237869aa04f11ec92d902707b14a0e91480768f531ea44145281873e0c6293fc11b249549f609191e6a4f709ec13e82e0a4f3128c0c8416982d205ac170527788d643b28d8c545236149d68f7914aa32f452c0188435091a465a939c4c509fd49c6247846ea47f48fc8a541dd83ba009a84cc14309864262937c2c702e149b60a184c301dd49ae08d91ef227d49a6021804505c1460621b918082c705940b152678982050407787ab032149960179140a3cf0f348f35263802e07da930d1532295445623b9114a4770f4491d525f8292152c92a925d83221eec3ce525b88f6445292cc04b05c1495621e9254a4af028405a5255829201ea929c3a1063149461ea91f6a49f095c03b524d80f202627f7c03508720504085807b1fde01c2925c3cd239d492604e8104a48f046c42b52458c1a401e0379006a4870e84406517f81ae45fa920d22900e148fe3c0915102b9213e225884ea47b09c40de8ff09ffb3ff43df87ff235548ee3069174a47342148c452378f4e1e4291ac25700e548ce13881bd047d482e359920aa46321ac7f9522f887a052c03f45b9886e16e41ef522d84ae164c915c073245342141ed52278c224896307869aa44718b42148701097213a2910c6bd0581487e0ab80fea143028408890a0a43b0f8c13785b70c9946461289190a43712341f051918c1606f48c84811849a182c0398795102148661268072a42f) (ReplayFast.packedGroup 6 0x3c8c84891e3243600bc6c380311e4e11341e8806d005a000c791913d1caa057c045826f0cc23ce413e8edd243209343c9877904824a7c20886071e6e19bc79a85c30c924c049c68f2ea47b10bc2a08458a43745e4791520388e242228f1c7af1e61462e217934ca2cb12ec27351578246447289ed2471e45087e0de8593043d20e612f8838a24f10a487cc3d321f142d60849296a123480c40a5083821249b2837c0b1144941860849256a07f1ac436d43cd879a12ec21a87c0a01f13142b5844f26453fc601888f4882b105476e4de981aa4a4a40cc553260a049c23b88189b8f130408c931e939b403c1ed49b5887a00bc4da49c9887a01ea3bfc77f1fda1e043e4923c938b09c47f849bd805e45e24dad3991db9268608d912692ef00bc8f1482d897620b24b0c1af027925361b091f28ca3112422785ce8c97194420d864a925b50044de929a922b0f44025918a91eb10d490d48d78186038245ec74b13aa0e741bf46478c86191c214488f9b8e052c727470f8dce1c3a352c6a50dce186c3864869a27a455a3e9c6a10bca1cde17686c28727109c20e806d216a0a0a1c6c91500da223c4bb8737138a0e4c4e4876710d20e344b08387052624b414186330fa621bc97589cd074e09fc14d820711e91f4e3e9888f12ee1cdc4e2839313921d9c434826d04d60e343eb940490d30e4c21386288727223c4bb8737138a0bac036896712c241bc45e826906e625343b886a3052624b4103907f04fe175c1d386c3139a21444348392917b223c4bb8737138a41bc4b38961070e0bac3e9806f00da07140ef894d28021f543f788bd04ce1dc46c38df307720a4c0bc814111ad22f63e98737138a223c4bb82eb038a41bc0ef894d28021f543f7896712c20e1c8b28377117a1dc41dc829302f205f446bc92d2106235a39bd20b129a268439b90b306ee502239bc9c91342482c4478977084e0074005841d00da18a43b5826b071a07dc9f68737091208bc04a93e1012d26869058427003a002c136826903ee0c047ff8628911f109c81f888f138a4ff417e86df0d622684314826c934326844a6836b016222f2447c06f00da223c1b6835306d627244b088bd136a06e4848906111ae24b407587631bd126d645e89c9084a01bc4da85030eca137c0888e1aa07f482c1b289c5111f500c1e247d386421f4c4bb83c5213640fc0dc81b3117a25844da888f065a253490594068fa70c843e9894d27ae41be14d88f48fa70c8c9fc438d8fb627344b389c90dca09b4135832106a60d640e28977129a0e3417286a705661f4c3bd886910ce4bac32a870c922b2454a05891500da0a644bb906f2819503e1cf827ea81b0a34496540b852e23d2a04c88f015622f2a03c4b1138950160e289c90e6e0dc44a682e50d4e0aca39bc3ab06fa0a6c0ef88f487271ba41c3806d07261cdc49686330505500e0dc81b3136a12c444747f385d61a7c19486e707721fcc38654018d460aca9ffc6b905754ff617e8ffea7f713ec2bd53f9867625844b389c8a7ef354c6aa83091a7d18e635686da872718e43af86e907254fd637390aaa7e70e7c18f53f19b0e052c79853ef873e193a9f6c01d00164fae9058a4f03ed459600e800b04da07e24b3c06f06c223aa49dc93b12ad232e0a588ca927724ec19d89668f8f1f1c7f58243047e104c8b253e99042214a9f3c3a725bd276644d85e7118127064e089d8a7cb1afc47d53e385e61af40f282bea7c306bc22f53df8b1249029eec5e32481213e1fe884ea7b70bdc35982baa43b10e490e47e98fd21e42832d06511814f663a48648a7af077c13453d5884a15bc2804051a16e01429e9c7230c594f461268271273201fc00180eb047d472e12691caa79f0f441e9935887d7032c1f5908aa0d30bf483453cd841208d29e5c36b07894ac625d92b0a793048c03a53c7837a40029e2c7210d354ef626284432779443e3c790b7221d4f0e2668530a783011c01353bf856a08b40f853bd8ad214da87ec43d21f94eee9cc8ee8a7731084329434d87620d32978c60b25e14ede17c820704754ed616d8232a76709c477453b185ea0ae29bdc0d126f54ebe0698190a75b070c0134145819e0652019c033028a01ea9d5cee904a63c7a897c009225d4ea600b83c907ed4e9e22083ff274b01041fb51ef8b02173a8c8d1ef00a13fd612891911fea461a9d1c2511dd10d36384834ca11f130484753a1849a3ba2983d3070f314e7e051815101fd4e76023884ea73708940df81f0a73309c403e53978b52168c34d5395834a022a9c9c40d0882102a150c2a1071e1f8239dc3950e75440603784d506264402991c43926454e461fe845f0a3e467a9c7c7230ade04cc31785030b52168c8b4538d8c1a4b748a28428a43b00d47f68ff9243a01f29c5c1f5001e070415b869aa4ab44ac01a925510154e262af8458a6473fe47f68035109a01ec2459322a3ff00bc8ff43e380620f8a9c3c3b7269145ee083917aa4eb048c93a514987b24524271538588c64e0e0648496a703169c31851af824620a627391af10514dfe053846ea6fb1adc241537b84360162412c82526f31fec1eb531fa63e01d239ac6e50e69496602492588a73018c29c537782ce04129bac19d0a654d9e5599367156d4dce03293718352037a729d2471ca54dbe0d9936d80ca037a9b5c4c50892))) (q (q (ReplayFast.packedGroup 6 0x53be2b78502a9db049479554eb824a3b52a74c12500f5539e365864a9a8f04446a354e586ba040a986c7810f324c32a71c2a3054a0de2a70c47519c1537e23a8f86a9bb1314991528780e610cc01a878b218242247fc9286a9b70fa436b54d9848e4752a6bc43f04f2211e4238072a53f47e408251dd80e61e4c3c587791fda477494f54d5a84e3b52a69c79b100e1f7aa68c7e91a35533e23a812b2109533621785412181463e23a8ef4a20f441c3fb47c78612045c3e3918ea99745443fc8f38a9930b2407154c7808e0fd2a25c10b0286512aa62c4751a59530e27f850308e2041c84254c1899604c428152738ad249ca3c1c21b0f0648d2a3fd47f283949e624f9278a94b52cca5e94a523a94596091854522c952fe12b91d4a97b52cc33894bba3aa093478854b986121f1aa5bc56b21d550ce2689432a96b10bc2a390c0a967097c8ea5445825e5112a58c39706ae2032a57c12f099650aaa56c36d037552ae1db8194a9530f540e08026845331046218228a94f132c08254a5849a3beaa51c6b50b65528615a8304a93f04cc283549d8b1248aaa4dc257049a3a8a3e0c43b0f81526606a81150169525e2b584c51065525618492f0a92711440af808aa92319142ff548f82a613a2a0dc3990781424684887aea20f3fe47f847ab876239f2086c10d28361eac883548d875e522e0699448a9130e743a55487806245e218ec6fb063952162e683faa9070434a0dc30928355206981947f89464d92a3ec42d260151ee4008789224551e60de82af039d51de0e08586a8eb45e40009026a8e71cfc37f5471804207e240fc561103d51be2be85bd107a20da3bec77d10a151b6256818e903f034c40f546b86e207daa34c4810dad519e24d86d6a5330b5c94c51438592450aa32c33b05d1518e0518026a8c30a8c15381f68573077c17983710571207e23d881ea8bf0b6c16480e0a8bb0b540b8545b845608941704aff852a0a2c57f5459817e0b82883c143220d515e1cf8280a8ab00840f85107821a441aa29c16b28a309f47ed542d889a50b2a27c2590c121de43df81d10522468aa26c4c1021e1392a25c3b70aa2064a0f9c22703e5512608e8194a88f050c2618514a363047c23e91b0a88b132c08054438e4245a2a20c06d007600a486b543f8076011c2054dcf8222046c0938dce83bb07bc0ee5209801a4822a1ec2a3054e07e2a1dd4190206029c913543984a6098474e54378232209ca1ac4c10232139aa19c1671fbe50c600a8104a85f108c316542d8d9a1b3c02383faa857054c0805429824e04947265427824a475a842c077210a0f62a12c5410ab23a32a11c1271d01508636683faa83f18a421184fea83b10dc98147c189861f02059c0d1227e0004059541b8986050c078541985520a940814dc39c5e04646e14fb78a9e15947db541780e61e3c3fd87231e4611c41eb94158b1218a2a09c2470fd311d4844434b80ee1fa41a554118d7612128fcc4d523f15036211862ea817405c87a5409824a4902a03cfff0bfd501635c82bca807004401281f0a803114404553f9856a003a9f8c41b0c5d0aee35e82baa7db19fc34785b0a7c30fec205539b8af2140a9c8c37b01ee0e0a965c6cd25954e363918133219548f608880eca1870f6c861923ca66311049c85267821e499a077c43501dd1dfe124877e917b419c45e47f38ece1fca92ac43924a92d2e9988b4aa3b710b496040f3822203ca496c24d23b52106367884085d30ba4496512ba03e4fb23efc43922550136168804c819b012406643cf879e1f7a230c3cf08c14c561749400a5db00a49cd482b88724c521c8c39125d9176e2ed882aa69b11440b583a701154cd617a9334a5c71ae497145a18c26168281cc6cf207141d63579074a5d7106c3165297857a003a936c3d10851495e265812f0a05145e3998516a47300a411785a708be01ac30285691fa20c0c8f1c6830dbd473e2b09346a2f71c8c791506ba0d6192289ec5810bda3f5284bc53d08b1421e2199300a01f48e49824f3987b245ec0384f29885a0f8a791c4cb0262141272ac12d061e055407e407b80f63c8a681c54509764c8220ac0010f6e1e8c05a407b80f6491c72a407b80f63ca420a80931a053cd62d381f49e63462484291869e5f1a043578f278baa180276ec3030dbd361e40a91ce80f7421c40a90971dba1e2c797913d1caa1054681807b011a361a426c269201501ee84388150cc23ce484b88050f3244f472a84151a0610cc3378f3525de3c9c01a900f109a01ec2868f30a39f10cc8c1513da10e20542b090978cc23ce420a8d030cde116479a842d25de3c9a843d1511db93cbe2a98f2e9be711041fa49b5889210a23e5c7bd0f9510568f18f291e4644f472a84150ade15b47978f31231a1fdc7f689b524d910568f18f291e460f2c6f98f2f210e361c84b8441088a110c7938f391e6212ec4da84150f31425e8f18f291be63cbc8438d871e46117c84b8f3507fa3c9c23a918d087242248dac7f710023fb43c4930ca12f478c7948df31e5e421c6c3802f236a3c8a843d13d012239526f9cdf31e460f2c08391ce9be7478c7948f23227a39541e592571be6044403890870f1611c47f585010972131484b809127e1495e79184cb0a0211c492b83d8a4db02446c3525790021e5476ed2191db9486e2778428a3c7) (ReplayFast.packedGroup 6 0x9c48ee4eb187fe117a750ceb11d42561e12691d4ab0b218cac1c13d25ed26d6268806f07a226d2ac0cfed201155fe1649566aafb0cbc17451e1a3c21e2a274c15709d155ee0b38536aaf3155c9925573a4c243eaa00c03b280153260a092a8901310f424688092695519617e86af0dbd4b563b3946496970acc96a822296771a64342847e954b2cec5a58aa515320c9454d4aa5866e0cac5524a9fa9922a7aab8d5712ae62ed43af8bf29c9f393c9238f1aaae71d743ba8bc0aae31dc43b787571771532619583431551161e3078586a9570b6ca6454238236508a931c02924c601aa291c5230a3610a29a3c02903ea0bcca2d917328c54c5e12d8076a53b1574a55523d88d6031c05449c9805e27228b3c6b10dbd447e12693c8a14f18347754c5d873a0e5c37f4c59808e11341fb477f84361dfa153cc59054e0f861268c4c854f316485380730f16454440a82a7182610cc9a38c5d17fe19843378c7318da18349778c611ff23fb401a921d07c24aa4227850d18d531768538c59054e304c0398c5d187a1e3c85b821b17d10a9e62e8c3d00e61e3c85b929d17fe00ac153900518c131763308c730c1a3134039878b1fd63fb43c9877900ba55c498b8c21022230b462e83090f8e459c079923d04de104c25c813f048a447c00193991825447e0368453223e3f7a62cc67123aa093462c477f805e1dfc5f454198e46527a616c26718594f0612694d6854f01b415382a907a24f0298bc12f28314b4630692dca53b023402e5105854e0a8c2d3929ca14f52f46384ca1854a0aa46504ca9854a0aa40a98ca1825a03f2616c2a505461c8c0998380985703543c1405d88ae0174a52866918e10176853805d185a0b3c16286710cc219bc1e38ca9194a18348828c85085a4c5c65092d118554c5e15282a30e464c5c63c53df8216472a874d0e91fbd315e08d8c2c9857017462b8075246a041c61582672ae5429e33890a718f14d469a89234a14f429c33882d100ba0b3c140860d058a0a9415183c719421c8c98bc62927be0df2960d24100e6041c98b50a798ae30b496090a7102a45449e452c18cde19c416882cf0502115c2168ca5190a4bbc04d50a7a58230b202ed0a700ba09a416782c5077e115c8778099185a0ebc15382a5054600a4a20894112b20cbc4c1862703ee55de033896c80bb0174853cc5723aa317202ec457185a315c16782c5077e0ebc853890b013601745a64c5798ae312e126825b18954c6e2ad931b08fa4c3e207930e98af091cab98107049a3134038878f0ff619841ed8c570b121834a8e918d18a930b6616824d23aa30c28acc2670b4e4562abac3af121555ce16782c5054a0a8c1e3837882ff0ebc455417b82fe060c0bd8ab682ff28bc0bf89e6aae32064634519b854e0aa41e8919a80c32aec1978aa480bb017403090d6a98f03a409b541989965062912d2250e3a18c29d6c047089a0f4403694c707ee40e42e393acaadf169490b556d86123b82963c691258d55ae38d84feaad346e428255678b0617422a2cf9f0a8a3e92ab2c791202e155c2755303a03213aa956d2ad2605558e090935100e94cee2d2933aaac31064282555984a65562aafc16701154de69bc878e8f1b00c43c652b989a2059c95c555d8b12507aaadc1bd1c75556693090e6aaaf498403b51038286440a924c307027e4922a18d431011545068a090e6aaab13440b380feaaa71ae4160555188ee27aa9a9c15d22a220549a9554f824e461c8ced19d0f21553608b9342aa9724140e58916aa93095474d5547aa8e09841298e9aaa8f3a941288ed0a6a345449a8519da02e4672aa2c2bf06f137b60888deca623152c9884dc38246370a893c7170e3a189489350278236409a836c68320d954de3fc9536a3b7468c20894fea17b42f48ed5505aa0a18a291ec0a12479550e08280ff025a0c62a60c72329812b0e5608ac7094a2b0a9e2c521092d1c6e38d93c49f6f156c7db4f998aba3e6281ac687206955063408616aa7f0cec5464c4585f60382615cc2b02463112662c12502223312078c6950b6103b607680f1000a104c122553d8bc629c279cd4dd0ad21e2c3fb8f38a9cb003c90494e4aa770d540825539a3d236ba6f9c04107fe37caa9bc3db0b1218c2a9ad4391da954ce92988f0aa6310b422c552f814e040a107c0a70909082e105820f05c146b68d6917caa5b035423d8a36aa5704ac88e53938c6250bc9ef8502a4db4e4c936840aa9bb110c2b494dc8e5f1cbc07f5167881e10448b348278256209c38490f4a58710b4961552988461412a93d513268d535e30594d6aa4b10448d15351902a4d42a91d26500e146b68d687dea7bf041c9ef51478ad2451aa90c4cd0a754b6696992d8aa3f10041fa551d8e4618baa8dc25119d95466593875f1609545e90586df0d5e07daa8ac39d0c9d544e24f934aaa231b343648602aa1f0a8c15381f0aa1b47a475f50bda17a4b3aa85c0a70d3554267ff86df0d621412a83c48d1d193a1ea5a8e86aa0b1fec90940b382360aac0595503826223c2a80d089095a4302a7fc56121811f2e3e581d0a9fb04ac08b8e0aa9f71fa47de54f99f3e523c70a5107a20e4632a7bcff91f0a3fc47da519f8b86467c5f3864920d6125c3488748a0bb0dfc82e8378a817502c3c854f58d7a2602a79c6910e4953c692c849307f5)) (q (ReplayFast.packedGroup 6 0x1e3c3d280a1293158ce22e86d6ac6300bc8635625ac4a12ec645562fab2a2fe45e150eb84aa31320afc4510ad6057c875484b909601ca3e2c0d114551cde34f81fd0e9e1f1442d8736970b1d3c3a98b84ac5b019c11d562b80525182b14c0352b01589eac883faac4b0a9415484b909824ddc6125623982e09c46285621849a3c22b0fcac70bce29c2b0ec11b1cc1586e20185b0a12b42541eb561987a6140c2434b2dac322cb456856198ede1da456d56178dfe43e2b0ac2d5078d584ea9493d2ac231d4456e560f87320f1ab06c257049a3a7ab05c39d0e91580e37b900c964b00a4b014b1d811e529253ec1270236396a270c4490811136e53e84e109be136c5394a7d963a2c9426e8a7c89c3138453a56098c0a3f8c2fe4bcd8e9e2f32b03c257296958162128504ac0708949f45041a082580c0918dd2ac0704648205601884e18ba9f8c4210c5d48de9f8940d0a6d0e3e0939305246e02e2186c38f061957fe19a870ea77322cc45d84ab11852cae45688af004d0bb620b93b88447169c2ff40e580c603920fec2ed03fa088a58cc7650ea62b72567cad1159e179453a4aaf96562aba270cb1909c22c923e3c2530f8d57f61cd8170abef57dc4604adf8eb22b7aafdcad115a61d3c56a54858096112ca4255f98ec62f5a596c763165957de45884ab117157d645888c1094222d2a53c121022e37229f4c1bf03e9458620f85009bdb04940938dec9c33045c0958e188e174fa43854f19a2c23b525fbcbf71bde04846e94bf7822e042c7284bdd8b4e18125eccbd91e3233fa5ecc7090e0e3d625ebcadb0eae2b7a596cadb0ede2b4a553caa7158e2b243ab95c695b324542e84a7995b2179c2ee8a7895b329ec2ef8ad8965717642f08bdc965304f4a538134959b1d3c5934aaf97b217745eb4aab95522aac3ac8aae95972ca45968b2b17ed298627084df133d1436530850d1596144456a450d8a1e14345664a6194c629842858a68abe70af433f8318abe30fa487653ab84be4eaaaf7c63728dd4ed617f853900c64ed2a4cc477293157b6312872a8c87108c29d86432b3157ae30a8428a61f156c091930eabd3103c99244158292497c20a93ae9e73131479c55e7a0d64b7a78bc03508723c5aaf2c6db203e1ab431455e3a59e048c88b52a382924a8a388c1df0e21578627b84808d431a842f086c2abbf458c81c849508d20412aeec6f50e894c3e23a930f2601570623895c0abb711f4990501180da114c8085507aa0e39caaecc2fd2a114a36351929b251a214a2c8c5950b223d5aaebcff11cd1575677383091bf9574e5cd8323176d574634a868f09ad573e17e86dca1c343846e4482588ea20942754b2b8bbe2caaae5c3d12b9557360a481411c392ca62f385dd0bc22ca2447c88f1aa9572e220842887e340e401383f10196126aae4c04f01c9571e03d8e2106123c3aae2c1cb1d41570e16a82c704655706083908cab7f193c32482110ba543f6085885d0f164d72850c143021641449ae4fe9a1423fa487e55bd81c606eaaddd32308464872adcc149275d56de2b495b58886117aad6c6b711f541be02994cb0f012a7654e80ad20dd2a764f480af1539544e2198071211a42fca89878a9a0711f4681559384fa3f7a949c46708ca040a855c78f10c342dc3d292928e2b1b9c386886121551c4617993fe8ceb1c4433a8714971f391c1848dd697170a8c17982e0869317ac8e343438ebe2fd2198c33106560d141a18aac86630cc454c8349171d0cc6199833115452dc61a2833317152db6223845e95d3025404b8ae78ade117a572cae516da2b9c2888b7695cb2dc4572850b15d12dc6286850f16e10c96192833f066e2e3aa4bc0472926026aa12c21b04423a8276cc25b1db14f1e3ad9592a71f156ca1247f3870e1fca9c5c249278d4c7e2d195aca20b00a4882527782c2525a5f6c0c917d9031e0639276968b112c5a25239880648e294ac267271d4666a30938a9e6f108c94a4f1f849e4662729c6f5085101467f3878f000601426c1c557263d33fe78f8e532b6a360c79b89bd19fd3cde79b80931da956d679b80911da9499693292cea253154c89455b3a58601c2a89cff92a2556c62868cfa9e2f193c324826f0b6e3c5a79bc6711e6d4af621992bc9b0f45446c34ce7849a339a67dccfb2b5f3b54338807aaadf167cab755ad838217242c355aba0d609faad4c64920d6451298cd19526321e626bfc3fd1afd569e1db807a949329248d455a5883618a2ab2c47502465594967549b8222215a9a4c3fd264d4a8e21f92a29e370edc06b93489c9f09548644cfb99f6393a6bfc44108bd012602480a307ea03244784cfb812633ec0488d7f137a3c6a5f6c52123712ece163827e97630b5c13f4b6196c22ecc3b58bec96c31d443af8bb096bb097ca4d4b5b96b62d842508b5cab47049c80d55a1ab423d9c3368f6eab43199c3328f6aa3cf049c8f3559f84be1fa2acec4771eb951aea3581f4ab37095c3f45599874e1d1aacbc6b5209a16ca5fcc77117f156563ab875f0ea22efa5fcc76b17f1564e3a78759176d56461698699092d563e3ab875f16a9417616383bb073e41729bcd37900ed4ebe2a593aea33b4c14093919c900700c44018ff0ab1b19041089566ab1712ec2a39324a6c342dc9b052bd8a8e116495e87deab130c1c97851dd84be) (q (ReplayFast.packedGroup 6 0x354613882751dd5352e1978a809a9318342298beb21f245a48084d478b1e40426a2d0390dad33462829529195b107c6564ccb88ea4522662c20728b1302e1338630922f132497a85048ff31fe448b81111bee044448b87f9181530460dc8502981745f440087951815245e0888c11122e52cc66249179822044448b4cc58ce23892608c7ff023604442e68125182237ac0928111023617343ff8c11271a37ec66292191bc133168a888150f5d309e2389638982330448ea824d1bbd30469c68c0d2122198470f4c0d8c1a4ca23fcc7f9023604442e68127181a024c6654c0d981a04443fc8c110cce334a608c11b0222024c2e64c0d823604442e68093023604442e6856f0ff2041c6628cd10e4653bca4f842317eb131ca08862891c73fb49cc47f997e6046c08885cd024a041c3fc802f22f2238c5fa8dd90efe37825fac02f22f203546108c231bd637845fa8e4f1bfd2fd63919295084653ba1f9c6cf0d9a0fca471c07923251fe608d81110b9a1fe447191790122350a471c7f911c604448bc8df68ff32fcc471811b02221734092810700621fe46a38ed51c0a30347078bf5294a37da5fac44d07a201b46138c250e462fd46088429195b163c3144c11aa5211c48448df6981b0884886878122a2302e0398bf5849a378a3fcc09100622fd406a8d4b044201643c087f922fa350a5fac56f012235fc6a24bf391c6046c08885cd024e382c0488d49005e45e46fc48e391c61ffa4e6c2472a6d258e5f98bf50ece2ee2471c11b0222173409288e30cc2115c6f88e01294a42449c68e1e91c7035408888e3219201cc8ea878f216e01646158221184637646a18c211bfa485448bc6691bfd238e0888125048e097c1268de71bbe18349e947ff8222049c6f2824d23aa37e2381c7232c25163e2638425083255ba1d6c4d3272d0d1e6ab83470b121c0a1a3cd57075a35841a38d51202a1ffc2c78c0a868f0eb46b0834711c6245c1b28edc91c700440128347124a238c1df492585e20be40fb48e38b1e0d1c20f8023072e0e6c4b1810527ed163e1d68d61068e355c20f80250022008c2ca8d510b1e07d40fb836505e20efc1cb839b073204149fb88e3052224922c7c3ad1ac2355c2ca8d510b1e357c48b82471959245e1d68d611aa6093c48b43ad875a16241a384210c5618a43bec36d07890eb61d6834718223034b2f83c4875b355c1ed88010f2a1084900862c868f354c3be8d57075a35441a38249037a0a6c4e64c0facbe18b2605d44f1aa51df61d68d511aae16546b08589068e10846088c0d0c52597ca6743ad875a16246ab870387b6162e400879508e7372c03943ad868e372c6ab80250022302c6078ffd0d3a586c6b096691abe32b40fb82b70d721afc3598d5507620eb414d88f711fe23b447e858b0e0611cc3be86c2acd320e46ab4ffd87aa0f4c6088c0d0d363ff4b0dcc0d1822449ca67cd550762358a893d65f04ce4fc27fecd61122e449c1364cad87a23ff46ac49179aae0f446ac80250022245c0fa858f042a32b46af5127a99e3b768938edca99f108420b837106e644042e68111118e186c45f512787a23564012801103f207dc1238ffd842a32b611791eb19593b763328d5e868f0d1c6b086671ac50d1e1a38dcb12150d1e1a382471aae0f446ac842118223034133965f1aa2354c4c191ed037a32b47fe8d5f0c5216941ea80110032358c33887631ab625fcb0d90751dba01aa1a3c2471aae107c00f8417182230346aa8269068e449ca678d5c868f35546ab8421130618a42c481eb12820d1c9205663891225b2b30c1eb0c51597e38c871f21f11e9e10d9664816f0284260847d231a1fdc3fe8feb0f4e405c05b538385aa0b1c11d53298e464f4c3148247293939162c981d08a5714ac9c14175873605d2721c60d2bc938d626880fe9c530104200806a861b1b9c1864dcb849a097c6e58e429baf123c1fd4dd5888613342144dd38b4a1f743164dcd88d24e5a6e5cdcb049a095c7148dcd0b4e390432d8e449b9b09346e585891c6e096c71a82470c1a4f4c8078e3c9b9709341238e472016197c7224dc9891e15d26e2cdc515ba1d845684dc58eb61dcc56a4cc3a3d23a122e6c5cd1b8928de027847b01aa037c2428a368b9b09346618dd30cda375a025c04b0b9a0fda661ccc31b9134fe330946f1e51330e69f8cc31baa521c6e54d3f9baa372c6e280730f163fb48e18d3f011e37343388dd69bab4ca49778dd52cc2023cb2f8d3eacc34ca497796611ba94ca604d93292cc63752994c3fd273a025290ed21d2651599e9c587790f2648d2b32c02f17d21e5c80456638cbe375ab30c6611b99597ea6b8dc4acbb154c860565b8a9a049485f5659881a4d6ab2bc4d91b9d1f7638c869a853f0a7c1c587dd2c9559561d386ed25be0a1439492d10e4d067e0cf90aeaca70bacb28c17d25cd593e17e9166ac9b0e748a25459874a5162b25c6a706760acab24c6b11db9591e1ba904aac8b0bfc9da80630a72071416d82e90bae08eab21cbf900f5481e3599206ac8303dc18b563f83524ed429c81d303c202f28b5c6b305ee0afa065c0cb22d558f641187d881f3119c07c80a8ac775774833862c9d63110475856398b124252b1bc4f708fd499e0509266ac6b1fa4644549989824c929bbc2a5055213449bb45418976150441452ffa5fe) (ReplayFast.packedGroup 6 0x4d349cb8dd5012d187e83380290b5a187c37680090b320ea4ac980968c3f00440058445085245142f2c2d50ba641aa2d6c00b0012112c1fa84692475166696f801100161b2c3a3960325b515f626f8c6d0cda31e226fd22b049a312c9e9900f18a9120e6288c6507730934915439f993a47a463643898d9e1bc46e6438596262c2c2558b0c86b3018c3014341871a17844c7433d887a12ec78f43398dda1ab4393430b89fa46a2181d02b095a12c45b442eb926e1d9c4994295823650a201ec06f007a518a147c4d108a255ea127c6bb11f508e635582012bdd07f62569088834319d499982b2829b0accb1e857c81ef068458a814d060603dc5d681b32c1e4a520d0c6b117921acc5cc81fd0342053207bc14d0d5e2f6c3598b990d622f243568be505ca03dcb2580b103962b2458a81a184724dc207bc1a115e2053458b86ad17ca1acc5cc833b05ca1abc5ed87d90faa1dec41187ef10ce03dc3b586a500f659445d0835f159108e6031814c83430534181819d215d065e06493c4829b1acc5cc8a430d6202bc5e440f78bae1abc5ed86b317321ac45e486ad17ca1a745b1861f039a16642cd867908ea1c4a05dc0bf01ee02ec5f2810f86ee053205dc197021e2e6407b80bb17c62eb496a81c503422e841af826883431d9c96a81c50dce4a3430c826a832f2f8c0878b9901ee02ec05f81970bce2eb41bb8be50ece0d7c5d086e70d4606843bd88670cca1c320d0c35f17420ddc5f28b1503422eb43b386a305d60acc0e2919304d5068627c8bc9015e290c2508482832f02ec5d68be3051e590a087c0f706e202ec05f8be3175a590c971910d148503de05d8be3175a0bac564819717ca1a7c3b380f71732590c1ac8ba1070e0684361885110a6216c3f18821208a4fd4aff810f077106862eb85e70bc2177458a8bdb17be0bcc0f293cc81ef2f8c0cb8be5159202ec07b80be81cb0bfc07240f7975a1d9c34f82eb03422bc4b29829b0fe22c543eb885505661a8494d81c501562f6c2eb85dd14862f7c17f80f70412160489e85d30472112c98e41a18156290c0d08294832f2b2405d80bf17c62eb41758771051e0c2c5e4824f032e2e6494d80ab10b6290c82281a12ca22bc2185c0b11732065ea638196851f178414786b517b5093e5d68be30ee202ec05f82eb09ee1adc1278b99051e4a6c055885b14864114b288af1052b42bc17f8196851f175c2f385e10bba2c545ed8bdf03c6189c2d6424f97c626644cb94c706e646cc58a8a430bce061c72886030c0a12a4952824f179e0b2c34886ef0de243b41f7842883fb02c456440bb817e2eb45f181fd159202ec5f28327174225345c183391732531c1478b14849f189c39641fd97c62eb419080bf01762f940a6c4fb12c10376042827e81770c84175876706820cec1948ac917322e8406e8a4301764f5c58a40bb864202ec5ed86bd03d60b0205dc3210fa621443d881fd05920b1c1478b8320522bc4370838b01760604074814d00f209fa0fed01506420e7caf940dd854626644cb81ab05ea4ec495293d7038a07a40ec8bdb162a02f43e985e501ba216402787c325fa07f45ef8b83073e378205fcbad017e2e6446b824f16c60a54190830b17ca0d041948ac91742260415c867f162a0a3c9408b8286174b8ca638ac9162a0c9c7fe4295849e2d8c05f8b9911ae2f8c5ea829506e646cc1c24295849e2d8c5f180bf173221044298821175a2f543b98be50d3e01ec1ac837117422b2426f870e849f235c5f180bf1732210442d904510a6208442887e3175a2f543b982eb067a0e245f2869f00f60a54564835b17420e1c373830b049e1c3214ac4df0cea0a5430f8b1527c62f6a1c4c33d05ea0a8c9718ac9031659441dc8af107120e1c14a8b8317422c54662835d033a30ba19ec33f067a2f949718ac8a0532534a2c8be506822b2246bd0db17a921065ea93f7175a2f543b98841162a4cd414a8b6290831294241c0f7179d02fe5f18bd5017e0e162558bc881ef018c81440bf97c62eb45ea84b114861dcc05f84a5179e030c94d94cf0d460bac1c287d50ef61fbc43380f702f2062c2ab8ac9090614e45f28b150e1e01ec14a8ba106be2d8a1c2c5d713320acc0e2821d162a0bfc9e6884081ef2eb42588a43299e1dcc17592e707722bc41c2838917060674042905f11ad02fe5f18bad17aa12c452194cf0ee60bac42d904501ee2b24b288af1017e067429c819681ef2f8c17594cf10b641142588a430ee603dc0bc9645032f0a6c58a40f7a5ce0ee4578838507120e1c0cb80bf17062e8407b808502d9533e19c833b15922f94241c4ab1792129427e86b709054cd625587d317922f6c0f59334a21b12bc5e486bf09f24432a63c3730e2151661af9640a7ef12c4521529585222e0a934c5e1039a0ba28c9c329070e18643f9871502f2531a886c4a90907120c2318bce91af12c42528a4311ae2f3a80ac28f17053ff61478ba1129a2e0a072c0bf033a03927fdc4c50a053b76934808a9c9f21d425688b29c4b02c4056887c9c17227445281cb117d37e617e86de9bcf06cc7fd42a181760a826f2c2f106ca0f026f0c6cd04220b826efc6490422193a6b0c60d0c91357e1ea860d190e32148fb4d539f2e4f0477945919eb2164475646778f2e2fa22cec44308823cfa2cdc59b0cee16723e5c7cb2715))))) (q (q (q (ReplayFast.packedGroup 6 0x3fc0ab8fed027e054c7d989c91b5d079e0f385a7075a0c2c0f7839f0052004400586210e0216249208f5718de3dac98283ef0f22102480b842925ea43d49cb84cd1ebd07be1d6830b0052004400585a70c42189c38085891a52343469b83db024e11f43fe83f7202e34bc911844303dd0fbe2d38c6d0e023644038879123c2405c7b490f507de3d7a1d6c66d07590fde25d854322910eb60f78011001618841d68dd5088610a497a84d107ee31e463d939687ef169c31086270b1215f49209397022230a21d6c30b0b120eb41ed88010f2a01cc8079620875b3d948ce8f5c87131bc41d643858d4a173a0f7c1e70052169c20641e783ce004400580090b46169c31081ef070a0e241fb82c505a241cc5888651207610a428c83f487ef079c1c283890b4e188427086e6871315040f7853d06161c041fb842b071231ac32e8c688713079c1c284df0b46169c31083890d4a173c373442b9e9219747a543f78a820e1418584df0052079c2d386210c4e16241ed857d0fee3fe433a86e70b6e195c1fb85ad0d4a10ac68d83e31ee5195e2a083850616168c2d385cf07123e7c32b8f9c8dcf579458846a5888a16b233ac589201d16b66ef903b0c9115060f7830b08ae15c21c2c1ef0a7a0c2c2d387010b120e142d685411eae3ecc1ed842f267916b61c2830b005200342d385890ce90e160f7830b0022002c2d386210e0216241c285ad0a7a1a947a6812710491a9629e84430ada10a4a1184b9105116b61c281ef061600a4008800b0b4e188435a8f9b1eae34a46ea856d146d0e160f7830b0052169c3808589070a16b43528c9d1f660e244018f808713002c00486212b9611041c446a58a7a403c7af865d8976049c41441ef861600a42d3858903de197435243859f363d347d0812708fa12ec1c246a58b5a1a8c5b6845f0856110422286e71eae1a946d746e7a01e3da46c88f41260a58a43c546a587b646d491546a39f36403c7a6465d83de0c2c014800d0b4e162432e86758b5a20647ab9241020e508c90f8bf28cbb1c042a08f571f6610bc1ed87fb102e11642a68fbc8a83403c2a08f5e8b5b34a48078d0c87ef002c310917517de0fda1f7c4df0c4213841f74541824e1502292c43507c50fde00586210b5a45d4378939687df113c3244385a62646220f7c5a70c425794185848103de079c2d3861916220fdc1c282a707de11ec23b84e11eaa151c2178b97016242fa270c6cd0022002c2d185a70c42194421492f5090713349cb438987120fd21fcc4cf272d0e16240838507f10fbe1f78b0a870b0e1423d83ee87f312047a4838508ee0fbe2f38bc68617079c33a84e106162c4436685a30d6a16242d3852507ee120c8b4800b0c42004421486510d460fba1fbc45f088211148f743ef83ce19d4270830b16221b3429280290016168c2d386210d6a1624241916907de45d435243ef8cba174a185c30b0cea00a41f795b7012d0fbe1fb86cd0a4a19d4008800b0b46188435a858907de10a422f848322d10fbe1fc83f709c2149433a80290b4e0fbc22586a5a38e1976a558a3887f30fdc18584df0052168c2d386210ba647bc6ef8445012d0fde2708525061619d438b872309be004400585a70c42189c2c483f707f210a422f8649098e120c32e939687f300a41fc8f5f1a1a200c7a043f9883210ac01494cb248253a42cc86e707f24c346cf43f988321a940188bcb20dd0fde292830b0cea1c5c01480090b4e16241fb83f90896106422086cf09064e5c2318501020e49046c88d0d1ed2478403845998b322ddc3ab8b728dcf096c67e46a588564ab233ccd511b2914962d386212bca169c2d181e70cea004400586212436149433c86a509ee13bc38b8b110d9a00342d185a70b121a8c2378483272d1a8e1f792f9093519e6328901f1621149627d80110016188490d86750e46137c00685a70cf214942b5901f11e21a8a33cc4f709f60c2c33a872309be07bc01485a70c4e1ad433c88eb0dce2a9438795cf0d451c3e3738aa5036e1fe454e8abe8dcf33ec6f78d811fd233f233cc00d0cf11b0e27784fb24851a9627d80110016188490d86750e46137c0f3800d0b4e11042b7844523de407c58886790d4723ac5fb8aa68cf313ec277872324850c2e33a8011001618841858b6d088e486a185c5a7203e19d438b872303ce003435a86a308a6114422691ef162219e447d84f706162b0c3fc81250236523c72846a38b4e407c33a871703ce004400585a30c421ad42c48429090635248b486cd16221972241c619054e120a350c25b00f519e62d385890cf201eca048f6a8cf310ac33c8f5f1e9a596c78e467987b61fec40b842b2482041ca75909721a519766478ca70cba328a33ac5890d6a189c31085a7001600a42be80090b4649b420c838922d21b349f045998eba1dbc5bc4409888e113420444e18b4e1884af244df8b4e188431385890afa137c37686cb03de00a4008800b0b46169c31086270d6a4e5c27090670b320e242698465228a59348b489d5058e1ca48398379026e06bc30fc1a90dad16662149175088a1022270c6cb2c063754270842889bf137c37686cb0b46169c31086b50e920b3c30f939689bf1bb4008800b0b46188431386b50b1218642918675089e1d0c22f8599054e137c63246758c42004400586ed0d9600a40048285059e) (ReplayFast.packedGroup 6 0x1de47a9879f011e19d231bc08f1ea50f960298e6507a23d1c9309200830741e431441458bba177c47e41138226014c1e2818300f6091c1f283af0c6e2094089807b048e060c1f283af0c6e023c0908291028a365c8e98ff2828b0a4410a80110032105c03993dd24621e446dd87bb0806051422f463780a60f1403d83e5075e02544b683e5075e048400c841708ba25d431b82150f86344c03990890f261e443e887bb053a09bc045813f28d91f0e41890e68c6f0f941d7845d11ce0a444938085119e1f0c441805301bd0f9602980250022399431b8cd923da47ac110922b1c66422410a8e930b1207dc90583e48c6f014c0478347246209c4723418387a2060c6d18d5300a6044c12383d11ce601ec0908077075e060c04a8da30f221eec3c987d10c6e0a741388ef28c6f0f447a380531ce6004400c821527ba3e442019327028b01ac29e81448307014c089824707a239cc03d812100ee0f141d788ab0f221eec3c987d1190e32140478d19030618dc137829d04da08844118f908c6f0f440298e73075e023c68c81210032105c045813f21e1060e1ea83d11f2e060c49382910c6e239c4bd87f1841217520c1c3d11f2e196c7c886551f2a10841ea826f1fae0a744bd821b0c6a3af44c285a7074e0a143144113822620820bfd4d71de5044e029817f00ba01ec123842107aa007c20b811318763994039878f0ff60f6c2c494a523ee54ac742411382fe014c02e807b048e0f44090807522a220541e283af1156026c41c94a50cde198408987f1010a233c0c195311f22208c7cb4183830625b403288828fe30ebc3f8483982fe014c03d81210cde3dac63d83c5075e22ac02e86610cd23dc44118f6e904b55dc4734823803e105c1349205027920860298098902f169c134417f80a6091c7a9807b1cfa048403b878f0ff652940bf8c99193610841ea801f082e0f6c2c491f702791fc64b6806711ce0a44493417f80f6014c73e8121078a05fa270c95911561384196871112811fbe10e8ce48fc7484c0fa47c3830606044ba47b1a386391a389c6cd05b20b7436590dc8e1f0a5c48541138842105c38740538226014c389847b0e5b0f6484487f7051a291a274c7f92495044e1e881131efa13a438941cf90f22284055890480a71c4c1e880530e5a3af46d1923504ae02343c9878f1a321efc85b90890436015e3c18057000602bc0e7472d80a61c4c08984210f620234a5286190f863b146248c4719ca1cb41238c0f0d411f0e08987130f620234a528053084247b412b8c09180e48ac2c4862b0c52597c13447b180a61c4c089842107aa007c20b8c1d183e35b412b94a52456162431491f72cbe1942029c713022610841ea801f082e014c3d88c1d183e35ec12694a5245616248fb91270ca3194403d47b18e26044c1e894a50f623bcc12690890cde0f4438986611f2e18641538c871f224854a6f47b182261c4ca528619054e02340e287b10f8619bc39686a1049a3c3c62d87d98b4e449a3e1c6611a791ec630c82a70e26023420f801f082e1ec46048cf7049a48ac844858924a253123d8c619038a19bc3968247049a3c3c2d3900a8e5b19bc039922b211247ac3c586a904323fe469f4053838a1c4c089802307a23df464d8c991b5a3bfc04694a5049a48646928619211248ac8f587930f161e3c01885890d52088410c87791ff242dc3fd912700a601ec3968785a8de4732396d495231a53e2389c1131ea61c4c3968d97011a344c77683d11e8e19bc7b5803118f631e421080250022105c126921921721e2c10a86610cd23fe47b88f6f1e5248542d385b703ee18a489390491ac11cb60898f5307a23d1c21680351dda093443593988e273adc1e88f4723da48d4689878b011a3fb42a08d968e1f2fac65544e980460f4423d8819212242347c38f8d09d21fe2373c3d108091a9633786611f9509967c888391f29044e08982650126009400883d10d4a1b9c4c3865d0816482c24485f5128e23b40fb870f13451b9e1e886a50126344c08986e708161c4c06a8025002222342558893241612242fa887d03ee21dc38788908e27024c1e881130d4a3d1c373840b083e0f4c20b93590e2612349ba8f648e27009400889ab095626bc90584890bea25240fb88ef135a1c3e0e58eb68dcf262c24f84ad13124f3c44246a588f61a921f2c031004a00442ff85b703ea091c039878b0f1e3fe485b916f07c91a9613289870226197424488ed052e4222089c56d0226099422e847b130d044e1e983d1092a3d1c7b2848d08ba262205bc113016d19d642f8d9684cb11c404983d307a212042be8107025e04cc27e84850d761afc1328f471a26380c01880a101aa1e12132c07b004a00441ec88010f2a4d0c03b824704ca094c0fc93f11d4519764cf89a50caf0f4c1e884b1094a221c9ac899a8ca354ac6d945cfa3963bb22bec41f07a6120424286b729dd15068e18eec89c322ac4ac8335130507a6228806d099e57aa0ecc1d903d2009a26fc2cb213d10ae020951e80c30184191833b15591026540953f15090fde16982c501c50fbe03784cb24750456260811522510f9e240846e875b04b40ab92f6873f1834222864e87130aa4053939686170b2415e92ec83df0f9c2e741e7875a0c2c00685a70b1207bc1cf81e7020e508c0938f57193e0f6c3ff87f70712)) (q (ReplayFast.packedGroup 6 0x3b9a420c053107231b4637965f1e3a0ec420b83d50842007c8a69073108225fc32f83470ede3da437689750bca1d248d4851f12de12844b848419072014c2108417283619343f1c65f1ed10bb6433805308421f8c31686290e76099444e82d510820bb244ec1b9078d22660d1808a912302346c8486fa3963b9a31dc1b911e50bb647c8019082e0e641ce839b11be2404176808b0c7619e2433c3d507a241ec2e982c910ce23fc02987e310d71d8c47e48678b6e20e46368c6f00a6597c42d8f1d0762215242dc3d507a21b342e9965f10b30b2458f485587aa0f444bd907b11cd214e28f84948bcb10841ea841707a21792428c1b90e7521060f18234907319b4029483186021f8a415c6cb0dda43e2414c2e52c9520961268ede85d70bac49348238d5e16c2410d07503e120264998763126d1f8e21090730dba1abc31447d9858a1a1436e47d380a6412c9ed86628f8710841e9862b0ab61bb483c47b18842107c17e8c5d07851cee39d89bb0ec626fa3cfc8c70ec6230a39dc7690ede275a331c6ed068d16564a5876112a9156e48f875712350d1e1a3875f0ee2276a1a3c9850eae25fa132c11313061d8c4bf41138ee21dac4eb40b38ee226ea029c053068e1e7c689405384ca02cc1a38053022634ec91f8e968227044c210862b0b1248a42ad8421022618ac2d3862d246a01cc6238c492cbe1a822adc2650226014c21085951d2632946538fc9181e156a2cac3470166044c21085950c5618b42c483db10021e543c4807322661a846048c072cbd16561a38265016634ec110866323d50996059834700a652cc73295731a2502ce1e88f47016609941e8873a8773093477940b387a2321c0298e73190a156c059825704be3af43ec8f948167014c1e88e730ab6321c642811308420f541e980b31f2a374c31540b387a20d1c68c8f4700e61e3c3d290b700a639cc089802500220ee42c485951d7a02cc0fc43b987a248ac7a3434787a20d1c7a383b91d7a48d43c987b11f2a1654a278ef28f630f441a3873b80a639cc2ad8c87190a044c2e743b980a60f441a38e730ab63d1c6438c850e763e54893858907723bca39dc3d1068e1cec3328f908e770f441a38f47022643ec3c787fb004a004411787e28ceb093413892308cc7093412f8f108c6f10e48ee45cf8842303a076c30901d9156e350811300a6173c03d434780a60d1c31b8e7d24fe156a31bc55b0226014c2168637218a372a31bc90d2a02019443c455b868e014c73293531ea50d1e2ad83468b9f0f14aba455b8226014c22e890d05320a3414b896d125223a41f2c2f92c1d0d1e1a385cf0ab50d1e02983e51cca107c1e8808f29960d1c4028f392a0e4d2a2e7c05307ca3994742918d0a7e1fdc746841f082e023c991834687cb0f942adc98b0226244c033829711e50f9620b83e50863100c22f43e587a60f441f284311322156c25293591311156e44284b1132110c60088019162e293c03543e5811e019c032854b083e105c93f8f651b2e4c8c3c5811b01a601dc14b887684c7130c40441d1a4c201ca089c11304c649fc0e8411387a2321c6428263048e0744039878b1fd6044c1ea83d3211211c41f28f7d08623e1c38d8f2324e638248418f8c8863504c0e843e583a2091c039878f0ff60f6c2c4908908e2098c089842107a2115c1f290c1081e10c47c3812310521c0431494a488630f4412381d10226098c844847107ca43042188f9700e6115c3c787fb07b6162400f84171abe52921f2c3d1190e321420f83d507a614f42ad956b1f0d098e12380730f163fb402983d11ce6098c3d8834684c7014c1e88e73048e0744039878f0ff60f9474b8113216e107c01280112112098c1ed84711c66162458e8cd920060854a3581f706e6141466143e580a6044c0e88c391876091c039878f0ff61084b2f92130c5107463e1824700ea044c1f28f6b0b9e365c63d8c79048e10843c987bf0c6e099cb2f8eb71dda0874a0a81d08c6f0f447a38f6b0f1e42dc8998d131ede198c31b45cf8f86173a1f2c7c307ca173c6cb43e58cea16dc08987c318f6014c73283d11e8e31e41238421083e0f4c20b83e51ee21cec7a9842d00ea1e2c8a886691ff220547b783df23161164b2f848b1eca14f431485310e7e41e239dc73b0f86014c73283d11e8e091c3e984032aae344a3e9c113004a004400c8023165602141b58929052625b239dc023083e044c39d835f020a380c33a85b700a639941e88f470fa6365c415908129911f4e1f28f710046107c089873b06be0414701836b0cea014c7328019082e022c32287d311a625b40c088851042050c7b24821883e105c9e7853a8fa70ddc2108025002217cc2f5946b21591cee33a87c300a6399420f83d50032105c01183d101fe226470181430282365c0458fd70c8a18cc464873b10de215445785f30bd617bc44e88bf0fa6230a2e7c3d10b9e3d1a33aceed0f860f447a386752396365a3e1c0530236399233ac6751ede1e7c689808f0cd23d4a3cfc0531cca0f4491f8f468ceb0f947b88c7b00a639941e88f4718f2044c123842107a6105c6b082672cbe3adc776862920f21cfc7b28675239601dc6cb878f22a242dc40a90051a26462c31b467580a639942108417020e042c8808e0287cb0f447a3811307ca344c32a8f6f04ce3adc776938b0cc2) (ReplayFast.packedGroup 6 0x15f2176c1ab02b2186416788d705da024c1e3470f8842105c16c82dd189e2fac63b828104e6202237fc4210c5a0d4c029873b083e20c437f45db884218b40d58053082e0b3416290f90afa0dac88087f90f3d15f6029873b03720f121acc159042a014c1ac877b0afa176c16682c52cbe551c3e145db8356056402982970522246c481876f2c1e166e0dc89128afb10841ac862b02b208543bd81ab0022006420b83d105fa40f42fa82970522166c481906b2836379c035857c8b3706ac17e86c902b2014c14b82910cbe240c639965f28350d660d593fd03560db442c8159042a189c965805308420f540128011003e105c1e885ff06b2175495a8399283637941628925229a176c2cd89cf0eae271a2cdc3d303963ab423b937d0b35176e4a8875712a9166e4d2875713510d660ac82150c4e4b2c0d5836d08420f5400f841707a20e743768fd91bca0f0416282fb229a46a4148892310f602bc49541ab86b2056410a80530b36176c38781ab068e1b2c13282910cbe597c3138927292231ca0d5c6c90b36176c133835902b2186414889270fa6597c2be82cf05a206ac46b47d386b21c3c02984210e5e18a2387c59b1072014c6378c6d2cbe18ec13245db86b21c3c0ac459b86b2056410a859b1216176caa3877b804a004479a45db86b2166c4858839115d166e134859b10821084b30459b90820d640ac88390c32014c1ea83d10c4e25e4148865f0fa6249c0e2859b106e20f42ed897b1fb21dea420c159042a0094008905502b20854029842104d20bacaf282648fa7014c21083d5003e105c15193db04ca0d1c31387d30d9647da41dced52ada37da411c0eb1bd51dee90583468e9f552c0e381c9129d1cbe4b685f504c919e62fa89948c7710841ea862d0c52099c411457d85da597c600821b187d156e25089aa86b30a6c0ac42ed97fe086c61e42eb804a00442d381f68357023c13f415985d6056435686c908420f541e9801f082e3ffc90590b3058a0c0443b914d11c211fc42041598afa0bac0ac82ed00a610841ea83d10c760d647ec862b0bfe17f4a63877107a625443ba89bb0356156c4d241ab815e02c444988c300d206ac06f435980a60d641a3463b86b2014c1a382eb05da15f40ac861900a60f4c36583a70dda41e416888d704fe0edc0488c308afb0d6447382eb00a615f418b83468afb0d6417588e702b2014c1d392df0afa0c5c4bf457d87a61dbc4ba851f12e212844b7855b8d6e58da175c35905da014c33c8359119e014a0acc35902b2239c14988de82b30d64176805302b215f4493863b0ab60baa31dc0530ebe24e43658421082e597c16782850c9a1dc42f889328afb05641ac82ed00a6108420b857d0c760d1c364965f0c9e31341398c728c77006420b86cb0c76597c0458c4d04e2304a31dc6190842105c36587112cbe1934168863b11ad1c461d482848afb0d6417680530032105c2be855b09c2022c388872f13ae1dcc3ad89bf26822772397c053117e1d9c3aa934113b51c46029898312fe1d3c3b28985268225d233cc2650ab710842fb862889c319e46a882731ae108e677182711b1905660ac805305da0d6411c431786023ffa11cc2692a8e219c48582278ee2246a0acc35905da20e430c805308420f541e881c50b4e089c0ac8863062e18ac1cf86290e22175447c8238862f08b4113822f083e006420b8023012e022cb2083170e5e026a0acc2ed06b220e4029855b045a089c11785a7038a186421084170c561c440ac88ef11fa25044bc82390b3617c42f9883b12fe117c3bd8095035e138498a48fd884208bc20f8417004623f408288f90c9a17c42f9845f012a2ba40d78ded121b1dc446148fd8842089c20b863b0c9a23e61d8865f1e4123be21085a70c561c4411381c50c32006420b808b012218ec11c88ed87620edc72442399282249c4bc823912f518ee1ea841707a217542f992b51fca117a0acc019082e235c04b808b013605648e48c5f076213822adc5a7084218a21acc2ed0842107c1e9863b05f20d642ad83c105b20b3c1ce839711dd15f621084170c9a17b4314455b8afa0bb431d83590ab60d4c17c80530842107c1e988ed078e0b3c1ce88ef8dfe060a476c4210c5217dc428457d80a6105c36686cb1ac2197c63b455b884218b21acc63b05f20bb4029857d07820dbc1b4836d10ce108431585a70bf217b42ad965f05a2313461e823304920d640e7455b8d9630fc62782490ab5219e21085f70c5515f621083d5003e006420b82d9059e0e641ce839b072e4534b2f808b10ce08bc9fe83c50046107c082809711da06b46f6857d277123b6029909d1bda23243ab88c290cf0b3c16c965f00a60e7413484210c56169c2fb95470ab518ee31d890110ce014c3ab93fd11f9235e1538c648c7718ec43380110d960e741e0965f06da3134a878c3d0492237231dc86700a60b3416282fd2cbe23f41e2876f0c75219e02988ff0ec61d443b488fd120223cc17e88318372410a176c05305da219c41882fd05f221ae43588fe9063014c1328831119f239c3b588fe90cf0bb4433883918da31bc029842107aa007c20b914d2cbe3c741d8865f1ed21924376904b2352233c473894112de0bfc0578882919f0be417d88e111da02bc43b48bf8ece1db44dd4841815e23b2176c86710820bb2457cf1d0496))) (q (q (ReplayFast.packedGroup 6 0x43e435b85b3816225ba243c3271045072646680b111a906ae4d480b112a90446073810900a625fc2d981c909ee26940d5805301ce04244bf85b309ee26940838159083e008c1138103022202b444941118d720a8c1ea83d313021c6c0888c22844f1ae4379835d0e4d07261e9937d02b21cac07381070842105c0e491010ffd07264d2815901ce1c9435c81ab81622542073c10900a606ac11380e70392099427d84870b671dd44dd448780a61dc4073433984ca014a0e4c1c901ce089c0d5815900a6121c27d83390b571dd43af89c28393039c02985b303921dac2d54317804a004441081f8839307248b581c901ce089c0d5810902b2014c132805309f60dd435c9057062d07260848053039209940e480e7044e06ac02984fb01671dd40594317862e270c3ad89ba862f1dcc3b089da8393121c0e481ab044e13ec0738053062e1dd447945b38d92089c1ea83d30b371c6c2cac2c51ffd072624386ad0356089c27d81c90b12039c0ac80530b2a1a4c61e872706ee1d3a2cac6ad0d920f541e9871b21f20ce4379859503963a94191895f0ec225a2243c487132a166c24488fe8b370a6c073448781ce09663b580528393039c11381ab02b2014c0e483d509f60964a5189b70ee6271a12cc59b0eea26da0e4c0e700a607243b589ca8393014c0ac80e70b36044a073c10902b2014c1ea8259039216cc07386b50e5d0726084897904b2089c0d5810902b2014c243898304ca186c75985d911ce072c0e489410cf2242a2ecc1092cc5121e1ea83d309f625d43ae876f130a25fc36583390e360ddc63890eb121509660d580250022096424385d906ea0ddc0fc4487890e1766084825900a609942ec920b0ef51766012801127d5121e11381ab0212056402984fb12ea1d743b78985067225fa12cc227035604240ac805304b2121c27d86b50e4e25d437685918eba261212cc1ab04b20ddc243c10902b2014c39795a084b304240ac879f1215089e0d5810902b2014c0128011044e16444c1872b06ea0ddc24381f103f21ad483a8258890f04242c8898302b21cac1bb890b06ea2504acb848712f11646084815900a61f0c2ed80e712f216443828f670bb2178c42a45db80a605643e1861d17b204242ed859b12f21f8c47381cb03921f4a3f1c5fb12d9176e02987010bb51f4e485837112811f0e029870102120994380920b02120564ad0877b80a60094008872f12da198e2fd81f6844f014c3b582268c3b3acc3828eac86cb0f4c1e88852844f06ac084815900a6009400883650c3a1cac1ba8377044e07e435a82598cc61c92113c1590e560ddc02982270ef609649d1477baa923aca30ec36500a6176e084826486cb06ac1b285db0b56187433cc37127b518762d5861d12a605642cd89cb11fe072c75686792c9211dc4d3467987a619e4358847e8cf3225405789a68b370f542cd45ab82b20f543bd86af0cf216aa3bdc0250022482c0fb861d891226522edc365053224722cdc6af0b650d96029875f03560564395837506ee009400886ad06ca07e439286ed123e25544e784878c3a176a1b2c3d50b5616cc2fb940285571ab437687248357166c46181ab241622920d5c59b11860d941e9877b10ea0aac46386ad090e06aa155c2ab0b36230c1b281091156056402983d507a61c043aa8bd911920df481786b103551dee2cd88c3021222ac02990b30ed6231a2cdc109115615f63b8805286cb04244558053121a0424455805306ca1dd445d4365821222ac1b290b310ea13dc459841f07a60f44a8482cb21da128c45b436580a6107c1e988c70a0a1d9c46181cf8d621212084c109037204240d681cf02b2107c1e983650e560bb428043658046107c08481a301fe166c02941cf82120564029841f039e0d941b5836d036606e439d85030e1e15f43bd8e25134d1dee53086671eb11c3e20f86b12c31166e20f85030ffe231c3b488ba839f04240d6877b02120564029841f0046166c1ab81030f3e22843ff81b90a021c3cb2481ce8b3704240ac80530f3e24743b4859a8ef705641b4877b0f3f097c9d0477b80a6482c2f2470f92261dbc48d46ff86d2407231dc421082e18d61cc95148bb7073475941ab815e22ca084c15900a6107c01183c503564f2c1a9836d0206176c1e382fd0f3e199c73081091bfd176e2108019082e0e641ce839b0c9e022c27089390ea224da0d5c15900a610841ea8019082e0f440d583c705aa0e641ce839b0c9e022c27085d5127224bc31a86671ed906ae1e281ab02b2009400882cd058a4efc31d8b5d0bb518ee1e28011035600949df82fd02b2014c5ae85e5923a1d8c48d45db87aa0f4c1b7871b14fa22822e7c1b300d50bb635b8484835756840acc05310720bb438781ab0bb60e646f3883905da056402985cf078a2164048827e8b9f31b4637821500220064b2f85cf0c761cec133845d284a01ac68645db90720bb46368c6f03561bfc1e2965f0bb6014c21083d5082e0f442f2864d0c761cec44e82c90ba51bfe41c82ed00a61bfc387c6711e991bfe41c815903560bb42ed8c6d08420f5420b83d101261934686885b0ba65094316826710b1176e17688390fc6014a1acc3992272583a176c1ab08420d6431485a51bf20bb22bece4f11750bb621083590c5216942d381ab00a60f4c2ed82ed0afa1c3c83c457d8dfe) (ReplayFast.packedGroup 6 0x1b9c175861908420f5400f84170e5e597c8a680530ce23afc76a847d02520ec4459909b12dd1cbe1538c408dcf1b9c008470d8d4e20a4999870c8e1f0b1416783c68dff09d4918467985b20f1a31dc6790c76276a359c0b300a506ae44e811281d70f541e986b2804b0b2417981cc804706bc9fd40198d6a20aa008c01112da06ac4c5877500a500460d5898b004a004400c841700461bfc397839d00a6117c38782a5058a25741e383c10ce2068c0d68ca1184a234c0758b2a8e5f26640d5898b0eba014a387c82b00a61ab43b7899083571c3c0d5899113321d5c02941ab83561c3c4c880530ee225b40dc872785f2410a387c1ab060204447ff8994835706ac37fc111132906ae37f8991216622140d5920b015e251237fc8e9004a004436885e70e1e18144c68111132a014c3b8875712da26640dc839d0dfe25140fb95c48e1f014c08887710eae26544b689990d6a06e41ce882b058a0f1a2cac59510551ace151869d8d721a6a30ec6ed0b571ab439444a78c3a11fc25340b3816625d43b7897e839307242d589748ab716cc32e93cf0956156a33cc75d0eae26ea32bc6b7105518ee3ab876f13850e1e1c387148bcb09d41398d728bb70b2c16d823a8b6719742d984af095a26ea2d9c88d0b66224a253c4a71112176c44344a78bca176c253899e8bcb26ac256899a896318ec2f289ab096226ba31dc88d11261294444461d883e0f4c20b83d1092a43b406485368c37013c20545e58952129c4dd45db8946127c4464113822604444c141cf8222073c4ee45d988464332114c2d30451072629e81c88b6712ac32b459b849652522c8c3d31ba915f616496148a571b2cb01449d867e2dc219ac75f17f10c3619a830c833f0bec0cf43c388d214aa025c44b00950ce61ce828482231c0408842e785464d1a171c44b233d0966263939a84530b2ca7841ff845e08a20e6d51122b5071e08f9114836f13646e14145884650ea088c0530222051439d41b18206373a0acc065080d0516029876300a604440a28259101105160db8159028a0536027845d0135051608881b100a6073c0a6839d02b20f1c17889510d4e0f441ea8fd913a20be443581ff05f6224c0a282e3078a0c845a581c7039906de08881b71321096608881b100a6073c0a6839d02b20f1c178895105f6224c17c886b051207362f293cb0156230a0dbc76300a505363b189da822306c417e86c902b2073c1ea83d102221ec41e182cf05aa0e741cb863b21f2482c4aa89690baa1a74357832f133212240a64111836e06c417e8159039e108420b832104b2044424485ef0bea482c36f869d0cfe05341ce87472c1e19320e5c74f11ee23840e688dc829b24044e989cf12aa186c17381cb029909660e7899903620bf40ac9042836f05640d882fd00a6073c821857c8363044c02981b70672044c0d889410d4e014c4b68111091217d42eb85ef11ce25e44bd81cb03fe186c32f946e844f052c2e641b1a4160ce20acc1130362014c0ac81b78ed225d20acc1b10226089c0ac81cf130a0d944b881b512de128c44141b1844e09640d88159036e482c18bc31710fa22940568946862f042445980af10e9096611381cf083e0f4c20b83d1062e0b5c167839d07360e5c12c83bb138625a446c85370d6612744aa89b3065e56c218bc2270b22014c2cd84210c5a0c5c5ae459b8ed2244a2c8c22705fa0f041b58de50e1e014c3b485b3117515f63b489c2862f482c18b422780a6089c3b281cf022615f44c289750b22275428f8971095206d4441459180a6089c3b281130afa25d40d281130afa014c113876512ea06bc011841f020a044c3fc88aa8afb21440294487872e0bc41a883c0844f073c089897f13b60e7411382f107820d9c4618023083e0d442ec4227822625fc4a88227112602ac0d688c2844f044c0d9897e839f014c0e7822684cb12bc44a42598842107c16c83972c2d089e3ab875113ad073e0298159039e1d444d341cf88f6039a0d5c159130d044e029811304b22654244829b11fd05661e981ce82230f4422e8404821338944a380ab110d039e07381070222099411381590afa042424081aa8213014c0ac810901ce089c3aa8953090e02ac44a448782220564113895301ce59242ed410981ce04441138109128202ac05888832c9225ba0acc2650212014c0ac8487039316ac2c8415982b2044436483d507a6166c0e4815909ee0444859822701ce0424029810711da2e42243c159044e04440738107083e14044a59649015622320e4c15902221ab411386c901ce041c084841f07aa0f4c85984f7034a542416290f90e361bcc0838023083e03fc5c881c9090e24f4055887e82b3044435680e7020e056421084170e561c9488087f88b67252c058899e84cb089c084861d04ca25044c1811101ce041c0ac805307aa0f4c2be8bd906fa40bc35885b28c3b0444073810702b2107c35686ed10561c94162950884cb014c3b580e7044e0444132964912a6176e05889a684cb089c073825904c915f620f83d3039e1412132c8950156254a113d20b0223014c0848265022215f401180e7020e107c0ac82270bb3040c3fc447f8d6e0f4c23f457d821215f44a085d9090225bc25784a111064f3c4b845d980a6056408480e70bb617644c2875912ea13dc2d945db8cce31c22ecc6ed0d96)) (q (ReplayFast.packedGroup 6 0x4a1c216808d260236ca459d30110ed195e3308541115e3a8445d86570e4619c476786a111664a1c6b648bb8cd2115c42d48afa97e1502452c08d1b81154e2b080228a8319842a9923522a220542a0842d27123dc22a9c5410cc23ad22a0c42d07ba15042a991ed04ae22bc45d8d0d116619a445248af8aa6095c8f68541085a22bc860808d21bd22be216965d1a11154e2a08ea10aa622cc3348eb28aa73ab42a9842d115d22ee8608561116f023401145418a820f52459c619054e156a457d0c11157093474d48a59d6647b468741d9a57a07647af4541914a19a41ee92bd0a82008c45591cf102a204c8a88fed246a532475987e31bb122ae21693511d5d15062a084c5089e15ac99186710f1648d475b4541a57a3abc91a878b1fda19c42a048a5903200d403c842d1d5a48d43c58fed047201f2450cd872469225626591a490a70084429420f8a02140c35b820f2485224e0538104911b1d0c327488986420ebc1e28b00910f19c469648858ce234f2441c6711edd1856227861490ff133c214487d88a2557a43dc28916fd21e64208ab68c2b133c30a842890ef52947ac455b88a618344048beb0ab520e603687d32949156e2ad933b107104367af8ee71e3a04346fe48758ce23daa435c4c508a210a2433c03d05c1216ea528eb290ab19c47de48538b7e161a428c3c5174e21061d795a6907b0a4459a4421889e2fac806842887ab19c46cb41818ce23d7202ec6611eb5008e011805d1ab210cc6e590c10abe39ca02ec66f004639b40c0806d004630d402e83d508a618342109205083e156c2cf88398e4618a2210c02308410f5601183d483b3113c216807321821e2c29e95ba802300440ec403d802200f20f4c01103d120de00891fa9063004448b482b802258fa411c0112435082e008820a8197004406548218022595205ec01101792026008901087e300441f847e380224912291c0110a450b9e00882e68fa7004496841dd802207723e4c01128811f0e00892168c8f004432347b18022435a3d6c01125e91dee00892dc8eb30044803474f80223f72214c01108511cee0088fce804f0044013452d8a5a073a011c66900451ace268953b1c69163e26384c9272e503223ec7230cad052e9c78e848047115c2538023002210b402e814b0e46195c619847d0c1a19bc9e986291cbe099c2c78e371c56404491a8d570f1600d44714657885a195c123908921824b04238853d2ab9195ea9b88152a6214f49c9459584ce4e02011c0230d66398472480110cc2398c2ca8d570e76529c095806f1cb64b4432b473ba39638da2cacc3300ba165472d92150e4116566e5812b00ea454440a85948d67008c22b94a50962052c02e8dcb0cde19c49438d631d2630ec90a44c390323a020a5c67110323a12011c14b08ae130ca52873b0d6612c4306874f268a1e3c3fd83db0b12008a3a7c05d185e39446e5855b250e355239dd42910ad156e00890110b1e156a359d1ab10021e549a2866b00f5130e3388e32829719c473240f584e20c24261814b245e1e643d687c90d6603d2390c66f1cbd1b9e00090088d67001411f465dabce358232bd2bd1cb918ee36694e68c3b0e7496f45b382d23b722cac42d2305156e13492d2896319c43308e98894f5294730447f843234fa23ec6611cc5108640c8e68883f0044306845300da351c8fb44178d06135a1eac6611ce106063348e6e82fb05f4571829115d505f614d829315c105ee0bd8185030205f44f643d380de135488543d188d211ac91d8ad886cb1aec89a43478cde3a8218bc48b1be50bb600883a325a22752175c2f303ca0aea132c26d1425084e1b6826c842300441d3820a839f00448a28e530e910726587903b162106ae3fc8076822705c476e403f807e084a088c52d22890426108945681cf0cec38640b38cb63d7a029c6551e89007e02a8019a3a21e02008c0e70032044c00c801100a6107c00f85030901007eae080528023006402980110222007cb2789d7112a12a44d88365039d014e059801900a60444084405381660044029801f88ba007a059c019016604444d382fd073a06ac6f381c8821304244eb41cb840e19320e4c895095a26fa084c265134d03ae165911a816700640e7405387a60f442ad865d0b6626ec24f9359135d006600c81c90022117420f83d3082e0f4402980b30c761bb4b0580eb021220aa075c1cb00320724008845d00a602cc31d86b70e4203ac8b041cb80320724008845d00a602cc23f936f0b6507269fe86ad0b2a014c00c81c908ba0042084c2d30e1e068c8768532804709a431540198032008c08481c900a50426084836f2135042601183d302120bb48b04159859a0b641e0410980220f440ac80230032129a011c023241600640119063068e014a011c0230022007caf0831681d706b487b85b28033529400883d10032019c203401980220f4400c865705a60b14845801f1ffe2cec27b84b0803f0f440ac401980220f440ac86190d961bb407582eb003e006431382a718a209244878905015e21e200fc2eb0d961bb4075861908420f5400f8417039611f4153914d021111f636586ed01d60bac21083d5003e105c23e91f70e460b1416780531daa0f0415783b1128111f636586ed01d6072c084c47d0212382a23ec37712c204f40d6861d0d650bae36586ed01d6) (q (ReplayFast.packedGroup 6 0x3cec994860d0356535249bc8a1017224cc3069329017224dc12b825b1d4d24de039878f0ff609a48db49338ce23d1a450c0b911423ae4494c9291e7524be1348630925302e412b87e91ee5249e1839232914302e44508927017224a4450492b8ce23e1a494c0b904ae01cc8a888152b36366c21993891f0d22866c48ea911423cf2493cd67210e3aea491c4332cb9247e13492e0923b19bc7c8491b8596125a44ac42f086636721c4c3891129245e9f688130e9216b2489d173014a009a44ac12f1129243e2c99282921b099c9fc490b8f5a412a429c419248618a2077c60d025e132c07788532485241631892d3257d240e265880881df04bc26580ef0c5124063b78ab891ff1eec9d740f18d7603c424248fd8d224a4c053953291ab04fc1839444844f052411340f391aa3d32077c71d0e2e542c92140b9817203bc07948f3898e1212386c03511e503ce0c0870d01e6362a386c60d030206ac8ea449f8832593432741ab848e096c0d541ff8c52309c27f40f38cea3b82077c0ef011a03ca077c09903fe060472c80b903fe127c40484cb030212342a580ef1bed127e306806d0ef606047a541ff81320f740ff8405297e02e40c088091072131c26584950e1a088c78c87ab078a15e48468ba5093e2e9a386ce2d1d824c446ed41ffa97e03cc05c81810e1a07fc04c872fa42a156a111c60d0e46099c31641aba7a63b52079c0f304ae071405c8181035647b403982230f1e1fec8d58d1f0ab61cba0d5c1810356341a079c181035602e4079818103561cba079ccdf180630143068ced1012093425c84c7099613249cb8cc9117e03cc1848ed491f33ffc16392de91cf15440ca41ab806245e40d548e18196126a46ec30901e506ae01880b9030245b43c09151012e202477084cb049a06aa397ccb50cea33b2111d1ed180507fe36682df05b21b2462181ff04451c3630c91050e5d0e1e095834c8563058441940b9830202e47a4818101720ac44738da48563060405c82b1290e346a158c1810172023446e40b9830202e48f3812723963b8205cd1e701724c143c790b703024b3468340b9a60a1e3c3d2818123ce362c05c8df7014202340e38e5881734c143c890170f761e3c3d287930ef2049c30c818101d2023472c870d04ae11dc0698557038e238405c838f253a0654275800508260ac41c382451dc11c360468e59260a1e4480b87bb024e1864770824d08ee034c2ab88e1071e4a740ca948d0e1a13aa210c6150841064e1db855d032523de953824091e7534c8f248efa33a3e82474c8632569239e33a8ef491c712e499248e18246360a46fd4d11a0d237693f8e7491b3095c1268e9c91ab19b47a948cfa7da233a469c3772959233eae884d70d0616c245bc0650dad22cead5864c882f1eb420b87288f571eac76a4891a84a224468f47ab90821eaa452ca770bc229ea448d425043a337a441c46d0151120e16282d10476543a0f4c80903d2120a409c2d5207641aa396c7bb253913762b881ba88ff099c805418188fe4b0c0c0807309ba096c90c8ed0830301cc26e8181048e198490c879f214e4f4a26ed48708ff10b422b91c509ba10b423f86691a1d15063378d0c89bb115c26e8079085a025a26ed4bd08ff11fc2168661110911fe0c08619054e10b42a0866f0ce234dc6608c09242911f612d8ce6830311f423f81808417082c76e4181824e060223fd47d09ba19442eb8541038a11fc33896208ca319bc42a44dd885a221a23ec8572b6610b43388d12885b19a4086c6610219107e09394ec87ab371455b410d88fa220c23e84dd021a0a9c1ea85410b4e231c328867129d10f562a0842d07ba153c1ea8d951e4213a4ab188b687ab08bc2d385a12596107c1ea454f8b4e231a23ec457294a1374086847d119e11f421683dd0a9e13a486086710ac22294011454f8a82169ca6c900a89bb13742a78181024e19468e586711dd9153e1ee854f004602341ea454f885a4aec0c044dd88ae137421688b289bb1374943872d051a3fcc3cd8fed100e204ca9344e984b6093476d44dd821a0f7426e84e900460234338865089d3137421690bd29fe096c1268ed689bb150411785a704ce45642ca92d306ea5394274410d912204340ecc66f1ecd043644884dd054e15041ee866f1ed204346c8854f0046234c78e825b03b1234e9c688d28a9f0f742a0810d1b22153c469d2bd1ebd153e3f18dfd27be3b9a086c60d18de01b404688090fa6008c26484c709963d7c9cb854f117e0432448c4dd1122234c33786751e19234e23e88cfa50e19c4350489189ba19bc1ee88c91122008c338808d1b7523263388fca912310b422b811b217e19c42a78dbb10723f0a26ec4dd112219bc7ab812710dd1376448866f250e544c3968671051a3fcc7f688132a6213747de489187ba2324011866f112219bc0469538919319bc46448cda94a3d9a464c42d217a3c0c12694fe918f1c8c60548c3a72e22fe133951c915f202404c470d897e1c32189c12d0626040243fc46f280a1aa6006934e8caf184443f45538612241a2a0c66f0a810abe1d4959281730abc09280b88a83150421693010a82154c32b88af2c1a4224a70847f80e61e3c85b878b1ff2422491586a90cd211fc80145538a82195c2a98671085a4c0476548bb8f8e33ea2a9c42d04ae430433883dd0aa6) (ReplayFast.packedGroup 6 0xc9620683f481830c94060849d172a0cac5cf4345a4823d94ac58f5c866b5654b1783350ec62f0219bc839068a2e6c19b8bb6868b0d1419f8b9290732d045ba833b16a51efe9208f5c864b0eac19280c082973edc0a547978152009a3c1c02f087a2fa4390c79700f903d612580f48b271c7c31745858dfa0c622adc71f0d350f6e43193ef06310d1e20690ce83570b6c24b9484822b27340394057822a025c0d580b900ae3ae41ed83471d4219b476243db8356015c1ed8eaa8a830ea496f43db80ae06aca8640578356045405c860d00ae34542ad85410e4618a410d83da8ab706ac02b80b91251150602b81ab01723b5408a8d151dde095c03987930f7e086ca3c43db8b1242947774057822a025c02b81ab022a0d1c12b88df043646ec46f43478b86112c03680470ab61f4cb1341fda3f248ea079c04723fa026a02bc1ab00ae03ca0dbc78f216e2fa202bc115036e04540d592350f1e1fec85b87930f7e095c448805707b106de0d58d1f0b260f6c40087952a3601ca0d5c619054e06ac0db81fd068d130e1f4906b27b107f60d58619054e045426181fd022a15040d5860d04ae48ac2c493291099130e2ad8096836f156c0db426181aa43220fec115012e095c0d58619054e156ca1291ba835706ac40c86711d9506ae08a8819110e581c0d5802f23e906ae3378115035620640fe90d504c107f608a81ab1032098412b81fd0f05098626182610ce236ca130d49704de09843388f0889873ecc906826f1e0209860de825100e643043c98411234d06de08a8096835706ac05c81151856345a0d5d1e9017224ca08ac115035601b42c281b712061f4c1308ddb1d824d743c887bb28963b12130c839035601b40db87d309864bbc08a8257246a1e4c3df82611f4208747228ef684c3161441c92350f221eec0d581b71206130c9778115245a383ca258faa836f16140bc811510721c841308ebf1bb606dc4934261822a130c41c92ef04c220e42c2811509861c8491a8791202e4bbc09188552556383a42ac12304ae243a390c5851072130c08a81ab2a1a4bbc390826184c23e6a390d2350f22405c3c9877904ae05e4977812310aa09847d081671df243a40de872090ab48d43c89017236120e626181151141161608a81ab0b0a0234716458589864bbc08a81ab0b0a095c0468e79043a556c2c98fe68b0b06ac08a808d1cb1130e08a81ab00da02e475c82570986240c3e98e051eea25048818e668987045405c81ab1ee6023473392cf02461e4480b85851c0a13042614585817218342c287591ee91c8613788f68b0b02e47b9808d1cce4b3c3c89017024612ec261c5851e75045608a84c325de0d1a261c0b9022a186415381ab0cde3a842ad8ebb1d52023449e4115835623bc41c84c3022a05e4977806d246a1e3c8a887fb102a46ac39087d320824c6c42a4721a31619c47e14115898606ac41c88ef25de01b491a879122a2405c40a866f1bfa462c7af87d3022a3d5a261c83925de06ac0368721125602343e992350f1e1fec8d584c292571c840d58839246a095c3c787fb23564bbc0468e868e4320e497781ab011a1c8241cc1ab0172251449c8839125625144a0893da61e008a49cc1ab1282008c4a28619054e02e491a82570f1e1fec8d5930f1272156c49e494583562504477806d017225143e98f3d0172008c91a8791202e048c6fa84c12251251605c88ef1282008c91a878b1fd637d48418f3e928302340d54939a96a3e22477c1ab01720234481893911de25040b390e904de2514977930f2c1a01cc3c9878f0ef21fec8d591db1e052516137890304ae48d43c9877929fe1fa420891a31de1250647789390356240c4a092ef0cde4c3c7d9842f26a125060d58903127223bc12b80b9261e24f67bf842f29fd23be3068759127206ac481893d25de19bc7af88ef1ead24f648180b91e7e23bc79e49398356240c046802325de19bc261492789824aba477c42f257521e606984b490eb04749d748278aae034c933455f878a15e443c41ab835602622a9cd891e2a3b7c6fa80f51e7d098610e8257246a1e4c3c787bf0ff609821ebcf9b1f56209c7d042618b2639148c783d68357157c0d592ef10ea0fbc130938d01e6154c6b48ddb1d82236421e807326161e2c3bc8fed10ba4f4474e4553a71a0fbc977922d1b4e383c7d08257087a48d4985878b0ef23fb442e93d11df109860d5887507de157c9778ed501e609846ed825b022e475a130ced504c223bc6d38e0f022e55343c5885d1f421f4c93b86e104d2154c77c48ef8b26098491548758abe21d46b48da52b36362a43ac8750abe06ac49c950d25de23bc9168f9b1f56095c23a8555246a1e4c3bc89271b8e383a493c3ad124e3be2477d2ef245a23bc7cd49398abe06ac450d2ef01e521d62af88751daa3aac7a48f530256155438493430f22405c8c24875aa6a53522afc55f03564bbc33786711b75157e0d588a125de157c606866f10e9157e0d588a108660fbc977866f1d42095c0399151102a52d449c87d30ad649dc3708269120e24442af95c692734e247e1492382b60332450c1ab1142248a49bc4bb2bb5248e977893712724bbc8f48936914306ac45092ef210e1942450c1ab25de228449188ab84ae22aa49ccd6b245a36ba49bc66f1b2122863378f56835702e430688a1126e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10436785890c1a194426e852d020608ac033874f274a433c065846b018a40e491e939709a20c54080410380ae00a4225860d001a2294a1781031bda25d2328c057005216a498f844b0c1a186431381fd1bda25b4030895911dd193e0fe813a8a5b01bc6f6889f053222a226ec619054e235c6448c4b1e610f5604c813d052a06fc06e901f068f18344b880570f92112c02086cf005216a498f81fd101207a44b6914507a9032e22580410d9e00a403590cf03ae032ca2d43458eaa56ba0fec44b00821b3c037919b03f90cfe1a288de8663218c49541bf81ba112c02b931f0c1a2fac20b85a9037e07f409d400d801a51520e5d38305f2072a0dfc34700ae037404d809700da011c20b81bf06620cfc0ee433180ae03741a3809b012e105c0df8ded0c1a112c4b6804700da2fac26e8331106e1eb49cb840d08d20fd2198c1b900ae16a4198807b2b9e2cb226ec05701ba0d1c04d8097082e06fc6f6840d07af2ac414c8a86837f01b4225860d17d616a498f91f902a650ac41b939f01fe218c0df800d00420f5c90381e520a60cd4a7486a1081329ac14d8a8487af07c418082f9066a53a4350840900f50d1e306844b00ae4c7c06e85a917d618642c48247064607f40f681db012e01b40238027067f48f41a341fd80de07f2191d22b11ad0bd635480fc837f0f6c37c83151bbe40d2079c0ff0202121c35440eb81d63112062c3a5018903760798fd300ae4b5c0df802900c6019406e8ded21660bd40d980db280a0c8a17ac0f3037e018c02b92d71fa600a4a3080dd1bda010403290cf2166030c306844b00962fac1e2809912e20b8417a8323801e091c29641bfa5ae112c3068beb01e63f4c02b931f0136025c19f81b3033a20347ed827b20461a746f6840d12a503ee5a48b4106462d4a079c1bf027601bc09e81af03324b5c02b860d01e600a4020808d07ae03ec11592d3280a07e401088e887af010402b8029027601bc225806b1216120402b813b00de112c30686a9122a5794a6d88b281e7112c3068beb037e04f40cc813b020e4b5c02b809701e6011c4b8827b101a0f5c2ed8b8b01f62414006947081f701bc30680fb0e750f5e225806f1216015c20b844b0c1a2fac380931f001e1aa4123929f020a1f8c35684b92b520c941f48b0f21a20f5cad744178c320a9c46b91e9191106fe0df92d70896015c20b822b00ce137448783c089bb13742d5c1252b5d137602b802908964e94020860d0c56015c867903709ba23ac91e873b20ca0d04ae388a689bb015c0e990cf00de1f8c1f84417a5ae06fc81b844b00ae183430c809b012e4e0c2ed8b21008e203426e8ded082e25540e582f3114113769c1880d164250ac0a984d109b90f5e1eb80750f22405c27386508a5b22445628ac70bc2257220bc06d11061cea0dfd2d70c72015c96b85ab005201040358481089618340df940520960b2416386ed0c9e192413f83e9011a15ec36b41bf80ae16ac020802900d64b5cb1580dd1bda178c4b484810896183435481f7003a06fc8ba84170a5a023445983e90dae06e4ad783b112fd14b62258beb078a0264182897102d2033417040dd889601bc485806f089618343549243122a1eb41ed80fd074a14b406e864e8b57025c036809b25ae112c3d685ab0896183402b931f17d625c4406869d1bda178c206806d08961eb430691751bda011c867846909ae524c294826f12662b243ab8ac68d3b054ca1580fd09a61bc4154869d0d510a2e5d3828b17010cde868833681f703ec8ba42898ece2a441448a6e92ff279c55a8ab88ecf0a2c54a8767152d0cee46288a3067622a24bdc48112ba536c56549798ede1dd45df48e988962454082886307b6193c18a827e90734e7c47481bb020215c4431883891d312040d28157267d040e22580ff0206245483e88e892eb25b403095ae92e3112c1d2945092df25bc149829114dd25be536829b152125b643193ef0dc125a67de88191f55220e441880892cb2a345418a8b0fe62a124b1c96317e21dc45db49638ed61da43b18bb492c31dd43ae8bc292bf1d443b48bb892bb53ec7b549598ce23b524aac2a711ae309476a80b7191101860308a9915460ca454d495394e20a6c558433f812e0674a28433386660cfc5ce495196ea2dcc3b38b52929f26744dc84af1115252e5c38b85171125265978acd16451cde53a8ad315a22b5456787371525251e1d481ce8eab434449e43378eaa0cda4a2d5fb16322b7c56d484d899e51ca1eac57b078a434442683d50abe2e3c554475592c64f1c5f8875517691b3e3679420866f0cdc03d484d909a3b52389c44b285a1c4a4a0c5e112c924f649e95d3174524f649e833b065e2e7249ecb8d06522e4a49ccbd3178a12bc51d493380f638843e38f0e9257377c13f864e823338646f781191e5524a6a7e8ed48397176c0e5823a921f506c1ce92b491df01ec48788ee874b0ea41d2864e924f243c03d41cb9fc6072a487c12b022e386a47bcb2d00f623be0308aa115362a8c3f98a9891bf3e7c8078f52916b47e407f48a583ce41643d6801d03e10cc61988a8d1a962a0a450caa500f61034448cab10ee22b1a2f1c5e31149221e67d807b0a9a2156568875715a9178e2f385e315ad213667d807b0a9a0f5241cc44b0c920fa429d449d93be297c2578a648657230445a84a910e1) (ReplayFast.packedGroup 6 0x189c0f840cd80d2033422580a500821b3c02b8021263e18341e288bf0b5245a445740cd804201a40668103835a3042066c60d0042015c264844b014a010436780cc80d3040c03680690131054644782271ba101a622580a500821b3c01081550e3a015c98f87170d3601a408183ef11d6109400e801b00da183489595af03aa18ac123815109f613dc0da846f0446077c033834103d241941d8893f065a255a111c0410052112c0fb806b280a0fa40fac2c9116505461c6903103d205444a041e99f8652d47d541d58042015c0528029225656bc1f788eb0e3a109400d806d0082112c30685890c4e075427d84f7036a2a9423781e5061601ac1f488b283ab40c435089091232241c48881d509560c9c9bc41d5abaa19bc41d41558c1a0554314415ba7ca13fa0aac0570b52040c034802107de112c30686db25c207ac4b6897d00f624ecae381518cde44c2081c44b014a0104367805700424c7c306914d22ea037626480cd898e4e5c31440c58c6a24aa052c0a5004218341f78619018a0b1416882a70fb208ec3148c8d0ff20f5427a85e2818b0294010860d018a033438e8628819b015c010931f0199031616c80c4814b015c2d48021263e029416c82cf019b45a41ea40a580d2015c2d4858900424c7c30c80c507aa02948b440c58896183416e942d04fe4cda052cc4b064501a602b82230043015c225860d018a040c065802100d202941e88635078d029602b857b0052099ca1e844b00821b3c98f80a50e860544066869b091e4f0a066c267056e1c7c1bd83a1246d029602b80cd045600a4133943d164a112c02086cf263e0b84318871f0e321a6c26680a4819b015c0148267287a2c94486920908960104367809928a605a417080cd09262912034c02100d218344b8809880d30314065810300d2015c0148267287a112c02086cf28b64c7c03380dd219d01a602b80c504ce040c0658b25089601043678029287a2434170806901862912034c0570206032c062802904ce50f42408b2508960104367890d05c201a401085770dae032c02b80c504ce040c014943d08964c7c06ec49103d101a602b80c504ce032c192402180ae040c01480c504ce032ca1e844b00821b3c98f802109020c9415a806901ba112c3a1816102a21a6c247952082a3183438c8311109903760148267287a2c9422580410d9e0364170815b092603341fa80672411008601081f500ae040c014844b00821b3c06580c504ce2c94115943d077643442b88b1b01b258b42408938804315c40104069856e1c7c360402180ae4c7c06281030896010436780cb03ea00848688068804300a4133943d00de04b401082b703aa47e4173830f02aa0402010c12d0052099ca1e81f907060de4010871f061e22d40a8945a80d3127c0fa8057020600a42258041018a099c06587f901ba07541448027247a0fd40349468851358041ba88b881bb015c08180cb018a099c06e849f03ea0c84033828917a103760818057018a099c0658b25011a07d424f84dd00ce037226ec27f074e55c224fca4f03e90d1e9af8a1283eb015c08180cb018a00a4240857104ce07d400e800f10920adc22580410d9e50f498f860d0c5e48ec38c869b08d222dc1fa414b82960d1c26e8f991ced0f9e1f38d8f1cba05046fd43e7844e355c0a18d428197162406542b584560ad41de80db0609029624980a507cd032e06584178cda19c435140cb8196237a081c057018a099c30681030c5507a63068beb0c621c7c3ee410383d2040a1d2c3a50e8614ea0f4c41700ae112c3068beb03d2025a1fcc4cd07f10f4617c890c864b2124527800e83fb1da44bc41cb965e1d4c3b28b308207040c02b80c504ce112c3068417039618bc38c83692c1607f400741cb80ae031420b810304ce4c7c225860d0b52127c38c81e706d2582c5f581cb03e2192434d8017003a0f4419241fd85f207f2081c57100ae0314133860d020618aa1eac809012d052e0a585451cf9040e29683d50b12040a296c057018a099c98f860d00de48ec38984d309aa105c8fc93970b250f5602b80c504ce18343158057018a099c225860d093e1c640f3848317d60f549cb923b08d2596404b44dd8aa2150c73a449f80ae0314235c26725c10f568959030868f15949c7854d1cfd0c5618a833f8eea240218acad10ee22ada145c8492146003a144cb9717a649a45af41fda706176c11d8fe3040e194a0dfd0d112c5040e3ff833e81bb0a2c5af40c5818a015c06e85a92b9e015c06e81bf018a1834225863507aa02340818ded037206b442c83c1058a07f4306844b0c6a16a498f827f0842127c91d41fd890257da081c0290b524c7c0fe40c5837e0374062828902050af646088b1095e21c2144c057005216a498f864f011a05e402b81e5008200a4a7a806b0b520af416382cb03d60c2c90382a30c3214b40ee83151bda02a434887292276259413f82890d410c5622580410d9e015c2d4931f0c1a47e405388388207026409e8295037e03740629207068d032e3378968818b112c0df80410d9e015c06e85a90b124c7c30683d502f203147e985af00c601940da819d0096032c26e800d114a036445a942f106625b41a240cb805216a498f844b0c1a186431381fd1bda25b447b40c5837e0f54046817900ae00a406e85a9263e407c32780570896)) (q (ReplayFast.packedGroup 6 0x848f78383066a07945888f911f863eac95e8dba807b008c13386310b12025c01e80d9085a237a01ec0570776099c04b80b928b600a431881d7007a16a4ae781ad037201a205cc057077a008c04b83bb22e600a419140698ff22cb202bc2670046025c01086310b52162430c8057058e1b740348335117a06bc0df406980d2036202bc2670046025c3188589004218643a58057066a0684034c10d11bd015e13386310b521b6a011c26725d6008c1f986cf00821032011c2670c6216a4a17802327a604cca948427244e1844281846700ae0ef41dd81a72a86496418f81dd0701015e1c181dd0082025a011c267019618c2010c10f044e03bc010861901720a9c306845317d61cbc02b806d0b42052c0f48023078a21042bd80690eb204e443481f3156e15847be41f38c1a04e443483150d5a10820f4c22700ae008430c80b9054e03bc0a581e90c1a043c0f985a108a601b45f5872f011a01a43f184210d5a101c5ee90f30ff204ec448849e83e7114c13e888c821f089c30680ef08a6043c31a80570042169c188814b07820be417e863a8297089c23f8056821f089c07780210c3202e4153860d08a62fac3978057021e02340a5802308fe04f414a855e821f01a40778453044e0f5c02b860d0042186405c82a717d61cbc2d38327066207a4836828905e207cc37692df10c6150482582af26aa005497985f31012135c07e810f174e1dc45e941f3804202e411380ef0c320a9c306845317d61cbc034805700da16842d392b52ae209f404d8085035e203440487ad09ae1a7407e80a303e50cc6193806901de114c11383d700ae1834010861901720a9c5f5872f0b4e099c38c8331080e43442b8957107722d7a198c34125be0abc00a912f25e639542f9964706f50c9e03480ef08a6089c30680210c3202e4153806d17d61cbc35683270f5a1ca2193c22700d2015c2d3826707dd0bc61938f730a863dd2144cf7d1f0e53347c640ef8812089c02b85a705e2231c1e280ef24ee1f4c1e0800b003a2492077c22700ae4cac3068057044e169c178862b081218a430e80c5083a008430c80b9054e1c7438b85a1084a1a6c8b488c7078a03bc12383310052151423884dd0782379416593550d52126c1444331844e015c2d3860d004218a420493fd0c750bc6113860d0896113c204863500ae02e401085a7018a1cfc23f81e9066241a41e283c105960be417882fb0a5a46a483681b921da1b5a296c3c5035a06e4296444b80d21024a58822700ae169c2a98021017207a430683c50c3a031420c8097045e112c83186a9020a066c429463b880e2f72317c31d12d90e1e20c95a885ef096c1c341c98bae0722012c2f700490c9680f83248b9f1da44b045af8ed6257a23fc5a708fd164e266927085db1f6c17645778b3e374a1c2c58107090a7e172829e8acb1b44afc45598836190a2a9c60d04ce1c648e0854dac160312225c44b0aa5151684485528a5b068c24f81771659109616e84248813015c11385a7017200843068409117e07a48ea8f3b1e8e362421992b72711137616b82c7093621fa225c4dd03d2112c3f48f730a8e3dfa26ec8951eea10f46cc444b83d201cc860878b1eea3664702892910b901a63068069044d102605c8021081207a4225849f9f0e1fa47a3444b83d247543388f3a8813089c02b85a7012e08bc05c802104ce16548ac837525a653943fc84090ff2215c412442585b209fc31d43efa4163ffc116800e87af183432e43d5aa7a2b121d2c2f92c590c46229860d0c6a023418841df9bce077a1c6c6810d1e1ca21bdc7f907ad02fe5e98ba70eb602fa1b2caff10f62c121a0d2df07520e9c87443379b9e0c52196d2df2ae10c9e2ac854d1efd0a9e1538c7c864710142e74311878a0f441e342e79bda0caa15bc13b00c1008e0118e66856b3c948f48f14851352a4942422b805208ac0eb891328b508a64248405149e2c5c93142278172008406c866d0ce23dda0bbc6a902ed088e4a2866f29d507a612d824d1da5077e014932d00d60bc489641d588da1a6a0d0cf87201e3d1a0bbc0fd1bd9056e0fe896281b324747be40cd8ae20cda052cc6318fe32048618c828043015c30686190896008490685c320d6029406682d30d320b4415388d7168a09fc628806d049a1f4cb1a40cd8896170c6b086ed0c1a41ac5f585a7263e033411481f30bfe482c35693551bae1a6a066c44b0c1a170c32e40a580421834034c0570b4e18a2010c61900420fbc03487d300da033439180a5054e3094b118c510f8e3b52052c02100d21f4c03680990c1a112c03480a500821b3c01080cd0e2e1c7402b931f0d36123c26287d3003649c41d284fd290a44ac1f780d902ab1fe419540cd804201a43e9806d00ae0fbc26c81c50c32033415182c5059e0b4434282a7184a588c628827f0dba323449a893112421b4c3e3869f0daa0682066c02100d21f4c03680990042015c03487d3003a006c05283ef263e18349c692770dc22134262856b09fe432c93b844b00821b3c01481a90332248c8b8945b02b60d940fb406980ae0294014802107de186403482d3059e0b4415387c92336322c6128c172c4605dc13f88ca80d3112c05280410d9e015c010931f0c1a01a4066871d0e2e1c8c8a691690d360f1400e8041005206b40dc850108c6418c1fa806703ee) (ReplayFast.packedGroup 6 0x1d43c887bb0a965232111c8ff0f3907e69778fa683b33d0c3308f6d25de07620fbd19d1eb107ce12d886483df0dbc07e41e99b5219d477d41e5a91a47443db41df8bfa1fc430241dd887a47720ebd4a51ec106fe88790fa834357a48ee40ef8b5e0d0c5db40db81de036a034c67100d103b612980ec81df19c401181a1037e197c2a880211926325c1db81c11c26077407780212c76075c76a83c504b62d620eec0210382384c1db8c97192615440ee80ef848e01cc3c887bb01de522c76a41dd876e075c76a83c50242096c5a98a8509f61d445ab41d78e4645ec09893d30c62096435d92268383512c827935c837f19c40d08021037e197c2a88021126e3e720dfc65f1ea1068633880230042197c73d417fabba1d1437b842882ef0344a2440ef8af25302011c02301b719c406d40238cbe19c401180211ea24d8c76a40238ce2008c01081771d8603bc0108f5102fe0234691417f80423bf4099872304ae086c85285890c52480ca9441778ce200840bf80ef81de05da0bfc0210e46165402b41778ce200847a88f9d09760084aed8f9c804719c401180db804201a632f8fa28047197c338802119263d446d58023087a3b0c12b92350f163fb403480db1daa3bf406ed2350f163fb43c9877904ae06f413887c7047e01fc46a8e1281b710f40108efd04e2211c9178607282e384a034c0211ea23e74077893680af19c433681be807f0c0c1a3402380d2008c01f87230d42025c014802102fe08bc0a5818101ba100471490b317b900fe011809700d2036c010803f0d42015c1178bdd029610040c0828880af1a840108056807f008c04b802100d2036c0bb802904ce1c648e08b2502fe08bc2ff92cb007e466434a85d482ff008403486a5029505de01085890b4e1a9446f40db8052008406d80f9048e18e4117814b030205fc06e40f98d5a0fbc14540db8b4e407a034c097004201a4117817680d301a407c8097004206845ee840101b5069e30785d4834300840bbc6710cda3be47d493c11b4d03e60118723012e481c07c822f206d03e636480970052008c01080f90b4e0fbc0fb8625003a07040d391f681f31c7436d406980d206cc0d181ad0372008ca5881a120da4ff407c90f305ae4df499f40f9a0c64ff4010906721a203e40bb885481f3418c01090670c4e41642cc800d0de203f407c8ded153e221a0d0c0690046418c0d981b90042025c014906704ce0ef48ac90730342019c02d81d7238207e49d480da83af12044e08d450e9d0686011806904ce418c04b9159001e162420b40698042008c83381a100d106fe32f8fa88343025c014802300421ab40d085a7045e0fbc13395ed240e1ca40fb86f1003a10a40d3c17f08a9068631c802282ff42cc7144159a956408a0a5ceff1f624f046d64119825a54ba086c12d020103e60dc81a3035a040449488550ede1d7456e40ef9f3a150c7d140cda3d23e72034c5712ae1008e0119381048e008403480db019a03766d1817f1f2d036e338865f01b303bc7bd40698046169cad28097007f1004020842b005208bc0358bdd01b6478c7e8402380d200fc01181590206029621180dc80d301a406c8069004601ec01f8021012e0294123805780ae19bca5a8fc2814b010497586310c5a16a421380a50182077481c83f507f60c2c1a440d981b203360c08eff0cea36b2034c03f004201a419a897d0d961d14348867f0d1e1f0c22a8021066a58ecaee862903b607b43a587450d221d341d4944505ae25f404b80410f2d01a6034901f0452025a034c02100d2025a052c61106320c7416c8388807f033401f8023014903be6d586751df902960dc8097035a2c6c0109489014a2514111841e819b00fc0118021019a1d2caee8745058e19fc37b86dd012e008422a80a512fa10a2066c097007e008c0668097007e407c11440cd866a0296010861901b21a8408680579f6236b4a6b8efe807f008c01f809700ae569442c80210506010458d9489014a43cc1d282d7274a0fd49088fd4814b06e40d6804f038a434439b94e90372252c148894880af008c01f805710b2008458d858903c6471c05295ae819747e408040a5835a105c09280a480af025c0108023007e2c6c97586310b4616a402086cf2912068c0dc81ad10b2471c9d283fb00ce40e445a8057124e029653c896880af2514494866b023100fe010803f0d921b2c19a8c9b194e1964655403f8046015c04b803f014a0894ad2802100ce4e94ab38628814b00a4868802100d215c44b180410506091c065897b00d500fe0108057012e01a4014802303b6188c2d181e303d643442b889632b5e0d140208283014a10740139039019601ac18281ef007e033416b83a1037603e436b40cd90ce1b82065c1a929d225ba052c041014a019405c82d50742471c0dd83fb2072009c037813a81731614370806f0851029602093a500d60fd40d483f129d20cea034d01f2b4a293c4248029008207dc1e486db0dc60fec341891a80af008c01092eb0c62168c2d480970082015c7ea90a305d60fec11e80cc80af43442b88283007b0d945a982931671008e1338023007a015c9e9813325ca54a202bc2670c62162430c8097014a04346298675183500f601182670c6216a4010803d27a604cca94963b084e489c81f840500ae0eec04b822b03bd015e1338631080a))) (q (q (ReplayFast.packedGroup 6 0x24c406d3c10cb633ca3e7c0932c621f9a1a1c3650f9e1e9c1a147cf8f9e33823eccec71d5a46b475d4455a33a3e2220bcd2708230354816440d86ca103420885af1fea1152206c36500461034982878b1fda105c8ca8ff5004612d220bd195082d103620687a7085514b6093911d08cd0fce32a8d0e86cb25dc3ec852d07e60d943f8c7c919a90d963f3856f0fe235fc1b247f184ae1bfa3f3d3c119b51f6629687d88fbb4f0425a47d992ee1d32296c52d01260fc69e083f08a5b008c9e0845487e70fcc32d8ea10f4e335c296856f04ea095c32a8d350fb233f49c694c11a5e1fe499c8cce8fb304944968cf28f9f5094b3243f384ee196c1f947c99b9647523d7c4450041088e0a4822325451c860178721227d1eae16d85d117cd1ea647086d68f3b37cc02092388f2f2bf414d8b7a8eff05e4428476787fe56da3b2c5691ff51d663d38d088303451c7fd86b711f606023aac655094d1d3e32a86e08e9b197c2134181830214ca02ec05d28711d0e02e87aa8e6f017446c45e580ba1792389c05d2c491bee02e915c8df301747d446eb80ba39ea373c05d183119ce02e86728acf01742b346e180ba348236ac05d1df51b4e02e8f9e8d9f01747d246a980ba39da352c05d1a391a8e02e8d068d3b01747a7467780ba3d22338c05d1e9519be02e8f528cd701747a6466980ba3962330c05d18cd197602e8f508cb301747d1465380ba348a328c05d1f39193e02e8fb08c870174707463b80ba39f22d7c05d1ce9168602e8df68b2f01746f1458d80ba38422c2c05d1c25158602e8dda8abf0174706455380ba38522a3c05d1991151602e8e048a5b017468f44e580ba3e8226ec05d1cf1135e02e8faa896b017467644b180ba3bd224fc05d1ddd119e02e8ee088c3017477b445980ba3be222bc05d1dfd115602e8e3a889f017477e444b80ba3dea224c05d1d7110ce02e8f72885f017463f442d80ba3df2215c05d1a35109e02e8d24884b0174755441f80ba3b0220ec05d1d89105e02e8cde88230174716440d80ba3afa204c05d1b55101e02e8d5a867701746d2431b80ba3052178c05d196909de049802283f30e8c18d94b683031c44298405d830209dc02e840708024d6c2458409103e0bc20c0c1810cc2115c19d81f8881307e4178856108ae0084330811b02ba034c3c887bb032a0edc7b8440788ae07e401086610cde2322202c24d1e0d0fce9e08e4085e3115c0fc802105e212c21f8c65f1c8d0fbe55f806513d50f2623a84b487733d1401a8d94874b008c926427780ba115c04c407d84ee01f21c4c47710f10266011809887071b9c0e342f180ba115c011422b8cce08aa02ec66907060bc40c0805d1e850e0e22b802105e2060402e86611e890e06268842886ff196c68643438cb634a20a5d395113255c202ec457012e07e422b802105e21984775921922a220540a584570136115c17880210686206402e437b8efe3baa178c2f129790d969e08cea85e319841788457004222121a4ccb9278233c219dc02106750bc60c0845700421984178833b8ce23e5a178c45700420bc4330834923a90bc687783650cc20cec22b8343049a091c22b80210ce23c2c17887ae86cb115c04d86610676115c1a18457004219c4a5a8fc6869309346bc8433051a0a5c33b90208677198422b861923d24754126833a868f47a4695432788920c9a1a1c34302bd0d1621484c7090a1a0435d91f686871144036865700425664a4b4341820e51d219dcf0500423c1a108c6cb04210cc612881bd237e01ca193c8fb07e90c8e16d945c86234d843c7430d82ae5112185d1c107e64892182c5052ac21b3c8b443038d024132153c2c704b108fe81c849709a603fa0fcc4570ce208aa087c6fb021d07a6552862500c102e618c86fb01710766a2687a920c1052e3d78f62821f1bf421440f3845e482206cc25b049a3b42066d48520722452011c10f0ce2043c32f814b021e008c04680211ea236ac06c80cd271a131476a82831dfa09c43e380571c26169c117812f02ae03cc06ec12512dd03360a58021019903660a580211ea2036408780231d8600840468dab089248b412b8fa9246a10ac3c9848b0ef207649c68ed51dfa0374138952483b3008491a8791202e1e2c7f687930ef21e5412b8c91192a3e742aa8475212a16342cb8efd037a09c44e2823f234600043758411082611843f6807f09ca138c3f3830c81b3043c338810f0296023432f80d88297043c33881d90296043c7d6866d03f10766087867102963de40a5808d03d1052e333810f8296043c0ec8021054e4e3403d86a10cc2509c7b842a7811a0a9c3308dc0854f19847e090871ee107660a582a7030252ec0ec42a78cd2052e153808d0042052a06cc02101b10a9e0468faf0caa3ec415392ef0cca3eaa0f9c85f03e61e62175c47521090a9e7d78f7d1dfe18dc6d6410f811a0a9c115810f05d60c0c3308f70860708ac08783030cc23f1a181c22b085e151ca5a8459048e0bc640a95370e461a82175c2a70456043c17582f11b1e3d8c9e08ee485e319847da90871b690bae153822b021e0bac330919d1eb50bae84882a7811a08ac087814a85131f3c14e425986fa0dfc13382be845752941158f6e82ef0ebc0bb422b8cd208aa11ec1251e2908aea528f528453296c544850f151d089e8ee8ede844b) (ReplayFast.packedGroup 6 0x4ef4813809d10c62ca212eced90ad2034c13240eb823e02cc0758fc501a6152c1d540eb801a047c05980eb0a9633ec12e94271ec503ae0068ed901a60a7a031c00d023e01e414380eb07de04f414a806312dd0fbe92680652b6e033c08f80b30756152c2b18fc68757003476c829f82360a7c03a81490f2233ec3dd948c833f2acc14d8a72801b00340cf8351823e0686059807901a606820fdc481031a27aa0d0c7f9026e0254240818d07dd067e0cf800d023e02cc03c81a10236034c240818d13d60dac507828d0e9d068608f800d033e034c05980790902063451682930e9d067e059811f001a07ec06f8079050e067c2408063075602cc0c68351076e02cc7e08fcd03423c4a1d5c5630aae3f020cfc19f188a028c35941fb823e003408d80b303f6063420a80b31f8a3ed40d08f0a86a32c0c1488b7c83f7152c2ab8fb4831b11dc23d8f5a82eb033c0c6818680ff389c87e8fc6801b003408f80b303f6047c006811b01a601fc1d590fb0f221eec0c793870282217a006c07f249a047c05984cb0262137caec8c4502ea034c00641758262132c428400d89be04c426584d9064201e4a448175020223c4187835306ae0d441e382f9001a2d7450b89f11432286c34f8147179907ee71180a1204e3db203fc79910ba0edc08f815d0f163fb442f814103f60a4c03f485f8166389a42ec799023e02cc069811b02ba1e443dd9387031e0504713485b8282052470f4799a49a047c05984cb02621e641db843f1f8e214622181818ad206023ccc07901a6046c09889e7012a0194558418793f22bb40c38a62870719b47dc411f90a21e649238f5901a6047c98287910f764a747b740e788ee047c2ab80d3264a0e3c9828383097e1e440e287bb202e4a740ca80e709d5214e87d904f270d214603c8095248e1e6442888530cce3bb2429c557034121464288f3d0c6e3b8a428d2ef0cca3d5a40ad1472b5a1d923ccc6ff249a1e6492388150ad258747748eb123963d0a40ac799248e10fc7b044998ad2131424c93bc8f334934923881525de16743cc4815a48e56823ccc79924aa1e7631b8ee48f3310fc79f459d8ad20fc2128c24d138908fe1ff8df3009240e4947823e848b497495441bd84a206f43bc87a5053e091492481c687e7499466643f188064c9a14fd05100e901f685a85848067046c069855708ee4c14992838f0f161e3c3c8840f1fda1e943dd90170066071c0c8819509d6000403e829e8707216c08d80d30aae4c1499287930f1e1e4436a841309721de43d287bb04a206f40e38191249209120f9d019279102ce0f980b307e1088e6ee922d1c3902ce059811b00e2409c3c580012b0102ce3cc81f300f20e0c04a80b3088615a421887670446196c7a042238f3201e40f983830236025405984430ad210c4944886e816701e40f9879907e60e0c08d8223012a02cc08d8ee5125a472c7578f3f0b3a1e721c1c3830f3225dc0f98a7d1a12034c1118f55102a196c7ab4815888610c429e8f5d076e06543db91511dc6093403b480d89c201fa1f9c79912ee20341f9811b044619547b095b708060ffc40a480d870619547ac4383a60a1e2c3c78fed0f4a0e0a3eec477023e105606984148f3307cc9264287a8be0a1c16b90a88703110c1c0474f8506288237fc079012911f61db837e887f046c0ae8149071323fc3c8437f81ae155caf1434988f63cf21a1c4d309aa4e5c969427589160e2211ec9e908ba27b20f9c275137a07cc8ce8079047a1bfc0498348847b09d4011823c84f3008c35141f383e626f413c8277278233ba13cc279137a07ca13cc2790ade09dc0f9874f08f6423484487f9298211f213cc27703e608f64de87dc83e709e413b8079087e18cc40684e106fe07cc2088d0883e705e403c83430e9e169c31984e10ade231c6bf81f3241e1e643cd9151100e3fc411e93171e2907ce68281f319f10dfe319807904ee138421f841106fd203613b86ff12ee342a13cc27704f104a609492c48dff09d48f4827512ee1bfc9e0856d04ee20346bf8cef1e7233aa406c27710191d3e13a8277137a4f0432a8cf484eb09d413b843f2782104467446ff84ee21449e086ff263212d237fc2770dfe4f043a7825b2b5e4e34258474fa78209d421f884b09691bfe9e08275087e1bfc3a74851a782119a1c4c5570711213621a92b081db045c07643d38d220f4a423c50901b50e1e21183868233134c08c47af8f5e358241dc4d326fd0e7e1cf802090734c9c010482da0260082412c06f0ff104568a881148aef15dc315481f82f222221e9c68707a516ce22885b290331ebc90242798d4610fc208827908cd20567b392891e851f9e3d687248f9f553c7c647a7a0ce1d1437b84fe8eb3008c04b46ff9096097c36a431389aa0c4a2c5c58b07b110366e587e886cb3a049168e5a868710341b283430dfe4f043ac83cb08ea4c6404987a704ae48d432a90950f161e442c49017069212ec29f882d09c6181c380862919e91e9e3ac93190fcd1d669e08275087e024c74d8257109633a237fc6ff0f4e024c32f8d2c8dff197c7654343881a0d942b6834301261d649e086ff2632566c66d46ffa7823a7c12b87a70dfe35fc68b475984ea10fc3ac87cf04ae48d4425878b1fda35fc42f8d048f9f337498391948eb31d647564343881a024c1a187cf0f4e)) (q (ReplayFast.packedGroup 6 0x1062218569086237cc9d3804107fe0c9c249867f0d02174416a874702da4ef2061c013006601fc0a480b310b601e40b7810701a604746f98283018627cc2709027087e028470f40c38186311407082ff02f901fe0098033029201fc0d08443098a060203fc03300260034059807902de216c0ba80b310b6057408a818f031a13dc03f418f8166216c277807f80fe046c2b18a62831b0524280845b0166216c214811b112d04560ae8115029218a40c686bb11f637cc08d811c831b02cc42d96052ac205fc0c6807e82bb02cc42d95dd02ba07ec03f8723031b046c534875114cd05d66e78481031a297a0a4c0b300fa19720a0c27f073d03aeb19860480d71ad42c085b080cf146c29486d680cb05ec4ef817514b9004e03c800d01d600cc09b8dcf02920194009809480b7018403d40138042183420192ef00b6019c31490b31ffe1ab416282310c0216fc2108013001601aa033c021088a183402fc5a5207a07d436f405b8042111420183f10c1a2fac45684290c2a164429185190c9216fc0338141201618143be805f00b608bc9da897f0f62156c42041418c1a00842228beb20b2189c83c80c529c5019e010844507e218345f5862920f20b4c16282cf031e03841e0884112fd019637f81bd001a00cc0a48e4301d6373c09b80652016050441c877d00ce0c542f18e21104e3ef20a0c00d01d600cc09b8dcf029201e47218065201606f42408021088a183422e877d115a10a429185190a3a0e7c6ef86491be6174c1c6826704fe41fc16b82c707aa038424e897f02820edc71041bd801a01e401981491c8603ac6e781370c1a18a404a806589020084222860d037a20e475880650b5a1b5c29495f7085106f6222845d115a10a429185190c9237cc1c2414981d612040068021088a01e42ba8149037a10c404a41bd801a03ac2ba883900f200cc0b78dcf026e0084222860d1c8606f4758806500ce051c24e85e32b9906f603c803302de373c09b80df048a12720a4c00d01d615d441c8021088a183431481bd086205220dec00d0c1a008431492e101d615d441c80790902390c0de809503da078c0ed8eb100ca088c3d442518b4e189c9108aa48293037c03c803302de03ac2408dcf026e003401084450c1a17d42f58251093a19342078141029209bc3908ccc84a301e4019816f090217d424e814102920f9c9578e16848b05040a483f31c2d088e03c803302de373c09b889711360f9c9ee95cc837b01e4019816f01d6373c09b800d0042111430688cf0852225c0a0814904460f9a0a3c5ad10264b7a075c0eb0dfd047e1fe82e281e30084222860d0852208c1c384f329b620e2075c00d004200cc075859d0fa615a485880f1026a0f147fd88150c722104195897303122202078c0210c1a1c8c9e992730c52099c07840eb801a18340108445006603ac09a8147078a210408f8429037a0fc441192e1102e18a20dec4c7092a132401084450c1a390c031862909de13cc45b883880c7018c2d64147826a1834010844517d637cc9d38eb12b2217241e28841023e10a4411834523ee131c05292211fa22e4208fc825115103ae03c803302de003401084450c1a1864190872327a6012c07583f10806047c278835f06d60dc4214899311a2256c4b589430d4e05040a383b70e29047e006802100f2012c0758403088a0fc430687230c522fac0c7933b023e10a20c7c2a3054a0b14167889d06f9047e41288ac81d718349e9826700421c8c3148445122d018e3a4838705aa40ea025c60d27a6099c01087230c524bbc6f983ff274e012c75885c90b621a0c974849717620e7a019c063016600cc07592471eb6499468840eb8166018c019800d01d601bc08a83810ad2530408d88571a22429c790802f04a6450208ac0b3248e3d8c4d08d1081d70034059865d0ca64a448bf95230ca21e0409081150e4656ba019c00d00c603ac08f806f0166063c26883810c0e09147ad8c7514fa429c2ab930501a600cc3c981bd0f1d091603180eb0166046c0c6908c831f02cc0c78f5b0fba3d8a0c7c0b30236063420a8fb5259e409c3c9878b000a00043bc8fed04a23c2a08fc0b30cba455c328411d816601e4069811d1ec60ee492f411d816611ec93f84151f1503ae0758063023e05743b380b3023a063c77591cb1e89063e08e885682bb02cc0c78f631e16409c0ae8253000a00043c9878b0ef23fb44e2418f887a052403c80d3023a21d492f87b70f6a00043d18fed24b6203208fc321016619742d5885681d7018c075841b0166047c2208443087e3d8c93f8f8a823f02cc32e927f087e112c4da865881d7018c00680b301d6047c2b494c1248e3c8208fc06301d602cc03c843f19f63d8c098811b249608fc7c540eb8166491c32e40638dfe0034306802100de111421484cb09721f8cabc8063248e3d52031c00d0042046c069843d0292152cadc82450f6a203c20a8515062e0d22006c079012a018c1a8811f249a003403180eb1db202cc08d8135228e11c412e80750f221eeca468563098a063a12ecdf119fe034c87d878f0f4a41820fdcdf121fa33ea031c00d023e02cc031825d052a04f406981fa84bb02cc006811f249a018c0758ed909a209742b1818f8886046c03d83af00ea1e443dd856901a6063c09f8533102a3dc408d80750f221eec069818f027e) (q (ReplayFast.packedGroup 6 0x91c90e806080b700d407880f503aa19b47ae8ecb23fe34b201ac0f1005e008430680f500b6047c2d3900b048e018421c8035028209c48e1879b100e1f7c20b41419dc645e467740619e7a0d24844405b80f2003401780f101ea016c3068021088a2fac72181d502e6018441c81af03562c3c557938304124b7c0a041ab8c4e416434987ad02a237b4456406181e201e4006802f01ea016c72181d502e641b42408021088a183420581ab03b622cc1f4806120da07b46f685e30bb6408c22e933e83db111403787ad20960f6c22e86d72046067417a41db8c1a008422280790b1241642d486930f5a0f4c376813b1bda031483287be83ab3d5c4de8d2882e700bc0788079001a03d402d8021088a1834133900b03ce2fac24181510b121fe433687be823b008422283d680c3117430f405b838a1834010844517d64b8431482670b4e16a42d181ed03d6076c0f1901f019a10a402d8839037206bc0d2806123f20aa408e40618c5e37b4030961f1e5504768fc82a501f9016e02d840a819b01bc09d862f1bda231445388c1114627643b1957c80b710a406684d50dfa1bdc09d8ded018a0cd402d40f5805e047401040cd97d610a406688b307da009c3d881d481e300bc01084450c1a003403c8ae7043a03c407a891f0e2e09a480585eb02e61eba07ac60d00420874222809315ce102c07a871d004211143068269201601ac2d888b30d2a06aa07ac0210c1a087448f40f1801a00bc3068021088a024c573856f00f203c40d480f507fa169c314871709fa13d4111882d0016089c36b849b05ae0b6c3a4814081eb00bc0108445001a03c40d4809315ce15bc306840b1c8603d438b84fd09861b5a0b9d06b0e9103d60178e43001a00842228ae70126102c07881ad020e183408a821d0c5e15bc9708629048e07ac0fd817300f603d449d91bd2b8d07ee97080210c1a18a40f6844517d610a4052838707da1ec2078c02f004211143068115001a08740498ae70ade01e40fd87170a9a03c42d3900b048e088c005801d27aa11c41139031046201ea111c60d004211145f5842910320e1c26384f305a60fdc2f7933e81e301e40178021088a183408a800d043a07ec38b854d01262b9c2b7840b1c864c7c11186a100f603c49ea8471046303d48448e031fd23d9207accf719a603d469940f18c1a00842228beb01e24532111ce430816088c81880f187ee03c20fdc56f29de18a40fd8506844f482c33142238c1a00842228beb1c86088c81880a50851088e3068021088a2fac2058e43263e40c48a6421d8ade5064391813317ea53ba0fdc4c7282107de97f858c83bb049c23b9303230d06f634194f28343008c352418f801a09dc8e2418184aa12d2017c1750302063c687804b001a00bc2b68ee904e256849a48f43087210420c7c18f030205d4025800d005e15b49a4879f04c2341431b8ce8831f0604ad0402f830200bc0c781a11ec1063e0de818f0fbe4c2440241bd9e8610f401a87df10161e849dd41a18f3a3cfa0c7c43d044d00be0c0804b031e00bc427802d034207dc7b041a1a5de06f486380791eaa097c21e8239109500be08e81a11a1a3d9c7af8f57005e0cf477341a1823a068408e81dc8343343c0d08f6083bb05bc0decd0b036f4674684418f8302012c006856f01264d240c78d0f1ec23d9c0d0c22127661e0a0c7c04b001a15bc9a480930302063c0b78ee703ba3d7a0c7cd0b03ba33a20c0c9bd0301063634191a0830305d4a59958719e905f66f6896e82eb012c08ec0930019012e025811d0d3a0c4487d411d937a012e00680230dc20034a598278801b02cc006804b023905be87d8221036d05b610e90a482bb035466c404b801a01e4025815d1cbe05b4977809482db38dc33a8e5682bb05bc025c079012a0574025800d081a3a04977817482bb057403c80950bae47a4926804b001a38f40ba83651b9609c49158eb11c5e162480582671c9a1f1c2e687e30ae9057603c8095009600340ae816d25de05d423a800d0b1505d671e86751cd105b674786671d250576006840d009600343328e8282a301bc1a188368293199c732404b81660034025811d823a398a025c0790096025208ac06f099610a2025c00d00f204542e6924d088a052402584310b3a4bbc29e815d0c1a00340a885cc8097052408a924d001a012c2b48eb11c8605d40b68e5e82eb1f4c2b4860d26523ce41e290311ce5012e006804b1cbe05be006816d8cda3992025c60d088a00342e6804b02a3372c2399329243a1e2c73593691c95012e03c816f088a18345f5800d07fe37cc9d3804b2b2217246e5922b0b12402c8fb862912ce23440a8895a8293045492681490b3a4bbc00685cd02da003471f870d1c7105b6239878b1fda09c433a922f1cd5057672e83e704c6395a0a4c00d023a39843328e5e823b00343e4411589964934222806f0852183408a85691d62047208ad24d0996111403784290c1a01e408a811d801a372c8ea8e371cc218dc72b41158996111403784290c1a08fc1ff93a7026219041368ed9078a030e5a68293166d028632483e926d501fe1c9839e8083239414b89088067183480583770c51004e01084450c1a051c2358916801b1bfc006803300fe04dc09a8723020e004c03c8149018649cc02080b3022a02847f790271e890456700924b1c0d) (ReplayFast.packedGroup 6 0x16c06687f9062a031405040cda9c6183411b93e3263e0de43ed8420818b25bc3228a788143403c7b5405b803600d4006802f004215b42c4805a80c3162400d8481001a00bc01a8021012615b43f192e1229e018426d87f905364d9a030c01b001a00bc01a80210ada016e3f187f9062a1efa00dc035001a00bc30680210ada56d4049840b009a1cfc2228beb00f21dec10e801b00b6402c31482690e3a4c7c030819909fa45c42c983e90d360b444594061801a00bc02fc60d004208743bd856d102a45c40d1819d206253a4195405b801a00bc3068021043a00d43bd856d00b606a40cc81ad22e240c412786a124e6189c01f405b805e008430680350ef600343f1881522e206740aa404d8ada111432480a107d2120436b819d0e7100d6017860d00f2018401a804d00b623e4314405b8042183408f844500bd013601084450c1a0e7c3d78ddf0bd218a45d98ffe806b0034017802100c2024c306803509b211140bc8079018a016c41c81b90a7a06bc0d2804d201618a41238701024e22b421484b9203501364ea80210c1a047c2228beb0c32169c2d2859f00560334026862725be411c1639544809b27540759145009a0b1c8fc82591bd903ae08087f8819b033432285ed12dd016e06289d5001a00bc01080610126183408f803509b2120403c80eb01e20084222860d00b606a445986d7265e577c07ac033027503c603c800d005e00d403080c5035e03ae010860d023e1364240844501d6582c31a8691039e125403787f92be903ae01080930c1a047c240844508ba016c459932f0c524b7c2a082d7058e56f2066c9d5070e41ac21492df118a229c46087f31151031601780210c1a111403c80c5005e003406680f101e9033601780210c1a018408f80cd0c5200d426c8079001a0e7c2228ddf01c641b424a900b090203c441c81b5034a03aa078c02f0042033480580610c1a091c08f8035005e0084222860d08ba3c5cab887ce81d703aca7480bb81761d7c3ab8ba881d700bc01084450c1a03ac24e40e380421834314900b012611fc83e827f05ae0b1cae180e30c0a117446940cd80c200bc3d780210c1a047c01a84d9088a00342d385eb107206940d781b5019a09a4970906d20b2125437887ad0de6040417340cd805e01843d785eb001a20e40d781b9004216942d3860d088a377c1cf8079019a417413f40eb95923c5c56088910a223e32066c627281e0a9c13f4061806a13640178021088a18347218061019a402c31480eb25be187416a82c720d60e9c2e9838d04ce00cc11a812712dd03ae01780210c1a00d426c8e4300c20334314900b088a003403c839f1bbe56fc1c6826720fe024c20581c91e2e1152066c021088a183448b80130b5a204c0a381c5039e4b840f581e3019901860178e43006a136424080210c1a0034049806101d618a496f82d7058e038c078803320da0462078c02f0c1a0084222806101d618a496f82d7001a024c16380e30c3a15047218035037614f409380f081d70184006802f0042024c721803509b21204306844517d605cc97086ed25be150430e86b505ae0b3c163906b2706038c2e4806b0d36079c0a881412c8e03aa0b9c061001a00bc01080931c8600d426c8481088a18348a781ab02fa076c09d806f0852073c269817283b700bc01a84d900c200340108093229e390c0d5817d09021114306826727da1d2416b82c720d6038c2e485b10d0604620d5c62700421114306960b0c6a4fb40e78de5038a099c066417d9c8606ac13486270c1a00842228beb038a4c7c2d481eb019a10a40e782cf074e47e40be41ab8c4e2754133837d27da1af415f82c70e9105ce16b82c701c604660d7933e80c3018401a84d9023241b401781732016183401084451bbe0e7c00680931c86120403c826904fe0b5c1639383092e038ca0293550dae11741fa411980c200bc1cf8173201625343068021088a19242e48ddf001a024c721803509b22fac03c80330e3e1c6483e827f05ae0b3c163869b01c60464469853d0ffe03c20b9c061005e183401084450c92377c1cf800d0126390c01a84d917d601e4313806b03ce120c0a881ab027603140b941ab80c200bc01a8021088a183400680790e32076c2a681aa83b700bc3068021088a2fac030864900d6189c006809303ce120c38c93971bbe0e7c721803509b2120403c837504fe0b5c163938301c603ae0f8882d08d203aa0d5c60d004211145f5864900d6189c04981e7090605446ef839f1c8605ce83e827f05ae0b1c0718141837614f43fc80f189b2120415e88e308510186017860d0042111432485c91c8600d426c807925c20184078826881eb06bc41c40f1805e00843068629088a19242e48079006a136472180610b621af43418ddf073e1204006940f018a09fc1be82d7058e125c6f980e301d706bc36b40618042183431492e1088a377c1cf8beb038a16a40f581e304ce0334a0780c504fe10a419a82cf23f253a415b807a80b70b6ca559466806b00bc01084450c1a00340788481006a016c08f809301ea018480580eb1e2e4b7c16b82c720d61f6412b849b0bd63ffc5ad40eb9e7a26f468b406181ea03c401780210c1a016c08f800d012600d42408445048e189c0308f1725be0b5c16395c309363ffc07180ea81eb03c401780210c1a016c08f844525c2))))) (q (q (q (ReplayFast.packedGroup 6 0x363a08fc00d1b1104660068d92813f00346df8d631b6e04642a587230efd012600695b70cb6195432f8dbb1b7e36dc21d800d1b2e56dc6db80931ac614f4024810700e2027c3c88d4f0f7604c4a46807a809300346cb8c1f183a024c6b1804919a21c8c03d83c5108204845584049801a024c6b195b7001a36dc29e80d3105e42846d18d4f088237cc02491b88233106c20c92eb048e07fa07ac0f50232023c006863300510466006865f1b6503d668491d5049a33ba079c4290bb214c4078c4cf0dea10a2075c49f0b361512073d2cf209e064a012c02527fe0aec49740b78046194a050c00d1b71027e2a5814300e21e2c3c8880f0f76511c93c908c8053001c19d86e70636102423b81270052101c2ab80d3260a467499281d9071e1e2c3c78791097a12fc3d287bb202e071c0c8819509d60014000809f0716053c1da86a70f661f5c16187ed0bca20a410b85bb040500a619d812708ee008c17880d50141001e00380290b5e046c42b867680c3096c8734029800e0184014809b01e200ec07380b721f646743c9878f0cb2113c3bc87a510fa071c1378005254102de003802901e2018432a80e680c300a4078855700c252642c24061805203c432a855729321632014c09b00760464091855701d655e420984bb0982047c014865d089e16149829027049a21f43c9800504de469a014c1190052455c32d866a805303ac08c8557024655e425d809b023e114438984b901e601b405b82670052018411785a727d224340b4857b280214dc94c8210816f03ac08c8557024655e425d809b023e1304209840f00e21e4c42180f50252050493e80b68283127c4968448825300ec43e826f080231642db863d0e6215ec14740f581ea165a08fc4810ae619642308671049a24b423d841f04ce2d9a08cc40d0cd103d6496856081e71984a16927d085d03c63aa86ea81d756bc12d86fb00ea1e443dd80eb2a5619a2075c5572919001e003867708f6422412684b081c71de4ac440cd80da082a003c023000e194c062c0d508ee049c050d0ab2609001e0508023000e09e423b8127096a09348424007818a14b43058273000e093490c87930f1e1de43fd8243231a0c1c1d68670818b4bfc8f485a0816f10944968466814356bc050825b0b5601dc3c787fb22fa19da050d5af0256028488e865c816711c46f440a1ab5e0284ad7825b0fd209e2050c12b04b601cc88e87930f1e119c3bc87a508ee4004002812880f309cc3e34067843642dc3de92b2800f093421d84bb1022486400391d880c3169c079405f8b864cc43d7405b80421a72020c3f9201500ce9678472803716fc8fc400d808258c4020800d137a006c059837b1d69003600d80b300f2016c7ad84e1031e00342b780410066006c059804d1e42096c09291bd00ee3da43c58d7f1fda3fcc7a2405b937a010602d801b016601048f48d1080b7016c00d80b300823444a5f8ce280b7006c059805b1eb611ec202908880b7063c019801b001a02cc02680411a224d8c680404d8ade1c8c1338c2d0266527ca7792e50b1d012e2b695b48083003404983a4806b1c140ee403382ea02cc00d8033006a010468840358166006c4de83468067006c059804b02ea00d47b680331e8a43ec3c58ff929ba1f7c7b1403382ea02cc00d804b006a00cc6884035a96602cc00d8034808358c47ad40338882003457383fd006500d64de8d388067006c0598f6d02de3da2017c041005e0a6446d402f8536010200dc02f00421114306800d00f200d42b695b50036390c2f785f50c5207d47ff401b805e008400680350ada56d404987e3088a1834059801b009a041c0d481ad00b6120409d847f006616242f585f90f5e019c21490310b6a4904689821b1d6d016e01081ad033206a42eb856d0a12183430c817909b21dec10e917120621a8402d862909fa253c2b38835108a19ca02dc5a7049e09a401f404d801a00bc01a801b004215b46bf95b5088a18340268635034606cc02d84810dae017c2e2932f201618a41b683c120da43fa02fc02f00421f8c222860d0f5e019c030842880b720548b8404d805e00d43f187f9001a00bc01a80790036017c240804d0042024c2b695b5088a183418a805b019a52ac05085f311650286a48896e80b701e4006802f006a006c010856d1afe1f8c222860d073e377c78b80e31f0e0ad470480b71e8d013601080930ada56d4222860d0bd61ebc326906b009a120406694ab04fd0136010856d2b6a17ac3d7860d0ef608741768ffb2062094403d401b805e00d43f1801b00b603d401780210c1a016c314900b0036120400680350ada56d4049840b009a1f8c05081b306da019c6f682bd24750286017805b0036120401a800d0c1a00842b695b50126102c02687e3014203340ac87f9062a178c06240cd837614bc36b40c5a3d23daa050c02f00b6402c123801b001a00d401080930ada1f8c0ea87f9062a46f4696405b8036120401a800d005e1834010856d2b6a024c205804d0e7e01e42228beb0b12016c08381a9035a019c36b923b091e0fa4818864d11661efc05082d1040e4e5c2da94250fdd016e00d8481006a0034017860d004215b4ada8093081601343f1805b0366019c91d80618ff20af202dc589003600d4006802f0c1a00842b695b50126102c026873f0fc6018431386b520b2) (ReplayFast.packedGroup 6 0x22a48349076805f001c006824a803b001c00681af0fa6197c0f14011a28e118c79b400d815e4e34075830d0886001c0378143001a1f4c32b81e5045613a410e874706120e74008400d80de02bc9c68007001a01ec115824d00164f54238908903b9002e2b58839003a002c9c680af035a40c40be920b091217d482d802e801b02bc003938d01d60c341298157001a42ec1848117035a01dc4ab878b052652e20abc0af000e4e34075830d00de055c12983b102be4f5485d8471211208920afc56b10720074005938d015e06b4818890902fa17d4113826882af079410e83b121760c2484d8956828701bc057938d01d60c3400393bd02c2050c03f822b03ca08741d890bb0612066c4ab414380de02bc9c680eb061a15ac26280070fa6079411584e9043a0c2408b8011035a576455540eb88860bb405c83a1277901be9c680af088618cc0378657028603ac17681f902ae4ef20a1d38d0cbe01ea075c30d000e197c03c800c802315ac0088b490eea2d1a008c30d015e110c32b856b098a03cc214938d04d2188c31295b5283e1d941f58199277a48f43a38011058e24f48b381fc80df4e34003865f00de003403c807a815f001c3ac408d812607ea003c0910586023426c8006811b057c36582ef05861144036808d008e4d343a386910cfe1a3c01487c304850236161815f0746023405780b702861a8ca5794a50a8e4e3425a80792b5d02be161831104861ddc24582c302be0e8ca57938d2b5e096c3fc80770f261e2c3c787791ff242dc3fd80eb0c9e112c2c2865d089e0ec49b283d9061202bc1a540eba83a03aa188c6d305e3197c328415f8586057c01442ef85860b3c349874702be024401441f7804208fc17781f70cce0bc217ac6ad0e490bc636992ff0aa50bbe3c6843285cf191c29d42c3812201d215fc17906420ebc1e289fe857b0e5c1aa80b882bb013c06b815c83830af40e08e8c857b491c7b241c18d9e02440e042a98ba6192a011c427000a008c31d425184a21db43b08b328393111c03684230ab203c429d41b78ff2215c0b641ab835619b40c9416d857a342c0db82bf056e0aa468881c9101218346008bff0e5e1c8c6868629014a05b467442bf857a342c35181c919f202443f8807d824201f215ec2b5056f344c3338d0e856b0aa468881c90fc6202466384b9056a33e412d88dd19d10ad635181c901221fc41548d1100da1f4c6848ce90aae0aa468881c900da1f4c68486a301221fc43f18cc70c1a111c32b8c0117fe447c3c89017286a1c040c192e10c523434133816d8b1205b466e42a98cbe344a0c1c59103050a9e9c9824700e6530c3c784232a090a965b68094854704c405c429f898a15a4a61401b8fc61c7c00d811c806f00dc8c64287888e01b40bf4283a2a600ca13fc24d032909e6009900a84e3024c0e44265809e037a131c3a7039d0986228865684bb4fcc18f83a10115096632f8f3281eb03d46954255a84a2be414c8b0484a32c243a98b068497197c0d742458d6e1f9a0bed03f0c7249ca01cc50106de13fa01bc48d086a11d429f84bb0fee1ff47fc880f103a405c47a83df109a144c25983c909c6000401b8039072a1b9434f82ef079a0f3c3f0857f0cf5053e32a81d4813b11dc0c84005800a01d60108242800b05f4ad780290496001402d94a5298214f408d80d300e2409c3c8809d0f76053a002c7f900ea0914002424b80ea0014083824588e2423402d423f84be093436a417d847e016ca5280210ca612d4125812102fa01c2121d4a500b508fe12d8121000a11c411f424180da21aa11fd08500b5034606888e680b7016c32e865f0cdd016e337866700b503b6290935680eb05e404d4005800a0084a52869d04be008c33480ed00ea1e443dd80d3270e19ba006c00d1a9d08e60068cbc846b003465f4231801a36c2117c00d1b4108ae0068d84844b00346a14223801a350210ec00d1a99085e0068d6e842300346b8420b801a35d2101c00d196507fe0068d9a83f7003465b41f5801a32ba0f8c00d17f907b60068d6483d700346d741e7801a36ca0f2c00d1b81078e0068d7883bb00346be41db801a35720ecc00d1b2d07560068d948393003465841c7801a32e20e0c00d1b6d06ee0068dbc835f00346bd41ab801a32ea0d4c00d1b2106760068dbe832b00346bb4193801a33020c8c00d1b19063e006833a830300345fd40ed800a0084a528023023619a203ec25b04490016002844f0cbe115a002c02900460604375865d294a0014ad7917b00f90016014818f098a02640c0865d00da1144214860700461bac12680730f163fac3c98779007603b42c2887d04de0014120418f80460604375864f005219640c885512b5e04840c74181849a008c32f863b030219ba0c8c65d0cb2193ca5281c122f616120c7c24d03c90606039817d8f261de48008005800a409a076c09900461bac07687c7290604fc13794010cb100a6006802882eb05d45088b6f095e2d920bac175141e12a45b441758946128450b417389ae196c327405780ae00843368667119905be149829b13f9056626e865b0dd50556194832f1445053e94588f080cf019c3c741478c3208aa0a1c00d005210ac21380210dc21c142aa818103b9027e00680210051012607a800d0092117c04995b70caa197c04f8d96828300346ab4129801a)) (q (ReplayFast.packedGroup 6 0x396c732847716c102d600084d101da059c228853b03920e8ca1840318002011c0188c58813b11ec23b8e5a813301240008007016a023c04c811f0186059c268827d08a203b40e480c7020a02e4aaa814101be0d6c1af8321057a0274323828f0c2609ec3198509010611740948a191412282c50d86a70ed61cd4172886d0faa0acc0e28049038600ac013414181ae00da094c2991455047e024800109a2047c62c845d0c8e0a3a08fc001008e213c01840c38092000404c816709a2030c06381052aaa02d408c808f000e04f41af8dcb0c8e0a3c22e80df006e035450640c38092000404c84d102ce114417340998002059c228808b002a555405a8119000e04f400084512866059c04580152aaa0af408380b5005a005c004808f0fc613448729377000e0c3c1af80df1dba02640618b5d277e0c94a508215006e464406a80368187000405a816708a24ae422e943301160054aaa82bd01850266000816726ee114426890e528660c3c76e80b501160054aaa835f01da184c15e8045002e00247ed87e301320a3c22e864b0ba64efc5ae80c2813300040b384510116010c7ed90ed0d06422c9bb84d121ca50cc1878edd002a55541b1835f016a0af4083802d002e002408c808f0fc6001c28f8099277e2d740c6811f02523a0c88e8e608253037c01b80d51429047e06f803701ae047a04cc0370db602649358dca823f284c4f8818514150466024800109a24ddc0b384510ad24ef43bd92b91066191c30994330546003205ac7e3048502761b191f28133037c01f4097800e024ea4d85cc812300040248451098a15a4871871b091e03ca032c0650f9201b6048800080cb0084a52404d800e1f22025c08f000101260368000803b086c025400b80ca05ec0c38189031627d2000c01d0002002c0038180803b00740058127000e44740a0401d8246447498280d30f221cb40ec400b801647a4005800108f60f6440087952432082a005c001032204a429f84bb0002027499040018016000404b804d025205042b7801d1afe047c0498803006d0076026809700160504049804d0352025c00581410ade007408c8099006e012430691bd048e096c9e981dc8093013402440998ff20494a6081dc803b01340a7800b009a097c04b81410ade02642eb8093264e007401b4099812e024c0d481bf006d013602691d504be09fa026d1d5049a095c12d800b02da025c10b804d03d9002e923800a812b0ecc88b40498352196c0ea400b81a6046c03887910f764e1c0ec4001800e0264000800b0232025404b856907e20652005c00102c2026404b85690fa620e400380d303b2158c9b6888a8003002c0278099012e13640ea800108060122000c099035205840ea800b012e066c1ff811f01a6046c04b8569098a110c0ce80770f161e3c3c88ff90f4a1eec2dc91810916000429980b5027e49e20cec24d0421066eadb8096832b19940d44161813214240b04099800e491c0b640978132025a0c9c33512fa073a0b6c47b02d9063e28094430a0d06060ed92470321027623d809c82fb1a54340848482db162c0a041618282001c094403782da11ec01b415f84260dcc5c84037a11200dc126825f19e9055e33f95408287059c44940f5820a00549a6408d821e0c7a037c70904b601ba03fc1672b0a0a3a01bc07f006e1d34329407f806e0082037c55d024607cc273405f8f5a1f3201bc02f00de02440d5402f806e0ff4017860d00be0b8a017c02f0122064c32f8234805f00dc1fe809526b601fc01787f118b2171c2e080f5027e046c046838900e103d681c95911fb64a64a2b84970d064a7c0db402f806e35fc1fe80070ad2025407a804718b200bc2e38fdb06b20a04a2b803707fa001c04a935b091e01fc0368261059e41e42208d7f0a3210a491382c70c0e011c0178fdb04de147c0938c590ad2055cae1860502da11d40a14157800e1fc40b69565036e1c042ca9582828717c43569167033e2d8409e8cf70662165467240ed80da111c21440af8c1a069a050c139156101fe16f82cd05b20b7434686c92a2258242d38232806f01fc01b806e811b02346984037800e02442b781c7030207c4101816d006e07ea03fc06f000e02440e3818103e2080c0b6803703f60a9c391807e80df01bc0b6408d8cbe34ca03fd36303e901be92387f0809751ec8c6403180da0e04ac6887c805f001c22e80ec80170254003c031015e00bc00380930569001e0038031001602bc2b680d5260a47c43c7811f216e35fc8aa81a8806347a4005402f806200bc0058127000e097c057800b009606a48de82708097097c175402f800e00bc0054031800e002c018802f823200bc88e40318bae02bc003825f0096024c018801d056d012eacf800a8063012c057402f824e002a00ec1a907fa1e3408f4011824a46f2005c0070016063c0f3820b0ada00440468191049a18640c780730f161e3c7fc90b70cda07ac6bf81ff211200c48f691eb26ca48ac23c947f04321e12008c007001608c433381e68017002c0038667002211ec0ec40118cce097c84481d8801b131422190e30021002e003800b033a003432f81ba801b001c005819d015e001c0ca824d0ad619b40508093269208e43c6822e801702bc2b584c5000e4e34075830d001a06bc11182170762045c00e802f03c60ac4005807f1172) (q (ReplayFast.packedGroup 6 0x134130806d018630dc1898e89049617340328e8b062e03b426484c7022e230c71896671c7d045e03683131d12092c0328e8b0b9a372c67d811700ee1e4c3bc859b1c7d0c5e6e58423298638fc39182731175092e109824b1d150c4e032806d0caa3a2a169c6671d1109862b4806d04c2019474542618ad2092e32f81c0848301b42c54223887609020f5c23f23a9050e03987e929ee1e2a070c5551995010602081e6818701b411181eb0186025c61840c3844607ac162806d05a6038412995c90252030c1fe924718c230848a5810b0f0245441f080768187035c34282d1058a1a64169823b0dba491c6368221018657c40a1422381c201b412982c505a657243498685059e1a643a486df078e55c41118c3903824cfc06b854b08e228bc14c908881c3094c070806d059e15a43498749058a0b4cae483c70d0a1b7c1258c3901aa0982125c0e100da0b3c2b486930e920b1416995c9078e1a1436f959101ae09840e0919704963212130c45d04c1088e16282d32b920b3c1e386850dbe30c463c80d7076e28d43ab8a3081c30384083806d04a6088c8468c6918620dfc1db8c7881c301b4070422388f611dc63440e184a60b4c1628b3b044611ec07080d518ae27aa111c2c505a62cec0708c6914fa0354aa8411382260e6c1114311832a0bd2187ce89220e39ba11fc23f04a608fc3cf917d10021e240368dcb052e448a087c10f04690c3689b85f925e50c2673086551cc50c1632285fc85df400c72b42e78be20b9a175c79705220a4c58042e784120c0411d42e588ba55c20e1c02b03850b8e505829b13f50b0e003809a857b07ec312800e856f2bec2558af6854b0becae4404f82ce0a92015c04f0055026e027809a8477013c11d4233809e08ca11bc04f046d00de200803684ef09dc01b403b807600da0fbc1f70051057e0af826c80c7106403142b5830e245a0a8c62702a10ace023830485633cbc0e6401b8036079a006c5690019044e16a8112849309243e5407f800e01fa157c16109310a9600395828097012c152416d82da1eaa06fc0df20cd04360a9810c8553061c32642a3830e1922017c04b005d03c60bd80f08343001c0d0428f82a60c4a146c17b21c50a1e0c38bea84ff059c97b427d835e321a13dc00702ce173213ac04702da0fea0abc157258e1212138c005094d098e2ba957084c328ac521875b147d09768fc80f484a7012c01b424b88ba06ea0cdc3fd03350916010823e848301cc844878b0f1e3fe485b9480847b05a429a405184ae014492740498092251a000c2870001043e024810e811b012404642398092098a0e4c1c9000103b60768000846b0974000407f80fe00020c1c049030508c6120800080bf012402f422f8092098400040f1809203c2115d5550001089e02487e6819b0334000422590fa00020a5c14b000105fe024817e84475144000421d855e000210cc9710001085e39780008427240c0004211809210820e7c049039d082e2d9800084070a3c00041ff809245320fdc049106d07e6024883083eb3b7400041f3809220aa0f8c049104507be024859083db012441041eba6ee000205ec0490179079e404800083cb564c00041e3a57200020eec0490a45076e62c800083b332a400041d5a3fa00020e3c0490fa5070e9d68000837f52bc000416982d200020ddd35b000106de93d8000835f50b400041ada91e00020b1c163000106aea1f8000835350cc00041a79fb600020cfd34d00010676024864683374e74000419580921eb20c8c04923ed06368e4800082cb059400041899fbe0002045c08b0001020e0418000808b01140004043808600020c3c4530001061602484288303012439d403b80760002013c049004d059e0b3800082d705ac000415382a60002040c081000102160428000810f021c000417b88a200020b6c44d00010226044800082c3111c0004047808e00020a7c0490489050e5008a07094a280a089c399073a044c31a4141a01618341b6862882532db400040f3800201242238569098a03ca04ac0d70ac6025208fc5652c222f5a089c613055104167578e2b0aa23ada07ac113000103a6165926e81bf00042688167074603d414240d381a62f943ab8be081a71d443b18be28187030c50285dd140d030e2ef85e714ad023e1ab81ee806b09ac5ae8a6a8033001c06180191cb6000406180d3011e00dc038878f08ee03544304019800e006401a8137009600dc0918557000e013c06b80df047900d600c92cf0f1e206c04c8275016900c6000809916da00d4000816718b200c47ed85c728ad034e0038a7c8033006404c80c31eb6197c7ae40198002023c0038dcf026e034c061803701be27a422e89ed090227ac25589ef01d20ff42fd8f3d13c2452c14b801881d33d5c01b91bd04420a6414689e113ce4edc4f240c3a48e013201ac001013202d428f853d0902122c26880ed011e001c06f803702ce050c97b9583020a0c8400a80c710fa00c4061952d0002059c97b810701d2001c284811f1cc2396c732825f0069047e24080d7023e27dc5258a29072a1ba41c887e510da1b1432f873c823f035c23b8f5910a63d72061c0010092041c240809908a213440b390e526ee001c32b922720f20d6438f8631048e0dc403b86c10f1e1e44368881b0f76215c06180d7096e4e1cace40c38902) (ReplayFast.packedGroup 6 0x340c8402580461a84049400d80aa1c740b0806d00960f140068025003e0b940d581ed01161c440e38540804b003402a806d078a012c06181610e3a1b247ff8639091217bc10b82cb058e35fc16f828503fe450c312803d004a13f408b849b040601741d8825b0eba2d6202ec563012e3922012c16101861b2431c805500da012c2f782df0912085c7ff9143078a07fc16380b90e3a25bc0a287f8801b0154036804b01861c740068423004a189c02e86c92bca17bc130916880bb0094313800d098a070427a84f30996131c211805504a601b41e2804b01861c7400f81ab0c3606bc8b482610b960fa42e487a700ba08dc11d8181059602a202ec31317ee08845264025801a13d426584c7098a108c03d805504a601b41e2804b0186058438b862b00ba007c01281ab0c36022c11a81af01d22a949cb82ba80bb17d4af2400d80da0f1402a80c302c21c7407681fb0c4a003427e808900ba1b247ff86390496045a044c00d020e015435080ed0c4a079c03d806d0096094c1e280c30e3a03cc075828d244e123c30d801f2166482c24480fb05c612b406b908d1cc9003607686250c1e05840fd81e700da0f14061808900ba0034079408981da18940b081fb00da0f1402a804b01f2122406e405589de13ec05b808900f601540b0806d01da07ec1e2862500ba482c7ff92c91549022604480b709de079c27d871d025e058403680ed03f60f14307862500ba3ffc31c82c9058e0c0405c814b034e1174793412f81b602de27d80070ad208c41e287432b5e189412d85ab1509022627781e709f602dc04491432a12007a05bc4ef03ce13ec06d816100da03b40fd83c50c4a450ca84805c811315a402b402580ba188438e81ed0112009427780ed03ce15e4011865f016d022602e8621025e02240f8412f8e3a07b402e86212ae201ec38e81ed003e1a840e0809301da021426384f315ca3f4401f40938022135a02ec71d003e402c8e0817f00ba024c27d84fd2ae20094350812f228607540078981007d04be02e91c1201605fc04984fb2ae21a8427e8025003e06b40c68265007d024e00f805d035a4704805817f0c561c7438b812f0126088c0b292530115088e8a18222812705fc0494223a52e0756103823a835b011401d92f3225e0bcc11d4165803e402c31591c102fe0174097860f25a61c74045814b02ca56bc03d825305ca55c427b940504ca2e4415e88411faa2abc7284165a80a2a920a5c2cd028a03a2097c06d2b5e04bc552940505920bcc8a19567225e2b2c0a584d680bb4704805817f0c561c7400f816500da56bc160805d154a04be47591f3035a00540ea405d80da56bc02e812f09f613f418e802501f608dca1282b682cb4704805817f003e088c0b29571004a0954a1280dd09fa1a8415b40dd80f60374aa98aa481bb01ec8f980dc82cb007c80591c104464b4c38b857909f61174587822d2aa62a94475831923e6490c0b28015011508b612c807a844705fc11b8093804a094c2bc4025aae2094c011401f803e06440b080c300da00bc09495b7062e0f1413e84230c1e009427b81fb0c4a13ec30281df061606ec24890390a721b0c18e81c3078a08b4a028aa500f62e444768841012500960c8801f025256dc03683c504fa030c18b8001005e136419a81c1004a011c0dd90390446188c13481810c09088e00f84d9032201b401780c3062e56dc0948001078a09f419a81c1004a183c9c081c2804b0f1419a86a100f6183c2eb861903be088c2d38623075e00945aa8b57167a2d6434f929b0dca1c2a13ec0c3062e0004017806d02c207c407683350c5a18a427884ed0382091c2d2859f26760acc111919704f9064601080d9000e026c002802301cb197c37540d9ab5e015606d93630cdd007e00f8037ab5e4d8c02d401f88ba01b41e283fd005e007c0ad807b054e3d1c77695591cc900b61538c7a803f00dc06182df00da0f1418b83fd02c21c5c00f8747055e0b94166819103fd007e38e8717006e030c16f831707fa00bc036816105ae0b640ff91690c4218942ff821501ca56641d495dd011603cc016800d00aa041c3c0801f29960362072c3c505ca01ec35080e50382126c11183af16b22d4c2858b50862f079c5f7821685bf1a2434a860f0b3e098491242af80da0f1438b874705ca0ff401780c302c200dc15781918c4218942ff86a103210abe11881ff030a0b7c34584f32b924cfa0c8c07b00da0f1401780e50382088c1d7911881cb03cc15793bd08c6039401f40378d9a17cc2f58317006e0584061806d005e0ff40c882171fae175430882db05920b54ae483bf0e8e0b94350816f0c4a0574171416f80f61174211806d09fe422c0ae80f30382088c0b782bf0522287201bc021062e17cc01b85d506360b543a3822f0e9500dead780370586036c35094270cdd0c6e01085b71fae175442c831b066a55c427d85ab12dd0c6ead780230d4210b43278125086e0c6a18bc5eb0be61b342db86950d2e1a3c30785c10b7e489411886290e8a091c18b87f52b5e0c9c011831f08590c9e2df860f046217ac34787450be61a542e08629062e036a18fc1250637477c1f143178462058403680ed022a07c41e2849509ea55c40e087f906271434042896e8447399474c82231ce50986a3b826884970b2c6bf849a822f489c41d813480cb)))) (q (q (ReplayFast.packedGroup 6 0x1b40b0800d0e4605c49c881150c46024a01bc0370dbd014601781bb001a1c8c00980112b6e0584000817f066a007c16582db0dc61b7c2a7803784660ac2017c0112b6e004c0008161005e126c8b180432532022a017c011003e003439180132b6e0584000817f066a076c017854f0b82070a017d5e52afe1b8a000c0110186003439183171c860002009c0112b6e01b4061800d09be00bc01b81e7062e004c263803d892e06ea01bc011005e5194adb8161001a1c8c0bf80d2805f004403695b7001a1c8c314863125ae108caee93cb2bb2034a012c00300220034391845d004a071c93980f32126093c028815a804b0034391801108ba0a9c001801f00da0584012817f005e153c01b803d00a2169402a88ab0b310156028801100da00343918623279603b4479850680a30044036800d0e4618a431884232796140a01ec00d0e4617d417e9167283d00de19a80ef0bf6094410d8104805f00440b0845d004a05fc00694c100da1c8c0d5802d066a407c81f941e805b137c1ac95fd01150096008806d01860034391860d03ce4b8496b83171c860a1c1c380a5056a056c2e493cb22d21aec0c7401f84a60042001c01100da000c7238003248e3bb2001c01104a6000c00f824d0022030c0068723004a08840168c7b1ee2079c10992d7014a380c2c48eb70216035c028402d801a1c8c915821f0b12231c96b8ece804b000c00f824d001a01cc3c790b7004a3f2c2a7937b1d9d009600880c3001a1c8c30681e725ae0c5c14380a50b1250948528ea080473a840338076803f000c126801100da00343918e651d32527496b400380060044126800d0e4601b4732829f03820f2c61d860b04e6030c03983310f261e2c71987790f82099c46385a925e217343169227060e45ec098929280070934008811b00ee1e4c3c78779216e4004001913f04a50046008801f0136008a00fc0210022197c00f86ea8023009401081730042001c0089489001a04cc3918025077a1b8c08f802f005a4f4a017c423020500b61a981bf0ff100460088025804a001c06d4025801a1c8c2ca80210c9e115cb33841c802300b4006813300421c8c01295290e0618a4133901f0b120cd40088022805b0034099800700421c8c17688bd02fe1d2c1be82672b4a0b1c8194025801a0084391903f066a05ca008c64f08ae1074a128248801b00440bc800d003f026c002400d802205e400680250ad2071c11795b70eca01e400f813503560894acc8202804b0034012802f00aa00b481f86dd0d5e507a016c05504a600440bc83c5004a00340ad802d04420a9c7b5402d80aa04a401282530c3606ac006801102f20f140ad802d038201ec01788410186058401b808b0092016c1cf8275007a094c0bc80ed0a06183c7ea937302ba0afa01bc239006d016e9c283c309fd00de04281d5006d0156008845d108205e41e2825304ca1f14129402f802205e41e280250186058400682cd05920b1c0e7802f08ba094c02a80a50172079c140805b06020baa02dc2c705920b341658179078a0cd41758b8b05fe016a02ac25302f20f14497901f066a01ec11b9425103d00be1668025018600340948253005e00f602e942e805f0b2416581e701da13fcab391b9005d00de5828b090a1e2b8a017c2750c35009600f80c3062e00bc0b0801102f200341e292fb2416009449785a50dbe0b1c13480b9018200dc03d4025803e030c18b92fb004a00440bc802f001a4e0401e81e103a60154008817910820f143e2405b908205e41e2807b01ae444c5194055817a14e201ec00d0b4e007c9058317002218044208179078a099401b807b02ba27fc519829102aa28740848a26806f05e41328841078a035c51987511469009600f801102f20f140618317005e003422e83fd0bea17eca0f86290c6259248b382470596450c0b7856301dd0046008806d007a009400680370ad249cc3b2824f00b500de0368064802300dc01295af00aa001c0084055804200dc0ac403d806e0094006863125ae091c01e95af00aa056201ec00d0c62091c96b8037004a01b40328569053e00f432d8e62806f0094006801f006e01b403c806580ca397203cc56924e61d94849805b83c604d202ac0070cb21184092807900ee157c3c980e3037d009600680550186022400f86c9004a32b4076402580aa022406183170a12007c97d805b00da0f1400680252286459c5b0865f015d009621180550112009406183170a12007c97d805b00da0f1429e800d08ba025c6e581bb034e122c5f680c92ad204fc5b0810700ee1e2c40780af0876145a057c47b1cc5025e012805500da0f14044801f08ba025c2fb82ea812f0034318824700aa01b40128089005e108c06183170a12007c97d805b078a117404986df2a12041c03b878f216e0bac10a80f720061ccc738409385920c0405786008113016c02a806d004a0f14284800d08ba000472180638dc6293c8a182ea800305840c9833507520e9c0008741034e18340f3806325ad016e02a807b00da4d8c73240558a120362012c00d004a0154153805a80ab01b40178d7f054e200c72b4025801a015401280c300da0a9c619865b1cc6079c970805d814a09a2012c84700490156006803d004256bc26e86f924ae190c03c8458807b01b41538e5e80230684272825b0021009601295ae801b) (ReplayFast.packedGroup 6 0x15ec2ba845d0a3e07740e482ea8007000c03c80928063117428f81ba800701940018093015e0d640d380a50006024c0b080af078a00c41ac808b002a52240048267285e44dc2438367005e047a032c003012602bca44857d00120d640d381cd08ba019402e8291129502be018800903ce59341c380af25ae17ac06940af800200c40f3964d00124b849e5811f014f19b4a114031800200c4053823f0122024c33380af1f06066c1c140af87ba005a054c0011c7a39fc741866524323a043c5819b1ff2575a018c093015200c416940a9847e02a4039878f0ff602bc8c68e60815f150c25d87052b4502a623e8090814f0004333865f014e3efa049c09b0123094c00286670cbe09c401086ea8007000c1298091003d021e0008fbb1d22048c073400380060124004814d01a5012604385270091000e83882fb0012035400187690ede2962048c001027e00142d7827b1b96423a00fc0250136007c12f827081130094121400980020024014800900e9007e13b801e806f0bf48384023843a0444045400980020024036825301861b24336803725c24b5c0f3860d048e162403e903d05460e1c07887e307f2060c820802280fb18340cd95e4806f00043368667001201b401b819b1ece3ee48ab8e8e806f08fc333806d04a6005c01b8f4324ea398201bc25300da199c11f8017006e455c737403784a601b4333823f002e00dc02a830e806f45dc129403188fa094a00bc0011f060744741400980020024044845d00fa0b1c16a806d04a615d4371816b006e011c0d3819f2c1e024c0484009800201f4163808908ba0b540368161001215d490586df0dc61abc15893550062067c087813701220df402d4009858e01b40b083590736022c00480172a2d029e74a8fc51a063db2044c07d05aa02240368359073a0e6c0d38253058e0b5c06186c9054a1b7c34190ed047a017405480a714a502a606a8252814f1d4452a40a584a619b432f8ea123da3e3a044c161012e01e40bf405580da013402a407d80da058403e80850112025e2e780ee81271dac14d875f1665024622e808d97561d445d6408988ba01b403e808d0dbe1b8c357860121b201b403e8088811b450c044c45d05d502160e780f10e8d01f617e83c680f70a5c14c8a6e80f3000400c40678c1a08441518581201501960e5894880c7000402e857519f639743848475176e29245d7405d8aaa00042b185491cfd016e00088ed10820ec4726805388ea0902028c04d1cc500e6000867d0d0e1c92017c001020e06c2015c0011b9d009e0008028804b000404f401f80020014354954f0b5d004e000857080230b3433c4001804e00440008341004900060138011004a041c000802b00264eac03b87910f763c6c7b74013804e004c000802b004a04c46ff90991ec213142b48f6f003e00440128265004e035c0838563076e3c6c51787b9007211c4430402b8022004c012805101aa04c487d87910f761e3c85b8027020e030c8a58f1b224a3dac7a3802b07fa00bc0cd804b08e202449394051804a007c09a801121f61e3c85b802700a2016c0098027002243ec3c790b7229601f479f811900a5016e8a58f1480a3009400890fb0f221eec013810700a23c6c03d40518026004487d87910f76009c0bb86670a7a199409483fd1ed5009e013801f1b960044028878d1cad014600f8027002600040288e5f03360c22028c01f0022372c8878072809717040ed402b9c0644840e040258022007c009804b01aa009422e856904ca0584015811509960004028815703f2141430b858300aa076c02d8f47232e0702028c011003e004c02580d5004a15a4132802b09960004028850500aa016c0e08f6f0cca465c7b5819b1e8d016e11f83b70cce58740af89e280ab0524730405180a2009600f801104ca012c0098161005604542658001047e030c281850125ca05f40ab8f37013223f494989d506c20d5c0128a131436278c505876103163992025c02b0996000411f804b24061402025c01100aa035402540558056132c0098001047e4224238850508ba007c008826500aa02140808361004a283202ac013000208fc22e801f00220994039878f216e009402c8291143d01460098001047e007c008826508ba283413581c500960c840b0802b022a132c06192e502ae13dc520805122121aec35886bf147a28fc51285e10ec60ba2028c0a7252603fc1a9808501020604175404b803e0044132802b0996000411f801304da283422e820e8057004c00f80270ff200441328001047e01dc3c5878f1ff242dc3d2802b0096173471b8e5d1cc203548aa8ff10c1221cc72f8e570f82066c731404b8ff20044000823f00ee1e443dd804b1fee004478d8e0280970044000823f00ee1e3c85b80131ec2452c89286551e7e3d7c0cd8f62805f2184008402b80261fe400880b3228d009e00081ea804b0354008401f80da004e0008242802300041298242801b00ac013400394a61d8c5284001800600440b0800d0e460094adb8013000205fc19a806300a200bc0dd800d0e46004c00895b702c201b4000817f066a1b24905801f0186153c02591670dbe00dc791868305aa0c8c054802b0199012e0dd86c9002201b402580c302c2003439182c70db2450c02a808b002a540c046837d09f213c4237922701d9015616380112b6e)) (q (ReplayFast.packedGroup 6 0x12023c001005600c400f806d0186001400186cb0dda1c940f3900b008e00ec08e88cf27ce17b403cc079053620f203ccaf305262bd2023c0012016079c00186ed0d961f8c2669079008d00ae0188107003e01b400280030d721ab41bc802b009202644ea4049ab1e2d643b88b788063000400f806d0062373a023c66d208100f60008037830e089c0014031803e01b4008800306ae041c061800504fe00ec03480310d5a00dc06540318002000c002801f018601b40088357020e09fc01d81870062089a01dd00b003601ac08e4031803e000c036857d00220da406186b70076058c17d803114122cfc2578b428077000c1b48005011e00540f28de7006228240568b3e806302c40558a0e803f00040028027030e000c16180210072007c135823f006204b414781d90092054c39282f50d6e1ae401d803d077a023c1dd81f5014606da01ec23f007a2d645bc8b6b0ee612bc81281b5143500f611f803d0eb62da40588b42807b08fc59e80b1169d00ee547803d151606e43ad8a84806300040028021004e0b0c11f801f04d6000c3fc803b00624f9c0d381f6806300c400287f9004208fc1358003007a0dbc0238b770ebe2d4a023c26b047e1d743ba8b58807b2a3c3ae8a888077000c0d181a5033215045428a890ec22a3a013c25304ee008400ec66704e100160028253004d00160008029000201b403c80050aea04a2002c003007a1c7c38c8005007601b403f8079003a012c02e80470002086c32f829702863ad2023c45d0006546459393fd0eae2c8a00ec00100da19b432f8ea11d223eec00e8f68807b0004036816100760014001959700d200f4023845d044e1ab4172836d0afa16642e88acb04ae3a82023c001007a01a400181bd00f202940dd816d092d00f600080690006565c03681610076001411386ad0bfe00f417283fd0afa175201ec001000a00ec03c803d0006565c0428161044e1ab42ff804700d201b42ea857d0119011e036804700a6023602e80be80a701b40b08052807b0004001959702c2089c35685ff00d206f416582c9007a1752042c00102c2000c22e83110c09012e06183fd009635fa03cc079058501fe36686c9035e00441728603014901a600083030005014e838960f011500ee000800500061b2c83386ed050a037c19c819f000e56641678047013600ec34a86810e4a183c02785770149013e00083771b9e25ba01dc6cb0006419c0038285059e026c376803b04d61c7c31281ef0d3500ee001828505aa419c0cf80470baa001c16782c7013605ec19c800500761c7c29581fb014a501c001403b8002000cacb82ab00aa08fc1db8af50bfe5092002c003000a419c142819f05aa0b1c119803a800b0004002806d00510016002809b00a60c0410a8005046e013c03482cd058a0b9400187190e3e04a4025807f0cbe000c38080851ce255947a24085800a0a0c801407f80020b3416282e500061c6438f81290096001432f8ec923da3e12025c001009606ec6e4869a80d30854034826f00fe197c00086671f7d01fe32f86671d2a3b341db92cf04ae0a22034c001000606f4027805306020b940b082c9000a08dc0349571044e1a042ea81bb032e069a034c0010006565c17285fc80a7001411b804f000608cc16d82dd05a20b541028209040e026c0b0805300d2000411f8003037a0014119816104120b6c0ca814f05ea0b940ed93b521da05d2034c0030e3e01a43108fff05ca5822034c1610aee061434a84cd04b9014e13586250c4e1c6438f81850b0e47e434d84cd01e90016129800501c9013e17c804f0afa08cc048404f80060d5c1b682f906de001c13b806d034606e41198045040e022c20c873700d204343fc82288007000c03682430002000c009c06d013d000e009857d078a000c17c9071012208cc1e3805707ca069c39382150cce197c2ca823f009e192c2f885f301a5013e8f58f9280270004009809f0026090a018c0010af6001c2b84017809e0622009c01304a611f4129801700da000c10a8dcb00e61e3c85b82ef00a6004e0008253002e01b400182150026372c8f58e68802f094c0b08003008e005c19a8075043a073c018815a80eb05fc0cf8084802f0b9c24481da8027094c1db801300da199c11f80168027094c0b08013000601d418090750c624b5c133823704660b542fd8085011901d60ad845d17561d8c5d4405785aa0b1c11d404f84de08fc14e4013809e000400995af076216ac09d8abb0e121c1c43b802105e1013e0278001002601b4434813900b62adc3b48aba809f01b402d800108ba004c03688690141004e03a804f0026015a03ac001009e015c036857480cb0b541638232809f000402b8003000e0194129845d009e02641d180b5066a0b9c0ed80c7027a08aa032c0070125015e000807f00ae007c04b800304a6056c03285fb0251019618090a3047619fc16a874880af001c0a9805713aa025a02bc06d0b5656bc032825b076201b4001821500ee1e4c3e887eb0cda0a7402b86670cbe07f43b485f120ea457c5cf8aef15762ef45dd834f03e61b1c10085bd0d5651bc1568a33054220fa032c06d2b5e0ec42d58003156e2edc49e83330572481c4a8404982a6001c096828f0011000e000800300da01d4014400993aa1d143a480fd002a0872001c00300120cd40ad80010092) (q (ReplayFast.packedGroup 6 0x14001800700b61d0a003c005000601b41d895ae8007000400180050e5600240b0806d078a0654825800d000e002c3c987eb001e33ec095825b069a0c1c008806f097203b409e81e8802300240028007001a003c03683c500c5003e004800700161e4480b800300da1c048b284bb0a86372cad1400780020034002800900da094c0038cfb1cfe04840074007800200340018005001205840ca87290d5a416403683c5071a004c008800720ce0b940ef40078002002400180050e5600340b0819520b2094c03681e720160e1c12385b700e61e2c3c88ff90f76001c2928e68800f0014004806d000e0344129401380020014004825300da19b47408f2b0aa201843c887bb02ed0046000800d000600140048161032a1ca4356806d078a066c1fe9067175a197c796825b0176563a006c00900da00340088001009a396a008c001000a046c00680030012058439581950e521ab403683c50cbe00440f387e302722ae418a87570a362af2008c001000a046c1298f2d001f0254038400d8002000c002800902c21cac0ca87290d5a01b41e287010cbe00342ae811b235e12e40f380ed09d21894023804901be04e2006c00100161e4c3f58003000a1cac036804d00a239243f190e105ed002e0368032801300040028003004a1caa003c00105290016002806d028e0004002806d001a001c001870110ee075c093940b260900160058005048e003400a825300ee1e443dd8f1b0011002e08d80098002000c006800b05ea001400a801100120b9405d400980020014006801504a6000c380805500160bd41bb82470022419c2a0800901521734b2b833f286d002e006801502c20654001400580020034002800300161ae4392823f0dda004c07c801c8017001400992f30006002c007801f20cd003e000800d047e006c0b080110032000a005c001001a08fc00d81610022000c00c8001002e0084006801b04a6030c0b0800500264bcc008800300721bb4155819f0e8e4bcc0cf800f0046009c17f800b1fca146c0ce808a804f082c182823a802f0004010801b04a6030c0b080050026003c10a92f30022000c006803908ba065417a82e500ea087496f80230016033c17f805902d21e1c3e883b7002d002e01383790016059c7f04027800201e409b84d10339008e00792f3040e089403c810f06f1008600d800d047e015400d816100060654000800500264bcc006800305ea00743a2801f843a4b7a00ec0110091006e006801581360072009c00d0486000400680030d6a1c9437786f101d90046000800d00d2000c01c81bd000a0da41b6801102c2030c036801300be4bcc00783e50115004e000801100da030c0b0800306da0da40068069007206f4002907105f2017c007401181260004001836d001a06f40dc81b327fa00a49be8245007d0036000801300020034387801100060d5c1b7800504ce1c649fe80150b4e4e5c00d818703ce0104089846508d215d46f386d680370004001862127fa1c3c0088339005205840f781510aea0174016803110a900560008003001a0da4002826720160f44979805300510036000800504ce000c38f8719001a11fc2d3801502c201b4315860f003603e40ef845d05ca037c03a830d06ea0cda00dc1af009500560008005001a11fc014400d80020034014800d000a099c0018161018601b400d801f002a1b2483a884920e605441fc9137228603a404540158002000c25c801500da1c0402495710a7a19b46e591af0cbe3eea00fc00504ce4b4c00dc00504ce003400a806d02c2000c38f81fb01da06b4145860f05ca006c00f91111faa022c557813f0cbe021a00fc00504ce0124001800f24120d741ba802f00f5006e001800504ce003400a871f02c207ec14582e504a601b402b800f24120d741ba802f1121005612980c302c2000c3659067050a01d402b912f07f207ea006c001000a099c001802103ce183480580c300da2fbc1fc8279064a15d410c832c800b000c0028027003e030c00d80150046079c30687190e3e0e7c1518083005600d41bb800d0b7e08dca128a7f0ebe29ba006c2a3041a2fbc013869b08da003201ac0010056005400280230c1a0a8c00f80030e3e01b4061900b00ce01ac2f4826280570004002801500461834151801f00061c7c03680c306da0504033806b0bd615d441c4023802a001400d800304d608fc011836f007a2a3c35687571515008e000823f0006061c00cc31100910056000801f002a000c00c93e6802b0004365801b003e01b40618005004e061c001803503ce008c00a8043008a00dc96f82c700560ddc01d8136806f000430682a90e3e079c36580c30fc61334295852926fa16042df92d9028208dc02740358002006c00f806d000a009c0019597055600d401b872700ca4b7c03c831508ba077431f85fc80f300041b181a9026d011e5428771151500de002801f0006006c0368027006e0dbc1b6861d04ca015411f80d713c500d600d8005004e000c11b9425006e0dbc01a403792de0ddc11f807880571b2c1708233073a25ba00dc001000a00ac0f38bef0006007c03680c31b9e006c05340318002041c0368015010203f46e7402b84d600ac11f8001000a00ac45580030e02079c25c80e12c1900ae00f8005006200ac0238049006e402c306807d207a0a8a01bc001006e) (ReplayFast.packedGroup 1 0x2094c0444001818a001400180011eb90016044800100da491c04e82408007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33617 : (runProg 6 (evenMask 217) (s33617,get4 s33617 0) p33617).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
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
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [58] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [58] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 54] [58] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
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
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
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
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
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
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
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
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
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
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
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
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h6 h8 h10 h24 h36 h38 h44 h56 h70 h72 h74 h85 h98 h102 h108 h128
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u10 (R u6 (R u1 Z40 1) 6) 10)
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have good : Claims4 f s33617 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3641,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u27 Z954 27),Z4944,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1854,(R Z5992 u98 98),Z1854,Z1854⟩,⟨(R Z2696 u120 120),(R Z7360 u98 98),(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨(R u72 Z331 72),Z4078,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R (R Z1196 u85 85) u88 88),Z5089,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R (R (R Z2165 u74 74) u98 98) u108 108),Z6580,(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R (R Z2165 u74 74) u98 98) u108 108)⟩,⟨(R u121 Z2932 121),Z7475,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z668,Z4312,Z668,Z668⟩,⟨(R u91 Z1429 91),(R Z5363 u36 36),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2377 u102 102),Z6837,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3158,(R Z7618 u85 85),Z3158,Z3158⟩⟩,⟨⟨Z783,Z4546,Z783,Z783⟩,⟨Z1551,(R Z5544 u36 36),Z1551,Z1551⟩,⟨(R u121 Z2516 121),Z7124,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3352,Z7783,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3727,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u24 Z1008 24),Z4970,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u101 Z1899 101),(R Z6254 u98 98),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2784,(R Z7394 u128 128),Z2784,Z2784⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z4132,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5124,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u44 Z2226 44),(R Z6670 u128 128),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u57 Z2948 57),(R Z7497 u85 85),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u6 Z685 6),Z4370,(R u6 Z685 6),(R u6 Z685 6)⟩,⟨Z1500,Z5394,Z1500,Z1500⟩,⟨Z2415,Z6860,Z2415,Z2415⟩,⟨Z3203,(R Z7695 u98 98),Z3203,Z3203⟩⟩,⟨⟨Z810,Z4598,Z810,Z810⟩,⟨(R u91 Z1591 91),(R Z5671 u36 36),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2571,Z7142,Z2571,Z2571⟩,⟨Z3390,Z7808,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3823,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1065 u5 5),(R Z5019 u36 36),(R Z1065 u5 5),(R Z1065 u5 5)⟩,⟨(R u101 Z1985 101),Z6370,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z2845,(R Z7419 u85 85),Z2845,Z2845⟩⟩,⟨⟨(R u91 Z546 91),Z4178,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R Z1358 u74 74),(R Z5149 u36 36),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u37 Z2285 37),(R Z6747 u128 128),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z2998,Z7541,Z2998,Z2998⟩⟩,⟨⟨Z726,Z4428,Z726,Z726⟩,⟨Z1516,Z5436,Z1516,Z1516⟩,⟨Z2437,(R Z7055 u85 85),Z2437,Z2437⟩,⟨Z3252,(R Z7737 u98 98),Z3252,Z3252⟩⟩,⟨⟨(R u65 Z866 65),Z4670,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R (R Z1654 u88 88) u128 128),Z5751,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨Z2623,(R Z7172 u128 128),Z2623,Z2623⟩,⟨Z3498,(R Z7842 u128 128),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u72 Z180 72),Z3873,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u6 Z1112 6),Z5065,(R u6 Z1112 6),(R u6 Z1112 6)⟩,⟨Z2086,(R Z6534 u98 98),Z2086,Z2086⟩,⟨(R u56 (R u24 Z2869 24) 56),(R Z7450 u98 98),(R u56 (R u24 Z2869 24) 56),(R u56 (R u24 Z2869 24) 56)⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z4264,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R u91 Z1393 91),Z5194,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2348,Z6800,Z2348,Z2348⟩,⟨(R Z3102 u108 108),(R (R Z7589 u85 85) u98 98),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z760,Z4490,Z760,Z760⟩,⟨Z1535,(R Z5470 u36 36),Z1535,Z1535⟩,⟨(R u44 Z2453 44),Z7079,(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3274,(R Z7760 u98 98),Z3274,Z3274⟩⟩,⟨⟨Z921,Z4905,Z921,Z921⟩,⟨(R Z1787 u36 36),(R Z5786 u36 36),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u56 Z2658 56),(R (R Z7322 u85 85) u98 98),(R u56 Z2658 56),(R u56 Z2658 56)⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3647,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z971 91),Z4953,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1867 u98 98),(R Z6028 u128 128),(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R u37 Z2710 37),(R Z7369 u128 128),(R u37 Z2710 37),(R u37 Z2710 37)⟩⟩,⟨⟨(R u72 Z336 72),Z4092,(R u72 Z336 72),(R u72 Z336 72)⟩,⟨(R u24 Z1202 24),Z5095,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R (R (R Z2169 u74 74) u98 98) u108 108),Z6606,(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R (R Z2169 u74 74) u98 98) u108 108)⟩,⟨(R u121 Z2936 121),Z7480,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u10 Z672 10),Z4326,(R u10 Z672 10),(R u10 Z672 10)⟩,⟨Z1455,Z5372,Z1455,Z1455⟩,⟨Z2382,(R Z6842 u98 98),Z2382,Z2382⟩,⟨Z3174,(R (R Z7622 u85 85) u128 128),Z3174,Z3174⟩⟩,⟨⟨Z790,(R Z4560 u36 36),Z790,Z790⟩,⟨(R u27 Z1558 27),Z5571,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2541,(R Z7128 u98 98),Z2541,Z2541⟩,⟨Z3359,Z7787,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3749,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1025,Z4993,Z1025,Z1025⟩,⟨(R (R u101 Z1904 101) u102 102),(R Z6292 u128 128),(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,⟨(R (R Z2800 u102 102) u120 120),(R Z7398 u85 85),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨(R Z455 u74 74),Z4146,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5131,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u44 Z2233 44),(R Z6710 u128 128),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u57 Z2954 57),(R Z7522 u98 98),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u10 Z690 10),(R Z4384 u36 36),(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1504,Z5403,Z1504,Z1504⟩,⟨Z2420,Z6870,Z2420,Z2420⟩,⟨(R Z3207 u128 128),(R Z7711 u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u72 Z814 72),Z4620,(R u72 Z814 72),(R u72 Z814 72)⟩,⟨(R u91 Z1598 91),(R Z5714 u36 36),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2585,Z7149,Z2585,Z2585⟩,⟨Z3420,Z7813,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3833,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 Z1096 24),Z5026,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u101 Z1995 101),(R Z6400 u128 128),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R Z2853 u120 120),(R Z7434 u98 98),(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨(R u91 Z557 91),Z4188,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1380 91),(R Z5156 u36 36),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2310 101),Z6771,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7555,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z733,Z4440,Z733,Z733⟩,⟨Z1520,Z5447,Z1520,Z1520⟩,⟨(R u44 Z2441 44),Z7062,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨(R Z3260 u128 128),(R Z7742 u98 98),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z896,Z4686,Z896,Z896⟩,⟨(R (R Z1658 u88 88) u128 128),(R Z5760 u36 36),(R (R Z1658 u88 88) u128 128),(R (R Z1658 u88 88) u128 128)⟩,⟨Z2632,(R Z7297 u98 98),Z2632,Z2632⟩,⟨Z3519,(R Z7850 u128 128),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z187,Z3880,Z187,Z187⟩,⟨(R (R (R Z1142 u70 70) u85 85) u88 88),Z5072,(R (R (R Z1142 u70 70) u85 85) u88 88),(R (R (R Z1142 u70 70) u85 85) u88 88)⟩,⟨(R u121 Z2102 121),(R Z6546 u98 98),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u56 (R u24 Z2875 24) 56),Z7455,(R u56 (R u24 Z2875 24) 56),(R u56 (R u24 Z2875 24) 56)⟩⟩,⟨⟨Z618,(R Z4276 u36 36),Z618,Z618⟩,⟨(R u27 Z1398 27),Z5221,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2354 u38 38),(R (R Z6808 u85 85) u98 98),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u57 Z3118 57),(R (R Z7594 u85 85) u98 98),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z768,Z4512,Z768,Z768⟩,⟨Z1539,Z5478,Z1539,Z1539⟩,⟨Z2463,Z7087,Z2463,Z2463⟩,⟨(R u56 Z3278 56),(R Z7764 u98 98),(R u56 Z3278 56),(R u56 Z3278 56)⟩⟩,⟨⟨Z926,(R Z4911 u36 36),Z926,Z926⟩,⟨Z1799,Z5793,Z1799,Z1799⟩,⟨Z2675,(R (R Z7331 u85 85) u128 128),Z2675,Z2675⟩,Z3602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3670,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z980 91),Z4958,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1880 37),Z6112,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u101 Z2734 101),Z7374,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u72 Z388 72),Z4100,(R u72 Z388 72),(R u72 Z388 72)⟩,⟨(R u56 (R u24 Z1208 24) 56),Z5104,(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨Z2211,Z6621,Z2211,Z2211⟩,⟨(R u121 Z2940 121),Z7484,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u10 (R u6 Z676 6) 10),Z4342,(R u10 (R u6 Z676 6) 10),(R u10 (R u6 Z676 6) 10)⟩,⟨Z1477,(R Z5377 u36 36),Z1477,Z1477⟩,⟨Z2401,(R Z6846 u98 98),Z2401,Z2401⟩,⟨Z3182,(R (R Z7631 u85 85) u128 128),Z3182,Z3182⟩⟩,⟨⟨(R Z799 u8 8),(R Z4580 u36 36),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u27 Z1566 27),Z5599,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2554,(R Z7133 u98 98),Z2554,Z2554⟩,⟨Z3376,(R Z7793 u128 128),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3754,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1035,Z5009,Z1035,Z1035⟩,⟨(R u37 Z1961 37),(R Z6310 u98 98),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R (R Z2805 u102 102) u120 120),Z7406,(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩⟩,⟨⟨(R u10 Z478 10),Z4154,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u10 Z1327 10),(R Z5138 u36 36),(R u10 Z1327 10),(R u10 Z1327 10)⟩,⟨(R u44 Z2242 44),(R Z6738 u98 98),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z2975 121),(R Z7527 u98 98),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z707,Z4410,Z707,Z707⟩,⟨Z1508,Z5416,Z1508,Z1508⟩,⟨Z2429,Z6876,Z2429,Z2429⟩,⟨Z3211,(R Z7726 u128 128),Z3211,Z3211⟩⟩,⟨⟨Z819,Z4644,Z819,Z819⟩,⟨(R u24 Z1621 24),Z5723,(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨(R Z2591 u98 98),Z7160,(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3460,(R Z7817 u128 128),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u8 8),Z3858,(R (R Z162 u2 2) u8 8),(R (R Z162 u2 2) u8 8)⟩,⟨(R u6 Z1101 6),Z5039,(R u6 Z1101 6),(R u6 Z1101 6)⟩,⟨(R u101 Z1999 101),(R Z6418 u85 85),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R Z2857 u120 120),Z7440,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R u10 Z576 10),(R Z4214 u36 36),(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R u91 Z1384 91),Z5175,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u101 Z2317 101),Z6776,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3052,(R (R Z7578 u85 85) u98 98),Z3052,Z3052⟩⟩,⟨⟨Z751,Z4460,Z751,Z751⟩,⟨Z1527,Z5456,Z1527,Z1527⟩,⟨Z2445,Z7068,Z2445,Z2445⟩,⟨(R u56 Z3266 56),(R Z7746 u98 98),(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩,⟨⟨(R Z906 u2 2),Z4700,(R Z906 u2 2),(R Z906 u2 2)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5768 u36 36),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2642,Z7302,Z2642,Z2642⟩,Z3550⟩⟩,⟨⟨⟨(R (R (R u6 (R (R Z269 u2 2) u5 5) 6) u8 8) u38 38),Z4050,(R (R (R u6 (R (R Z269 u2 2) u5 5) 6) u8 8) u38 38),(R (R (R u6 (R (R Z269 u2 2) u5 5) 6) u8 8) u38 38)⟩,⟨(R u24 Z1151 24),(R Z5078 u36 36),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z2117,(R Z6558 u98 98),Z2117,Z2117⟩,⟨(R u56 (R u24 Z2879 24) 56),Z7459,(R u56 (R u24 Z2879 24) 56),(R u56 (R u24 Z2879 24) 56)⟩⟩,⟨⟨(R Z642 u5 5),Z4286,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u91 Z1421 91),(R Z5276 u36 36),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2359,(R Z6813 u85 85),Z2359,Z2359⟩,⟨(R u121 Z3137 121),(R Z7599 u85 85),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z773,Z4524,Z773,Z773⟩,⟨Z1543,Z5487,Z1543,Z1543⟩,⟨(R (R Z2482 u108 108) u128 128),(R (R Z7097 u85 85) u98 98),(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨(R u56 Z3282 56),(R (R Z7768 u98 98) u128 128),(R u56 Z3282 56),(R u56 Z3282 56)⟩⟩,⟨⟨Z930,Z4922,Z930,Z930⟩,⟨Z1811,Z5850,Z1811,Z1811⟩,⟨Z2682,Z7351,Z2682,Z2682⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3696,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u24 Z995 24),Z4964,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u101 Z1895 101),Z6139,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2753,Z7384,Z2753,Z2753⟩⟩,⟨⟨(R (R u72 (R Z403 u70 70) 72) u88 88),Z4124,(R (R u72 (R Z403 u70 70) 72) u88 88),(R (R u72 (R Z403 u70 70) 72) u88 88)⟩,⟨(R u56 (R u24 Z1216 24) 56),Z5115,(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨(R Z2220 u108 108),(R Z6626 u128 128),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2944 121),(R Z7488 u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u6 Z680 6),Z4358,(R u6 Z680 6),(R u6 Z680 6)⟩,⟨(R Z1495 u85 85),Z5383,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2409,(R Z6855 u128 128),Z2409,Z2409⟩,⟨Z3193,(R Z7691 u98 98),Z3193,Z3193⟩⟩,⟨⟨(R u72 Z805 72),(R Z4588 u36 36),(R u72 Z805 72),(R u72 Z805 72)⟩,⟨(R u91 Z1584 91),(R Z5616 u36 36),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2563,Z7137,Z2563,Z2563⟩,⟨Z3384,Z7803,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3780,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1039,(R Z5013 u36 36),Z1039,Z1039⟩,⟨(R u37 Z1971 37),(R Z6346 u128 128),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u56 Z2815 56),(R Z7414 u85 85),(R u56 Z2815 56),(R u56 Z2815 56)⟩⟩,⟨⟨(R u10 (R Z485 u2 2) 10),Z4162,(R u10 (R Z485 u2 2) 10),(R u10 (R Z485 u2 2) 10)⟩,⟨(R Z1354 u74 74),Z5145,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2276,Z6743,Z2276,Z2276⟩,⟨(R u121 Z2979 121),Z7531,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z721 u70 70),Z4420,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z1512,Z5424,Z1512,Z1512⟩,⟨Z2433,Z6881,Z2433,Z2433⟩,⟨Z3234,(R Z7732 u128 128),Z3234,Z3234⟩⟩,⟨⟨(R u72 Z823 72),Z4662,(R u72 Z823 72),(R u72 Z823 72)⟩,⟨Z1629,Z5737,Z1629,Z1629⟩,⟨Z2600,Z7167,Z2600,Z2600⟩,⟨Z3471,Z7837,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R (R (R Z167 u2 2) u8 8) u36 36),Z3862,(R (R (R Z167 u2 2) u8 8) u36 36),(R (R (R Z167 u2 2) u8 8) u36 36)⟩,⟨(R u24 Z1108 24),Z5054,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R Z6446 u85 85) u128 128),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u56 Z2865 56),(R Z7445 u98 98),(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨Z596,Z4252,Z596,Z596⟩,⟨(R u91 Z1389 91),Z5184,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2329,(R Z6792 u128 128),Z2329,Z2329⟩,⟨Z3093,(R Z7585 u85 85),Z3093,Z3093⟩⟩,⟨⟨Z755,Z4472,Z755,Z755⟩,⟨Z1531,Z5463,Z1531,Z1531⟩,⟨Z2449,Z7073,Z2449,Z2449⟩,⟨Z3270,(R Z7756 u98 98),Z3270,Z3270⟩⟩,⟨⟨Z914,Z4726,Z914,Z914⟩,⟨(R (R (R Z1734 u2 2) u36 36) u38 38),(R Z5776 u36 36),(R (R (R Z1734 u2 2) u36 36) u38 38),(R (R (R Z1734 u2 2) u36 36) u38 38)⟩,⟨(R u56 Z2648 56),(R Z7310 u98 98),(R u56 Z2648 56),(R u56 Z2648 56)⟩,Z3568⟩⟩,⟨⟨⟨Z300,Z4064,Z300,Z300⟩,⟨Z1164,Z5083,Z1164,Z1164⟩,⟨(R u44 Z2131 44),(R (R Z6566 u98 98) u128 128),(R u44 Z2131 44),(R u44 Z2131 44)⟩,⟨(R u57 Z2923 57),Z7464,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z650,Z4296,Z650,Z650⟩,⟨(R u91 Z1425 91),Z5320,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2368,(R Z6829 u98 98),Z2368,Z2368⟩,⟨(R u121 Z3144 121),(R Z7608 u85 85),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z777,Z4532,Z777,Z777⟩,⟨Z1547,Z5507,Z1547,Z1547⟩,⟨(R (R Z2486 u108 108) u128 128),(R Z7105 u85 85),(R (R Z2486 u108 108) u128 128),(R (R Z2486 u108 108) u128 128)⟩,⟨Z3326,Z7773,Z3326,Z3326⟩⟩,⟨⟨Z934,Z4930,Z934,Z934⟩,⟨Z1815,Z5872,Z1815,Z1815⟩,⟨Z2689,(R Z7356 u98 98),Z2689,Z2689⟩,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3642,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z959,Z4945,Z959,Z959⟩,⟨Z1863,Z5998,Z1863,Z1863⟩,⟨(R Z2698 u120 120),(R (R Z7361 u98 98) u128 128),(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨(R u72 Z332 72),Z4080,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R (R Z1197 u85 85) u88 88),Z5090,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R (R Z2166 u74 74) u108 108),Z6584,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,⟨(R u121 Z2933 121),Z7476,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z669,Z4316,Z669,Z669⟩,⟨(R u91 Z1430 91),Z5364,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2379 u102 102),(R Z6838 u128 128),(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3167,(R Z7619 u85 85),Z3167,Z3167⟩⟩,⟨⟨Z784,Z4548,Z784,Z784⟩,⟨Z1552,(R Z5550 u36 36),Z1552,Z1552⟩,⟨(R u121 Z2525 121),Z7125,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3353,Z7784,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3729,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1013,Z4980,Z1013,Z1013⟩,⟨(R u101 Z1901 101),(R Z6256 u98 98),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2786,Z7395,Z2786,Z2786⟩⟩,⟨⟨(R u65 Z443 65),Z4138,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5125,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u44 Z2227 44),Z6696,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u57 Z2950 57),(R Z7498 u85 85),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u6 Z686 6),Z4372,(R u6 Z686 6),(R u6 Z686 6)⟩,⟨Z1501,Z5400,Z1501,Z1501⟩,⟨Z2416,Z6861,Z2416,Z2416⟩,⟨Z3204,(R (R Z7696 u98 98) u128 128),Z3204,Z3204⟩⟩,⟨⟨(R u72 Z811 72),Z4600,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨(R u91 Z1592 91),Z5691,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2574,(R Z7144 u128 128),Z2574,Z2574⟩,⟨Z3413,Z7810,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3824,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1066 u5 5),(R Z5020 u36 36),(R Z1066 u5 5),(R Z1066 u5 5)⟩,⟨(R u101 Z1986 101),Z6372,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2847,(R Z7420 u85 85),Z2847,Z2847⟩⟩,⟨⟨(R u91 Z548 91),Z4180,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1377 27),(R Z5150 u36 36),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u37 Z2291 37),Z6764,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7544,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z728,(R Z4430 u36 36),Z728,Z728⟩,⟨Z1517,Z5440,Z1517,Z1517⟩,⟨Z2438,(R Z7058 u98 98),Z2438,Z2438⟩,⟨Z3257,(R Z7738 u98 98),Z3257,Z3257⟩⟩,⟨⟨(R Z878 u85 85),Z4672,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R Z1655 u128 128),Z5752,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2626,Z7293,Z2626,Z2626⟩,⟨Z3512,(R Z7845 u128 128),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u72 Z184 72),Z3874,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u6 Z1114 6),Z5066,(R u6 Z1114 6),(R u6 Z1114 6)⟩,⟨(R u121 Z2093 121),(R Z6536 u98 98),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u56 Z2871 56),(R Z7451 u98 98),(R u56 Z2871 56),(R u56 Z2871 56)⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z4268,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨Z1394,Z5197,Z1394,Z1394⟩,⟨(R Z2350 u38 38),Z6804,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R (R Z3103 u108 108) u128 128),(R (R Z7591 u85 85) u98 98),(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩,⟨⟨Z761,Z4492,Z761,Z761⟩,⟨Z1536,(R Z5472 u36 36),Z1536,Z1536⟩,⟨(R u44 Z2454 44),(R Z7081 u128 128),(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨(R u56 Z3275 56),(R Z7761 u98 98),(R u56 Z3275 56),(R u56 Z3275 56)⟩⟩,⟨⟨Z922,Z4906,Z922,Z922⟩,⟨(R Z1788 u36 36),(R Z5787 u36 36),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u56 Z2660 56),(R Z7324 u85 85),(R u56 Z2660 56),(R u56 Z2660 56)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3651,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u91 Z973 91),Z4955,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R (R Z1868 u98 98) u108 108),Z6109,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R u37 Z2716 37),Z7371,(R u37 Z2716 37),(R u37 Z2716 37)⟩⟩,⟨⟨Z352,Z4094,Z352,Z352⟩,⟨(R u24 Z1203 24),Z5099,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2170,Z6610,Z2170,Z2170⟩,⟨(R u121 Z2937 121),Z7481,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u6 Z673 6),Z4328,(R u6 Z673 6),(R u6 Z673 6)⟩,⟨Z1469,(R Z5373 u36 36),Z1469,Z1469⟩,⟨Z2388,(R Z6843 u98 98),Z2388,Z2388⟩,⟨Z3179,(R Z7625 u85 85),Z3179,Z3179⟩⟩,⟨⟨Z793,(R Z4564 u36 36),Z793,Z793⟩,⟨(R u27 Z1559 27),Z5587,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2547,(R Z7129 u98 98),Z2547,Z2547⟩,⟨Z3372,Z7789,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R (R (R Z87 u70 70) u74 74) u98 98),Z3750,(R (R (R Z87 u70 70) u74 74) u98 98),(R (R (R Z87 u70 70) u74 74) u98 98)⟩,⟨Z1029,(R Z5002 u36 36),Z1029,Z1029⟩,⟨Z1958,Z6294,Z1958,Z1958⟩,⟨(R (R Z2802 u102 102) u120 120),(R Z7401 u98 98),(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩⟩,⟨⟨(R u10 Z471 10),Z4148,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨Z1307,Z5135,Z1307,Z1307⟩,⟨(R u44 Z2235 44),(R Z6712 u128 128),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u57 Z2955 57),(R Z7523 u98 98),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u6 Z691 6),Z4388,(R u6 Z691 6),(R u6 Z691 6)⟩,⟨Z1505,Z5405,Z1505,Z1505⟩,⟨Z2421,Z6872,Z2421,Z2421⟩,⟨(R Z3208 u128 128),Z7719,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z816,Z4624,Z816,Z816⟩,⟨Z1606,(R Z5715 u36 36),Z1606,Z1606⟩,⟨(R Z2588 u98 98),Z7150,(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3441,(R Z7814 u128 128),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3837,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 Z1097 24),Z5028,(R u24 Z1097 24),(R u24 Z1097 24)⟩,⟨(R u101 Z1996 101),(R Z6406 u85 85),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R Z2854 u120 120),Z7435,(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨(R u91 Z558 91),Z4198,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1381 91),Z5165,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2311 101),Z6773,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7556 u128 128),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z739,Z4444,Z739,Z739⟩,⟨Z1521,Z5452,Z1521,Z1521⟩,⟨(R u44 Z2442 44),Z7064,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨(R Z3262 u128 128),(R Z7743 u98 98),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z898,Z4688,Z898,Z898⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5761 u36 36),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2636,Z7298,Z2636,Z2636⟩,⟨Z3521,(R Z7851 u128 128),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z191,Z3881,Z191,Z191⟩,⟨(R (R (R Z1144 u70 70) u85 85) u88 88),Z5073,(R (R (R Z1144 u70 70) u85 85) u88 88),(R (R (R Z1144 u70 70) u85 85) u88 88)⟩,⟨(R u121 Z2106 121),(R Z6550 u98 98),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u56 Z2876 56),Z7456,(R u56 Z2876 56),(R u56 Z2876 56)⟩⟩,⟨⟨Z621,Z4278,Z621,Z621⟩,⟨(R u27 Z1401 27),Z5224,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2355 u38 38),(R Z6809 u85 85),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u57 Z3123 57),(R (R Z7595 u85 85) u98 98),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨Z770,(R Z4514 u36 36),Z770,Z770⟩,⟨Z1540,Z5480,Z1540,Z1540⟩,⟨Z2465,Z7089,Z2465,Z2465⟩,⟨(R u56 Z3279 56),(R (R Z7765 u98 98) u128 128),(R u56 Z3279 56),(R u56 Z3279 56)⟩⟩,⟨⟨Z927,Z4912,Z927,Z927⟩,⟨Z1800,Z5799,Z1800,Z1800⟩,⟨Z2676,(R Z7343 u98 98),Z2676,Z2676⟩,Z3603⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3689,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z985,Z4959,Z985,Z985⟩,⟨(R u37 Z1885 37),(R Z6130 u98 98),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u101 Z2738 101),Z7375,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u72 Z397 72),Z4112,(R u72 Z397 72),(R u72 Z397 72)⟩,⟨(R u56 (R u24 Z1210 24) 56),Z5108,(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨Z2214,Z6622,Z2214,Z2214⟩,⟨(R u121 Z2941 121),(R Z7485 u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u10 Z677 10),Z4344,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨Z1483,(R Z5379 u36 36),Z1483,Z1483⟩,⟨Z2403,(R (R Z6847 u98 98) u128 128),Z2403,Z2403⟩,⟨Z3183,(R (R Z7632 u85 85) u128 128),Z3183,Z3183⟩⟩,⟨⟨(R Z801 u8 8),(R Z4582 u36 36),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u27 Z1571 27),Z5601,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2557,(R Z7134 u98 98),Z2557,Z2557⟩,⟨Z3378,Z7794,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3756,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1036 u88 88),Z5010,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u37 Z1962 37),(R Z6312 u98 98),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2806,(R Z7410 u128 128),Z2806,Z2806⟩⟩,⟨⟨(R u10 (R Z480 u2 2) 10),Z4156,(R u10 (R Z480 u2 2) 10),(R u10 (R Z480 u2 2) 10)⟩,⟨Z1329,Z5139,Z1329,Z1329⟩,⟨(R u44 (R Z2244 u36 36) 44),Z6739,(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨(R u121 Z2976 121),(R Z7528 u98 98),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z713,Z4412,Z713,Z713⟩,⟨Z1509,Z5417,Z1509,Z1509⟩,⟨Z2430,(R Z6877 u128 128),Z2430,Z2430⟩,⟨Z3219,Z7728,Z3219,Z3219⟩⟩,⟨⟨(R u72 Z820 72),Z4648,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨Z1622,Z5724,Z1622,Z1622⟩,⟨(R Z2592 u98 98),(R Z7162 u128 128),(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3463,Z7833,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u8 8) u36 36),Z3859,(R (R (R Z163 u2 2) u8 8) u36 36),(R (R (R Z163 u2 2) u8 8) u36 36)⟩,⟨(R u6 Z1103 6),Z5040,(R u6 Z1103 6),(R u6 Z1103 6)⟩,⟨(R u101 Z2000 101),(R Z6420 u85 85),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2858,Z7441,Z2858,Z2858⟩⟩,⟨⟨(R u44 (R u10 Z578 10) 44),(R Z4216 u36 36),(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,⟨(R u91 Z1385 91),Z5176,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u101 Z2320 101),(R Z6778 u128 128),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u44 Z3069 44),(R Z7579 u85 85),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z752,Z4464,Z752,Z752⟩,⟨Z1528,Z5457,Z1528,Z1528⟩,⟨(R u44 Z2446 44),(R Z7069 u85 85),(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3267,(R (R Z7747 u98 98) u128 128),Z3267,Z3267⟩⟩,⟨⟨Z910,Z4708,Z910,Z910⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5771 u36 36),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2644,Z7303,Z2644,Z2644⟩,Z3563⟩⟩,⟨⟨⟨(R (R (R u6 (R (R Z270 u2 2) u5 5) 6) u8 8) u38 38),Z4051,(R (R (R u6 (R (R Z270 u2 2) u5 5) 6) u8 8) u38 38),(R (R (R u6 (R (R Z270 u2 2) u5 5) 6) u8 8) u38 38)⟩,⟨(R u24 Z1152 24),Z5079,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R u10 Z2126 10),(R Z6562 u98 98),(R u10 Z2126 10),(R u10 Z2126 10)⟩,⟨(R u56 Z2880 56),(R Z7460 u128 128),(R u56 Z2880 56),(R u56 Z2880 56)⟩⟩,⟨⟨(R Z643 u5 5),Z4288,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u91 Z1422 91),Z5313,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2361,(R Z6814 u85 85),Z2361,Z2361⟩,⟨(R u121 Z3138 121),(R (R Z7604 u85 85) u128 128),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z774,Z4526,Z774,Z774⟩,⟨Z1544,Z5491,Z1544,Z1544⟩,⟨(R Z2483 u108 108),(R Z7099 u85 85),(R Z2483 u108 108),(R Z2483 u108 108)⟩,⟨Z3283,Z7770,Z3283,Z3283⟩⟩,⟨⟨Z931,Z4923,Z931,Z931⟩,⟨Z1812,Z5851,Z1812,Z1812⟩,⟨Z2683,(R Z7352 u128 128),Z2683,Z2683⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3697,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 Z1001 24),Z4965,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u101 Z1896 101),Z6140,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u56 Z2764 56),(R Z7387 u128 128),(R u56 Z2764 56),(R u56 Z2764 56)⟩⟩,⟨⟨(R (R u72 (R Z405 u70 70) 72) u88 88),Z4126,(R (R u72 (R Z405 u70 70) 72) u88 88),(R (R u72 (R Z405 u70 70) 72) u88 88)⟩,⟨(R u56 (R u24 Z1219 24) 56),Z5116,(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨(R Z2221 u108 108),(R Z6628 u128 128),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2945 121),(R (R Z7491 u85 85) u98 98),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u10 (R u6 Z682 6) 10),Z4360,(R u10 (R u6 Z682 6) 10),(R u10 (R u6 Z682 6) 10)⟩,⟨Z1496,Z5387,Z1496,Z1496⟩,⟨Z2411,Z6857,Z2411,Z2411⟩,⟨Z3194,(R Z7692 u98 98),Z3194,Z3194⟩⟩,⟨⟨Z806,Z4592,Z806,Z806⟩,⟨(R u91 Z1585 91),Z5636,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2564,Z7139,Z2564,Z2564⟩,⟨Z3385,Z7804,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3783,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1040 u88 88),(R Z5014 u36 36),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u37 Z1972 37),(R Z6348 u128 128),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2824,(R Z7415 u85 85),Z2824,Z2824⟩⟩,⟨⟨(R u27 Z518 27),Z4164,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1355,Z5146,Z1355,Z1355⟩,⟨(R u37 Z2278 37),Z6744,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2980 121),Z7533,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R (R Z722 u70 70) u74 74),Z4422,(R (R Z722 u70 70) u74 74),(R (R Z722 u70 70) u74 74)⟩,⟨Z1513,Z5431,Z1513,Z1513⟩,⟨Z2434,(R Z6882 u128 128),Z2434,Z2434⟩,⟨Z3236,(R Z7733 u98 98),Z3236,Z3236⟩⟩,⟨⟨Z826,Z4664,Z826,Z826⟩,⟨Z1635,Z5741,Z1635,Z1635⟩,⟨Z2607,(R Z7169 u128 128),Z2607,Z2607⟩,⟨Z3472,Z7838,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3864,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u24 (R u6 Z1109 6) 24),Z5058,(R u24 (R u6 Z1109 6) 24),(R u24 (R u6 Z1109 6) 24)⟩,⟨(R u72 Z2046 72),(R (R Z6448 u85 85) u128 128),(R u72 Z2046 72),(R u72 Z2046 72)⟩,⟨(R u56 (R u24 Z2866 24) 56),(R Z7447 u98 98),(R u56 (R u24 Z2866 24) 56),(R u56 (R u24 Z2866 24) 56)⟩⟩,⟨⟨Z608,Z4254,Z608,Z608⟩,⟨(R u91 Z1390 91),Z5190,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2341,(R Z6793 u85 85),Z2341,Z2341⟩,⟨(R (R Z3099 u108 108) u128 128),(R Z7586 u85 85),(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨Z757,(R Z4474 u36 36),Z757,Z757⟩,⟨Z1532,(R Z5464 u36 36),Z1532,Z1532⟩,⟨Z2450,Z7074,Z2450,Z2450⟩,⟨Z3271,(R Z7757 u98 98),Z3271,Z3271⟩⟩,⟨⟨Z916,Z4728,Z916,Z916⟩,⟨(R (R (R Z1735 u2 2) u36 36) u38 38),(R Z5778 u36 36),(R (R (R Z1735 u2 2) u36 36) u38 38),(R (R (R Z1735 u2 2) u36 36) u38 38)⟩,⟨Z2651,Z7312,Z2651,Z2651⟩,Z3570⟩⟩,⟨⟨⟨(R (R Z322 u5 5) u8 8),Z4068,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1193,Z5085,Z1193,Z1193⟩,⟨(R u44 (R u10 Z2132 10) 44),(R (R Z6568 u98 98) u128 128),(R u44 (R u10 Z2132 10) 44),(R u44 (R u10 Z2132 10) 44)⟩,⟨(R u57 Z2929 57),Z7466,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z651,Z4302,Z651,Z651⟩,⟨(R u91 Z1426 91),Z5324,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2371,Z6834,Z2371,Z2371⟩,⟨(R u121 Z3149 121),(R Z7609 u85 85),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z778,Z4536,Z778,Z778⟩,⟨Z1548,(R Z5532 u36 36),Z1548,Z1548⟩,⟨(R (R Z2487 u108 108) u128 128),(R (R Z7106 u85 85) u128 128),(R (R Z2487 u108 108) u128 128),(R (R Z2487 u108 108) u128 128)⟩,⟨Z3339,Z7774,Z3339,Z3339⟩⟩,⟨⟨Z935,Z4937,Z935,Z935⟩,⟨Z1817,Z5957,Z1817,Z1817⟩,⟨Z2693,(R Z7357 u98 98),Z2693,Z2693⟩,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3644,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z964 91),Z4947,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R (R Z1865 u98 98) u108 108),Z6000,(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨(R Z2699 u120 120),Z7362,(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨(R u72 Z334 72),(R Z4084 u36 36),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R (R Z1198 u85 85) u88 88),Z5091,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R (R (R Z2167 u74 74) u98 98) u108 108),(R Z6598 u128 128),(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R (R Z2167 u74 74) u98 98) u108 108)⟩,⟨(R u121 Z2934 121),(R Z7478 u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z670,Z4320,Z670,Z670⟩,⟨Z1446,Z5366,Z1446,Z1446⟩,⟨(R Z2380 u102 102),(R Z6839 u98 98),(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3172,(R Z7620 u85 85),Z3172,Z3172⟩⟩,⟨⟨Z787,Z4552,Z787,Z787⟩,⟨Z1553,Z5569,Z1553,Z1553⟩,⟨(R u121 Z2529 121),Z7126,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3355,Z7785,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3745,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1018,(R Z4981 u36 36),Z1018,Z1018⟩,⟨(R u101 Z1902 101),Z6262,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2788,(R Z7396 u128 128),Z2788,Z2788⟩⟩,⟨⟨(R u65 Z447 65),Z4140,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5127,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u44 Z2229 44),(R Z6698 u128 128),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u57 Z2951 57),(R Z7512 u98 98),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u10 (R u6 Z688 6) 10),Z4376,(R u10 (R u6 Z688 6) 10),(R u10 (R u6 Z688 6) 10)⟩,⟨Z1502,Z5401,Z1502,Z1502⟩,⟨Z2417,(R Z6862 u128 128),Z2417,Z2417⟩,⟨(R Z3205 u128 128),Z7699,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u72 Z812 72),Z4612,(R u72 Z812 72),(R u72 Z812 72)⟩,⟨(R u91 Z1596 91),(R Z5709 u36 36),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2578,Z7146,Z2578,Z2578⟩,⟨Z3415,(R Z7811 u128 128),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3829,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1067 u5 5),Z5021,(R Z1067 u5 5),(R Z1067 u5 5)⟩,⟨(R u101 Z1987 101),Z6378,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨Z2850,(R Z7421 u85 85),Z2850,Z2850⟩⟩,⟨⟨(R u91 Z550 91),Z4182,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1378 91),(R Z5151 u36 36),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2304 101),Z6768,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7545 u128 128),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z729,(R Z4432 u36 36),Z729,Z729⟩,⟨Z1518,Z5441,Z1518,Z1518⟩,⟨Z2439,Z7059,Z2439,Z2439⟩,⟨(R Z3258 u128 128),(R Z7739 u98 98),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z883,Z4682,Z883,Z883⟩,⟨(R (R Z1656 u88 88) u128 128),(R Z5754 u36 36),(R (R Z1656 u88 88) u128 128),(R (R Z1656 u88 88) u128 128)⟩,⟨Z2627,(R Z7294 u85 85),Z2627,Z2627⟩,⟨Z3515,Z7846,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u72 Z185 72),Z3875,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u6 Z1115 6),Z5070,(R u6 Z1115 6),(R u6 Z1115 6)⟩,⟨(R u121 Z2096 121),(R Z6538 u98 98),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u56 (R u24 Z2872 24) 56),(R (R Z7452 u98 98) u128 128),(R u56 (R u24 Z2872 24) 56),(R u56 (R u24 Z2872 24) 56)⟩⟩,⟨⟨(R Z616 u108 108),Z4270,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u27 Z1395 27),Z5214,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2351 u38 38),(R Z6805 u128 128),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u57 Z3106 57),(R (R Z7592 u85 85) u98 98),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z764,Z4502,Z764,Z764⟩,⟨Z1537,Z5473,Z1537,Z1537⟩,⟨Z2455,(R Z7082 u85 85),Z2455,Z2455⟩,⟨Z3276,(R (R Z7762 u98 98) u128 128),Z3276,Z3276⟩⟩,⟨⟨Z924,Z4907,Z924,Z924⟩,⟨(R Z1789 u36 36),(R Z5788 u36 36),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2662,(R Z7326 u85 85),Z2662,Z2662⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3661,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z977 91),(R Z4956 u36 36),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R Z1870 u98 98) u108 108),Z6110,(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,⟨(R u101 Z2729 101),Z7372,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u72 Z384 72),Z4096,(R u72 Z384 72),(R u72 Z384 72)⟩,⟨(R u56 (R u24 Z1205 24) 56),Z5100,(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨(R u44 Z2175 44),Z6614,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u121 Z2938 121),(R Z7482 u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z674,(R Z4332 u36 36),Z674,Z674⟩,⟨Z1470,(R Z5375 u36 36),Z1470,Z1470⟩,⟨Z2389,(R Z6844 u98 98),Z2389,Z2389⟩,⟨Z3180,(R Z7627 u85 85),Z3180,Z3180⟩⟩,⟨⟨Z796,(R Z4568 u36 36),Z796,Z796⟩,⟨(R u27 Z1560 27),Z5591,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2551,(R Z7131 u98 98),Z2551,Z2551⟩,⟨Z3373,(R Z7790 u128 128),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z88,Z3752,Z88,Z88⟩,⟨Z1030,Z5003,Z1030,Z1030⟩,⟨(R u37 Z1959 37),(R Z6298 u85 85),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R (R Z2803 u102 102) u120 120),Z7403,(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩⟩,⟨⟨(R u10 Z472 10),(R Z4150 u36 36),(R u10 Z472 10),(R u10 Z472 10)⟩,⟨Z1318,Z5136,Z1318,Z1318⟩,⟨(R u44 Z2236 44),Z6733,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z2973 121),(R Z7525 u98 98),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z700,Z4398,Z700,Z700⟩,⟨Z1506,Z5409,Z1506,Z1506⟩,⟨Z2424,(R Z6873 u128 128),Z2424,Z2424⟩,⟨Z3209,Z7721,Z3209,Z3209⟩⟩,⟨⟨(R u72 Z817 72),Z4628,(R u72 Z817 72),(R u72 Z817 72)⟩,⟨(R u24 Z1617 24),(R Z5716 u36 36),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨Z2589,(R Z7151 u128 128),Z2589,Z2589⟩,⟨Z3443,Z7815,Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z139,Z3841,Z139,Z139⟩,⟨(R u24 (R u6 Z1098 6) 24),Z5029,(R u24 (R u6 Z1098 6) 24),(R u24 (R u6 Z1098 6) 24)⟩,⟨(R u101 Z1997 101),(R (R Z6410 u85 85) u98 98),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R Z2855 u120 120),Z7438,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z560,Z4204,Z560,Z560⟩,⟨(R u91 Z1382 91),Z5171,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2313 101),Z6774,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7564,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z745,Z4446,Z745,Z745⟩,⟨Z1524,(R Z5454 u36 36),Z1524,Z1524⟩,⟨Z2443,Z7066,Z2443,Z2443⟩,⟨Z3263,(R Z7744 u98 98),Z3263,Z3263⟩⟩,⟨⟨Z901,Z4690,Z901,Z901⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5765 u36 36),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2639,Z7299,Z2639,Z2639⟩,⟨Z3524,(R Z7852 u128 128),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3882,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R (R (R Z1145 u70 70) u85 85) u88 88),Z5074,(R (R (R Z1145 u70 70) u85 85) u88 88),(R (R (R Z1145 u70 70) u85 85) u88 88)⟩,⟨(R u121 Z2109 121),(R Z6554 u98 98),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u56 (R u24 Z2877 24) 56),Z7457,(R u56 (R u24 Z2877 24) 56),(R u56 (R u24 Z2877 24) 56)⟩⟩,⟨⟨(R Z639 u5 5),Z4280,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u27 Z1403 27),Z5261,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2356,(R Z6810 u85 85),Z2356,Z2356⟩,⟨(R u121 Z3132 121),(R (R (R Z7596 u85 85) u98 98) u128 128),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z771,(R Z4516 u36 36),Z771,Z771⟩,⟨Z1541,Z5481,Z1541,Z1541⟩,⟨Z2470,(R Z7094 u128 128),Z2470,Z2470⟩,⟨Z3280,(R Z7766 u98 98),Z3280,Z3280⟩⟩,⟨⟨Z928,Z4914,Z928,Z928⟩,⟨Z1801,Z5816,Z1801,Z1801⟩,⟨Z2677,Z7347,Z2677,Z2677⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3690,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z989,Z4960,Z989,Z989⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z6137,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R u101 Z2740 101),(R Z7376 u128 128),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R (R u72 (R Z400 u70 70) 72) u88 88),Z4116,(R (R u72 (R Z400 u70 70) 72) u88 88),(R (R u72 (R Z400 u70 70) 72) u88 88)⟩,⟨(R u24 Z1212 24),Z5112,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R Z2217 u108 108),Z6623,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2942 121),Z7486,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u10 Z678 10),Z4346,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨Z1489,(R Z5381 u36 36),Z1489,Z1489⟩,⟨Z2404,Z6848,Z2404,Z2404⟩,⟨Z3184,(R Z7688 u98 98),Z3184,Z3184⟩⟩,⟨⟨(R Z803 u8 8),(R Z4584 u36 36),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u27 Z1572 27),Z5606,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2560,(R Z7135 u98 98),Z2560,Z2560⟩,⟨Z3380,(R Z7795 u128 128),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3761,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1037 u88 88),Z5011,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u37 Z1969 37),Z6316,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u56 Z2811 56),(R Z7412 u85 85),(R u56 Z2811 56),(R u56 Z2811 56)⟩⟩,⟨⟨(R u10 (R Z481 u2 2) 10),Z4158,(R u10 (R Z481 u2 2) 10),(R u10 (R Z481 u2 2) 10)⟩,⟨Z1344,Z5140,Z1344,Z1344⟩,⟨(R u44 (R Z2245 u36 36) 44),Z6740,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u121 Z2977 121),(R Z7529 u98 98),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R (R Z718 u70 70) u74 74),Z4414,(R (R Z718 u70 70) u74 74),(R (R Z718 u70 70) u74 74)⟩,⟨Z1510,Z5420,Z1510,Z1510⟩,⟨Z2431,Z6878,Z2431,Z2431⟩,⟨Z3232,(R Z7729 u128 128),Z3232,Z3232⟩⟩,⟨⟨(R u72 Z821 72),Z4650,(R u72 Z821 72),(R u72 Z821 72)⟩,⟨(R u24 Z1623 24),Z5735,(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R Z2593 u98 98),Z7165,(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3469,Z7835,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u8 8) u36 36),Z3860,(R (R (R Z164 u2 2) u8 8) u36 36),(R (R (R Z164 u2 2) u8 8) u36 36)⟩,⟨(R u6 Z1105 6),Z5041,(R u6 Z1105 6),(R u6 Z1105 6)⟩,⟨Z2009,(R Z6426 u85 85),Z2009,Z2009⟩,⟨(R u56 (R u24 Z2863 24) 56),(R Z7443 u128 128),(R u56 (R u24 Z2863 24) 56),(R u56 (R u24 Z2863 24) 56)⟩⟩,⟨⟨(R u44 (R u10 Z580 10) 44),Z4220,(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨(R u91 Z1387 91),Z5177,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2322 101),(R Z6783 u98 98),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u44 Z3072 44),(R Z7580 u85 85),(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨Z753,Z4468,Z753,Z753⟩,⟨Z1529,Z5461,Z1529,Z1529⟩,⟨(R u44 Z2447 44),Z7071,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3268,(R Z7754 u98 98),Z3268,Z3268⟩⟩,⟨⟨Z911,Z4722,Z911,Z911⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5773 u36 36),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2646,Z7305,Z2646,Z2646⟩,Z3564⟩⟩,⟨⟨⟨(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38),Z4052,(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38),(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38)⟩,⟨(R u24 Z1158 24),Z5081,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u44 Z2128 44),(R Z6563 u98 98),(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨(R u57 Z2915 57),Z7462,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R Z644 u5 5),Z4290,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u91 Z1423 91),Z5316,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2365,(R Z6815 u85 85),Z2365,Z2365⟩,⟨(R u121 Z3142 121),(R Z7606 u85 85),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z775,Z4528,Z775,Z775⟩,⟨Z1545,Z5492,Z1545,Z1545⟩,⟨(R (R Z2484 u108 108) u128 128),(R Z7101 u85 85),(R (R Z2484 u108 108) u128 128),(R (R Z2484 u108 108) u128 128)⟩,⟨(R u56 Z3284 56),Z7771,(R u56 Z3284 56),(R u56 Z3284 56)⟩⟩,⟨⟨Z932,Z4926,Z932,Z932⟩,⟨Z1813,Z5852,Z1813,Z1813⟩,⟨Z2687,(R Z7353 u98 98),Z2687,Z2687⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3706,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u24 Z1002 24),Z4968,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u101 Z1897 101),(R Z6166 u128 128),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u56 Z2766 56),Z7388,(R u56 Z2766 56),(R u56 Z2766 56)⟩⟩,⟨⟨Z406,Z4128,Z406,Z406⟩,⟨(R u24 (R Z1222 u8 8) 24),(R Z5117 u36 36),(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨Z2222,Z6658,Z2222,Z2222⟩,⟨Z2946,(R Z7493 u85 85),Z2946,Z2946⟩⟩,⟨⟨(R u10 Z683 10),Z4364,(R u10 Z683 10),(R u10 Z683 10)⟩,⟨(R Z1498 u85 85),Z5388,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2412,Z6858,Z2412,Z2412⟩,⟨Z3201,(R Z7693 u98 98),Z3201,Z3201⟩⟩,⟨⟨(R u72 Z808 72),Z4594,(R u72 Z808 72),(R u72 Z808 72)⟩,⟨(R u91 Z1586 91),Z5656,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2567,Z7140,Z2567,Z2567⟩,⟨Z3386,Z7806,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3784,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1041 u88 88),(R Z5015 u36 36),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u37 Z1973 37),(R Z6362 u98 98),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2832,(R Z7417 u85 85),Z2832,Z2832⟩⟩,⟨⟨(R u91 Z541 91),Z4166,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1356 u74 74),Z5147,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u37 Z2281 37),Z6745,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z2981 121),(R Z7538 u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R Z723 u70 70) u74 74),Z4424,(R (R Z723 u70 70) u74 74),(R (R Z723 u70 70) u74 74)⟩,⟨Z1514,Z5432,Z1514,Z1514⟩,⟨Z2435,(R Z6883 u128 128),Z2435,Z2435⟩,⟨Z3237,(R Z7735 u98 98),Z3237,Z3237⟩⟩,⟨⟨(R u1 Z836 1),Z4666,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨Z1644,Z5745,Z1644,Z1644⟩,⟨Z2616,Z7170,Z2616,Z2616⟩,⟨Z3491,(R Z7839 u128 128),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3866,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u24 Z1110 24),Z5062,(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨(R u72 Z2055 72),(R Z6494 u98 98),(R u72 Z2055 72),(R u72 Z2055 72)⟩,⟨(R u56 Z2867 56),(R Z7448 u98 98),(R u56 Z2867 56),(R u56 Z2867 56)⟩⟩,⟨⟨(R Z612 u74 74),Z4256,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u91 Z1391 91),Z5191,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2342,(R Z6796 u98 98),Z2342,Z2342⟩,⟨(R Z3100 u128 128),(R (R Z7587 u85 85) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z758,(R Z4476 u36 36),Z758,Z758⟩,⟨Z1533,(R Z5465 u36 36),Z1533,Z1533⟩,⟨Z2451,Z7076,Z2451,Z2451⟩,⟨(R u56 Z3272 56),(R (R Z7758 u98 98) u128 128),(R u56 Z3272 56),(R u56 Z3272 56)⟩⟩,⟨⟨Z918,Z4732,Z918,Z918⟩,⟨Z1765,(R Z5780 u36 36),Z1765,Z1765⟩,⟨(R u56 Z2652 56),Z7315,(R u56 Z2652 56),(R u56 Z2652 56)⟩,Z3572⟩⟩,⟨⟨⟨(R (R Z323 u5 5) u8 8),Z4072,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1194,Z5086,Z1194,Z1194⟩,⟨(R u10 Z2135 10),Z6570,(R u10 Z2135 10),(R u10 Z2135 10)⟩,⟨(R u121 Z2930 121),(R Z7467 u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z665,Z4304,Z665,Z665⟩,⟨(R u91 Z1427 91),(R Z5330 u36 36),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2374,Z6835,Z2374,Z2374⟩,⟨(R u121 Z3150 121),(R Z7610 u85 85),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z780,Z4542,Z780,Z780⟩,⟨Z1549,Z5533,Z1549,Z1549⟩,⟨(R u57 Z2490 57),(R Z7118 u98 98),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3341,(R Z7775 u128 128),Z3341,Z3341⟩⟩,⟨⟨(R u27 Z941 27),Z4938,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1850,Z5959,Z1850,Z1850⟩,⟨(R Z2694 u120 120),(R Z7358 u98 98),(R Z2694 u120 120),(R Z2694 u120 120)⟩,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3645,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u91 Z967 91),Z4949,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R Z1866 u98 98) u108 108),(R Z6026 u128 128),(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,⟨Z2700,Z7368,Z2700,Z2700⟩⟩,⟨⟨(R u72 Z335 72),Z4088,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R Z1199 u88 88),(R Z5092 u36 36),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R (R Z2168 u74 74) u98 98),(R Z6600 u128 128),(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,⟨(R u121 Z2935 121),Z7479,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z671,Z4322,Z671,Z671⟩,⟨Z1447,Z5371,Z1447,Z1447⟩,⟨(R Z2381 u102 102),(R Z6840 u98 98),(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3173,(R Z7621 u85 85),Z3173,Z3173⟩⟩,⟨⟨Z789,(R Z4556 u36 36),Z789,Z789⟩,⟨(R u27 Z1554 27),Z5570,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2537,(R Z7127 u128 128),Z2537,Z2537⟩,⟨Z3357,(R Z7786 u128 128),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3746,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1019,Z4991,Z1019,Z1019⟩,⟨(R u101 Z1903 101),Z6264,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2797,(R Z7397 u128 128),Z2797,Z2797⟩⟩,⟨⟨(R u65 Z450 65),Z4142,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5128 u36 36),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u44 Z2230 44),(R Z6700 u128 128),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u57 Z2953 57),Z7513,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u10 (R u6 Z689 6) 10),Z4380,(R u10 (R u6 Z689 6) 10),(R u10 (R u6 Z689 6) 10)⟩,⟨Z1503,Z5402,Z1503,Z1503⟩,⟨Z2418,Z6869,Z2418,Z2418⟩,⟨(R Z3206 u128 128),(R Z7704 u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z813,Z4616,Z813,Z813⟩,⟨(R u91 Z1597 91),(R Z5710 u36 36),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2580,Z7148,Z2580,Z2580⟩,⟨Z3417,Z7812,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3830,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1095,Z5022,Z1095,Z1095⟩,⟨(R u101 Z1988 101),(R Z6398 u128 128),(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨Z2852,(R (R Z7422 u85 85) u128 128),Z2852,Z2852⟩⟩,⟨⟨(R u91 Z554 91),Z4184,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1379 91),(R Z5154 u36 36),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2307 101),(R Z6769 u98 98),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7552,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z732,Z4436,Z732,Z732⟩,⟨Z1519,Z5443,Z1519,Z1519⟩,⟨(R u44 Z2440 44),Z7060,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨(R Z3259 u128 128),(R (R Z7740 u98 98) u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z894,Z4684,Z894,Z894⟩,⟨(R (R Z1657 u88 88) u128 128),(R Z5758 u36 36),(R (R Z1657 u88 88) u128 128),(R (R Z1657 u88 88) u128 128)⟩,⟨Z2630,Z7296,Z2630,Z2630⟩,⟨Z3517,(R Z7848 u128 128),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u72 Z186 72),Z3879,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1139,Z5071,Z1139,Z1139⟩,⟨(R u121 Z2100 121),(R Z6540 u98 98),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u56 (R u24 Z2874 24) 56),Z7453,(R u56 (R u24 Z2874 24) 56),(R u56 (R u24 Z2874 24) 56)⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z4272,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R u27 Z1396 27),Z5215,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2353 u38 38),(R Z6807 u85 85),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u57 Z3112 57),(R (R Z7593 u85 85) u98 98),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z765,Z4506,Z765,Z765⟩,⟨Z1538,Z5474,Z1538,Z1538⟩,⟨Z2459,Z7086,Z2459,Z2459⟩,⟨Z3277,(R Z7763 u98 98),Z3277,Z3277⟩⟩,⟨⟨Z925,Z4910,Z925,Z925⟩,⟨Z1797,Z5789,Z1797,Z1797⟩,⟨(R u56 Z2665 56),(R Z7329 u85 85),(R u56 Z2665 56),(R u56 Z2665 56)⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3663,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z979 91),Z4957,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1879 37),Z6111,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u101 Z2732 101),Z7373,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u72 Z386 72),Z4098,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u24 Z1206 24),Z5101,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2207,Z6616,Z2207,Z2207⟩,⟨(R u121 Z2939 121),Z7483,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z675,Z4336,Z675,Z675⟩,⟨Z1476,(R Z5376 u36 36),Z1476,Z1476⟩,⟨Z2392,(R Z6845 u98 98),Z2392,Z2392⟩,⟨Z3181,(R (R Z7629 u85 85) u128 128),Z3181,Z3181⟩⟩,⟨⟨(R Z798 u8 8),(R Z4578 u36 36),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u27 Z1565 27),Z5596,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2553,(R Z7132 u98 98),Z2553,Z2553⟩,⟨Z3375,Z7792,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3753,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1031,Z5005,Z1031,Z1031⟩,⟨(R u37 Z1960 37),Z6308,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R Z2804 u102 102),Z7405,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R u10 Z475 10),(R Z4152 u36 36),(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u10 Z1324 10),Z5137,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R u44 Z2239 44),Z6737,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z2974 121),(R Z7526 u98 98),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z701,Z4404,Z701,Z701⟩,⟨Z1507,Z5415,Z1507,Z1507⟩,⟨Z2427,Z6874,Z2427,Z2427⟩,⟨(R Z3210 u128 128),(R Z7722 u128 128),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨(R u72 Z818 72),Z4640,(R u72 Z818 72),(R u72 Z818 72)⟩,⟨(R u24 Z1620 24),Z5718,(R u24 Z1620 24),(R u24 Z1620 24)⟩,⟨(R Z2590 u98 98),Z7159,(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3446,(R Z7816 u128 128),Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z141,Z3854,Z141,Z141⟩,⟨(R u24 Z1099 24),Z5033,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R u101 Z1998 101),(R (R Z6412 u85 85) u98 98),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R Z2856 u120 120),Z7439,(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨Z565,Z4212,Z565,Z565⟩,⟨(R u91 Z1383 91),Z5172,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2316 101),Z6775,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7566 u128 128),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z750,Z4448,Z750,Z750⟩,⟨Z1526,Z5455,Z1526,Z1526⟩,⟨Z2444,(R Z7067 u128 128),Z2444,Z2444⟩,⟨Z3265,(R Z7745 u98 98),Z3265,Z3265⟩⟩,⟨⟨(R Z904 u2 2),Z4692,(R Z904 u2 2),(R Z904 u2 2)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z5767 u36 36),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2641,Z7301,Z2641,Z2641⟩,Z3546⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3883,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1148,Z5077,Z1148,Z1148⟩,⟨Z2112,(R Z6556 u98 98),Z2112,Z2112⟩,⟨(R u56 (R u24 Z2878 24) 56),Z7458,(R u56 (R u24 Z2878 24) 56),(R u56 (R u24 Z2878 24) 56)⟩⟩,⟨⟨(R Z640 u5 5),Z4284,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u27 Z1404 27),Z5266,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2358,(R Z6812 u85 85),Z2358,Z2358⟩,⟨(R u121 Z3136 121),(R Z7597 u85 85),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z772,Z4520,Z772,Z772⟩,⟨Z1542,Z5485,Z1542,Z1542⟩,⟨Z2476,(R Z7096 u85 85),Z2476,Z2476⟩,⟨(R u56 Z3281 56),(R (R Z7767 u98 98) u128 128),(R u56 Z3281 56),(R u56 Z3281 56)⟩⟩,⟨⟨Z929,Z4918,Z929,Z929⟩,⟨Z1808,Z5820,Z1808,Z1808⟩,⟨Z2681,Z7349,Z2681,Z2681⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3691,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u24 Z990 24),Z4963,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u101 Z1894 101),Z6138,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R Z2748 u85 85),Z7383,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R (R u72 (R Z402 u70 70) 72) u88 88),Z4122,(R (R u72 (R Z402 u70 70) 72) u88 88),(R (R u72 (R Z402 u70 70) 72) u88 88)⟩,⟨(R u56 (R u24 Z1214 24) 56),Z5113,(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨(R Z2219 u108 108),Z6624,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2943 121),(R Z7487 u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u6 Z679 6),Z4348,(R u6 Z679 6),(R u6 Z679 6)⟩,⟨(R Z1494 u85 85),Z5382,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2407,Z6850,Z2407,Z2407⟩,⟨Z3192,(R Z7689 u98 98),Z3192,Z3192⟩⟩,⟨⟨Z804,(R Z4586 u36 36),Z804,Z804⟩,⟨(R u91 Z1580 91),(R Z5610 u36 36),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2561,(R (R Z7136 u98 98) u128 128),Z2561,Z2561⟩,⟨Z3382,(R Z7796 u128 128),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3775,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1038 u88 88),(R Z5012 u36 36),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u37 Z1970 37),Z6332,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u56 Z2813 56),(R (R Z7413 u85 85) u98 98),(R u56 Z2813 56),(R u56 Z2813 56)⟩⟩,⟨⟨(R u10 (R Z484 u2 2) 10),Z4160,(R u10 (R Z484 u2 2) 10),(R u10 (R Z484 u2 2) 10)⟩,⟨Z1351,Z5141,Z1351,Z1351⟩,⟨(R u44 Z2246 44),Z6742,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u121 Z2978 121),(R (R Z7530 u98 98) u128 128),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R (R Z719 u70 70) u74 74),Z4416,(R (R Z719 u70 70) u74 74),(R (R Z719 u70 70) u74 74)⟩,⟨Z1511,(R Z5421 u36 36),Z1511,Z1511⟩,⟨Z2432,(R Z6880 u128 128),Z2432,Z2432⟩,⟨Z3233,(R Z7731 u128 128),Z3233,Z3233⟩⟩,⟨⟨Z822,Z4652,Z822,Z822⟩,⟨(R u24 Z1626 24),Z5736,(R u24 Z1626 24),(R u24 Z1626 24)⟩,⟨Z2594,(R Z7166 u128 128),Z2594,Z2594⟩,⟨Z3470,(R Z7836 u128 128),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u36 36),Z3861,(R (R Z165 u2 2) u36 36),(R (R Z165 u2 2) u36 36)⟩,⟨(R u24 (R u6 Z1107 6) 24),Z5048,(R u24 (R u6 Z1107 6) 24),(R u24 (R u6 Z1107 6) 24)⟩,⟨Z2011,(R Z6442 u85 85),Z2011,Z2011⟩,⟨(R u56 Z2864 56),(R Z7444 u98 98),(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨(R u44 Z583 44),Z4230,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u91 Z1388 91),Z5180,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2325,Z6789,Z2325,Z2325⟩,⟨Z3074,(R Z7582 u85 85),Z3074,Z3074⟩⟩,⟨⟨Z754,Z4470,Z754,Z754⟩,⟨Z1530,Z5462,Z1530,Z1530⟩,⟨(R u44 Z2448 44),(R Z7072 u98 98),(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨(R u56 Z3269 56),(R Z7755 u98 98),(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩,⟨⟨Z913,Z4724,Z913,Z913⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5774 u36 36),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2647,(R Z7306 u128 128),Z2647,Z2647⟩,Z3566⟩⟩,⟨⟨⟨(R (R u6 (R (R Z272 u2 2) u5 5) 6) u38 38),Z4060,(R (R u6 (R (R Z272 u2 2) u5 5) 6) u38 38),(R (R u6 (R (R Z272 u2 2) u5 5) 6) u38 38)⟩,⟨Z1160,Z5082,Z1160,Z1160⟩,⟨(R u44 (R u10 Z2130 10) 44),(R Z6564 u98 98),(R u44 (R u10 Z2130 10) 44),(R u44 (R u10 Z2130 10) 44)⟩,⟨(R u57 Z2916 57),Z7463,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z647,Z4292,Z647,Z647⟩,⟨(R u91 Z1424 91),Z5318,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2367,(R (R Z6817 u85 85) u128 128),Z2367,Z2367⟩,⟨(R u121 Z3143 121),(R Z7607 u85 85),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z776,Z4530,Z776,Z776⟩,⟨Z1546,Z5493,Z1546,Z1546⟩,⟨(R Z2485 u128 128),(R Z7104 u85 85),(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3322,Z7772,Z3322,Z3322⟩⟩,⟨⟨Z933,Z4928,Z933,Z933⟩,⟨Z1814,Z5854,Z1814,Z1814⟩,⟨Z2688,(R Z7354 u98 98),Z2688,Z2688⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3726,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1005,(R Z4969 u36 36),Z1005,Z1005⟩,⟨(R u101 Z1898 101),(R Z6168 u128 128),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2771,Z7390,Z2771,Z2771⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z4130,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5120,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u44 Z2224 44),Z6660,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u57 Z2947 57),(R Z7495 u85 85),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u10 Z684 10),Z4368,(R u10 Z684 10),(R u10 Z684 10)⟩,⟨(R Z1499 u85 85),Z5390,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2414,Z6859,Z2414,Z2414⟩,⟨Z3202,(R Z7694 u98 98),Z3202,Z3202⟩⟩,⟨⟨Z809,Z4596,Z809,Z809⟩,⟨(R u91 Z1590 91),Z5661,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2568,Z7141,Z2568,Z2568⟩,⟨Z3388,(R Z7807 u128 128),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3792,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1063 u5 5),(R Z5018 u36 36),(R Z1063 u5 5),(R Z1063 u5 5)⟩,⟨(R u37 Z1974 37),(R Z6364 u98 98),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2843,(R Z7418 u85 85),Z2843,Z2843⟩⟩,⟨⟨(R u91 Z544 91),Z4168,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1357 u74 74),(R Z5148 u36 36),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u37 Z2284 37),Z6746,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2982 121),Z7540,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z724,Z4426,Z724,Z724⟩,⟨Z1515,Z5434,Z1515,Z1515⟩,⟨(R u44 Z2436 44),Z7053,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3251,(R Z7736 u98 98),Z3251,Z3251⟩⟩,⟨⟨(R u65 Z859 65),Z4668,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R Z1653 u88 88),Z5750,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2621,(R Z7171 u128 128),Z2621,Z2621⟩,⟨Z3495,Z7840,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),Z3868,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R u24 (R u6 Z1111 6) 24),Z5064,(R u24 (R u6 Z1111 6) 24),(R u24 (R u6 Z1111 6) 24)⟩,⟨(R (R Z2058 u102 102) u120 120),(R Z6496 u98 98),(R (R Z2058 u102 102) u120 120),(R (R Z2058 u102 102) u120 120)⟩,⟨(R u56 (R u24 Z2868 24) 56),(R Z7449 u98 98),(R u56 (R u24 Z2868 24) 56),(R u56 (R u24 Z2868 24) 56)⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z4260,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R u91 Z1392 91),Z5192,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2345,Z6798,Z2345,Z2345⟩,⟨(R (R Z3101 u108 108) u128 128),(R (R Z7588 u85 85) u98 98),(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨Z759,Z4488,Z759,Z759⟩,⟨Z1534,(R Z5466 u36 36),Z1534,Z1534⟩,⟨(R u44 Z2452 44),Z7078,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨(R u56 Z3273 56),(R Z7759 u98 98),(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩,⟨⟨Z920,Z4904,Z920,Z920⟩,⟨(R Z1786 u36 36),(R Z5782 u36 36),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u56 Z2654 56),(R Z7321 u85 85),(R u56 Z2654 56),(R u56 Z2654 56)⟩,Z3575⟩⟩,⟨⟨⟨(R (R Z324 u5 5) u8 8),Z4076,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R (R Z1195 u85 85) u88 88),Z5087,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R (R Z2164 u98 98) u108 108),Z6572,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u121 Z2931 121),Z7474,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z666,Z4308,Z666,Z666⟩,⟨(R u91 Z1428 91),Z5333,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2376 u102 102),Z6836,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3155,(R (R Z7611 u85 85) u128 128),Z3155,Z3155⟩⟩,⟨⟨Z781,Z4544,Z781,Z781⟩,⟨Z1550,Z5535,Z1550,Z1550⟩,⟨(R u57 Z2499 57),Z7123,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3351,Z7782,Z3351,Z3351⟩⟩,⟨⟨(R u27 Z945 27),Z4941,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1851,(R Z5990 u98 98),Z1851,Z1851⟩,⟨(R Z2695 u120 120),(R Z7359 u98 98),(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3639⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33617 ok33617)
