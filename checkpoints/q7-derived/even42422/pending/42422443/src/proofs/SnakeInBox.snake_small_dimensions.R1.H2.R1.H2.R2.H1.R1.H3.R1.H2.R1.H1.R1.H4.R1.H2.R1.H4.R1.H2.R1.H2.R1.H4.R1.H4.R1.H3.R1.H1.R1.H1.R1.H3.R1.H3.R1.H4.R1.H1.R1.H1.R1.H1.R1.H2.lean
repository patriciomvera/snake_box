import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s37965 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195173) (lf 1044923081459990560) (lf 57349)) (node (lf 11342766243) (lf 117658348077086) (lf 11342766243) (lf 11342766243)) (node (lf 9445602264933327044768) (lf 1008911877164236864) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 7449976939) (lf 999920075568562268) (lf 7449976939) (lf 7449976939))) (node (node (lf 17985536004) (lf 3178861) (lf 8781713118765142343716) (lf 17985536004)) (node (lf 59927477755949) (lf 14362214486) (lf 59927477755949) (lf 59927477755949)) (node (lf 7852499029) (lf 12013600776) (lf 7852499029) (lf 7852499029)) (node (lf 958563) (lf 90169080578056) (lf 958563) (lf 958563))) (node (node (lf 828750302635278472) (lf 107212585173016) (lf 8781695121958818873412) (lf 828750302635278472)) (node (lf 1466515) (lf 8412426952121298173980) (lf 1466515) (lf 1466515)) (node (lf 1135030266232471708) (lf 1112518860668239898) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 8523833403) (lf 8560009904213916385294) (lf 8523833403) (lf 8523833403))) (node (node (lf 1318945) (lf 1135023667417153620) (lf 1318945) (lf 1318945)) (node (lf 68723570860085) (lf 9371720695450234617886) (lf 68723570860085) (lf 68723570860085)) (node (lf 107598382910851810972958756) (lf 990888681219186736) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 70926889590897) (lf 8117306067439661121562) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 1335431) (lf 3522869) (lf 8191345248612301635616) (lf 1335431)) (node (lf 57727649128485) (lf 11275206696) (lf 57727649128485) (lf 57727649128485)) (node (lf 954873085387358340) (lf 1035953272043389028) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 68727060930605) (lf 1062977062656868403) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1237139) (lf 3473779) (lf 129754184122416) (lf 1237139)) (node (lf 12819243183) (lf 17046683760) (lf 12819243183) (lf 12819243183)) (node (lf 8120885333) (lf 1112518859460280328) (lf 8120885333) (lf 8120885333)) (node (lf 2056371) (lf 990866690986704904) (lf 2056371) (lf 2056371))) (node (node (lf 981886983818403986) (lf 1026927928699289640) (lf 140753058660456) (lf 981886983818403986)) (node (lf 1515699) (lf 9150359765465805717532) (lf 1515699) (lf 1515699)) (node (lf 140202833862815) (lf 10738393120) (lf 140202833862815) (lf 140202833862815)) (node (lf 70926889361469) (lf 8191147080333092323342) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 123705863938201) (lf 1117019164512288870) (lf 123705863938201) (lf 123705863938201)) (node (lf 95509714830349899919622172) (lf 9150548923247225389096) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 134706081079461) (lf 135804450734140) (lf 134706081079461) (lf 134706081079461)) (node (lf 141304359002305) (lf 1071941381091983386) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 1351813) (lf 3522881) (lf 8117360116132747804708) (lf 1351813)) (node (lf 128104984289445) (lf 102266661453876) (lf 128104984289445) (lf 128104984289445)) (node (lf 1794243) (lf 9298276029010826690656) (lf 1794243) (lf 1794243)) (node (lf 62129856897071) (lf 7231763262812585050120) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 14295670937) (lf 3383707) (lf 1153029265336860732) (lf 14295670937)) (node (lf 1450033) (lf 7822194189957278826520) (lf 1450033) (lf 1450033)) (node (lf 14832853203) (lf 12013649934) (lf 14832853203) (lf 14832853203)) (node (lf 16980582645) (lf 130851011411976) (lf 16980582645) (lf 16980582645))) (node (node (lf 14832378013) (lf 878307492533633076) (lf 8781713150650979549278) (lf 14832378013)) (node (lf 4362543157) (lf 900825489059872796) (lf 4362543157) (lf 4362543157)) (node (lf 6510321697) (lf 90163980427300) (lf 6510321697) (lf 6510321697)) (node (lf 1153060609606910172) (lf 8781532962685419290638) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1368227) (lf 105563317338136) (lf 1368227) (lf 1368227)) (node (lf 17114341567) (lf 9297996777246626889772) (lf 17114341567) (lf 17114341567)) (node (lf 1108013067185963174) (lf 999906881429028932) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3252619) (lf 8707854079378573721626) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1188963496369373188) (lf 3244381) (lf 122056797306916) (lf 1188963496369373188)) (node (lf 15772016813) (lf 139650862661696) (lf 15772016813) (lf 15772016813)) (node (lf 15034073288) (lf 1112467182413004808) (lf 15034073288) (lf 15034073288)) (node (lf 9372022478413690945710) (lf 8559982879317617229832) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 14429642899) (lf 12885450816) (lf 120959433146436) (lf 14429642899)) (node (lf 106114751783081) (lf 1008889886931681304) (lf 106114751783081) (lf 106114751783081)) (node (lf 12839366271999406669852) (lf 1152999578523328526) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2089207) (lf 9445804897225986129928) (lf 2089207) (lf 2089207))) (node (node (lf 122606352326811) (lf 963877535526600768) (lf 122606352326811) (lf 122606352326811)) (node (lf 12416524441) (lf 8486529180390187106332) (lf 12416524441) (lf 12416524441)) (node (lf 15772459235) (lf 1062947929356861476) (lf 15772459235) (lf 15772459235)) (node (lf 9445881521099734106334) (lf 8707908115977032499214) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 125905692598437) (lf 13423050780) (lf 125905692598437) (lf 125905692598437)) (node (lf 96716463925156082222497824) (lf 9298167914032467279916) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 128108608659657) (lf 14898937907) (lf 128108608659657) (lf 128108608659657)) (node (lf 3162383) (lf 90170691190816) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 155655) (lf 3408169) (lf 8117450185926272122912) (lf 155655)) (node (lf 11745419427) (lf 138549069316126) (lf 11745419427) (lf 11745419427)) (node (lf 811075) (lf 9150620994035402981440) (lf 811075) (lf 811075)) (node (lf 15906726115) (lf 1112516666074136668) (lf 15906726115) (lf 15906726115))) (node (node (lf 1215997190170861574) (lf 3309933) (lf 11811651632) (lf 1215997190170861574)) (node (lf 7315365933) (lf 125359358771296) (lf 7315365933) (lf 7315365933)) (node (lf 14295916741) (lf 990890333439754248) (lf 14295916741) (lf 14295916741)) (node (lf 111830139851395718072385586) (lf 8707601867903835865096) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10404224882845128286226) (lf 109964250284060) (lf 9445804930211334963268) (lf 10404224882845128286226)) (node (lf 11363716797751741530148) (lf 8412471988117571960860) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 69825498701855) (lf 1112479278651703328) (lf 69825498701855) (lf 69825498701855)) (node (lf 16980598971) (lf 738668408241160206) (lf 16980598971) (lf 16980598971))) (node (node (lf 53330676293657) (lf 1026943873429831776) (lf 53330676293657) (lf 53330676293657)) (node (lf 35738221977645) (lf 7084324435803647606824) (lf 35738221977645) (lf 35738221977645)) (node (lf 128108474425541) (lf 999895882286219312) (lf 128108474425541) (lf 128108474425541)) (node (lf 70926889525313) (lf 8781388854094412939290) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 1597603) (lf 3473719) (lf 9445723845626832846880) (lf 1597603)) (node (lf 57727649128457) (lf 98967589650476) (lf 57727649128457) (lf 57727649128457)) (node (lf 15638012101) (lf 1117019164847833190) (lf 15638012101) (lf 15638012101)) (node (lf 13429788193594314407980) (lf 1112519965414375528) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 14161207443) (lf 3424633) (lf 8560280138883256778800) (lf 14161207443)) (node (lf 131403519221927) (lf 6346382606463792283672) (lf 131403519221927) (lf 131403519221927)) (node (lf 8120885273) (lf 1112477078420455438) (lf 8120885273) (lf 8120885273)) (node (lf 9224480056518695862450) (lf 1071931485487333384) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 33537319477275) (lf 1135014319756378152) (lf 8560289170271767347292) (lf 33537319477275)) (node (lf 2023609) (lf 6862972507520915324956) (lf 2023609) (lf 2023609)) (node (lf 9371954918371161194654) (lf 990879886938439712) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 114852675792889672658419772) (lf 882783596854083598) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1008894837821505688) (lf 136352529055856) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 4362592315) (lf 1026913081534218280) (lf 4362592315) (lf 4362592315)) (node (lf 9003074085041039229092) (lf 135805256138812) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 141304224751841) (lf 8560172040397571784730) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 1006706695) (lf 3227973) (lf 882795691481989156) (lf 1006706695)) (node (lf 101716705222793) (lf 116560715481146) (lf 101716705222793) (lf 101716705222793)) (node (lf 1695823) (lf 9298194966416557129828) (lf 1695823) (lf 1695823)) (node (lf 110621361578709332567834670) (lf 8559928836122088685576) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 954862087519273106) (lf 3178881) (lf 15838576700) (lf 954862087519273106)) (node (lf 62125695688745) (lf 8265006119719660945432) (lf 62125695688745) (lf 62125695688745)) (node (lf 16846151899) (lf 999877188910473230) (lf 16846151899) (lf 16846151899)) (node (lf 16980549861) (lf 8707854069482969071624) (lf 16980549861) (lf 16980549861))) (node (node (lf 52229017165851) (lf 107214464221236) (lf 9445795942803289505896) (lf 52229017165851)) (node (lf 4362543129) (lf 1026930676673052700) (lf 4362543129) (lf 4362543129)) (node (lf 141302345490653) (lf 882795694904606756) (lf 141302345490653) (lf 141302345490653)) (node (lf 70927023726687) (lf 127552879132686) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 55528357437477) (lf 123155503644696) (lf 55528357437477) (lf 55528357437477)) (node (lf 12819226783) (lf 9371810775139363586092) (lf 12819226783) (lf 12819226783)) (node (lf 62129454243941) (lf 1044942877702815812) (lf 62129454243941) (lf 62129454243941)) (node (lf 3383707) (lf 8707863086577828479002) (lf 3383707) (lf 3383707)))) (node (node (node (lf 92919001325703) (lf 3162463) (lf 140748495257636) (lf 92919001325703)) (node (lf 15772016803) (lf 1638512) (lf 15772016803) (lf 15772016803)) (node (lf 5839167571) (lf 806234502379896840) (lf 5839167571) (lf 5839167571)) (node (lf 70926084202601) (lf 6493974564656153624584) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 7895918115861830975622) (lf 15033983072) (lf 130855037943876) (lf 7895918115861830975622)) (node (lf 97318457409704) (lf 1026904285441196056) (lf 97318457409704) (lf 97318457409704)) (node (lf 123709890978005) (lf 84666422288410) (lf 123709890978005) (lf 123709890978005)) (node (lf 8658034793) (lf 84671925010446) (lf 8658034793) (lf 8658034793))) (node (node (lf 87421577519247) (lf 107215269527616) (lf 87421577519247) (lf 87421577519247)) (node (lf 1531963) (lf 1035913683719208988) (lf 1531963) (lf 1531963)) (node (lf 1876069) (lf 1153011673150677028) (lf 1876069) (lf 1876069)) (node (lf 9408965512754617893054) (lf 9445795893325266255886) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 125906229502117) (lf 125354795368476) (lf 125906229502117) (lf 125906229502117)) (node (lf 96718788228420168508112928) (lf 9372062976718496792620) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 128108608430249) (lf 15570722920) (lf 128108608430249) (lf 128108608430249)) (node (lf 3293455) (lf 8707601881097975398432) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 548883) (lf 3211569) (lf 8781532972581023940640) (lf 548883)) (node (lf 15503515783) (lf 102265856147496) (lf 15503515783) (lf 15503515783)) (node (lf 1613893) (lf 9372062987713613070400) (lf 1613893) (lf 1613893)) (node (lf 16846282987) (lf 1071977669606621276) (lf 16846282987) (lf 16846282987))) (node (node (lf 9961593105864873598982) (lf 3309935) (lf 8191237171017337569328) (lf 9961593105864873598982)) (node (lf 130304007577765) (lf 139653010145376) (lf 130304007577765) (lf 130304007577765)) (node (lf 16443416773) (lf 999897532694511624) (lf 16443416773) (lf 16443416773)) (node (lf 2007251) (lf 96766150443016) (lf 2007251) (lf 2007251))) (node (node (lf 10404369013426501148690) (lf 1116999920441557020) (lf 130856648556636) (lf 10404369013426501148690)) (node (lf 466995) (lf 9297915703657241051164) (lf 466995) (lf 466995)) (node (lf 105785658228184424664121374) (lf 87968916668448) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 16846250171) (lf 8191093037137563779086) (lf 16846250171) (lf 16846250171))) (node (node (lf 10625756967207516225560) (lf 1135030264486920288) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 68723839311917) (lf 1026930677478359080) (lf 68723839311917) (lf 68723839311917)) (node (lf 125909316706469) (lf 1112518862144634928) (lf 125909316706469) (lf 125909316706469)) (node (lf 70926620958785) (lf 8191147086930162090010) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 2483101701) (lf 3178813) (lf 8707908125872637149216) (lf 2483101701)) (node (lf 97318121824421) (lf 11543642156) (lf 97318121824421) (lf 97318121824421)) (node (lf 127556839309448) (lf 1144050658216755320) (lf 127556839309448) (lf 127556839309448)) (node (lf 139104127590573) (lf 1153057309863182440) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14295441555) (lf 3187075) (lf 8707863098672456384560) (lf 14295441555)) (node (lf 11745419407) (lf 9297861658262689251352) (lf 11745419407) (lf 11745419407)) (node (lf 8120967193) (lf 78069352521742) (lf 8120967193) (lf 8120967193)) (node (lf 8121131093) (lf 8560172030501967134728) (lf 8121131093) (lf 8121131093))) (node (node (lf 4093911069) (lf 107213927350316) (lf 8707908158857985982556) (lf 4093911069)) (node (lf 1564839) (lf 9371756723147742019612) (lf 1564839) (lf 1564839)) (node (lf 1843297) (lf 1112516662047604768) (lf 1843297) (lf 1843297)) (node (lf 139105067180253) (lf 1044913185855340558) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1008911880453062808) (lf 1135043458626453624) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 4228341791) (lf 9298194933431208296488) (lf 4228341791) (lf 4228341791)) (node (lf 9003074085041038983332) (lf 135805658841148) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 1157564759124410592) (lf 120956614574106) (lf 1157564759124410592) (lf 1157564759124410592)))) (node (node (node (lf 9597689991) (lf 3162443) (lf 1062939679261163556) (lf 9597689991)) (node (lf 6789194545579406164104) (lf 138550948364346) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1827023) (lf 1117019159479058534) (lf 1827023) (lf 1827023)) (node (lf 140203773485231) (lf 5903651732698609958920) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 2080579607) (lf 13087473688) (lf 1044956066809086012) (lf 2080579607)) (node (lf 62126769446957) (lf 1117002668952191000) (lf 62126769446957) (lf 62126769446957)) (node (lf 9224371956933029675162) (lf 1112516660839645198) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16443547829) (lf 8707863076682223829000) (lf 16443547829) (lf 16443547829))) (node (node (lf 52228882915351) (lf 878307492936286266) (lf 52228882915351) (lf 52228882915351)) (node (lf 8120639513) (lf 8412670146501176623132) (lf 8120639513) (lf 8120639513)) (node (lf 17248821469) (lf 16577232932) (lf 17248821469) (lf 17248821469)) (node (lf 141304358985967) (lf 8191345238716696985614) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 88255274378863047984037892) (lf 138548666662936) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 35738356162593) (lf 7896161321232462676012) (lf 35738356162593) (lf 35738356162593)) (node (lf 62129454243881) (lf 1112518863486812228) (lf 62129454243881) (lf 62129454243881)) (node (lf 3260681) (lf 8781695098869074690074) (lf 3260681) (lf 3260681)))) (node (node (node (lf 110512261243017) (lf 3391845) (lf 8781641061171104284708) (lf 110512261243017)) (node (lf 128655344124076) (lf 117661971955796) (lf 128655344124076) (lf 128655344124076)) (node (lf 14698602707) (lf 74770817638408) (lf 14698602707) (lf 14698602707)) (node (lf 62129722695729) (lf 8117288043145546956808) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 2214797321) (lf 1597552) (lf 8707854102468317904964) (lf 2214797321)) (node (lf 1466419) (lf 1116976278525575192) (lf 1466419) (lf 1466419)) (node (lf 139103322218709) (lf 882790197346467866) (lf 139103322218709) (lf 139103322218709)) (node (lf 9445854497302812360888) (lf 9445426598155821203470) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 122606218043535) (lf 123158725681248) (lf 122606218043535) (lf 122606218043535)) (node (lf 12819325083) (lf 1134992876326748188) (lf 12819325083) (lf 12819325083)) (node (lf 59930430971973) (lf 882802288551682096) (lf 59930430971973) (lf 59930430971973)) (node (lf 70927023841377) (lf 87971265249306) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 8412490009117514285188) (lf 138548935098396) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 106115288670369) (lf 8265006135112823734324) (lf 106115288670369) (lf 106115288670369)) (node (lf 136904835670185) (lf 15839158380) (lf 136904835670185) (lf 136904835670185)) (node (lf 3277083) (lf 96767761055776) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 1204357) (lf 3375413) (lf 127554087092256) (lf 1204357)) (node (lf 22542605918217) (lf 117659019165736) (lf 22542605918217) (lf 22542605918217)) (node (lf 11953940565910645915652) (lf 117661166862422) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1941613) (lf 1112516666208354398) (lf 1941613) (lf 1941613))) (node (node (lf 113261375774854) (lf 3482023) (lf 9445615768031868780592) (lf 113261375774854)) (node (lf 61027123601455) (lf 15435956326) (lf 61027123601455) (lf 61027123601455)) (node (lf 1108007568553951382) (lf 1044933528968298504) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2023635) (lf 8707655911099364409352) (lf 2023635) (lf 2023635))) (node (node (lf 102815008776339) (lf 1116999920575774750) (lf 130856782774366) (lf 102815008776339)) (node (lf 417831) (lf 900814493943431196) (lf 417831) (lf 417831)) (node (lf 123710025162959) (lf 882793495881351200) (lf 123710025162959) (lf 123710025162959)) (node (lf 70926889607277) (lf 9445471634152094990350) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 106113677910169) (lf 1117018065000661092) (lf 106113677910169) (lf 106113677910169)) (node (lf 68723570745373) (lf 7896161319033439420456) (lf 68723570745373) (lf 68723570745373)) (node (lf 134705812644037) (lf 491571) (lf 134705812644037) (lf 134705812644037)) (node (lf 116061638510494949099438144) (lf 10335256602) (lf 116061638510494949099438144) (lf 116061638510494949099438144)))) (node (node (node (lf 4630814725) (lf 3350935) (lf 9445795903220870905888) (lf 4630814725)) (node (lf 128104984289447) (lf 102266258800686) (lf 128104984289447) (lf 128104984289447)) (node (lf 1486246157188972610) (lf 9150593984532266614870) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 1135037413930598572) (lf 1153057310265835630) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 12147990681) (lf 3416479) (lf 13153894460) (lf 12147990681)) (node (lf 16040452239) (lf 8264898033328603856920) (lf 16040452239) (lf 16040452239)) (node (lf 8255152219) (lf 882783596854009870) (lf 8255152219) (lf 8255152219)) (node (lf 8389566517) (lf 120955406614536) (lf 8389566517) (lf 8389566517))) (node (node (lf 10478164998020239958042) (lf 878307492130979886) (lf 9445795936206219739228) (lf 10478164998020239958042)) (node (lf 2023591) (lf 8412553052910864777244) (lf 2023591) (lf 2023591)) (node (lf 8657838175) (lf 1112519960582537248) (lf 8657838175) (lf 8657838175)) (node (lf 139104664527069) (lf 8117450176030667472910) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10699552943005363372067) (lf 92369177608216) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 8523341855) (lf 7084360466799689891884) (lf 8523341855) (lf 8523341855)) (node (lf 131407277777123) (lf 990899676335603763) (lf 131407277777123) (lf 131407277777123)) (node (lf 1157564758855778496) (lf 130852219371546) (lf 1157564758855778496) (lf 1157564758855778496)))) (node (node (node (lf 11208351879) (lf 3293515) (lf 8191237164420267802660) (lf 11208351879)) (node (lf 8560118009301034123400) (lf 123158187999296) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 14966972559) (lf 135800423866400) (lf 14966972559) (lf 14966972559)) (node (lf 1144045712696983726) (lf 7231817306008113594376) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10671562903) (lf 13087637548) (lf 1062971565098647612) (lf 10671562903)) (node (lf 11216124835161333678124) (lf 9371900836136794882072) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 53332555767837) (lf 1112518859862933518) (lf 53332555767837) (lf 53332555767837)) (node (lf 1040503) (lf 8781695088973470040072) (lf 1040503) (lf 1040503))) (node (node (lf 86441664369572064459407374) (lf 1116999922454822970) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 16711622837) (lf 1008892085954936860) (lf 16711622837) (lf 16711622837)) (node (lf 1153045214564941984) (lf 1112511164757819428) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 141304358756543) (lf 8560289127390813863950) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 125905424130211) (lf 94568469331996) (lf 125905424130211) (lf 125905424130211)) (node (lf 70922862567473) (lf 9371909854331165917228) (lf 70922862567473) (lf 70922862567473)) (node (lf 66527500738601) (lf 14764703795) (lf 66527500738601) (lf 66527500738601)) (node (lf 3244301) (lf 9445804907121590779930) (lf 3244301) (lf 3244301)))) (node (node (node (lf 7379454317793297612932) (lf 3408231) (lf 9445732855025110859812) (lf 7379454317793297612932)) (node (lf 33538393350181) (lf 138552693194836) (lf 33538393350181) (lf 33538393350181)) (node (lf 6241820755) (lf 882780298319126536) (lf 6241820755) (lf 6241820755)) (node (lf 111225898279995991999184944) (lf 9445453616455050592264) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 10805780617) (lf 878288798956634136) (lf 8707863109667572662340) (lf 10805780617)) (node (lf 417811) (lf 7084261378811794538524) (lf 417811) (lf 417811)) (node (lf 1135030266232520916) (lf 990876586591281178) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 2056315) (lf 7231844330904412749838) (lf 2056315) (lf 2056315))) (node (node (lf 8191210140627843104918) (lf 963886881576763476) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 35738222026797) (lf 7822176178857304195102) (lf 35738222026797) (lf 35738222026797)) (node (lf 64328745918501) (lf 11811577904) (lf 64328745918501) (lf 64328745918501)) (node (lf 70927023808577) (lf 6493992588950267789338) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 1368103) (lf 95668115193886) (lf 1368103) (lf 1368103)) (node (lf 869299194036617376) (lf 8486457139288823463994) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 9150634525732254580904) (lf 16577839214) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3178785) (lf 8707655924293503942688) (lf 3178785) (lf 3178785)))))) (node (node (node (node (node (lf 155653) (lf 3227941) (lf 1062937480237908000) (lf 155653)) (node (lf 11745435815) (lf 123155906297886) (lf 11745435815) (lf 11745435815)) (node (lf 1153027619828400288) (lf 9150593972437638709312) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 7449960547) (lf 1112511168515915868) (lf 7449960547) (lf 7449960547))) (node (node (lf 17985536028) (lf 3195245) (lf 9445795905419894161444) (lf 17985536028)) (node (lf 7315267629) (lf 136353804124246) (lf 7315267629) (lf 7315267629)) (node (lf 7852433477) (lf 9127780360) (lf 7852433477) (lf 7852433477)) (node (lf 958515) (lf 8117306057544056471560) (lf 958515) (lf 958515))) (node (node (lf 32437673631771) (lf 1116999920173121560) (lf 9445777908613570691140) (lf 32437673631771)) (node (lf 1482805) (lf 9371657643955939688476) (lf 1482805) (lf 1482805)) (node (lf 1826911) (lf 738678303241830432) (lf 1826911) (lf 1826911)) (node (lf 17114833147) (lf 8707583856803861233678) (lf 17114833147) (lf 17114833147))) (node (node (lf 18144022470681) (lf 1008923977362178134) (lf 18144022470681) (lf 18144022470681)) (node (lf 33539064438813) (lf 109961766895646) (lf 33539064438813) (lf 33539064438813)) (node (lf 107598678058756990325784612) (lf 990888683031461936) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 70926889590881) (lf 8191093043734633545754) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 1597575) (lf 3359031) (lf 8560280130087163756576) (lf 1597575)) (node (lf 31338833158153) (lf 136350717116456) (lf 31338833158153) (lf 31338833158153)) (node (lf 1026930679425286276) (lf 125357748256868) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 68726792429613) (lf 1062977067421630568) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1269907) (lf 3252619) (lf 130853695766576) (lf 1269907)) (node (lf 11879702671) (lf 138555109113976) (lf 11879702671) (lf 11879702671)) (node (lf 5839167513) (lf 1071955126732570632) (lf 5839167513) (lf 5839167513)) (node (lf 1859795) (lf 999873890375663624) (lf 1859795) (lf 1859795))) (node (node (lf 981886983952621714) (lf 1035935127954047016) (lf 130857722298476) (lf 981886983952621714)) (node (lf 1564857) (lf 9297933718055750565916) (lf 1564857) (lf 1564857)) (node (lf 140202699612319) (lf 16577200160) (lf 140202699612319) (lf 140202699612319)) (node (lf 68727329366109) (lf 8560081961807954444302) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 123708011454621) (lf 1135033563021803622) (lf 123708011454621) (lf 123708011454621)) (node (lf 95509714816837451367415836) (lf 1008898683024703528) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 130307497435301) (lf 127550328635443) (lf 130307497435301) (lf 130307497435301)) (node (lf 141304358969569) (lf 107762474844186) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 1613957) (lf 3547567) (lf 8191147092427720228900) (lf 1613957)) (node (lf 101716168319113) (lf 105565196386356) (lf 101716168319113) (lf 101716168319113)) (node (lf 1925315) (lf 9372063005305799114848) (lf 1925315) (lf 1925315)) (node (lf 69826572574767) (lf 78074452492296) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14295670941) (lf 3408255) (lf 14764703804) (lf 14295670941)) (node (lf 26941189365801) (lf 7895981166252251250712) (lf 26941189365801) (lf 26941189365801)) (node (lf 16846135515) (lf 9530433550) (lf 16846135515) (lf 16846135515)) (node (lf 16712114405) (lf 140746616209416) (lf 16712114405) (lf 16712114405))) (node (node (lf 120957017759898) (lf 1008913530995081268) (lf 9445795937305731367006) (lf 120957017759898)) (node (lf 3825639465) (lf 864776897878818844) (lf 3825639465) (lf 3825639465)) (node (lf 70925010313249) (lf 90167939924004) (lf 70925010313249) (lf 70925010313249)) (node (lf 1139548161054703836) (lf 9445615749340171108366) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1859747) (lf 13423018008) (lf 1859747) (lf 1859747)) (node (lf 12819325103) (lf 8265006130714777223212) (lf 12819325103) (lf 12819325103)) (node (lf 1108016365787996326) (lf 999906877402497092) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3318163) (lf 8781641055673546145818) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1188972292462395396) (lf 3277149) (lf 127554355527716) (lf 1188972292462395396)) (node (lf 12550774947) (lf 14362935382) (lf 12550774947) (lf 12550774947)) (node (lf 1687752) (lf 693629112828510216) (lf 1687752) (lf 1687752)) (node (lf 62129856946281) (lf 8707556831907562078216) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10671546503) (lf 13087801408) (lf 122058944790596) (lf 10671546503)) (node (lf 106114751766697) (lf 9150593950447406153752) (lf 106114751766697) (lf 106114751766697)) (node (lf 12839492374438441861148) (lf 738675004706947098) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2023655) (lf 6493947546356924235790) (lf 2023655) (lf 2023655))) (node (node (lf 88521357582479) (lf 1008913531800387648) (lf 88521357582479) (lf 88521357582479)) (node (lf 16711622825) (lf 9150611967044938924060) (lf 16711622825) (lf 16711622825)) (node (lf 15369789603) (lf 1112518861339328548) (lf 15369789603) (lf 15369789603)) (node (lf 9445881521099734106302) (lf 8781695092272004923406) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 125906229469349) (lf 116558702215196) (lf 125906229469349) (lf 125906229469349)) (node (lf 96718788228421268288241712) (lf 9371954890327439704108) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 128108608659625) (lf 14899634270) (lf 128108608659625) (lf 128108608659625)) (node (lf 3211535) (lf 8117306070738196004896) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 286727) (lf 3424553) (lf 8191237162221244547104) (lf 286727)) (node (lf 15503515811) (lf 139648580960286) (lf 15503515811) (lf 15503515811)) (node (lf 1614019) (lf 1116998268758130752) (lf 1614019) (lf 1614019)) (node (lf 16846266603) (lf 1062970470351863900) (lf 16846266603) (lf 16846266603))) (node (node (lf 1216014782356905990) (lf 3342701) (lf 1062946276330930224) (lf 1216014782356905990)) (node (lf 11879686309) (lf 15033303136) (lf 11879686309) (lf 11879686309)) (node (lf 134705007206597) (lf 990866692798906376) (lf 134705007206597) (lf 134705007206597)) (node (lf 2023669) (lf 8781388844198808289288) (lf 2023669) (lf 2023669))) (node (node (lf 10404368998033204142098) (lf 954870333855924252) (lf 122060555403356) (lf 10404368998033204142098)) (node (lf 12416622757) (lf 8486258964412544385052) (lf 12416622757) (lf 12416622757)) (node (lf 69825364451359) (lf 792721498770374688) (lf 69825364451359) (lf 69825364451359)) (node (lf 17114816747) (lf 7231862345302922264590) (lf 17114816747) (lf 17114816747))) (node (node (lf 10625612834976808796184) (lf 123152819290179) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 35738221977629) (lf 8264916056523206393896) (lf 35738221977629) (lf 35738221977629)) (node (lf 128108474425509) (lf 1044931877552939056) (lf 128108474425509) (lf 128108474425509)) (node (lf 70926889394241) (lf 7231916395095520575514) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 873787397950718084) (lf 3522871) (lf 8560289137286418513952) (lf 873787397950718084)) (node (lf 57728185999369) (lf 105564659515436) (lf 57728185999369) (lf 57728185999369)) (node (lf 13490495625) (lf 136352864600176) (lf 13490495625) (lf 13490495625)) (node (lf 13429788191944845590572) (lf 1153049056546455603) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 14161240211) (lf 3449251) (lf 8707854091473201627184) (lf 14161240211)) (node (lf 105015240155279) (lf 6420169582758764707864) (lf 105015240155279) (lf 105015240155279)) (node (lf 8120967253) (lf 738668407637180430) (lf 8120967253) (lf 8120967253)) (node (lf 2007157) (lf 107761266884616) (lf 2007157) (lf 2007157))) (node (node (lf 51129505521691) (lf 1144021519011135528) (lf 8707863122861712195676) (lf 51129505521691)) (node (lf 1564851) (lf 900815593455075356) (lf 1564851) (lf 1564851)) (node (lf 9371954918371161129118) (lf 1112510064977739808) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 114852675792889672658288700) (lf 9529950222) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8265006124671624773784) (lf 138551552344176) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 4362592303) (lf 9150611973642008690728) (lf 4362592303) (lf 4362592303)) (node (lf 8707908163813707907236) (lf 129754385449020) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 141304224751809) (lf 8707745992987516633114) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 1543577607) (lf 3260741) (lf 11006345252) (lf 1543577607)) (node (lf 128105521225897) (lf 123157785346106) (lf 128105521225897) (lf 128105521225897)) (node (lf 7449862223) (lf 9371981942711529554020) (lf 7449862223) (lf 7449862223)) (node (lf 110620845065368920025317422) (lf 8707502788712033533960) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 954862087250788484) (lf 3211649) (lf 15972810812) (lf 954862087250788484)) (node (lf 62126769446959) (lf 963880281621315608) (lf 62126769446959) (lf 62126769446959)) (node (lf 14967070875) (lf 999877190588547086) (lf 14967070875) (lf 14967070875)) (node (lf 16980549845) (lf 8781641045777941495816) (lf 16980549845) (lf 16980549845))) (node (node (lf 18144022421519) (lf 1116999922052169780) (lf 9445804950002544263272) (lf 18144022421519)) (node (lf 8120705081) (lf 1035937875927810076) (lf 8120705081) (lf 8120705081)) (node (lf 123710025212065) (lf 1112496871106445348) (lf 123710025212065) (lf 123710025212065)) (node (lf 115457138711704186634747966) (lf 129751902421006) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 55528894308389) (lf 126454038577176) (lf 55528894308389) (lf 55528894308389)) (node (lf 17114325167) (lf 1026930677746794540) (lf 17114325167) (lf 17114325167)) (node (lf 66527500755045) (lf 1044942873676283972) (lf 66527500755045) (lf 66527500755045)) (node (lf 3178761) (lf 8781650062872800903194) (lf 3178761) (lf 3178761)))) (node (node (node (lf 110511187370119) (lf 3318163) (lf 8191345250811324891172) (lf 110511187370119)) (node (lf 15772115119) (lf 16644636792) (lf 15772115119) (lf 15772115119)) (node (lf 5704933395) (lf 738665113665699848) (lf 5704933395) (lf 5704933395)) (node (lf 62129856913457) (lf 720650711196762120) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1253401) (lf 15302418532) (lf 140750642741316) (lf 1253401)) (node (lf 105564995961004) (lf 9150611964845915668504) (lf 105564995961004) (lf 105564995961004)) (node (lf 139103322218715) (lf 98416625942554) (lf 139103322218715) (lf 139103322218715)) (node (lf 113643749955258445950943288) (lf 8117261024846317568014) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 105014032031887) (lf 1116999922857476160) (lf 105014032031887) (lf 105014032031887)) (node (lf 11585104751533025091634) (lf 9150620974244193681436) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 59930430972003) (lf 1153011673151234084) (lf 59930430972003) (lf 59930430972003)) (node (lf 2105473) (lf 9445804900524521013262) (lf 2105473) (lf 2105473))) (node (node (lf 125906229436549) (lf 126454307012636) (lf 125906229436549) (lf 125906229436549)) (node (lf 106115691323553) (lf 1116988373153480750) (lf 106115691323553) (lf 106115691323553)) (node (lf 136904835899593) (lf 15570231400) (lf 136904835899593) (lf 136904835899593)) (node (lf 3326223) (lf 8781388857392947822624) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 548899) (lf 3260721) (lf 9445615759235775758368) (lf 548899)) (node (lf 8486285992611741450374) (lf 105564391079976) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1459221260487139394) (lf 116561655234644) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1958123) (lf 1112519964609069148) (lf 1958123) (lf 1958123))) (node (node (lf 96217938911367) (lf 3342703) (lf 8560172052492199690288) (lf 96217938911367)) (node (lf 129754184655012) (lf 126459138850916) (lf 129754184655012) (lf 129754184655012)) (node (lf 1098999269653364932) (lf 999873892053663752) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2007219) (lf 8117360100739585015816) (lf 2007219) (lf 2007219))) (node (node (lf 102815008792731) (lf 1135014318951071772) (lf 140752253354076) (lf 102815008792731)) (node (lf 516153) (lf 6420241642551826022428) (lf 516153) (lf 516153)) (node (lf 123710025195735) (lf 135800423940128) (lf 123710025195735) (lf 123710025195735)) (node (lf 16846119099) (lf 8560027918612425900046) (lf 16846119099) (lf 16846119099))) (node (node (lf 10625756967207516209176) (lf 1144037463741677664) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 68723839311901) (lf 1035937876733116456) (lf 68723839311901) (lf 68723839311901)) (node (lf 134706081112293) (lf 1112519961656279088) (lf 134706081112293) (lf 134706081112293)) (node (lf 70926084087873) (lf 8560081968405024210970) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 4630585349) (lf 3277117) (lf 8781695102167609573408) (lf 4630585349)) (node (lf 92919941079177) (lf 136350985551916) (lf 92919941079177) (lf 92919941079177)) (node (lf 745551) (lf 8265105231896812109908) (lf 745551) (lf 745551)) (node (lf 138554371817700) (lf 1071986465699643500) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 12147990675) (lf 3219847) (lf 8781650074967428808752) (lf 12147990675)) (node (lf 16040452263) (lf 6346436649659320827928) (lf 16040452263) (lf 16040452263)) (node (lf 1794139) (lf 98415820636174) (lf 1794139) (lf 1794139)) (node (lf 8121131061) (lf 8707745983091911983112) (lf 8121131061) (lf 8121131061))) (node (node (lf 6241394717) (lf 1116999921515298860) (lf 8781695135152958406748) (lf 6241394717)) (node (lf 1564823) (lf 900822190524940316) (lf 1564823) (lf 1564823)) (node (lf 6510338141) (lf 1062937480237834272) (lf 6510338141) (lf 6510338141)) (node (lf 141304224719085) (lf 1062927584633257998) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1335331) (lf 1144050657881211000) (lf 1335331) (lf 1335331)) (node (lf 8523341883) (lf 9371981909726180720680) (lf 8523341883) (lf 8523341883)) (node (lf 1892455) (lf 13153894451) (lf 1892455) (lf 1892455)) (node (lf 1157564759124410560) (lf 122056126218266) (lf 1157564759124410560) (lf 1157564759124410560)))) (node (node (node (lf 10134560903) (lf 3195211) (lf 1071946878650122276) (lf 10134560903)) (node (lf 8560118009301034123428) (lf 139650460008506) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1958095) (lf 1135043453861691504) (lf 1958095) (lf 1958095)) (node (lf 140203773452463) (lf 6051225685288554807304) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 2080563219) (lf 13087506460) (lf 1062970465587003452) (lf 2080563219)) (node (lf 62126769446953) (lf 7896161310237346398232) (lf 62126769446953) (lf 62126769446953)) (node (lf 1810525) (lf 1062927584633184270) (lf 1810525) (lf 1810525)) (node (lf 16443416757) (lf 8781650052977196253192) (lf 16443416757) (lf 16443416757))) (node (node (lf 52228882915343) (lf 954870335869190202) (lf 52228882915343) (lf 52228882915343)) (node (lf 12953526453) (lf 9298113862040845713436) (lf 12953526453) (lf 12953526453)) (node (lf 15101304993) (lf 990882084149420068) (lf 15101304993) (lf 15101304993)) (node (lf 141304358985919) (lf 8560280120191559106574) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 88255274414894044026257412) (lf 139648178307096) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 70922862583857) (lf 9150539918246993887276) (lf 70922862583857) (lf 70922862583857)) (node (lf 66527500754985) (lf 1112519962998456388) (lf 66527500754985) (lf 66527500754985)) (node (lf 3326217) (lf 9445777885523826507802) (lf 3326217) (lf 3326217)))) (node (node (node (lf 756688309476966532) (lf 3457381) (lf 9445723847825856102436) (lf 756688309476966532)) (node (lf 128655344107682) (lf 123159530176596) (lf 128655344107682) (lf 128655344107682)) (node (lf 14430134419) (lf 98415417982984) (lf 14430134419) (lf 14430134419)) (node (lf 70926084186161) (lf 8191075019440519381000) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 10805780631) (lf 16644595832) (lf 8781641078763290329156) (lf 10805780631)) (node (lf 434227) (lf 1143997876692451352) (lf 434227) (lf 434227)) (node (lf 123709890928797) (lf 1112496870435356698) (lf 123709890928797) (lf 123709890928797)) (node (lf 1153058410315284664) (lf 6051252710184853962766) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 122608365592719) (lf 13423370352) (lf 122608365592719) (lf 122608365592719)) (node (lf 16845856923) (lf 1144000075715706908) (lf 16845856923) (lf 16845856923)) (node (lf 59930430971941) (lf 882803945067020336) (lf 59930430971941) (lf 59930430971941)) (node (lf 70927023841345) (lf 8117288053041151606810) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 8412526037914533249156) (lf 139648446742556) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 141300197695665) (lf 9298023803242437673012) (lf 141300197695665) (lf 141300197695665)) (node (lf 1117020816129425608) (lf 16577822828) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3522845) (lf 8117360113933724549152) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1335429) (lf 3391797) (lf 129753110380576) (lf 1335429)) (node (lf 26940786663433) (lf 123156577386536) (lf 26940786663433) (lf 26940786663433)) (node (lf 125908377215173) (lf 1117010368754810966) (lf 125908377215173) (lf 125908377215173)) (node (lf 68726792478821) (lf 1112518865231642718) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 113261375897743) (lf 3359091) (lf 120958090969136) (lf 113261375897743)) (node (lf 61026184060943) (lf 136354877866086) (lf 61026184060943) (lf 61026184060943)) (node (lf 135254360342678) (lf 1044909888327450632) (lf 135254360342678) (lf 135254360342678)) (node (lf 2023603) (lf 8781442887394336833544) (lf 2023603) (lf 2023603))) (node (node (lf 120409073901723) (lf 1144021518340046878) (lf 140752387571806) (lf 120409073901723)) (node (lf 417815) (lf 7822194192156302082076) (lf 417815) (lf 417815)) (node (lf 140202833862871) (lf 1112496870838009888) (lf 140202833862871) (lf 140202833862871)) (node (lf 68727732019293) (lf 7231916388498450808846) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 123705863954585) (lf 1135032463510175844) (lf 123705863954585) (lf 123705863954585)) (node (lf 95507501207548606221221916) (lf 8265096200508301541416) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 134705812644005) (lf 2023484) (lf 134705812644005) (lf 134705812644005)) (node (lf 116061638501487749844697152) (lf 990876586591354906) (lf 116061638501487749844697152) (lf 116061638501487749844697152)))) (node (node (node (lf 1122437) (lf 3375425) (lf 792723698397610020) (lf 1122437)) (node (lf 128104447402121) (lf 105564793733166) (lf 128104447402121) (lf 128104447402121)) (node (lf 1695939) (lf 1117015860944175200) (lf 1695939) (lf 1695939)) (node (lf 138554371768492) (lf 6051171642093026263048) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 14295474329) (lf 3441021) (lf 990899676335603772) (lf 14295474329)) (node (lf 131403384938639) (lf 8486258962213521129496) (lf 131403384938639) (lf 131403384938639)) (node (lf 6241869851) (lf 882783600276701198) (lf 6241869851) (lf 6241869851)) (node (lf 7852564565) (lf 122054918258696) (lf 7852564565) (lf 7852564565))) (node (node (lf 10805813403) (lf 107214061568046) (lf 9445804943405474496604) (lf 10805813403)) (node (lf 2023575) (lf 837755300114546716) (lf 2023575) (lf 2023575)) (node (lf 6510338081) (lf 1153057305031344160) (lf 6510338081) (lf 6510338081)) (node (lf 9445872513900345131228) (lf 8191237152325639897102) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 11208532131) (lf 94568200896536) (lf 11208532131) (lf 11208532131)) (node (lf 12953575611) (lf 8264952087519248678956) (lf 12953575611) (lf 12953575611)) (node (lf 131407277777063) (lf 990899678147739716) (lf 131407277777063) (lf 131407277777063)) (node (lf 1157563659344150720) (lf 140747824168986) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 747680011046158471) (lf 3342667) (lf 8707745998485074772004) (lf 747680011046158471)) (node (lf 8560118009301034107016) (lf 12885819456) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 16040714383) (lf 16576380979) (lf 16040714383) (lf 16040714383)) (node (lf 1076488969238724782) (lf 84671522357256) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 10268893319) (lf 13087653934) (lf 1071978764487606332) (lf 10268893319)) (node (lf 11216124835161333661736) (lf 8265105198911463276568) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 68725987057693) (lf 1071955127135223822) (lf 68725987057693) (lf 68725987057693)) (node (lf 974951) (lf 9445777875628221857800) (lf 974951) (lf 974951))) (node (node (lf 88521357615255) (lf 1144021520219095098) (lf 88521357615255) (lf 88521357615255)) (node (lf 12953526441) (lf 9150593952646429409308) (lf 12953526441) (lf 12953526441)) (node (lf 6913040483) (lf 1044933530847346724) (lf 6913040483) (lf 6913040483)) (node (lf 140204578824415) (lf 8707863079980758712334) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 99517413499043) (lf 95667980976156) (lf 99517413499043) (lf 99517413499043)) (node (lf 70922862567457) (lf 8412724198492798189612) (lf 70922862567457) (lf 70922862567457)) (node (lf 66528037642281) (lf 14765416540) (lf 66528037642281) (lf 66528037642281)) (node (lf 3260685) (lf 6493992592248802672672) (lf 3260685) (lf 3260685)))) (node (node (node (lf 900812294652502150) (lf 3424615) (lf 8707908128071660404772) (lf 900812294652502150)) (node (lf 3288703013) (lf 139652204838996) (lf 3288703013) (lf 3288703013)) (node (lf 5704933445) (lf 882780301741817864) (lf 5704933445) (lf 5704933445)) (node (lf 13577380161132323209264) (lf 6493992579054663139336) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 12416458905) (lf 954870333587488792) (lf 8781650085962545086532) (lf 12416458905)) (node (lf 1482931) (lf 900806797361922076) (lf 1482931) (lf 1482931)) (node (lf 1008927827197329564) (lf 1112510064575086618) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 8523849851) (lf 87970459942926) (lf 8523849851) (lf 8523849851))) (node (node (lf 8191210140627843104910) (lf 1008922877850550356) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 35738222026781) (lf 7084324430306089467934) (lf 35738222026781) (lf 35738222026781)) (node (lf 59930162274341) (lf 12013928496) (lf 59930162274341) (lf 59930162274341)) (node (lf 70927023743073) (lf 738675005310926874) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 3154452519) (lf 105563719991326) (lf 3154452519) (lf 3154452519)) (node (lf 1153027620231119024) (lf 9150539925943575281722) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1117020816129196200) (lf 17180917811) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3211553) (lf 882793492458733600) (lf 3211553) (lf 3211553)))))) (node (node (node (node (node (lf 286725) (lf 3309861) (lf 1071944679626866720) (lf 286725)) (node (lf 11342766215) (lf 10604118046) (lf 11342766215) (lf 11342766215)) (node (lf 565315) (lf 9298167925027583557696) (lf 565315) (lf 565315)) (node (lf 8255299691) (lf 1044956066809086003) (lf 8255299691) (lf 8255299691))) (node (node (lf 147337511141380) (lf 3244397) (lf 9445804912619148918820) (lf 147337511141380)) (node (lf 4094009381) (lf 138552827412566) (lf 4094009381) (lf 4094009381)) (node (lf 121510330785989) (lf 16577003528) (lf 121510330785989) (lf 121510330785989)) (node (lf 1007715) (lf 8191093033839028895752) (lf 1007715) (lf 1007715))) (node (node (lf 50029859676187) (lf 878300893853155356) (lf 8781713136357328388164) (lf 50029859676187)) (node (lf 93091568025198314593337380) (lf 6862945485923151052828) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 69825498701911) (lf 806234503990509600) (lf 69825498701911) (lf 69825498701911)) (node (lf 16980599019) (lf 8781370833098833657870) (lf 16980599019) (lf 16980599019))) (node (node (lf 35736342749213) (lf 1035945575126450262) (lf 35736342749213) (lf 35736342749213)) (node (lf 68723570860077) (lf 9150539910550412492830) (lf 68723570860077) (lf 68723570860077)) (node (lf 107598678076773038304034852) (lf 1112510066051481648) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 70926889590849) (lf 8560027925209495666714) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 1335443) (lf 3408183) (lf 8707854082677108604960) (lf 1335443)) (node (lf 57727112224777) (lf 138549740404776) (lf 57727112224777) (lf 57727112224777)) (node (lf 8412670170696942895236) (lf 1117018065336205412) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13429788193594314408036) (lf 1062977063395098728) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1728659) (lf 3375481) (lf 140749300564016) (lf 1728659)) (node (lf 16040468655) (lf 139654620758136) (lf 16040468655) (lf 16040468655)) (node (lf 8120967255) (lf 1112519958971924488) (lf 8120967255) (lf 8120967255)) (node (lf 1859763) (lf 1044909887320457224) (lf 1859763) (lf 1859763))) (node (node (lf 1286173) (lf 107213658914856) (lf 140753327095916) (lf 1286173)) (node (lf 1515687) (lf 9371720694350722990108) (lf 1515687) (lf 1515687)) (node (lf 9371954918371161194702) (lf 990879885126164512) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 68726792364093) (lf 8707655914397899292686) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 123708011454617) (lf 1144040762276560998) (lf 123708011454617) (lf 123708011454617)) (node (lf 95509714830349899516968988) (lf 9150593959243499175976) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 134705543946405) (lf 127555362160700) (lf 134705543946405) (lf 134705543946405)) (node (lf 141304358969537) (lf 8117450182627737239578) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 13221798021) (lf 3178821) (lf 8707655926492527198244) (lf 13221798021)) (node (lf 128105521160357) (lf 138550545711156) (lf 128105521160357) (lf 128105521160357)) (node (lf 1925339) (lf 1035953266137808996) (lf 1925339) (lf 1925339)) (node (lf 69826438291503) (lf 8117206978352254140424) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 810733705035399300) (lf 3441023) (lf 14898937916) (lf 810733705035399300)) (node (lf 62125695688749) (lf 9150359763266782461976) (lf 62125695688749) (lf 62125695688749)) (node (lf 14832853147) (lf 16577052686) (lf 14832853147) (lf 14832853147)) (node (lf 16712114389) (lf 8191345235418162102280) (lf 16712114389) (lf 16712114389))) (node (node (lf 1302559) (lf 1026927929504596020) (lf 9445804944504986124382) (lf 1302559)) (node (lf 8120639541) (lf 963880281889751068) (lf 8120639541) (lf 8120639541)) (node (lf 8657838113) (lf 882795691481915428) (lf 8657838113) (lf 8657838113)) (node (lf 1153060609204256988) (lf 120955809267726) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 1351717) (lf 116558433779736) (lf 1351717) (lf 1351717)) (node (lf 12819325087) (lf 864785693971841068) (lf 12819325087) (lf 12819325087)) (node (lf 1108016365720846502) (lf 1112511166905303108) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3416479) (lf 9445723842328297963546) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1188972293469052934) (lf 3293533) (lf 129753378816036) (lf 1188972293469052934)) (node (lf 15772115117) (lf 15034024032) (lf 15772115117) (lf 15772115117)) (node (lf 1835214) (lf 720650710592782344) (lf 1835214) (lf 1835214)) (node (lf 70926084202605) (lf 8781343808202534502408) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 14429708439) (lf 14228676692) (lf 127556503011396) (lf 14429708439)) (node (lf 864788446912544936) (lf 9371954879332323426328) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 12839492372788973043740) (lf 792718200235491354) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 2023639) (lf 693632411967373326) (lf 2023639) (lf 2023639))) (node (node (lf 105014166282383) (lf 1026927930309902400) (lf 105014166282383) (lf 105014166282383)) (node (lf 16711622809) (lf 9298185919634883772444) (lf 16711622809) (lf 16711622809)) (node (lf 15504007331) (lf 1071955128611618852) (lf 15504007331) (lf 15504007331)) (node (lf 9445881521099733975230) (lf 9445777878926756741134) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 125905424130181) (lf 117658213859356) (lf 125905424130181) (lf 125905424130181)) (node (lf 96718788228421268288241696) (lf 1116987273641852972) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 136904835915977) (lf 16577708126) (lf 136904835915977) (lf 136904835915977)) (node (lf 3244303) (lf 8191093047033168429088) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 548871) (lf 3457321) (lf 8560172043696106668064) (lf 548871)) (node (lf 11745419399) (lf 94569274638376) (lf 11745419399) (lf 11745419399)) (node (lf 1728707) (lf 1144019866925006912) (lf 1728707) (lf 1728707)) (node (lf 1941739) (lf 1062970466325332060) (lf 1941739) (lf 1941739))) (node (node (lf 1216014783430647814) (lf 3211631) (lf 107763951239216) (lf 1216014783430647814)) (node (lf 15906250925) (lf 136354475212896) (lf 15906250925) (lf 15906250925)) (node (lf 14832804037) (lf 1112510063367127048) (lf 14832804037) (lf 14832804037)) (node (lf 2056437) (lf 9445471630853560107016) (lf 2056437) (lf 2056437))) (node (node (lf 10404369013426501156891) (lf 963877533110681628) (lf 127558113624156) (lf 10404369013426501156891)) (node (lf 16443154597) (lf 756690506821730332) (lf 16443154597) (lf 16443154597)) (node (lf 69825364418591) (lf 87964957171744) (lf 69825364418591) (lf 69825364418591)) (node (lf 17114816731) (lf 90169483231246) (lf 17114816731) (lf 17114816731))) (node (node (lf 10625756950164884652056) (lf 123158389456992) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 68723839311925) (lf 7822257249148155150376) (lf 68723839311925) (lf 68723839311925)) (node (lf 130307497681093) (lf 1044931878560006192) (lf 130307497681093) (lf 130307497681093)) (node (lf 70926621089889) (lf 96767358402586) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 1089541) (lf 3359035) (lf 8707863089876363362336) (lf 1089541)) (node (lf 89464347826477860678582308) (lf 13423181868) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 128106595131529) (lf 138551887888496) (lf 128106595131529) (lf 128106595131529)) (node (lf 13429788193594314358828) (lf 1153049059969204328) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 10537345171) (lf 3473785) (lf 8781641067768174051376) (lf 10537345171)) (node (lf 131404458762415) (lf 7895909108658213191704) (lf 131404458762415) (lf 131404458762415)) (node (lf 6510256153) (lf 792711603165724686) (lf 6510256153) (lf 6510256153)) (node (lf 8389599349) (lf 8117450172732132589576) (lf 8389599349) (lf 8389599349))) (node (node (lf 4093878299) (lf 878307491996762156) (lf 8781650099156684619868) (lf 4093878299)) (node (lf 1466535) (lf 9297942725255005323292) (lf 1466535) (lf 1466535)) (node (lf 9371954918370892693662) (lf 1044923081459916832) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 141304224768237) (lf 990869989521588238) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 1008911880453079196) (lf 139646433361987) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 4362592287) (lf 1035920280788975656) (lf 4362592287) (lf 4362592287)) (node (lf 9003056068993060733092) (lf 135805524607036) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 141304224555201) (lf 8781532969282489057306) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 2617319431) (lf 3293509) (lf 990882084149493796) (lf 2617319431)) (node (lf 128104984289417) (lf 12483166266) (lf 128104984289417) (lf 128104984289417)) (node (lf 6375989263) (lf 1117018059967430756) (lf 6375989263) (lf 6375989263)) (node (lf 110621361578709332567638062) (lf 8781289765007005958152) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 954862087519223940) (lf 3309953) (lf 17180917820) (lf 954862087519223940)) (node (lf 35737416605737) (lf 1008916277895102488) (lf 35737416605737) (lf 35737416605737)) (node (lf 14698569883) (lf 1044913185855266830) (lf 14698569883) (lf 14698569883)) (node (lf 16980549813) (lf 9445723832432693313544) (lf 16980549813) (lf 16980549813))) (node (node (lf 34636831121423) (lf 1135014320561684532) (lf 9445804952201567518828) (lf 34636831121423)) (node (lf 3825541145) (lf 109961632677916) (lf 3825541145) (lf 3825541145)) (node (lf 17248821471) (lf 11006271524) (lf 17248821471) (lf 17248821471)) (node (lf 115457138711704186634616894) (lf 130851414065166) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 88253503491431971867082756) (lf 10201464856) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 17114325151) (lf 109962706419756) (lf 17114325151) (lf 17114325151)) (node (lf 57731273498665) (lf 1112516664463523908) (lf 57731273498665) (lf 57731273498665)) (node (lf 3211529) (lf 9445732849527552720922) (lf 3211529) (lf 3211529)))) (node (node (node (lf 92919001325701) (lf 3342687) (lf 8560280132286187012132) (lf 92919001325701)) (node (lf 102266259734690) (lf 16913072252) (lf 102266259734690) (lf 102266259734690)) (node (lf 14430150867) (lf 1112479277041090568) (lf 14430150867) (lf 14430150867)) (node (lf 70926084202545) (lf 7231844327605877866504) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 18143619768329) (lf 15436636262) (lf 8191345268403510935620) (lf 18143619768329)) (node (lf 105564995961000) (lf 1035911484695953432) (lf 105564995961000) (lf 105564995961000)) (node (lf 123709890977949) (lf 135800021286938) (lf 123709890977949) (lf 123709890977949)) (node (lf 136905641238713) (lf 8707556835206096961550) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 122606218076303) (lf 1135014321366990912) (lf 122606218076303) (lf 122606218076303)) (node (lf 94905178124558541550665754) (lf 9371981903129110954012) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 59930162520133) (lf 1153057305299779620) (lf 59930162520133) (lf 59930162520133)) (node (lf 70927023841401) (lf 720660606801412122) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 6641602578041397330052) (lf 10469900316) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 141300197744817) (lf 7084387492795500675124) (lf 141300197744817) (lf 141300197744817)) (node (lf 136904835899561) (lf 16577790056) (lf 136904835899561) (lf 136904835899561)) (node (lf 3162395) (lf 9445471644047699640352) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 9518817198302440767492) (lf 3309873) (lf 120957017227296) (lf 9518817198302440767492)) (node (lf 1384489) (lf 13423149096) (lf 1384489) (lf 1384489)) (node (lf 1459212463387459588) (lf 1117009269243183188) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1925347) (lf 1153057309057876060) (lf 1925347) (lf 1925347))) (node (node (lf 95668115988614) (lf 3441009) (lf 8707746005082144538672) (lf 95668115988614)) (node (lf 1433647) (lf 15301738596) (lf 1433647) (lf 1433647)) (node (lf 122609976631447) (lf 1112511162878771208) (lf 122609976631447) (lf 122609976631447)) (node (lf 2056439) (lf 8191147077034557440008) (lf 2056439) (lf 2056439))) (node (node (lf 120407194837147) (lf 963877533244899358) (lf 127558247841886) (lf 120407194837147)) (node (lf 466983) (lf 6862963500321660567580) (lf 466983) (lf 466983)) (node (lf 140202833862875) (lf 882793492458659872) (lf 140202833862875) (lf 140202833862875)) (node (lf 9372081034554964132026) (lf 8707601871202370748430) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 106113677910173) (lf 1035953271707844708) (lf 106113677910173) (lf 106113677910173)) (node (lf 68723570810925) (lf 109962437984296) (lf 68723570810925) (lf 68723570810925)) (node (lf 130307766132933) (lf 107764152565820) (lf 130307766132933) (lf 130307766132933)) (node (lf 116061638510497148659695712) (lf 8781442897289941483546) (lf 116061638510497148659695712) (lf 116061638510497148659695712)))) (node (node (node (lf 303109) (lf 3309885) (lf 9445777888822361391136) (lf 303109)) (node (lf 128104447402149) (lf 138550008840236) (lf 128104447402149) (lf 128104447402149)) (node (lf 745539) (lf 9150548947436481200212) (lf 745539) (lf 745539)) (node (lf 130307833233580) (lf 1112519965682810988) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 14295670931) (lf 3375485) (lf 8707908134668730171440) (lf 14295670931)) (node (lf 12819226767) (lf 7822176175558769311768) (lf 12819226767) (lf 12819226767)) (node (lf 6376104027) (lf 78073312018446) (lf 6376104027) (lf 6376104027)) (node (lf 8389566565) (lf 8781532959386884407304) (lf 8389566565) (lf 8389566565))) (node (node (lf 51131384602653) (lf 1135014320024813612) (lf 9445777921807710224476) (lf 51131384602653)) (node (lf 2023615) (lf 7822257242551085383708) (lf 2023615) (lf 2023615)) (node (lf 70925010329693) (lf 1062937480976498720) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304224719069) (lf 1071934784022216718) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 2617548835) (lf 1144052856904466556) (lf 2617548835) (lf 2617548835)) (node (lf 4228243487) (lf 1116985074618597416) (lf 4228243487) (lf 4228243487)) (node (lf 108203214782563847118798886) (lf 13154803780) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 9482770506747171569856) (lf 127553684439066) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 11208302727) (lf 3244363) (lf 107763145932836) (lf 11208302727)) (node (lf 8560081976655523119240) (lf 116561118134336) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1695887) (lf 1144050653250650224) (lf 1695887) (lf 1695887)) (node (lf 140203773255855) (lf 6493947543058389352456) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 5838725143) (lf 13087522846) (lf 1071977664975962172) (lf 5838725143)) (node (lf 11215908654132681343016) (lf 8265096191712208519192) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 68725718605853) (lf 1062947927880466446) (lf 68725718605853) (lf 68725718605853)) (node (lf 9298276040562678857908) (lf 9445732839631948070920) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 52228882882575) (lf 1008913531397734458) (lf 52228882882575) (lf 52228882882575)) (node (lf 12416622761) (lf 8265105201110486532124) (lf 12416622761) (lf 12416622761)) (node (lf 141302345474209) (lf 990890335318802468) (lf 141302345474209) (lf 141302345474209)) (node (lf 141304358887647) (lf 8707854072781503954958) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 88255274414894044227608580) (lf 86871887822876) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 35738222010401) (lf 8265105209906579554348) (lf 35738222010401) (lf 35738222010401)) (node (lf 66528037642341) (lf 1153029268759904324) (lf 66528037642341) (lf 66528037642341)) (node (lf 3178765) (lf 8781713113267584204826) (lf 3178765) (lf 3178765)))) (node (node (node (lf 900803497552822404) (lf 3539301) (lf 8707863092075386617892) (lf 900803497552822404)) (node (lf 128655344124066) (lf 14227996756) (lf 128655344124066) (lf 128655344124066)) (node (lf 8043744303020015894674) (lf 74774777135112) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 70926084153393) (lf 8560009900915381501960) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 10268893321) (lf 16913031292) (lf 9445723865418042146884) (lf 10268893321)) (node (lf 483379) (lf 9372062965723380514840) (lf 483379) (lf 483379)) (node (lf 139103322218653) (lf 10335182874) (lf 139103322218653) (lf 139103322218653)) (node (lf 1121531563521933496) (lf 6493974567954688507918) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 7010483411371519295630) (lf 138551888470140) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1126004372998078618) (lf 9298275991627431346204) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 57731139018789) (lf 882802291974373424) (lf 57731139018789) (lf 57731139018789)) (node (lf 70927023808625) (lf 8560009910810986151962) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 8412526040113556504708) (lf 92369580261406) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 141300197695649) (lf 9298167918430513791028) (lf 141300197695649) (lf 141300197695649)) (node (lf 1117020816129425576) (lf 15972810803) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3408159) (lf 8191147090228696973344) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1597573) (lf 3424565) (lf 130852622024736) (lf 1597573)) (node (lf 31339370061861) (lf 125355600674856) (lf 31339370061861) (lf 31339370061861)) (node (lf 125907571875973) (lf 123158725001312) (lf 125907571875973) (lf 125907571875973)) (node (lf 68727060930661) (lf 1071978769118249054) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 927837191354310790) (lf 3391859) (lf 122057602613296) (lf 927837191354310790)) (node (lf 61026049777679) (lf 16643981424) (lf 61026049777679) (lf 61026049777679)) (node (lf 135254830145686) (lf 1112516660436992008) (lf 135254830145686) (lf 135254830145686)) (node (lf 2056419) (lf 882780298319200264) (lf 2056419) (lf 2056419))) (node (node (lf 837756402579759250) (lf 878307491728326696) (lf 129757942218856) (lf 837756402579759250)) (node (lf 516135) (lf 8264916049926136627228) (lf 516135) (lf 516135)) (node (lf 123710025162911) (lf 10737836064) (lf 123710025162911) (lf 123710025162911)) (node (lf 70926889492573) (lf 96766553096206) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 123708011454623) (lf 1144039662764933220) (lf 123708011454623) (lf 123708011454623)) (node (lf 95509714830349899919687724) (lf 9150539916047970631720) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 128108474179749) (lf 120952453562419) (lf 128108474179749) (lf 128108474179749)) (node (lf 141304359002361) (lf 1044919782925107226) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 11074084997) (lf 3408193) (lf 7231916400593078714404) (lf 11074084997)) (node (lf 101716705222821) (lf 11677859886) (lf 101716705222821) (lf 101716705222821)) (node (lf 1794255) (lf 1135030259722092640) (lf 1794255) (lf 1794255)) (node (lf 1957999) (lf 6493893499862860808200) (lf 1957999) (lf 1957999))) (node (node (lf 12147957893) (lf 3539325) (lf 1044942872669356092) (lf 12147957893)) (node (lf 131404458745999) (lf 756688307798474776) (lf 131404458745999) (lf 131404458745999)) (node (lf 6376087579) (lf 1112496869630050318) (lf 6376087579) (lf 6376087579)) (node (lf 7852564533) (lf 127552476479496) (lf 7852564533) (lf 7852564533))) (node (node (lf 121506840682651) (lf 1116999921649516590) (lf 8707908159957497610334) (lf 121506840682651)) (node (lf 9076653869361316282518) (lf 9150422815860589019164) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 70925010329633) (lf 792723697793630244) (lf 70925010329633) (lf 70925010329633)) (node (lf 1153060609606975724) (lf 8560172033800502018062) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1351843) (lf 95667712540696) (lf 1351843) (lf 1351843)) (node (lf 12953575599) (lf 9297969755648862617644) (lf 12953575599) (lf 12953575599)) (node (lf 1108016365787996386) (lf 1112510067393658948) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3162371) (lf 8191345245313766752282) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1122313) (lf 3178845) (lf 9445615761434799013924) (lf 1122313)) (node (lf 11745468579) (lf 136352327729216) (lf 11745468579) (lf 11745468579)) (node (lf 15101190345) (lf 2023475) (lf 15101190345) (lf 15101190345)) (node (lf 1144045712696787118) (lf 8117261021547782684680) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 14429659287) (lf 13087703092) (lf 1062977062656868412) (lf 14429659287)) (node (lf 97318524526761) (lf 9150548914451132366872) (lf 97318524526761) (lf 97318524526761)) (node (lf 68725718556701) (lf 1112519959374577678) (lf 68725718556701) (lf 68725718556701)) (node (lf 974935) (lf 8781713103371979554824) (lf 974935) (lf 974935))) (node (node (lf 88521357615247) (lf 109964250579008) (lf 88521357615247) (lf 88521357615247)) (node (lf 12953526425) (lf 9298167905236374257692) (lf 12953526425) (lf 12953526425)) (node (lf 7181492323) (lf 1112516662316040228) (lf 7181492323) (lf 7181492323)) (node (lf 140204578824383) (lf 8781650056275731136526) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 125906229436579) (lf 98966515908636) (lf 125906229436579) (lf 125906229436579)) (node (lf 35737953509409) (lf 1008900882047959084) (lf 35737953509409) (lf 35737953509409)) (node (lf 13282196226605860028456) (lf 14764925020) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3293453) (lf 738678303845810208) (lf 3293453) (lf 3293453)))) (node (node (node (lf 900812294652502148) (lf 3457383) (lf 8781695104366632828964) (lf 900812294652502148)) (node (lf 59926672416805) (lf 123159664394326) (lf 59926672416805) (lf 59926672416805)) (node (lf 51132995625029) (lf 1112496869227397128) (lf 51132995625029) (lf 51132995625029)) (node (lf 13577380161132188991536) (lf 738665109706276872) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 12416393353) (lf 963877532842246168) (lf 9445732872617296904260) (lf 12416393353)) (node (lf 1532083) (lf 7895918118056491204636) (lf 1532083) (lf 1532083)) (node (lf 1135030266232520860) (lf 1044919782925033498) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8389615675) (lf 8117288046444081840142) (lf 8389615675) (lf 8389615675))) (node (node (lf 8191210140627843072142) (lf 116561319690324) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 68723839311931) (lf 7895981169550786134046) (lf 68723839311931) (lf 68723839311931)) (node (lf 107598678076773038304280644) (lf 11812134960) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 70927023743041) (lf 7231862351899992031258) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 6912548903) (lf 13423067166) (lf 6912548903) (lf 6912548903)) (node (lf 1153027620231119008) (lf 8486529196882861523002) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1117020815994978472) (lf 17181335680) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3277089) (lf 10737909792) (lf 3277089) (lf 3277089)))))) (node (node (node (node (node (lf 548869) (lf 3375401) (lf 107762877497376) (lf 548869)) (node (lf 15503532199) (lf 136350046027806) (lf 15503532199) (lf 15503532199)) (node (lf 680003) (lf 9371954901322555981888) (lf 680003) (lf 680003)) (node (lf 16040960235) (lf 1044956071842349148) (lf 16040960235) (lf 16040960235))) (node (node (lf 1171471) (lf 3260781) (lf 882802288551755824) (lf 1171471)) (node (lf 7315234853) (lf 139652339056726) (lf 7315234853) (lf 7315234853)) (node (lf 14832804051) (lf 990866690986631176) (lf 14832804051) (lf 14832804051)) (node (lf 1007667) (lf 8560027915313891016712) (lf 1007667) (lf 1007667))) (node (node (lf 50031738707987) (lf 878307490923020316) (lf 9445795923012080205892) (lf 50031738707987)) (node (lf 11363716799950966136882) (lf 900812294920142876) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 53332690001951) (lf 738678307805233184) (lf 53332690001951) (lf 53332690001951)) (node (lf 16980599003) (lf 9445453619753585475598) (lf 16980599003) (lf 16980599003))) (node (node (lf 35736342749209) (lf 117660831318102) (lf 35736342749209) (lf 35736342749209)) (node (lf 68723570860061) (lf 1116979577060458526) (lf 68723570860061) (lf 68723570860061)) (node (lf 130307766132963) (lf 999895880608145456) (lf 130307766132963) (lf 130307766132963)) (node (lf 70926889525345) (lf 8707601877799440515098) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 1597587) (lf 3424567) (lf 8781641058972081029152) (lf 1597587)) (node (lf 31339370061833) (lf 139649252048936) (lf 31339370061833) (lf 31339370061833)) (node (lf 1026937276495052932) (lf 126457259884646) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13429734148749317144620) (lf 1112518865902731368) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 10403111059) (lf 3408249) (lf 8191345257408394657840) (lf 10403111059)) (node (lf 97318524477583) (lf 139654889193596) (lf 97318524477583) (lf 97318524477583)) (node (lf 6510272537) (lf 1153057303420731400) (lf 6510272537) (lf 6510272537)) (node (lf 1728691) (lf 1062924286098374664) (lf 1728691) (lf 1728691))) (node (node (lf 2214830107) (lf 1116999921246863400) (lf 140753461313646) (lf 2214830107)) (node (lf 1515671) (lf 6641611578635998052380) (lf 1515671) (lf 1515671)) (node (lf 8265145767599913156766) (lf 990890335050367008) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 114852675792889672658419804) (lf 8781442890692871716878) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 864779649745649816) (lf 136347495825475) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 1564735) (lf 8486529186987256873000) (lf 1564735) (lf 1564735)) (node (lf 9003074085041039229124) (lf 127551335628860) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 141304358772929) (lf 8191237158922709663770) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 1105927) (lf 3195205) (lf 8781442902787499622436) (lf 1105927)) (node (lf 128104447385737) (lf 105565599039546) (lf 128104447385737) (lf 128104447385737)) (node (lf 128657491869890) (lf 9150621013826612281444) (lf 128657491869890) (lf 128657491869890)) (node (lf 110621361578709332567834702) (lf 8190993954647226564616) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 954848893111255172) (lf 3473791) (lf 15570108476) (lf 954848893111255172)) (node (lf 35737416622121) (lf 9150395792063801491480) (lf 35737416622121) (lf 35737416622121)) (node (lf 14967070931) (lf 1112510063769780238) (lf 14967070931) (lf 14967070931)) (node (lf 16712114357) (lf 8560280116893024223240) (lf 16712114357) (lf 16712114357))) (node (node (lf 18144022454287) (lf 1035935128759353396) (lf 8781713156148537688168) (lf 18144022454287)) (node (lf 4362543145) (lf 1008916278163537948) (lf 4362543145) (lf 4362543145)) (node (lf 15101321437) (lf 882803944261713956) (lf 15101321437) (lf 15101321437)) (node (lf 2089087) (lf 122055320911886) (lf 2089087) (lf 2089087))) (node (node (lf 55528088969251) (lf 117657945423896) (lf 55528088969251) (lf 55528088969251)) (node (lf 17114325179) (lf 9298023798844391161900) (lf 17114325179) (lf 17114325179)) (node (lf 1908841) (lf 1044942872669356083) (lf 1908841) (lf 1908841)) (node (lf 3547567) (lf 8560289133987883630618) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1188972293469052932) (lf 3342685) (lf 130852890460196) (lf 1188972293469052932)) (node (lf 12550791331) (lf 15436677222) (lf 12550791331) (lf 12550791331)) (node (lf 1835208) (lf 738665109102297096) (lf 1835208) (lf 1835208)) (node (lf 62129856946225) (lf 6051252706886319079432) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 14429642887) (lf 14362894422) (lf 129755526299716) (lf 14429642887)) (node (lf 864788446912544936) (lf 8486529178191163850776) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 12839492374438441811996) (lf 1112485875318915098) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 2039929) (lf 7231817309306648477710) (lf 2039929) (lf 2039929))) (node (node (lf 122606352326799) (lf 1035935129564659776) (lf 122606352326799) (lf 122606352326799)) (node (lf 9150449853405299277976) (lf 9371972895929856196636) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 8634112179769926238370) (lf 1112519960850972708) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 9445881518900173848766) (lf 8781713106670514438158) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 99517413499013) (lf 123155772080156) (lf 99517413499013) (lf 99517413499013)) (node (lf 96718788228421268288176160) (lf 1144008871808729132) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 136904835915945) (lf 15570108467) (lf 136904835915945) (lf 136904835915945)) (node (lf 3260687) (lf 8560027928508030550048) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 286739) (lf 3178801) (lf 8707745996286051516448) (lf 286739)) (node (lf 15503581351) (lf 95668786282536) (lf 15503581351) (lf 15503581351)) (node (lf 1859779) (lf 9298276011418640646208) (lf 1859779) (lf 1859779)) (node (lf 16040943843) (lf 1112518865097424988) (lf 16040943843) (lf 16040943843))) (node (node (lf 1216014783430770703) (lf 3285391) (lf 8117450194722365145136) (lf 1216014783430770703)) (node (lf 15906218149) (lf 138553498501216) (lf 15906218149) (lf 15906218149)) (node (lf 16443482325) (lf 999873890375589896) (lf 16443482325) (lf 16443482325)) (node (lf 2007267) (lf 7231916385199915925512) (lf 2007267) (lf 2007267))) (node (node (lf 10404369013426366930962) (lf 1008913529384468508) (lf 129757136912476) (lf 10404369013426366930962)) (node (lf 1098979476296319140) (lf 9150341751067296202780) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 105784551419033653416149022) (lf 98417028595744) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 17114816699) (lf 8117306060842591354894) (lf 17114816699) (lf 17114816699))) (node (node (lf 10625756967207516225564) (lf 1117015865977405536) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 35738221912093) (lf 9297996775047603634216) (lf 35738221912093) (lf 35738221912093)) (node (lf 130307497681061) (lf 1112516663121346608) (lf 130307497681061) (lf 130307497681061)) (node (lf 70926621089857) (lf 8117360110635189665818) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 73733) (lf 3391803) (lf 9445732852826087604256) (lf 73733)) (node (lf 89464347826477860678582280) (lf 125355869110316) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 15638012041) (lf 139651399532656) (lf 15638012041) (lf 15638012041)) (node (lf 139104127639781) (lf 1153049056546578536) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 12147957907) (lf 3539321) (lf 8560289146082511536176) (lf 12147957907)) (node (lf 131403519221903) (lf 702645112269930520) (lf 131403519221903) (lf 131403519221903)) (node (lf 8120868889) (lf 1112485874513608718) (lf 8120868889) (lf 8120868889)) (node (lf 8121131109) (lf 8191237149027105013768) (lf 8121131109) (lf 8121131109))) (node (node (lf 6241361947) (lf 1026927928967725100) (lf 9445732885811436437596) (lf 6241361947)) (node (lf 1466519) (lf 810733702350274588) (lf 1466519) (lf 1466519)) (node (lf 9371950412022486253726) (lf 1044923082466983968) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 141304224768221) (lf 999877188910546958) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 1008911880453079192) (lf 139651063988336) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 8523358271) (lf 9150620980841263448104) (lf 8523358271) (lf 8523358271)) (node (lf 9003074083391570215076) (lf 130853897093180) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 141303956119745) (lf 9445615755937240875034) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 1543626759) (lf 3342661) (lf 1044925280483246116) (lf 1543626759)) (node (lf 128105521160329) (lf 136351925076026) (lf 128105521160329) (lf 128105521160329)) (node (lf 7449731087) (lf 1135032458745348196) (lf 7449731087) (lf 7449731087)) (node (lf 110621361578709332299202606) (lf 9445372551661757775880) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 954862087519273092) (lf 10201096216) (lf 999920069864292412) (lf 954862087519273092)) (node (lf 62125695672361) (lf 109961364242456) (lf 62125695672361) (lf 62125695672361)) (node (lf 16846119067) (lf 1044913186862333966) (lf 16846119067) (lf 16846119067)) (node (lf 16443547861) (lf 8560289124092278980616) (lf 16443547861) (lf 16443547861))) (node (node (lf 52229017165839) (lf 1144021519816441908) (lf 52229017165839) (lf 52229017165839)) (node (lf 8120639529) (lf 1135017067730141212) (lf 8120639529) (lf 8120639529)) (node (lf 15101321377) (lf 12013830180) (lf 15101321377) (lf 15101321377)) (node (lf 115457138711701987074490430) (lf 140747018862606) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 88255274414894044227608610) (lf 136349643374616) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1581121) (lf 1117002670294368300) (lf 1581121) (lf 1581121)) (node (lf 66528037642343) (lf 1062957276212330564) (lf 66528037642343) (lf 66528037642343)) (node (lf 3227913) (lf 8707908122574102265882) (lf 3227913) (lf 3227913)))) (node (node (node (lf 110511187370117) (lf 3375461) (lf 8707854084876131860516) (lf 110511187370117)) (node (lf 128654538801314) (lf 17047289982) (lf 128654538801314) (lf 128654538801314)) (node (lf 14698586323) (lf 1112485874110955528) (lf 14698586323) (lf 14698586323)) (node (lf 70926084186217) (lf 87970057289736) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1677910025) (lf 917571) (lf 8560280149878373056580) (lf 1677910025)) (node (lf 105564995944616) (lf 9150620972045170425880) (lf 105564995944616) (lf 105564995944616)) (node (lf 139103053766869) (lf 882790193923776538) (lf 139103053766869) (lf 139103053766869)) (node (lf 1153058410315284712) (lf 8781343811501069385742) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 122608365592731) (lf 1144021520621748288) (lf 122608365592731) (lf 122608365592731)) (node (lf 11585104751532957909018) (lf 1116978477548830748) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 59930162520101) (lf 96761050193968) (lf 59930162520101) (lf 59930162520101)) (node (lf 70927023841393) (lf 7231844337501482516506) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 8412526040113757855906) (lf 136349911810076) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 141300197744801) (lf 9297996781644673400884) (lf 141300197744801) (lf 141300197744801)) (node (lf 128108474212521) (lf 15838576691) (lf 128108474212521) (lf 128108474212521)) (node (lf 3195163) (lf 7231916398394055458848) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 1106053) (lf 3326257) (lf 122056528871456) (lf 1106053)) (node (lf 26940786663461) (lf 116559507521576) (lf 26940786663461) (lf 26940786663461)) (node (lf 1459221259480481796) (lf 1008923977697722454) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 2056427) (lf 1044957166320730163) (lf 2056427) (lf 2056427))) (node (node (lf 113260302033030) (lf 3457393) (lf 8781532981377116962864) (lf 113260302033030)) (node (lf 61026184060967) (lf 136354743648356) (lf 61026184060967) (lf 61026184060967)) (node (lf 135254830145746) (lf 1044909887320383496) (lf 135254830145746) (lf 135254830145746)) (node (lf 2023651) (lf 8560081958509419560968) (lf 2023651) (lf 2023651))) (node (node (lf 120409073885339) (lf 107212987826206) (lf 129757271130206) (lf 120409073885339)) (node (lf 516147) (lf 7084324429206577840156) (lf 516147) (lf 516147)) (node (lf 123710025195679) (lf 882803943993278496) (lf 123710025195679) (lf 123710025195679)) (node (lf 2072701) (lf 8781388847497343172622) (lf 2072701) (lf 2072701))) (node (node (lf 123705863954589) (lf 125357412712548) (lf 123705863954589) (lf 123705863954589)) (node (lf 68723570810909) (lf 1117002670025932840) (lf 68723570810909) (lf 68723570810909)) (node (lf 130307766132901) (lf 135802839924796) (lf 130307766132901) (lf 130307766132901)) (node (lf 116061638510497148122693696) (lf 882790193923850266) (lf 116061638510497148122693696) (lf 116061638510497148122693696)))) (node (node (node (lf 565253) (lf 3326269) (lf 8781713116566119088160) (lf 565253)) (node (lf 97318121824393) (lf 139649520484396) (lf 97318121824393) (lf 97318121824393)) (node (lf 876635) (lf 9150593983432754987092) (lf 876635) (lf 876635)) (node (lf 138554371817644) (lf 1153052358504087662) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 10537345157) (lf 3391869) (lf 8781695110963702595632) (lf 10537345157)) (node (lf 16040583343) (lf 7895963151853741735960) (lf 16040583343) (lf 16040583343)) (node (lf 6241869907) (lf 135799215980558) (lf 6241869907) (lf 6241869907)) (node (lf 8389566549) (lf 9445615746041636225032) (lf 8389566549) (lf 8389566549))) (node (node (lf 6241624093) (lf 1144021519279570988) (lf 8781713149551467921500) (lf 6241624093)) (node (lf 1368215) (lf 8264979100320919928860) (lf 1368215) (lf 1368215)) (node (lf 53332690051105) (lf 1112518861070893088) (lf 53332690051105) (lf 53332690051105)) (node (lf 141304224653533) (lf 107761669537806) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 6644080675) (lf 85772107743256) (lf 6644080675) (lf 6644080675)) (node (lf 8523341871) (lf 6862999537914772619308) (lf 8523341871) (lf 8523341871)) (node (lf 13208400238713586335782) (lf 16577495108) (lf 13208400238713586335782) (lf 13208400238713586335782)) (node (lf 1157564759124213952) (lf 129752707727386) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 10134610055) (lf 3260747) (lf 8117450188125295378468) (lf 10134610055)) (node (lf 8560118005452542083208) (lf 117660629778496) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 16040845519) (lf 1144052852273938544) (lf 16040845519) (lf 16040845519)) (node (lf 1144045712696983758) (lf 693629113432489992) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10268893331) (lf 13087604776) (lf 1044957166320730172) (lf 10268893331)) (node (lf 11216124826914795126824) (lf 9150539907251877609496) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 68725987057749) (lf 1062927585371848718) (lf 68725987057749) (lf 68725987057749)) (node (lf 991351) (lf 8707908112678497615880) (lf 991351) (lf 991351))) (node (node (lf 86441664369572614550765582) (lf 107214866874426) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12416622745) (lf 9371909845535072895004) (lf 12416622745) (lf 12416622745)) (node (lf 17248821409) (lf 999897534573559844) (lf 17248821409) (lf 17248821409)) (node (lf 141304358887615) (lf 9445723835731228196878) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 99517145063587) (lf 92369446043676) (lf 99517145063587) (lf 99517145063587)) (node (lf 35738221944865) (lf 9150548925446248644652) (lf 35738221944865) (lf 35738221944865)) (node (lf 62129454227497) (lf 1153057307447263300) (lf 62129454227497) (lf 62129454227497)) (node (lf 3195149) (lf 9445795899922336022554) (lf 3195149) (lf 3195149)))) (node (node (node (lf 900812293645844612) (lf 3359079) (lf 8781650068370359042084) (lf 900812293645844612)) (node (lf 1417261) (lf 136353669906516) (lf 1417261) (lf 1417261)) (node (lf 1744981) (lf 135798813327368) (lf 1744981) (lf 1744981)) (node (lf 13577380161132323242088) (lf 8707583853505326350344) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 88520954929289) (lf 17047249022) (lf 8560289157077627813956) (lf 88520954929289)) (node (lf 417827) (lf 9372080980121890029592) (lf 417827) (lf 417827)) (node (lf 139103053717661) (lf 16577151002) (lf 139103053717661) (lf 139103053717661)) (node (lf 1153058410315186360) (lf 720654009731645454) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 8191075032088930599054) (lf 139651400097918) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 35738222026805) (lf 9372080982320913285148) (lf 35738222026805) (lf 35738222026805)) (node (lf 64328745918533) (lf 1112496871911751728) (lf 64328745918533) (lf 64328745918533)) (node (lf 70927023808609) (lf 8707583863400931000346) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 8412526040113757855876) (lf 94568603549726) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 141300197630113) (lf 9298023806540972556346) (lf 141300197630113) (lf 141300197630113)) (node (lf 1049465172316979368) (lf 15973376110) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3440927) (lf 8560081971703559094304) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1204359) (lf 3473717) (lf 140748226822176) (lf 1204359)) (node (lf 26940786647049) (lf 126455112319016) (lf 26940786647049) (lf 26940786647049)) (node (lf 1026937276696404162) (lf 1117015866312949856) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 62129722662957) (lf 1112519964743286878) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 5570224147) (lf 3424627) (lf 127555160834096) (lf 5570224147)) (node (lf 11879702695) (lf 16912449648) (lf 11879702695) (lf 11879702695)) (node (lf 6510272597) (lf 1062947927477813256) (lf 6510272597) (lf 6510272597)) (node (lf 2056403) (lf 9127297032) (lf 2056403) (lf 2056403))) (node (node (lf 981871590655615122) (lf 1008913530189774888) (lf 130857453863016) (lf 981871590655615122)) (node (lf 93696104730989123072213014) (lf 774704905331245084) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 140202833862863) (lf 12013797408) (lf 140202833862863) (lf 140202833862863)) (node (lf 70926889492541) (lf 8117360104038119899150) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 106113677893785) (lf 126456924340326) (lf 106113677893785) (lf 106113677893785)) (node (lf 95509714830349899919687708) (lf 8265105207707556298792) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 134706081079493) (lf 120958292295740) (lf 134706081079493) (lf 134706081079493)) (node (lf 141304359002337) (lf 1062934181703024666) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 13221568645) (lf 3440961) (lf 96768029491236) (lf 13221568645)) (node (lf 97318121808009) (lf 138550143057966) (lf 97318121808009) (lf 97318121808009)) (node (lf 1925327) (lf 1144037459111051360) (lf 1925327) (lf 1925327)) (node (lf 69826572574823) (lf 639585917903945736) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 14295441541) (lf 3359103) (lf 1071964470836232252) (lf 14295441541)) (node (lf 8781505959783715618958) (lf 9150341748868272947224) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14967087323) (lf 9529876494) (lf 14967087323) (lf 14967087323)) (node (lf 7852433461) (lf 129751499767816) (lf 7852433461) (lf 7852433461))) (node (node (lf 14832345243) (lf 1144021519413788718) (lf 9445777922907221852254) (lf 14832345243)) (node (lf 1515577) (lf 9297996768450533867548) (lf 1515577) (lf 1515577)) (node (lf 8657838173) (lf 792723702357032996) (lf 8657838173) (lf 8657838173)) (node (lf 1153060609606975708) (lf 8707745986390446866446) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 15235063971) (lf 98966247473176) (lf 15235063971) (lf 15235063971)) (node (lf 12953575583) (lf 7084387488397454164012) (lf 12953575583) (lf 12953575583)) (node (lf 9076870068535266394278) (lf 999906875724562483) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3227907) (lf 8560280126788628873242) (lf 3227907) (lf 3227907)))) (node (node (node (lf 9740061028098481635332) (lf 3195229) (lf 120957285662756) (lf 9740061028098481635332)) (node (lf 12550791341) (lf 138551351017536) (lf 12550791341) (lf 12550791341)) (node (lf 15034073288) (lf 639585917299965960) (lf 15034073288) (lf 15034073288)) (node (lf 1144045712428351662) (lf 8191047997842755108872) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 10671546515) (lf 13087752250) (lf 1071984262045827132) (lf 10671546515)) (node (lf 106114751783085) (lf 9371909843336049639448) (lf 106114751783085) (lf 106114751783085)) (node (lf 12839492374438441861204) (lf 1152999578522771470) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2040055) (lf 9445795890026731372552) (lf 2040055) (lf 2040055))) (node (node (lf 105014166282395) (lf 954870336271843392) (lf 105014166282395) (lf 105014166282395)) (node (lf 16711688377) (lf 9371954881531346681884) (lf 16711688377) (lf 16711688377)) (node (lf 15504023779) (lf 1062939679261089828) (lf 15504023779) (lf 15504023779)) (node (lf 140203773386943) (lf 9445732842930482954254) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 99517413531813) (lf 105563585773596) (lf 99517413531813) (lf 99517413531813)) (node (lf 70922862469153) (lf 9150593961442522431532) (lf 70922862469153) (lf 70922862469153)) (node (lf 136904835916005) (lf 16577691740) (lf 136904835916005) (lf 136904835916005)) (node (lf 3326221) (lf 7231862355198526914592) (lf 3326221) (lf 3326221)))) (node (node (node (lf 17985404932) (lf 3309929) (lf 9445777891021384646692) (lf 17985404932)) (node (lf 4094042157) (lf 126458199326806) (lf 4094042157) (lf 4094042157)) (node (lf 6241820741) (lf 9127223304) (lf 6241820741) (lf 6241820741)) (node (lf 1007733) (lf 7231862342004387381256) (lf 1007733) (lf 1007733))) (node (node (lf 101715631349897) (lf 1035935126880305176) (lf 8707908145663846449220) (lf 101715631349897)) (node (lf 1466531) (lf 8264852999531353325596) (lf 1466531) (lf 1466531)) (node (lf 1135028616763703452) (lf 1112516661644951578) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 8523833435) (lf 8191075022739054264334) (lf 8523833435) (lf 8523833435))) (node (node (lf 8191210140077751713934) (lf 1117009268907638868) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 33539064504365) (lf 8264916051025648255006) (lf 33539064504365) (lf 33539064504365)) (node (lf 107598678076773038304280612) (lf 16577331248) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 70927023611969) (lf 90170288537626) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 6912598055) (lf 116558836432926) (lf 6912598055) (lf 6912598055)) (node (lf 1153027620231053472) (lf 9298194943326812946490) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1925227) (lf 17181892736) (lf 1925227) (lf 1925227)) (node (lf 3391779) (lf 990879885126238240) (lf 3391779) (lf 3391779)))))))
set_option maxRecDepth 524288 in
private def p37965 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4ba60788064a5cf052429d927381e206323e7c16d24e5019e45187cf00cb019c0008064a5cb10a422f52e388fe4872970c33307f14b7e24692db88164b6a8e3c0d9238d4b763ed928d03254b6e0218426a5b3011496a52d78a4a1b94072849aa5ab06f40f952d3908e1fea968c40f0c2a111a5a1c6170c2a1aa2557caaf238e2d0a967c2b9250d4b3609291cea5974b24223521b8dca486a964c6110c1e1aa2963c3d7031d4b1613a802101394b0e0a084fca5830b640c78295028a027295fc4bf2502481429552bd8992184422352bb88fe14fc26f52b98aa6118295bc1c304e94ad601e80ff048601f2959c7550cb94ac63608742a55f152c8e852ad881e1aa2955c4bf25094aa60de826ca54f14ec0788192a54b06f40f652a3891e48fa950c35d07f14a7e29a84e2a53b155c232529b81f201d294cc44504e94a5e205842b24914a562a68464a52701448b24833911e20ca3efc8390fbd4a4623b80c701d60182947c7510cb94a3644787fca517184c930c27524c209c2944c8b310bd4a1e309865ca50b184c2235283897e14aa940c4bf0eaa1524295527f8572184c8ef527d8d961cf293dc13509c549e60518744a4ef014404b52758c2609d2939c0a324e3132c08f526f805e0202936c6e50dc214ba935c6e50dc21492934c1bd0055499e19686a50b7d49961578098a4c700bc03147f1911e1fc2930c1bd0525497e0de8274a4bb08848dc525ba4a2020292cc725051204dc31491690105495e3149255911221921fac3ef07ea0cf2929c30105fe00aa928d1690c51493e10f81cca36f00bc11491b6a49b0ae404c481590d62052925c15d023d4926021848d0841491e0b18165067949160fe914e911321ac444452d86c20402294c52d087a14a2921c43f088a149a920c0e1093147be37083c723dd1d963708764a47f1c2439e523d8df61b643b786430e9548ee03087e18fc222c43e55239825e3fca91bc327064605fa42dc85b087148d61ac80c4a4670f041fd4ba18dbe2e82918c049010248be3ec80632417228c3e746f78dbe1bda45fd20b117d220e4598882a3171b7c8c551f3a3e60c1a916c365231548ae0998f8e86db0bd41b652299076230646088bea44f12f40a9810aa44b068c1ff5223a42e0202910c7e3108f22cc423521f8fda1f5290ec405243300dc90c807e974317c45d0521b88da126a90cc415242f1f7c41c884e9083210442188bc903b22ac40e482d918220b2728c12f1ca1206e10385c08f8b1f1440d8306a42b161c354521382f60c1a908c6df0bda1bc28f6c6df23d9483e34f873ea2eb0f2c32d4821845a0c7c8ba88068f8f1f1c410430785e60c1a906c6e10e061d82905c8c11149203644c880ca41320fc454c8ab1151481e364873ea40b1c0c39e5203901a2264456417ba3e2229a0bbc177066605ea900c18d23ff1f5c8fec8b30ff547ee366873ea3f31f1c42051f79f7e049c811487d913221f244dc6df0d8e0d6437847c98f92226c34451f58abe17028f9c83d23e322e440d51ef8e1e1d92411c7c910460c7a405c8ab101521de4608876a3db1b0437848979132225a8f5c6a106790f8641d83e0a3d30bf4370870f0d510c3e17d830ea3cf1bf41b5c2f506d5479643b88c1100d478e3818762a3c318348efc1bd04dd1d16262811e8e831d143468740a3bb1b7c3618ad6a3b71a742d451d78dbe475a8ecc6cb0e852b7e18f9175107516c636f8ade8b571b8c10585650b7d100e2d5868f0b610ffe201832307fd475e1b186c50de947566038c3f0f1e310a8e9c3230662095a605cc0b18a61dcc62a51d18282123427d416182c2473e051811ea39b1b3c2d351cb8f4e0f043b251c986c209628e3c35d0332040243fc3f307da0cf23e1c7c310fd47168d691af23872214424c8a31091470619883faa37f0d7c37b4ba58dbe2e861b186f695bb1a3434f849284b7081c2e1425584aa0c9412d4ad786c61bd256acad515ae2b7424f8ae2973b0d9437b4adf86ca1bd256dcadb17422e9424f8b9c95b72b6c5cf84a117352b6e25284ab17312b565698adb09422b52569c4a509562b4a56ccaf515be128456c51bd841e157c2df51bb8d861bba8dcc03504f646de04091b585ae46ce3eb88b3102146c6152865aa35f10142b88033082d1f0604087d90f82212420b51ad8ae2189a8d5c7db2353223c43151a7880a15ec01c8416a34b1b2435451a38062089403151a18c1a111a8cfc607088d46760e186a8a33703e40625199909a20164358804a32f131c35451958c0e18d28c9c29b0119464622a8462a31f132c2235167806a459c040518d8e4a18aa8c5c6c10de5462601c82210aea07428c3c455230b0a8c04c51838042006c8c0c24d00ed45fe03b807506c2094a8bec35d080145ee45c889ca2f3199c3135177863e20648bac8c1104545ce11f8076a2e3114c23140b7879a1c0c05b516f8faa45b645887e0a2d703dc19e47ed91621fb28b4c88910d61f728b3c1d10fb2200e4518802a2cb115404c5163887e118205bc6e10a421e7c3b240ad815a02dc01551618dc6081c19e515f878e1c3c1ba515d88b60272329c6e10ca62ed610785c4975f2ed462885d7175d2ed62e485cd1769456e2e48c2aa2b3081c2df51578b92156c2bf515581ba12628a9c24b04720cf28a8c34106ee0f8a8a7c55b0b692b1e1a08349158d) (ReplayFast.packedGroup 6 0x1faa01c7d500fd50062ba8416a7ff15a420b53fd8b2e18d29fdc0bb08414fe614a91e0a7ef0f0c98d519d822e1334267919d04e54fd6365873ea7e7165431a53f180664fbe42493b8a7db189c4428849082d4fae3aa8524a7d31c4c1ba53e781be4f96071802aa7c745b404547f18fe21f9c04553e18e2e18aa9efc71d0ce618b29eec01f00e9463e22b918ea7b71ef43e58062a7b310849ebc6cf0b514f5629984e0a7a71c743398628a7a300c410f8062a79f4d9403953cd8092464a9e5c4450cad4bce0df92f2a7930fdc0d753c78276473a9e2c69f09354f0e150833ca78311fc20c53bf8546026a9dec4b510b54eee01b93b988fe10529dbc13b27154ed625d810ca767122435453b1886e138a9d7c13b251d4eb62c885a50d5103de07b9150a71701049c553ab9122192a9d3c7ed09764e9c08553a9896a20a29d3c01110494e8e01e93a2a74b085403153a3847e01ca9b9c3eb26e54e86017807ea64f03e4993539f806e10529ced15305d94e6e15182eca7330f2414f833ca72f01240455395a6e601ca9c8c28324dd4bde07980fb06794bce2c585b90acd4b3e157845b01354b160248060a57f0124046528f8146031a940c4c109861644354522782a6489c922c0090115456e300829b0c99454611b82490679453e02487d522da0232569c87910d21caa466c45b25892086017882091730bf497b48b788ae4afa459c40525e522c614593908f8310143e048ab88a64a72451c45725292286308928e913f1b6c922489d89622b4a375c6db229d16de36d85b68b6b1b6c2da4415880a105220cc4050831104e2028412882f101420b436f85ea0dba36bc6d70dd51d3636c874c8e9f1b643a7474b8db21d2a44cc5cb22b50c16179830486130bcc184487387524542421c45b259d20e622b92808fe7210c3f9468991561a223ffc8ab0ffd20de41c88368fd720e43f54829916620a2400c8b3100121c644c887290d722e444e41b9917206e2434c8b9116d216645c8870905f22e4417485790d6233241ac86b106900564518014904b22c441247bd91621ef242ac8b110d11a2644f868890a72284344443990ae10e2428c855087120a64298438904f216421c482590a210e218fc829063d1ffe413831e8f7f209418f41b98ffe06e200ac7bf00291ef63de8014a4cf00fc211522d8dbe48b291ec3b72479206e371881aa48311cc92051e38dc2478a908c363242147d637191f4a3971b848e54b9d8dbe2e728ddc6df237546fe36f91be95af1b7c56b51bd8dc646f212dc6e304b51d863708760958f0d2c56347698dc21da23b1c6e10ec511d620684748deb1b7c37a46f18dbe1bc2377c6df0ddd1d9e37087668de71b7c37945c18dc617025dac6e31769171637185c48b7b1b8c2de51598dc645622dfc6e30b7d170e37185c28acf103c2b3441f8816107a212c40b0849108e2058422a2ab1b948aa44978dca125a24cc6e509311276372849c884f102c21342bb88b60aea34dc69b24cd4e4e22a9276a3c30a3c8f051dd8bda47729c8c2a302ba026c21f91dea71f11dc27d538d8516477a9c5c33d01f60c2c0625389908e1f329c3c28b03e14c9612081f08faf02043eb88b32649109e022848b0b4a109a9c2c74918a94d562619354a7071ba454e538185420dc495b537f851607b29bec43d09f54dee153833c912321ac44853798b121664354537785160a8c0de826d23be10fc30b83750135499622d9264a6eb050407c81b0a6e70fc49b253718ad24dbe0de936d808207c23e0c037050e15ec3e0536b8e1209ca9b4c7cd0fc6018404580eb028a06a29b2c05326c94d9e1f582ad05d94d9602a833c9043498c030834d104147968f2822ca493102c92447d390721f4a9b1c13d0e8901f6126807b80f6005c03e53618d921cf29afc613054a09ba9aec55108c94d6e39284e2a6b303c42a08192a2f70c7c344917b104907de122833c83df07dc00d81ee8577016415d8098a6af05a419e535589821aa29a9c0370f814d461a980caa69f050c4ec52b1849e0cf2415c31f108620aa3fec7b725621ee23f7c8b30fdd1f463e887fca56f185495b51fd8326217e8fe885ea69b17f42fd855f0b894d2e24386a88843102c2105349a692049c0998f9aa6933ffc0978f6ca68f08a403253458f9a4d0e45987d6a683367c6d0833ca67f078412a533d87be1c7452f533b881a111a8afc40b008a108a860d0bb0e3a4302447c2fd22bd218e431888f10954ce625f84faa66f007c04b5335825a04dc7de53338e1a1d92998c7250c514cbe0178229010246cc16d532da3660b62995c2b506794ca60289327807601ca992c7cd00c14c8e372805709394bde27e84fb0e121b2c97b5315877e4c540be532187fe277a1bac2fd078a0dd27b9c131026e04b47b9531f8e4a297a52cca6114b21ddc52e531d8a86138a98dc2fd06e94c6615c93178c2609ba98ac32707f1126e372849aa6270c0c065531187ae0b62987c7d711661f34986c0f100c14c2e30b86a8a6130f641d05307837a09ca43dc8ab10f54c163098270902f20e440b5303861607b2980c46d0d514bfe12180fd00e5227644e8688a5fb027400f8122a5f700840f852f9804207b2962c2b90c264b1297bc48725eb4b4435447d1911e1f42979c0370ae21f02978c40b084d4bbe2a084e0a5db15140c752eb8452)) (q (ReplayFast.packedGroup 6 0x1d2428855af86c2095a928d251010956b63068272ab57218c27255a981f60fc40d855a788fe569620a886309c1568e07c803b07d60fc4a3a9365014250aaad0c15d012d567e0178049257e022c9318061076a034416181fb104156763ee87e901020004045559b88fe137aaccc12f2b2f00dc03f5595842a498aac9c7670ec20c8c34686f2ab2317c456b51cb8e06146c8e5558f8056494c104833cab1b1c143838446ab170d940805589876e1d2aac3c017004207d2ac2c2bd2b07059404d47b78f721edc3608ad6aa6300d42b99530a6a710149a955818c264e32abfc55308c955f61dd931aaaf71bec3a555798d9a1c2498d83230786478418755778ee60ebc1f2557582260dd2ab9c6070c6d55c63818764a53f12d494f556f897e115c2235325808a06f42ce9324aadb00d49bbc287010122c64589376aad70a2c0de8445098a130c8ef827305424c6a405c80b117555a63a48c3eaacf0f343b4556584ee0212ab1c047012d558627d850109661c5c41288810c51557e21f92430a4a0f343b1555d8c0e18caa7fd4ff239d202611688090afd556e2228634aab304f426284fa901321644045557888a13eaaaac05710fd554e36b920907c54ece24893b2aaa300bcaa7c13300fd553638b84fcaa9712cc27d53eb88ae4faa9f1d3e30f95552621c9547a352137a0b0c13b02c1551636f85f4a8f318ec31a870528f1550e00a87d8aa8311640b38096a9f34f5425a94f8aa7f1cdc2aa84fd088a18caa9ec295013554ee1fb82eeaa73051c04555378e6e13e2a9ac4590a4d54ce01795318c4e45a4040552f82ce4b3a0c2c18505b154b68b6880eaa57007c03c5529899605f29dcc0332771549e303865ca443488420b55138da2544aa31c61328c54eae050833c904f4eac41355258016018aa91c7092635542601c9508a33346640e8552180664bbe23f92ef10c61052a8fc21505d154763e98062aa3705c404b54f5899253d2a7dc4c9098e53eaa8cc0390af61062948c03325221052a8bd1a925dd2186977885d10c21fb4424810b00061052a8ac33702f9544e0f4830ea97f03c4a5f5499885a5262a88c29b011d543ea878414a327113c8c9550f90c65022a86c71d0a86139aa85c3450dad202e405822eaa1350048cc9188aa0f13f427d86cb0e0a1aa2a82c4fb2a0711dc20a43c78e1e0f1c3b15501879e0bb2a7fc3c502412b7e56f83e28fa31f440c654fd899e1334a7dc58d0b3e1aa28bdc4b922f553e68d48438a9ef5024a5b87eb10cd53d630b8446a97f0124a5f54f389764bbe23f92eea9e315ec8bc54ef90921052a76c33d01fa4ca2a75c0e5093945e63009178a9d301448c252b184764ac2a73c6c90b51539625f91a0a9c7112c412537b812e4dec04c54e1a8fe0212a27c1bd289d4cae158932aa9bf128c0c6537b87924dea239c4730935502629b9408a9bb04fc0518120a9b712fc27c53a18f9a4d0c9d04495892a11d2a6cc7050e79535e0ee802aa9ab0c8c0bc54d3829212f408554d180ae533e02c833ca99b011426784cd275a4bc29abc16b26ad532ea3d8446a3cb07f48f2889ea993012498747f18976051c3f8810aa98f03f49b254c5804207caa61c477243153060a2808aa97f053c29d94bda96e0634a5dd28d0fcd52e63e5916d296d4a3e09f928ea96f11340a7808aa96b022c8b7807ea70f06f49c354b3890e11d28c7c607231d52c62d19430a95f0d5c08054ad81e24b12a55c0370ae252a6a3f807ea94f184c8c754a584de09cc10183c3057d528e29a84dea9431f84031549f84f60202a4ec7372315526e0e18566a8ab1b1ca2a54998b2a499aa4bc03b00e952561ad8252a9270a7c137549188fe4862a47c44d02a6023aa46c0a3018a075c015548b818a1b4c063548982ce116493b524d88b64932a43c55509f952161aa830ea9070b840d35477806e09eca3b5481810251fe90b8416a8fb1f8c9a18080a8f7182ca3cc6090d514e163749384a8ef488ca005475818a031ca39c6d3061d51c607c93a2a7ff211c9ff546f838616b2a36c7370c6d51ae38b84dea8d31f0c2ee54678fbe216aa32d3550d52182c2235463857209d2a30c40b088d517e33486e90f29517626783730241516e22692bea8b30a3431a54578086108aa2ac3590de5514e0528474a8a300940f840cf805e09ec10f926f0fba1f64402920b1092498c0328415001603ac23b81cd0606032606780190191513e14781f0a89b130c262931aa89709ec10f9449a4de4d1493154478c1a0a3413754458016459aa21c27701014e26017822528024e2493154418b1a167c20d935509fe50fe3178446a87b1334354543ba2a60fc4176543990f221642bf54378c664cee39c873126aa4cec354543582ba4f1aa19c04103e2009406354318c0e0a4431a53f38c1a0a349f9542f8c1a18d2a16c5a325bd50ae8a88072a8531cdc319536785224d9aa13c04900c5509638b8632a8471f540425421808a168c978541f82ba026aa0ec7bb0f72506e3818768a8330f1c3878768a42b164c90a54178cd646daa0ac55f0b7d504e2bf887110a50c7e43e831ea45f48bc0425411812e015c19e540f90061f64042540d88da12629e6c44f2799502e15191e0a72b12ec0875367807a08fc174936705de0aa48b59394a81312d4270516b81fe45aa9eac4b527a9501e42794058fbe) (q (ReplayFast.packedGroup 6 0xf412381bd2e13165c0f85707853646e2b82c6f32e071a3c36185c50bed5c061b286f2adff20ec1f256fd889a0a5495f56fb88fe4f52b7cc845109e45b43e9959eadef01249b456f5815e00aab79c4eb088d4fc69f887d8ade311dc91156ef809252dab76c56926d95bae25a84e2add30a4430693fca52304fc94856e7850622ca956c40d255959a6b3487d8a9730124a5c930caa3b08a4a8e91aeadcb1b1437756e380be002c0e856e1885245c2b6fc40b25094b2e205848509d24b2ab6ec4292db9547e14a951eadbb16748af46118cb619641e686110a421d920b0c4cb02c15b6e214859508454fa6306826e8237046c9f45199a332105ab29c14f089a14dc25a9652adb3028c09156d7889a022aa8ed51d109d5b562288464ada710a492456d188da125ab67c42b08c55b360cd8074a9c712d4a7156cb8c02198c31356c9885645c2b63c0430841515e2149456ad8b09ec04254bd829e52f2b33c4512ccd5b0e02893932b6e4a4a32fc1992bf9196632f843f0cb105eeb56817b2a155b06051811cad7f04ec079815b2cb519563288655088d56061529580ad7b1bf439556bb8d6a1bf430e8728ad731af41834f739ee64d22375c1ff0c821baab5bc34f0dad5ad641691e6aaa70d1c2ed86b30f1e554ab59c6c52b215ac635685db0dad5abe35c8306ad5b1acc18256ab86a65aa6366830ead4f1eac1af918aad4b08fc0f856a38d821bbab50c1a505dd5a7e1e58766ad3b1dcc3a6c6fb0e99592e095964aa6ef00dc9bb92172a315a6eaa18080ad330f2cab856438976590c90f8082a74300bc02493a100c510ce3639698821710cc085569986b21bd2b4bc3590d8e0c3ab4ac085074620ce41987da886710cc0455693852a0bb2b48c84910a15a3e20695fa91d323a4015568d8f3a462ab45c35f0f4a48caadbc3c900ea01dcadb80fd04060cf2b44c2db2366020ab43c6c50b615a165359683973a2e9403d5653aca6143a436c7eb10d95a065d08b9d00e559fe0998082acfb0b5c1a382d8acf700d4a4f567982a62ef2a50d4a1279959ae25f84512cd559de093807eaceb087c13d82daace70f649975671911e14a2026c04b009959be025805eacdb049c7d5566b8a8e14aa5e7c44d179d54b6a9682d6a6b30f5c9ac5669a4164ba2b33c54f08c159962e58a228f8b1efc35e87c48cc3184c330566386e209b2b30c4430055597e9f18060acbb03e403d565b81464f1c26687452916124c06352fb802e4beab2cc03d270d595e2de85c30d3a4adc968833109964c6ab2ac55f0b79594e43687eb011530c63a486e91861594625d81470219593e8da8082ac9b057c0d3564b828e063c3fd87f90fde45b4047808908665926004810aac8f029c0ad811eac8b04d49635643825e042ab20d1ab010558fe11f82eeac7b16842c786a8ac77116404b56398e4a1804928482b85ea0ec4415563783fa58d62ad85b6ac67053c5de5307851e4c1ab18d63106460a841e18253051e09cab18d151057d18163008605282558be303956f2666111ab16c4bb0256042ab15c1350a6e12d49ad562982620212a9ec1452a794e260249388ac4f151c230562585060202b11c3df2c0158862c6859f26aa13e29c7c125271d587e20a886309bd5876099961b89c65016a028866ac3302ac23a56178a9a117aadfd5bf0109585609792e2aa6f12fc2a49536ac2704ccb08d5bf0105583e568817cac1b489c3ea560b825a489a026c04d10455826012801b0195581e96a8292ac0b00cca5656038a8a14e481656018a8a064aaffc1272b2d57f61ae83fcabf7037424d55f986660c8c08055f790b2229a0e4c1c903960e924f2c9ef13c612844f255f588a211823ebc0490fad57ce4f784ab13cd57c602080cb2bdf00940f954c5a98a01ca614c0670fb12f3e0a99396979b0a140424bcb89e21b2c39d4bc78a420f343b340bf817e02c40154bc189322b525dfd3ad172f01149784b9398522e5c2e78b92977b01249f1806297732f345e585d5179d2ede5db8bc7177a0ddc5e04bb7976e2efc1c08bb8976f0df41c68bb68faf00bc3eb55ed911e1972af5c0d902fd57a67a481531f69035e06d80d70055579e9b2802aabcb00dc040523b809248ec04655e3943a176c54a42b385660adc19e55e182821402aefc283183d489e3f6916d089a489aaeec5692951576e2c39354a95300dca5455d981c200aaaebc5d314d5422e17f81c326a940ee14482872075307e60d908b050a411260dc27f04f6414260bc04901112b461e483c524e92b3636286f495972b2c60b8acd094a2b4260bc4a9094e307a565cc17159612c460d550b8d66542aaeac8a911292da62e98b68aba720b445a4c298bb617446145223806e488c20a55d1888a10f4ae7c6e30dc2195aae6c12d0105572e02080c498733c8c4598f1a986f110461ac32f00b6494a56acad5113a30ce61984a7094630da619cc35095a30e244ec4af113a12a461955c98bc247d29d5c0410192031c17d93aa97232e44ae48c230bb230aaae4c5d70bb630925c8cb95172e17545c855c788a6117aae2c2830cce18a2a8bd5170fb5570e23f906cab83491408553efa7de1f62adfd1ab09c1203e16c8811101e4d0c8b6808100020222adec1270506020aaddc445023609d2adcc37106e61d8aadbc0e301b201d2adac0372a9d56ce22a8460ab63) (ReplayFast.packedGroup 6 0x1fd4abf87f508aa2c9c67281090ad20bc4a548317862e5c7c09b8ce8862f36740968cf885e315a418c82f905e20bdc01b840502ba025c00f8047002a550c3ec81250102047c08e827f099a1c4c62d963d1a81042659384550fea339418b809702ba183431c81090e2e5c7cb4a8ce8862f0be417b8037080a005c010804700ae00543ec808104fe0c5a672c4051ade3604672813702ba558caa14ce39aa65c7c67147f5a7825204a178569295215a401b973b2e5e1fd4686572f824a15a418c845505e204c462d860d1a8233a42d084c50146111c0908373255952065938d6f1a1604c4a4053c1964e00dcba28b2f00fe1f6442493c1285d5c4e6a097131a052cbe09b8b2f1a19520630693f7abba18d2632cd2d2d623192702ce052d62321a3fac27f29011a1e267943c8d0715a46b78d8b2e5e165c69e431b84e64fdc137431798b60bc4b3d8d4123c207d4185932a82af05b493c4109830206ac18d82f90d0e0c5c34182f505e6186401b8d9d04fe02043ee87d5106a1fb4ba48cf9025a042408783a3073612f41ec81570e4e21a43fa5749806e101417b82f91b3a09fc04087d50f7a011cba49435014601042209268ae930be417b82f3006e10146a9827b2cf61f743ea88050f7a493c0e68047190e08549934ce599ca5c7c6c0574788ee0322b4ac2f505e600dc13f81372d295d1601b8d9d1b023494ba1c27f2e2620cc0405741a35211fc2734b27964e06ac65f416788b2059c04d573f8da20c3ab93c68d0d3a16b2a08d2472821551637280e5067937d6371954498b30ba4175835b04ad2c9e593860d054609bc0e1940b08222cc631a85ad0d9218da593c60d054609bc010827128160bc41798df50c7a025404c82e905d60efc22c824b0c6e506438496ab2afa55d40ae8169164e0ff48a9873718b22cbe09881331b392c9e5988b2f0c862c9a6fac60d054609bc01092651be95c7601b8285281e5c9ab85c60d04e637eca374e179c0a12d470b56b188aa5c32b56c0f526515a76334969b8e922a82b2dc45529d1594609994a8a33300e48cc56438276596ab1cc2892c711fc609587f0a33b11148ce548d80825232aa9c2d32aa558de0979642ac671134b195531850e54c2b18c0332619456e333915aa30310bc8c0524f8062493a0bdc34502f558a60959650ab9b1e04b58558b805e58a2ac2c2892b9940ee141903a913b03ac44e4c37865a30daa00c03928014ff614893fc83730bdc0dc549f851e5c2aa4dc42f2305197e1df865e8dd717243755491868a5ab29edc3af2d394c962e69636a60f1144b0b52f385164c92920c0dd2b15484622d9584913f173444f4dfb8c1a4c1a6ccc6152935353606e921a99eb183c9794c5d8dca4902405c6c324210e762ba8319806e527a188caa514c21e1455341ab83560c44ba18037080a0be417b8c7f1af2379c024822927b506ae1888d9903560a3c18c41ab873a06f48f0803d06221834ba097431b3206ac01b8405010e0be417882f719ea31746bc84c504fe02043ee87d5106a1ef4b8980471a3a5d1c09e81f503e2591c1aa8233056658c21cec3111b320c666f3973f1a990c466cc831106320a3cb4d43198c1a5d0c04383190b2e47840de9307232a0f0c15f823526d90c66188969b1b310c4602e85c70c1a5d04ba18d9903561864a4880371bf609dc14780810fba201441a831104ee33d46bc8d4d1a3a04f4b8e856905ea0bcc319953f07390c46188868706321a0c17a82f705e604c4b8983a3073634f41ed81cd10161c9a6fdd70b0c1a5d0c6cc80372e8a02043ee88052e8a3534b9a971c873b1c5c6fd83d907395d1613f82851a795d0e146974323c2560414a8df52e92113c01b84052e8a012463f574b889e4afaba4c28d035600dcba1823f007a10148f081bd2b020a540f88df5089e5d1402397478c1a4c1c0de82f119ea31741b9963d081a02ac015574585f20bdc00a87e501195d0e6a6860d1b325cd4b975741a9223762b9fc5752e5d5a6e01b840505f20bdc63f8d4d00920a14b4d572f806e0a14b978080ae7b0934217807b08c60ba417784672d42530e21f83bd2bfa1eb431b4de181b205f20d5c1ab025a36622a5c4512e1d0e7e20294c283570be417a95970faa1fb408784b30212051491387dd106a1014aa180492e7a52441798d991bb231fc6f0854b01f205040d584fd079e1c5c1cf573d85f20bd4b9d8d1d028e565c90f8108ae77049c0968d0cae73131409e84fcae6f1f6cacb57358ad218d2b99c3df05b15cc6333864aa93f527c13d972f8fba2014b8e572d8fbe565ab95c24700f55ca625a850eaa2f545cada57238a6a56c29e0c56927815246202972329215c4e13f9712ae4f00dc17b82f30aea0a140e957258da2169ab91c1371b315c7e0979599243e5c7ab26c03b253603e409d80f726e65932b90c03b01f24ebab8fc2f905ea4e52aa1c2f905ee00dcaa19596a2eb45d432b56a5807a5a92b50c42f00fa0934b508466a2b3157c2f19158ae3b0bdc179803503a54e3e9cf938f2b2d49e609f9278ae3710ac933524f85ee0bcc927571985ee0bcc01a81ccae270bd417981312e255c5e3d4922cae2b19c4313571387ae0e6aa78c27d29e103deb89807501ee01dab89c05500a645ac8a8807aae2311442a388b8a53700ec94d570f8a9e11928b9c03d22e55c362178462ae17)))) (q (q (ReplayFast.packedGroup 6 0x1f543ec916d2416022c04683b500c11b9e0d880d90359177630086630bba189437387170f755f5eb4984112fab10c4be75693ad265ede21797cead275edcb4997d0afa72134422884f111220943ef862b09aa0212be8c7c11d015f3e2ab8466af9b09049a985692f9706f4145936caf6f0904bdb57c9806e5f1e23f8137195958e609b9638af8b0a2cb1f57b9af721b242fe57c388fe3cb2be0c59b0d9a07babdfc47f24455ee62fe85fb0abe16ba410c145052a305a1dac0d1076a0a7441057b5a57e0a5414582e6ad270fdc2ab97b526ba112421e97b92d264e3e9a18847271d5a4e02487cd0fc6498c95f82152d255ee61fb97b904ee0a1c14482ef04823c22bdcd7b526ba114421e88ab0aae119cbd781410e5e0fdc0d681b109f6559c3dc85f105da0bbc05883c904be0484af557b59156155c23383f72f6a09dc17582ef0be21ee43dd83cb0e065b543b457b58aae0fdc01b80812f6a1f543ec804922da482c9318061042a03ac17681af052a051404457b587ee5ee48d393b91e1e0904bda57bd841a563abddc43b08c95ee601b8405108a213c3ef80851e8a3d3409786011dd2538c0b08f46af6f0fdcbdac28b05dd5ece2a895c6af6304cc98e4235824e052411a531d8e3a4c72bd7c03709f213f423b81251959191e36c86db0c8d5eb601d96c2af57154422f57a9827e546a985c275256e4c2aa6dc54729b5233644788cc9853087c614967aaf4f4c949ed8648a9bf127ca6f57a5824e0632bd1c1332dd714dcb7557a18c065e22bcfc12d024e400abcec6010cc646b2bb7c0a12edd5e6e20781bf00555cce3399732af33083c2e15797898a048abcac6c90b5d5e4e45f874aa36b46d4b125791a4fe39ea302c1272955180e3018604af1f185c137578d86a60cf2ad5c47f2b564ee2bc5c8632df55e262258318af0f029424948278c02209abc2c097003e03141a981a6af070c2c06457818dca1b84294577f85021c94316577da56245ac03d577b911e4a2abbcc7a123c51fd601e80ff0fe95dde1de83faa387105c8e1862aaeeb1804a715525828a49e28fec5372c5604d48fe47978ce61c7c3cb51998066469c2bd827d043e213c8cc87d32a49204e9468812aee70f043b357719b321aa2bb7c0a302f15db642393b8aed74ee482f5769a772434abb3c6010c515d9623f8ec8a873156ca1c85b4aec710fc04c576181da1efabafc7430f655d7622d86e10dc6198615c8660aea318043339750aeb70514bacc3d702525b64256818aae7703f4b9d5757920226a42548986aeab2134444862caea715ec2b88fe682f70e340bd40a7814e00aaba8c0390af609f49f6574f85f60bfc0f9574d86020bec0655749800658b2ba2c5ff0c515b8e17d82ff0d261a942d381f2a5ff00ec07a80a1018d08ce1218233067905c60b892ff2dc55d0e06c833cae770c2cae5531185024c42b97c02b01424caab8fc0f5014203a208cc0df02315c760a496d8ae334d5c93c57138c024fb2430c47f097604ac43056e3ad5a05e20b8c03d00a205c4b7152ff807a014497f9356a60700f41219302adc74bfc19e56d982524b1a998c28126615a5608d8274aa8312ecaa04837906e222aab1c80524165b8aa6ed4dd0c59550609584e08e8b03640538744a2bb0af40b9915c846b0f7c29e818e83ef08d40fb551b898a13fa287c149097a143aa6ed4dd05b5495eb15872524ad53764418810981b1d2460654d789965b62a40c57b04fa189aa2cd507088d51461df83f882330f1408c8178a81f0f7c16d485f826a14dcb15885f258d5026098818ea7831314a6e53a58a864dee1ed818ea693014401e9252a66f014421853298556026c1df82ea83d707aca6b5217803251428c4c047274a4bea549ca93152a433e2e78a969c2f5b640a14e05a35602126cec0572a3535be25d812f09c5354e22286369a1701649bd4cfd8556026a674cce9025a04dc7e14ce99f4204bc86a4ce5824a04c49a487cf219d338e8028137204d32b60429217082932ae25d84b51cbd31961fb90cc98c70fc412582ee98bf03e49944b2f8c1a51621cec13328110c6625e8824862f12f40a4810c85f30c0417e81208357037c06c95ca822306ac088810905f20a3c65542f9821209dc01b80810fba201408881ab0c1a0be418c839d249e5c642b48ccd18be085421785fd0c66119cb8b807a85f3044408481ab051a32b2088c455022255fc0848277006e02043ee8c65165e042417c8316965f0444341c4552afd0be608482f902621a0a18bc28d1a150be61468d6e85ef1834319411188aa042413b82f905ee00dc20280810fba1f5440287bd008e2cbc6749541012e05140ae828f19ca338c18b971f249e0444b588c6299d32cbc01b810904ee02043ee8c65906a3194147971298cb042413b803701021f74402924f073a31946748c712d62368a672cb2f021209dc01b80810fba20146a9924f073a3812597c455165e36746724b2f821233f45978683821209dc01b80810fba20d417a82f30c1a0a341478d6f1a7a0e8cb8e87170d0618ca6cec28d021133f61468d8099f311dcb0841098356042465f4ce9806e5d0a419c08510660e6a62dc13d02ba4cdc3a24b27837a0c6a3fac24300e50bc63ed91a92df5044617c82f505ee00dc13d82f1010a385c67e87d50fda0442178c03704f6503c8c4410988aa) (ReplayFast.packedGroup 6 0x1bc3b58d6500fa48c46ab88849acb11549674885910a1c740378d651ace14d425a9067234e212c8d4959a9acf1c7401b92bb20ed359622a970e910b1c7426980370f865f142bd888510925daa6abc4550ed609dc143914b2652318c96187672a0608e46ab8d591ace3594a084d598cca5a6a6abcd571ab25042a81c27729df0a8c17451c38af6470a918d231274722c403752318ed601bc22a9231259f0abc967917108ca067430885e905d948c603784552afe48c401b93a30af61f0c88853a3a74601ba03ec42f272601f40cd8466a7471154abf905ea7170fc40cc9474a5870a8c0b3523180de22c4144828700de1154abf904ca29709dc932802126bd41fe2bd857120fd41f62bd857120f93cd622688249e5f1c74be24e2f8fbe49ba2fcc5af0bf11396010801b00e910e621c91a909c938ae34f873a9b4f08fcb2c4da3aeaa105a382c1bd2ad6154cbf184fb0d961cf438287092a8d35061da807e8c37327464c833c834f08c414f82e480df4b0c6a0806f034e368c45995810c35214611f92fb28e1186e9a981c5058200dc2b4861b229638ac71785dd1db608fcbeb94708c3715a401b84051b4e1c5c30d871f0e3a437c868844f0282154cbf195e1096611dca7788509b4f01040de828b006e07c4b5282151b4e48c476c4da7806e180422797c50cca222c92887df24de570c2a995029b47069c961806f006e368c2b88417109a2224bce95811b4d36be38b97e29b4f3cd4b2f8f6a9b4735047a441a7a5863504037827705125f9c8668da32b02069a410d3732745069e86681a710420fc41f580370ae2105c4268889108a01042028da71e5e36bc6d88ea901f208fc9e74f2fafc21c5c7974da787d600dc2b88417109e1f4c4268889108e21140208619082210140249263295608546d38daf1b6206f40f681f1061a169c34e856106364e3405196bf053e4e2a6d3c04922da180422797e1104a4da4045871d096606742a98105278e3e6a0d3c0370ae2105c42787d3108a213444490cd080a20848b681a71b4e3cbcb1f8ea89e5f180422797e1104a1c7425997e32185369e30c87170e825f842a993751d51368e1448037080a06f4ac090df0c02113c3328da30ad2105c42688451112209431284b30e2e1c7479790d09b47368c6d3827700820714b5281f11d4a08546b493a1177a20a40a2810509664f1c7ce52f9808203e411f92f927455fbe30086650c495f9e14492c31a8201bc01b8f310ae2105c4268889219a560479a97e10e2e1c74796956b1e5d5f8e2a984fcafc318043318624acbf19bc38f862c90430494a5541a780924b1493180eb042a069c41082e4aac30124b2f52c380de3504961956126a55f1e3708658ab873a9409b8ec6aac315ec2b8922308ee4e64ae152c38c32104420182870512413c86685710cde2a52797c55325853c26229957e9d471f049a982891e1135a63e687e32b3d35060378f2f1a8235a4729c289050e412a6b4c2772d420a2430c841104820bbc17490cd07d60a546b487412b020a7c7298ea321aa36c46d7871d0a7e4b8c5478ce900824bdc0ce96429d4700dc332844f153e4afc31192209ca73aa47508d6b8cca1c7454f4d698aa655fc224843d08a2114c3b38d69257e4e3c3f14d699d465f847544d419e5e171c03782c1006e55846a08e532fbe1f047468d6b1ad217748424e539a82114cabf87c12f7e41ca6a0c2c11ca65f7cbf38d409a8710dc26f4d418b8e186401b87412f8e1f0cbf1857b1cfa350c6a085dcafdb10f42314e538f825fac229957f006e5dac425884f23521f7c93780851d065fb4097871d0a7e137c72984b502c23a12bb5c037082a5dacbf6c47f1d055fae2179170aac301bcab097e7244611fc88957e985160ba2bf2c42f2cb95586ac095612fce5f1c33297e4afc71994bf157c7af8e5efc86a57c7af8e49bc3ec884927724442be3c0372f8e3b2abf3d6f127315f961458a30aac30a2cb505503806e101433286010c52494444281251092540cab057e38e3e2a7abe1c4b51d455c4e09d96bf01464e2aab4c6652c71551e1458272a7df4fbc0424f2f9e5e551c1438f0caa8f3cbc03780372a8e3d3c786857b0f863d3295dc57b234e470c425843723524aeaaa3c4532afe3cbc0379569006e3c248668f2d2f8615ec8d3871d0a7e470c42584372a8d55a601b9569234e213c3ef8085026e3d12ab4d7c91e1d3cbe03782412e2609dc14490cd2d420ba471f82a5037a3cd433297e30aa655fc21f845104e647bc79785392ad15f8e30086650c3210143a08f2d27721c7429f8845187a538c2a78f2eafc314e43a48665187d5f7e21797d981f201f2bebc28b25f55f163329766ae273cac0378619006e5c4c42787df010a049409681371e8a154cabf9399087a123c27e873d0e124f0477457138482010401b84172d2715a49c353998aa655fc0a0937c8f871994b8946e7a4de4d1496245dd876a49ba037d7d72d260fdc01b85572f9e01bc13b82872c7e0bbc175821500e206c409286e70ae2105c42688890f86177415290668dcf00dcbec807e80df0fdc2ab97dd2f9e5eec01b97c50ae2105c42787df010a049437381b1035a03fc035807100de494c9cc82ecaf8b5f1401b97d901015f7636f86e10f715f6e04297d98fb221248d390628123051404857c587ee5f121dac44f0092)) (q (ReplayFast.packedGroup 6 0x93430c8411085e135230dc46700f6186c7304ea38dc61b7c2fd4e61a6a6435c5344e3785f60bfc0f64d5788b205b404b48b98c2646c226ac07b08ce135430dd7172f711356534862114d90e8e156833c820b0a9417440b3816622cc082811985123a7a059c119020a02cc22a82a3051606f404d916504da016402b83c5020e08f4120861a820f0a8cbf440b3820a135445c8e49244602cc23f8ec6816701bc0828e7502324d4c2b4922308ee3a940988041006e02043ea87ed22da1f7441a8889193a32642029581051606f4ab58ed903ea1804227888506060c344128edb0aa25ebc27d87170e5e04fc05983a3255a3984083802b028e011c08548b989aa22e2639c1311ed922e6be6811889ab041426a8ebd117209dc08c8241051204140378e371eda39aa45cc06f020a046413b828904820b9c9c6843f088a38dc0de826d024a0eec6ab8c770aa222e226ac4d518e6041475e4c73851204146398ea31edb04cc7504ea38232090413b8e3698e7046412082a104ee04140378c731c6f4dc4a544c7384820a2413b8125024e31dc639956b1cae473c9e0936f01465c441b9859b0b1605f435480e52965135603781051c6d046626a8119020a00dc75180850fb221248d38e809d47041409887c11cf9135608292ce823304141438e80820b046408284550b8e10443234105a35e213c3e987df0ae201bca5588b3024a09dc1448ea31fba0414aa8812709aa0124931821521b5135665b8ee51e5a010405181bd271a13149e0837124f25c4422193e502f904167ee85c70ae246bc422884f0fa652ac459827705123a8c092916d109a222403786190822101477b804924c60854ac0938d200a17fc22286152fc2113c0828717011620947b6814509aa047c7ff9217239a13fa7eed1af108a213c3e994ab11660a248b68037052a3f740448f2a9fbb15c48d78845109e1f4c45982891d4645b403782951dee4afc227958120093a8e3e0806f1fba58147514105a2da1804227808b020a2092044c049258a060c0444e39852a3bcc95f82a5089e3faa323c43108c517762a69020823317743238037023202043ec920b26a615a471c8047230d38e693182151c71177608c8647261e177401b80810fb2482c9a9856900824ba4a0ec215270d177601b87c100de0b046978d2d1e021774ac09032a523028c948530f8c8e0464be650d78c3a29b2323c7c120c600dc08c80810fb2482c911847726a615a43e0806f0c8e115415191650136007c00b804700b2015c9318061042a03ac17683bf2c62435a8c4c2fb2f19435e6fa8d0526a20cf2323c037023202043ec920b0f82191cb02930e9a1b482cb184cb3854a49d2323c06f1fc10466a0e8d0d051209dc03780371966191c1519165023201fca5487d90ad2482c8c44119824a049c09982a308aa026c0de826d05fa4e34222916500b236a48688f9d2e225c6411e81188c8f32ccac082890582435c798864721bd435e6598d0d051209dc7988133024e049401b90db042a58cc6d490d11f3a435cab59711278132ce13b824129de09040de827719665bb4a544cb384823434144827700de049409381331966436e0248133024e04940de9581006e01049c38569082e2114427916d0fa652dc9628183272e305c22782951b623e8486a90db04da507e2629710996709040de804126de32cc7968ee5196e166cab580a324f24f04a2e92ad00560f14071971102f9507614487c12095191e30080490f8200dc202954300fe52a430f8646a61f1f047864d11a61e01fa686c28904ee01bca0e8d0d20020904a774d0d851201bc800806f0f820a24a0e82411a19191e3ee8891076a113c3234d0d808200dcac093870ad23bdc8028d0d1a22105c22796f8a83b01bc3e08fe0a50f0a94943411980820a2c9c681bd04da4e1c0f684430c2e0f1498d811903d60c2c0b494cea74703c42a2812727170634994d1ff00fd4b3e03787c11ccd38e614582a3271a4becbb14e37851239aa716c2412f9535963d494549aaf06f402081ed06160ff23e1c71f07b60e9203ec74714b21de43bf8a8c80df01bc03e8d572525059e34586950dc25d7a03ec41100fa41f4037807d1156359203ec07d00de10443e18d5702ce5f54893416788aa026c0b2916500ae01640b393291c6e38e4a1d94108f874e8c037807d006e1f0c95d92cf1aae115404d916500b238b40b2816705da095c1b1938b0aae50729c5c03725764482716c3f707e238b47189246a59f01bc45892cea6530fdcbe7855705da17c4a0e52cf9aae01bc22a809b22ca007c00b92cf05da092c56b8464a59f06549c552c385fa0bfc13a4ad78336065ca3a47b7a83a1edc56b868d0ed14aee30085710cc64fb2918c24105dd1f0e144827700fa355c3e1514b87ee0baa3e1cc6505d501f6037845529d201f420887c320fb10c48b847c3a7461f0a6abc2a300dd1f0e037845500fa00dc6ab87c30cca19bcabf907d2266105c42787df010a04bc151941f1fa11f0e6ab807d00de115401b87c320fa105c9f6884d109e17fc44487df0c5a021438b871f0e3a049415191650136008413a811b2fc643523e1c0370f8641de2bd857120c5359e38b97ae9aaf0a1c03780371aae15c420b884520ce115420286010546059c04d815d1efe5e248304d57850e01f483148858e3e5f1203ec06f1162) (q (ReplayFast.packedGroup 6 0x2ef4ab0808b042a03ac30dc61b0fc50e3e799804104ee02242e38411071e08fc42892f91c6e0c342d386970e090e3e0828f3301661014836838f24325d94827d4a90ad20104a0e93a0871f02cc1c78ec9026e3a9a1c7c041016641ec092804104ee02cc01b8411026e0e641c78383025a382c7078fc12b02028cb5f913728ba113c86d8569209e105a86dc0a3037a01040f881f504620c349db874307d60dc45fb507b809200dc20890d32ed204bc422884f1f3e45b43e98161258a4364075844d2982590a836c0890b8e10446b44f3381663cca7f3d78b27753cce7998f85850a4322799c0b320c93c4e2b4863a9d4b563c106833c9d0f04dc9714e398c76354c8e684fc9c5b04bc9134e25a6d60c6a710c6c10e7d36ae14686369ad3154c224c43108cd022604484489abb04cc09b8ef69ab700dc09b8e051a831c8494f4d358a8e5b52699ccc1198a1aa2044c037011202043ec8849261d344622284fe8893022422480b31a224472410c0f91042568a688c24d007610bc8c0807b00aa03f468297bf1a1302cc8874d0588ce3a8c2a891712e0a4d32224c089020a11240598ebe889302cc01b86e724de1f6491188490892305e078901a889311dc059939903074ee48874109838209d2082c0b31e9502260448449182e04140c1827702624064020823f1c6e37b43824105982e112408280891a0a485c1428131026e09dc08480371bf618348f081bd2b022cbc17e8637053e0a842b48709082e0c6c422884f22da1f4c6848e751a5e36ac8194d098146010420896bf276e32749b78e089a0b11247a44c178892041404482851e26305c7439217050a04c47f382851ab635740928399071e04b409b95a31f0a41b49ba8a5f09e25c8260bc28504ee00dc5978569082e52a40988137182e3f9a224c10504ee5cf42244705807603e486d4449820a5ba40448105089204c490b4449820a02242248137242d1126082827701120a14382860d165e18dc2c38593089231b46348e671d064e64398934a889300dc0828b2f0ad2105c422916d108e183413b810901120a1460b8e391a0e34146848fe327d235a49aa80290892111a60bc0370a964dbc835844d209d1c16b748f0c820b022414280b3006e104416081051c4238947b0907b2b0201040f691471dae113c0248d411ad204b409b88471f9e44c493c9291028a4f8a082c089050a09dc05981050076093421796a123020ba41778ea300f6015402983bd06ba3fac6b09364820b022414280b3020a04c4a5485691c5a4192082c089050a09dc05980370e0a305c08292e31a21305e7818f15008209049c382ef0ad20fdc20b8f69109646a460b847f0a7e1c842734c179e06305c0a08f548e0b02241428277016604940968137182e344412082771a2201040598037082256049c38569082e2114427916d0fa61c1469a8d331cee40dc6d5c44f2b3d1c160208e3705d20bbc7ee829f07ee1c147e08e0f2e2534460598fe920de4dbc7444c179e063c547aa82412a761c120c1d5dd1b4d041602082412d2652a2044d0c71a2204140c082770112093421782e905de01ec23194c308cd02266888105242e3cacb748277006e183459786370ad2105c422884f22da1f4c74f8125258a02240758183052a305c9f496ab004a006c0624d11820a09dc0598dad1e6636ac86e8d111d4a3a9a688c037009234446d68125024e04cc7cf90d3278249e426281452e2203c486c9339889a55828e6c1252bb936962a393389a1f04cc971410584ee02cc20881051b4a40046898d0f1d4b093421782e905de0ef47ff4da5807609dc07c96a121ba36a46d290db047e09243068b2f0c6e5c9c36485ad2e7e070c18d8c63814608e609d80c4820b02cc01b8105042a08e47358ef7200601248e680628473085413b803704723a94798804900c64dbc3e6976d21a108e613b841126e208e41208c630c1a2cbc31b85930bde5cfcbe784670aa61cfc34a86a115ba1c24138827305424bdcb044105820a3ff230dc8470c35041613b810526e302cc01b8f331d4e4dbc869976925c604bc8278f9f089a058486c536f806e4e64abf84770892413c20a410585d20a5401b8b2f020a15a420b884522da3cac74f974b21954c3e20b8569165d4b3e0978f70a42f577459751cd8f9a4ffc59751b181ea4f3a86dc07326e60bba86bc7d32619413e422884f22da1f4ca13951f257d394e34c84929ca339447384c178092305c0318295042a0b9a26ac44f097a054cad840b389aa596c05944d59ca622cc26a5005a8ba1d9494344d58166401426a90d6a00b401426a904f0262135401b8e532fb5413e3e0904ea00b394c05984d500de401426a80b321af1864810c41103db0a2c0f650059a62400401b9753082e213c3ef8085024a04dc09690231eea131493c93c1014600ec1e2971102fa0c9c07a94749ca702cc26a8e5304ee186420881ed847e00f471b8da7037a07b498186d10b4e1a5c207869d0ac20c6c13780a30542579a7ffc03b00ee531c03d4feb9c6e0ba417783bd10fe57f27eec28b05420ba27b6c33d07460bb4730c3c10cb9135673080b309aa00f4126969326a5398605984d5007a093413b8e37085e526c8c082e905de3a8c98183bd26c9186e20b84150ad211dca1944d5816610bc26a80b3049a1864208861a87470aa41d144d58166) (ReplayFast.packedGroup 6 0x4ccabb6d3cd2eda1f8ac0ac3df2199604e56e93f4ab8b1804ae258118cd60a6c92e540f8cea503aa1dc47f026656d42a0943ab01f0a1c33286012da960362148462b01746ecb7292dab01310a4ae3580788aa493430982b90042008c223809b023649d2c02c1bd1c4954462279510ac030f7c0789600b0075494ab05801ae3610acb2a8a6698b7115462d548583ae5212a06c51d2819306e1418c1aa7bb00649ee57ffacbe032abfdc2fb06aa491ab66d39300a25b3284cd09921fe441c33a9094a1335fec849866f21315ff63748c2aaff719cc3389102aff3515406257f7826e2f32bfac27f2f91436629990d8afe74434b73909aafe319c492e57ef8ce2593a9f7c03727dd5fa67c5909102a63c6abf3c3cb0ec530562528c14afb7006400f8076a07740ec60f57d7879257aabe2c021003601dab76c27b050641ba62bd7c521cd303e2578ace98170c446078c0b18ae5bb2607c7750efa1dbc6074c578f1e1de43c28c56af9b0cbc3538498af970b841ad9776a1b700dc86d8084af8b0a1c141903ca80f00dca038418aa5b54b40464d0d8076590a3f2cd0d0fc95f0e3ec884927755ee604b809b002e083497b978528215ec6262813f09f553de1ce813329ee219c000979f8fbe553aa43c737290d5e761ed8192aecb00fc93384210d9e5d92957c4bf255d5e5e98693452aa15e36354848908e95e2e2159666aed710acb1343b58faa45b41da57698c1a5d9630a85a8876b4f341da53318c02199c99857638cce4c42b13c4512c4d435e9dc80330092435c42752ab8816115c955575f850659fc3ee87db111246a49e984372f615d562a695c6ae9b53eca30574b87fe28aab9ec53b2e395cbe01780848acb082c2b285c0a763020c3ee87db111246a49d8862aae3306f4b975713acb60222b88c35f0d865c3e3d786f2ae0b0694afe83ff077a0ba20bdc78502f55be6b7c827f04f64122b7cd087050a40f2934c0a32e76394c6218add007a4d9493480c101ea0cf411981bb03e600ac36792aca4d3028c7298c4315ba522c95692689ca71a2c7294c438d4e1a4c2494c11825e33b2603c5a32e35036e06d8c0718061df46214c078ef61e4c60840db8f1e1e343ba8c0681b3036406d8096addb1db452f56d78c12159ab6ac71d24b55afe22a935cad5b02641e4809686d71c041b5451f8a3e145422356a58092051c3f880032ac15a6e22a8464acc70124b6b565f8d8a1bca507ca2114260b2c507565987820eec38a42ff85fe0bf4145826c847300ec11c563385fa0c040ae813b023908e617d830101f208e2af3c6930d4e0bec18084930199466e01d919aa567115c95955dd85fe0bec02081f2abb7181cab755c3825e52a2ad8c04d1075287e2e785db143d56b6533863f14dd568e03680690055367e2ca863299d70bf409981271b3e4f04675559f822a050aacdc2ff05fa56b2aa1c3d711c524b61eb892c948f0cb419582ff05fa09b41398613057d290e5218a470702297aa9ac13101054a6617e83012f2d048e94c812299670bfc17e8cb2aa53010c246974c85f30cac19782fd06020474a9482f89c6f0a4471b551f85fe0bf414695ac9c6f08fc71b5503808600aaa80c2af08b6181c32d520f80a2483aa76c34106ee47cc43954e986420cbc08054e5898a0be2a69c0c706ae0332a67d4790e7218eaa63c59328c9530ebe18ea08023049c00854c18ad24f8427c47d18fa20192a59c7f903191096440885d0c4e13842b48477084900463f697890022534a90cc1352431511e3319258910b0a24442543ba356139a70bc3691c2d50ce2c995da84b7096cb2a941d8b5607c29ffc1271f494f9610a9500a1b7436c3ec53e3899605b4a9a53b78e6e18ea9b8c60d28c14dbe22c94e4a6d30da4091534b82da535a987c4bb02564c7297cc145277d4b160b693bea5231c74bf75245869e08b290cc72509cd483e205803f24a52f3601a8bcc939712a44e54bdb807e10acb614b8b97762e2c0e58bda906f037424e47c3906e1f0a8f5c289050e41228e6c5752261367622c8d9ca1bb0a8ca234b31881e110c5984e37807a38da628c6e90cd2314286dc8490831436625a847f025e5692869c1271f8541ee06c9474a0db13cc06550518d22483a827d6ad29d93c4e01b88471e26105a672c13319c9408606c8178a00716b436886cf2c1117e636f86e30d161a5c2fc4f9f8d2a47aa7bbc54d2da935766ae8efd02623cb2728c487014a031a5cace510266049c72e4b93972630ac61385d317290e3e36784930d4616b2082c089071e041401b80810fb22124a00803701021f6442484170ad202cc6d390649d0f0f6c9764105820a0e3c74380889e673ccc09681371f813cce7cf812f21a53a1e74380b31d7e010401b80810fb2212420b856924165074a134e87806e02043ec88492802482c9a180b320a23a24b028fe91e663a1c8374f33809205042a98f0926d2113c8404ea7aa52048230dc23d04620cf21c7cf330112171c8108f33020a0e3c30d4dad8542598a382c147248a58b230dc0b3209e3afa1c7c38f01661c1430d885190a204c409b902490a3400c09990d28e0b39dc0988ea68c3702cc1c7979f024a3ccc0828277006e012430d81311eee560493c9037028a113c382461b8092400c6d68f9f2782131493c83c52e2243640be9633296e036410a861a8e0b))))) (q (q (q (ReplayFast.packedGroup 6 0x4d948e34b4581820eec153835707f202e424c811b16be1b7c19c86e5037a20c45be90dd02fa49ac21d96f500b601ac5a38c1516892df606083bb054e0d5c1fc80b90932046c5af86e10dbe0c34afe87430f612d7e9be955724d64e34151817c95ff0fe4145936d1b4e14b224ccaff06ae0eec15383f9037a0a2c14f978f093255f257fc35707760a9c1fc95fd037a03ac8c48f9f2afa02e493c91cf051602f421e8441088a132c8ef96f505460b8402393870ad220c423285310f5a354c57f8b5f1a5652f46634b5f96be52f469b8b031a252d7e66c8cb716070a243928b2295ff20c48628e031c362a9e1448725276120c64188da1026234aa418c133026e344a24cc339061a0bec8e784410e26133457f96f50d5207a41088d98854f03040d2819930ee03e40cf81bd01d60a9c24c8aa716be20c409b812d266a473c2208aff16065bd25afc16116be4f14abe4831818206940cc9877093220c48854b5f82c259c2418c0c1034a06640cf80f930ee0a9c24c8aa706720da41e7830305f62d7c1cd88331062000c01b802f0fda3abc9ca8e5f299a473a5afc0c1034a06640cf9877054e126455381bd04ee2bfc8e7957d2f1e083446996f495ff110422296f5041a477a553c3bb23121b9436f97811c0604dc4f24499854e03040d2819930ee0c3407c819f077606f4281849915fe2bf409b812d154e462467d8b57a39e10f42324aa795fa04b409b830d01d62d5c106987916062df41cc8a8f141214245534b03861a0bec0f48b0296af5bd422091cf1f612c0e13b833900b208445818713239e39743eb8eea960755f48e78d9928792bfe1dd82fb0dc2223c387931723124ab412f826530e65bd224cc19f0332126257ecafd15fe2d542868b5e95ff14242838b5695fb2bfc57e850516050a9e0d28199018261dc86181a50332366c8628533054d366e22881612afa223c389852a854f03040d2819930ee0c340cf81bd1b360a9c10689e714e6137426c98798e1247843a14d9b8776366c8c442a7815e02f4474409580b20a9c04a5877a4f25784384957cb0eb02bc05e80c12dea23a4472968f093e239a26cc9f114f213645475873803e084408f843d0996196ca0c587184fe0a24858449989321a7c23891cf2af94c5e1dd835305f61b84a0c918903820acc98b586f83d65cfac36c35705f60cf410282012deb02f4b7a48bf840a22fa686c0f91a1952ce0a39227296560b6017982cb0d719a43748c54a487111429792430ca20f2c2a68762af3f5e7c43358698a9a4b926b7c53f0e3a35ba94fc71d253d4ce60a79338a8fb00dca3e94b6b0cf18341478dfb037a18d431b85a10b1e389438492ad0d521334223547f806651fc93755018c0e0aec15795012b92026c32e80b70c65619637791bb0d8218cac31d55102664b72c30c14f2a214c161529304b0bf077c8a448bf840200aa3a7c6af0baa1b5a1dbc6430eea0edc36b88bf0e9d61763858760aba715ecae9585b806e04dca70585984060afa369c045037a4e34145978f0c2a4eb45df86a90da607d28cfc45b233d4c8e991809683ab13d43a041cf8c1a09c2002c1d5000a073ac2bc713063561562bd857321dd614e2058430b09f613c80658478bae611a8edc68d23b5147628e94ea8d471a8c34e84d0aea71044ba9984f2061470e01c91c2988b1ebc2ac4bad8d461a3c2494bab8ba22eaa5d4c14f028e3f1a5d3cba7188a2ea42e58bac988b17642e98c44a413482436b4ba78bb6173c2ea8ba6b0a3575436b584fb09e3fa42ba900eb09f15c42b98fdeb09718fcc25584d8c7a2ed262ecc5d0056039c24e584b8e9619ecc24c897118d611e0e59062b08b0cc41918250aa3b00cca8e54cb881653eca65584389121244a3c5841844a4e82c1fc60708ae5182c1ec04308161144215971b08421b3ca7d8489299560ee32e8657041e1702317c4bf25be1234205845129b65184364958d0c5e1cf293bc15d24ed60e60bb89fcb06f049c91387d52bfd5c7e0a48127240257fa1b5c82d06d5574e14390da964f18345934409881206dc3de541b899e13349bc530ba3de49d2909c87b11294826aea867a90831e241be83e310825aea1b6d5d306d945261aa96a8a0ff452483f9102a3cf0bec1aa833c87d30f2ca0d43e78762479a189c3e906260f9a5f6c395070a2fb25ecc37326152f5621e843f0e291ace35992132a152e061f192092a152df65be8bd516fe14345f14b7d97b22df42828b8097b3141c2848bd897df0de41c8838917dd5b7e205858d28c9514607887d09867087c1149062982b127c60a4b3188162cc20d3c28b034d06560ca9450913b2274619515b889e456aa7fc4532dbd33ae05194fe876704c4675436b87660daa5edd20f17b5551e0de9546ab9b014cb8f540d869e5732239c0e5281903860708472a883102ca205507888a541ac1ac70b088d60ce3f193432cf5019e1148066b0631504b0857c18d9a581cbe056858dd25a12c17d1ff2b2d60b6a649550b05712249bc5829898a010c246927923a2066c9d753cb8eaa4fac22b93cab04f11348b68825001a52dac12c3df0cea296ac11c54d21891fc6097844f028e4e9c3ea954f0002000c3f8416f82de0dc4a6b582188662f02a63c587298d607e20b886309c5555693282bb2aa9607635185a8b03709f40e8581988a61192c0bc65722ea) (ReplayFast.packedGroup 6 0x7aa485c90b2d1e2434250849f12225c3c48741eb837a5bd20f3d65b2e263cf20bac1e7024a08dcb6093c1033205d20f3c1eb03ce17ec1c18bb907d602f405780f930a62d2c6d4812d19fd2d2e1ab918930da5ef41744707a5525cfa373c131025a3dba2cec58b182236822c5c137025a33ea0f5cb4b024a17ec11b83570dce1b44b9f81dd0bd6165c2ce858b066a1a543708b4d03d61d0c3d8865f2bfa5b04383806f1e651c1e6cb81371b7907ae1ab8b4b0dce5cfc0ee86d10b162d3434a80af0b2e04942fd80c10a021cf41fb8b610e0e07aa5b0c44109f52d3619a81250bf603041ab81a5152657f4b7a87ad1062110427f458b86ae2d2c37386d12e7e162c0ee81e7024a030417d8b4d26aa0ba41de9189041a5bd495684fb09fe1cbcb824b4d96960d5c373973f03ba02bc0f38125046e0d5c17d82e9077a46245a6820d034a61d25a5c125046e03041ab82fb04824524126830f16ae1a2c2808b6122a51b9e0f382fb1bea1b9c2fa969726da51540dd887e8dcf2eac0f3c1250182079c0d286e7166b4df4abf46e783ce08dc1f58199166a03e413b80eb169604dc0978ced1cae462401780950dce3b925a5c1e7046e0fac0cc8b3501f209dc1ab80eb169604b467d8e5d231200bc04a86e71dd52d2e9a08ea1012a00bc3738f2c966b0494b60470780d604020f3c1250182079c3838f7309fe11040f38707024a17ec1c180c106ae14045ab8a932dea526c5dc4707824a0304a8d8175824a08dc1ab82fb015e2d8441881752311079e092823706ae1b34b548291015e079c9e08121099e1d0a0f3c12506ae5aa40ed81e7166a0a440f486cd05c60e0c06082fb17723dcc6fa84fb2aae110438393550e7a159c57f887e966b04942fd8383046e0d5c5ab8a930f5a197cb60918117712c3e09681371f7d05d6b60812103322d2c0ba45fb870608dc06083570bf61b3436386d101722c3c9e08bfd13c12c6e58d8b35070a2d4a5fec501034a2ee42fe824d02012c3e587846696d32c0c0804b0f8bf61b4405c86c70d1608dc17d8b0f0bfa454c5b089e0961f0e0c0d280b9015e08dc1ab81012cb605d4b608bb913c12c0e8a88ffe8bf70d5c18782371bf60d5c1878b6907ee51542fd823701720664b6083eb015e02f41c18bfd0e82308416f82e1161e46247048cff025e2c0a587c1bb041a07c4bcd8b0f03d530861ab830f046e2ffa5fec357061e2da411b80b9034a03045fe45fb848217f42fd81e9175530565488a7d0a1a280a5ffc28b25512ff6aab954697572eac1744bb997723e740988f74977304b4093900097671b7c37087b0974f2e9c86090c8974f1c8438f90f096df2dc45ba877516ed2dae5ba878d16b92da65b4835716d657f47ee830e96d757f41de823706ae0c3c17192a896d30d5c1878b69047e04025b4c38316d23a8c6f64b6985f60fb47ff94ae8707171c2198382969b3dcc0908ba7169710f46854b33969a2c1c48485d115fe2d2a587c40b0b4d2c365a78b33070a2c62585cb0f16d22c2c2e78b0c96d3176c5b44b0f961e2dbc2e88b6a82eb0efc0ba4b478a522bf48624a9380d62d5a2dfc4750e2a1aa21d1c6e1078246221c1cb4707062a4c17485bf03d2578c1d14bb1815e5e6c2e04b4787462a4c5d58a1f0bb62a662e98a98943f287c51043a395262d1c5d583a3054d2eae1de86e3041e46221d1cb471526171c1ab82fb0746288c54e8b8f8ba22a6a1d1c6e3074646f20bacba702e92d861df83eb2d823dca5a3c23707062d1c9544b57834a04025a3ca930b7e0e0c2e3835705f6076c0f4899917220a9c3718aff2dea01ac2e085c300b6183c22d8f6c95270e0c11f94af0706078c2df835705f60fac8b08a928b7f0e0c11b85bf05c20b8c0eb826c968b2e5c2184b058ad22d1c5a245bf87060104b49838287330694232438386ae0c3c347868b01725aacb4b973f0b8e08dc17d8b05231221fc1e08b5704ee2e3c1c193050b7d0e0e1cc8bab17fa2d846238c4918960e0c5d7c76d21992eae5d58a9687330e648668baf0b9a59925d7ca9b0bb22ec43b68bb2971f0d5c187868f2d2e5cfc2e382570b8201c444cc899184a30842e78c22913322645334b5786ae5a5cb9f85c716ae0b8c12b807117712d5e1ab830f0d1e5a5cb9f85c7167b17041534b0586ae02bc05e96972e7e08dc5ab88bf15fe0a9a1cccb8f070a0e6458285d916792e3e5c78383162217645ba4b8f97fe17345c74bab8ba628725d3cea702392bfe1058afe96af00a42218b5705c209d25abc2a7041e110c0148274968f17642ea8924968b249c4d485d713310a9e5d38baf189a2eac623423787760a9c1ab830f0d16462434681c12afa02e4b55973f046e0fe40cc91cf08821114b7a820d04de18cc149423787760d5c153830f0d16462434681c1053e55f434782fb168a0584afe8101046e4d94b7a821308864acc2de842f1ffd2d168c481c101722d140d2819916ad2d1605c835705f604049b2965b2dea05f422091ce95ff0844b7a454989ba136c53944998d6a18743229438876f0d3c1db42a786ae0eec15383f9037a0a2c24c8f9f053e5e3a24cc35707760a9c1fc81bd0172126457f81e30a92041c0be454987760a9cafe8b47168a030405c854910622df636f8b5f8dca2792581ce091c4e2c0c6d44b4786ae0eec0de830d0172126417d92ad2dea)) (q (ReplayFast.packedGroup 6 0x2bc05e8069067223d454f802b0592079c51f413982ea04e411b8a4f06ae0254034833107f2069411b84ab149504e60ba8357012a01a419883f9034a01b41fd876b03320db426e86b7070e07e445e87f3030204e4081850714050db61ab809500d20cc41fc81a5151e2a1c0ba436bad823e3a0bac0c114f20d5c04a806906620fe40cf81a501821404539806d06ae0254034833107f2067c0cc82370182136c0ba8b8517f6040c1c396c11f3505d603684db06ae0254034833107f61dac1fc8199046e0304356817506d6174c1b68387211208a407c8ea086db03044a98aff17f10dae3b584db0d5a5adc4538869149207e61c396bc82eb2de45c683b102060e1c37e836d2d7901b6036809500d20d5c19883f9033e0694060817513cd0546321864116d901b60a88357012a01a419883fb07f2067c0fc8339046e0304b4b968b0f5607140dd843306d616fc0f3806d121e27c44f689db13e627a424c89ea80db17dca89806c86d706ec19c82110b7d05461ab809500d20cc41fc819f01f2171c2198b331616614c57f406982a2171c2198151017202bc2ce809500d20daa036cb07161a2cac58c82c3211101a62e3835704a64724036806900e2075c484802a86d7054405c859d06ae0dac1fa973e86d7167405c81511616171c1ab836b061e1a3c2e0436b8b3a02e40a88b91161603045cb836b02a2171c1cc83350746025411b80c106ae0e0c54985650b7d0e0e3d883ff01f211221b5c59d017205441ab96a9012a0fd41b580bd0b8e47240348071176222621b5c3830732167405c815106ae5aa404a83a707ea0dac1df83a3076e27ba1fac5c703c647d4585436b81721674060850882a30d5c0a886cd07ea0daa284c9e30d6227ba1fac7ab0de50fbe321958886d702540a883a706d602e42ce80c113ce12ac4f143a7834a0dbe3d683fe86d7167405c8b5b0b3a02e4060817586de278a0a8c1750746054404a836b01f21ec41ff436b817203042ce839906ae04041f7882c82eb0d5c0ba80b90b3a0e6419a83a3046e030417d86c72d2e076c37983f5020216fc03589e082a305d405c859d07320efc1c183a3012a08dc0d283ff0ed61ebc4ed835701820e9ca89836b0e0e2ce45808b6716a22d8c28481511612077cc22807116911c1e38389ec82a31bf417a81508e0f0d5c06083a72a260dac38389f2916b017408047078c3a190c91e88c7112e19da1b5cb3f16ee2cb45a98b6516e22dd438086bb0c861d2c46288a92d6e2c440808071169d05d605c859d07060e8c04a82370e0e15a41b5890d116a05d40d283ff0c761dac53d8b2316e2187c57e4a7b94f6188c57ed2a9183d29ee5928b1f0c8648f430e98490cf105d60608b1b0a0205d457e84d7162612ac53d8b209627188c0e790aa95fb12ac53d8b74916b08dc1c1859d017202541d1870706d6243445a82c516e20e1459d48b58b3a02e44ec436b94f62bf45918b25162a2c843b6836b116a5aec58f4afd839e4aa481d4707817216741c182370e0d29ee95496968e0f0d5c38389e8921f17ac219490d96522cb41c28b128a131ac435b8b74876f276c4f9850913da275c4f485d5076d20b64f194552be50dbe25589ee82a307ec36c834f2d6e229441688c110460dbc0a8874c82eb2cdc0ba8b5c8a13279c4ea850913e516761cc83bf046e0494b608357018208dc04a83830b3a06941ff87ad024a3dcc6889261285217eea8986368b3b04941cc83bf070608dc06083570bf65b047b985012aae16722dfc30d015e02f417d96f52f361104221968f0b7d1526092854909b1242e72e812d1d4117ee11b83a307060e641df83ef0bf6515409296c101822434294890f121629ec57e93c523f52bf653c8a8789562a8a53dca7b070e29242558a4e94f7136c8668f9b0f06040c527490f8a5251545258a8d1522243c29584c923f62a3c1c38bae921f0d5c21f95fb0d22497c187490d824a5b0432f850522aa1a4434f873f121a292c5398a03151e040c26e83871f3524364858509154a12ac53d490b93fe141e2558a068a0b30542838a0b0a0a280232fd335218917ee09280c12aae0d5c280859da4be5aa2283c5070a122a1a1ccc383012a08dc060835707f246240d28199033e1a2c18796c1037a09d45be95570b390e0e04a823701820d5c1de83f9034a06640cf83bd23125b041fc8b7d166a16720f5c3bf02f1079e1de820d231105d61c28b1c812b0d5c0f5830f0d1602bc05e85fb046e0bec04a83f710fe0404035829f0382598413a409586ae07ac060973f25b65aacb4b80b902ea17ec1c1890b0732079c04a83eb2bf210bcb899102812b05d405c81eb2d2e5aac485839903ce0254043865f06ae0c3c34880c12e7e4b6c1c195fd034a126c57e8529011243f21ccc35703d60c3c34683c10ec61d94afe84570731079e5b787810eda2dca04ac90b0bf60d5c0f5830f0d160304b9f92db2d565a5c05c8175070602548c483eb2bf210bc0f340958cbe0cc404a95fd034a24344878b590f062dc2487c78116d524360448f42921707acb4b80b902ea27ba0f5c175017207aca2a890d121627ba486c0b902ea03044f1490b8956242c0ba80b913cd242e0f5945506ae03040ba80b9061a242c2fd81a516ae2a4c03896f5017a03040ed81bb16be3faa0f5c357018205d405c830d121617ec1fb810100d6) (q (ReplayFast.packedGroup 6 0x42a789c45925793a9e029849a967f0ddc1c68b3e9caf12fc205848b090a2fea6fbc60708a619726f1d4bb258d36d614886369b4713e406184fc9b430324bc380c48217051c08540ab860202acb1e4be98aae5a6a5f2c4b50a6a587a5f1c45317bf083c8fa865697bb2f745f28be30eea2f7a5f3d0cd04fe42925f2c77b0f1a2fa25eecbe517ce1ddc5ee4d9b866217048ba4d538866475c0654d438cce0a0c1db829b000246d268fcd4327a52dde1b08b769a171c0c360879d0e790d161a2874e99ff0f3c1698a0e814f014c0534cfb8bc25952676c46f0925208e1df83bd01350c4e8f9831281a303441d6882293b70c144ed9156996747c41844c4b8f120b4c1f14c49ad6a229227bc4f723b1311e08983c52a4530f60cf92a0986b0d6c17183f8984b0d4c1fc467b8c821bac909867a984312fc27e4915a9a2027247cc915123212a447c48bb86be1bca395c72b11762074b57482b81a220aa60fc35307f530560798068841f195c107865c9823168c31a4bfd806a0a140404bfba9ea4bd25fcc5650b82103c0154bb1a1e2615482b4bab8fc2509a340c3d702625a222c2c45121c516062c086810b092e3601f8420970b10f42304b7d96a2467a5b0c44116c12de623f961e96ef080c4fc4b758ae2368a5b9d2df23a2109c9404b71806e58925b7c4c32b1a13fa5b6c4c309fd2dae61d8c3d0f0a30025b3d487286654fa5b2d16d0c022094006919296c712ccbf14b6196a218ca513c749144d2d7e9aa945896bb09dc7894b5bab023df25acd355090a4b24a304b53864e0c8c0be4b51898210f4a634b4f87760ef493a4b4d803a009c1ae80ca96970d4c1ad81f29693110c01483bb077a09d259ed4430c6d2cee365849296731cb439992ac966f12d438e94a2966b070415893e89667087c0188a92965b563493e4b2b8c6e18d438b8569303d2ca60fd82c9248909e61ec827905b12c963039864964310a48c84b1f8c360bb253cc60114f12c6e14191791102222c8b687df23260004b124b19896a586a58ac13f098a49e4675817c9627389431b412386e20a840914b1188a2111a54dc20315360962586c451098e111a584c27f1ff92c1e226829b0e92193a580d6ad02f12bfe024951c95fb1214b6f4a9b86460afa54cc56928512a4e02494a0950f010cb6d4a7f850e49ba53dc48b259529e6331953094a701248d14a51a1ba0a8c0109164949f114cb4d9501232129362148422949700dc09784bb2b492926392961a948b275c4f682d313bd28fe020971894730bcc1d6917713e5287e1dd87ad07f928461af87af2cbd280e1e0933293f30f24ba149f38d720e3418249eba6da5a5a4f3c6c52e011496264852481cf039caec49e381ae01a24edc871103d272ec2e920d0c6d254e0a180c6921b243402a80532ef9243603a8077047645aa463c41d0b5236d242dc7172c3516a62d4885b1be12266278849290b7547c6bd485988aa191a3fec601089e216a2d4c0b31af514162828d7b2cb6547c08245059b6a10766bd841d2cb600fcb8d842b08c64924210845108ee14146ed8cc11bc653dc68f45058d4a1a4c07c97d900f608fca8f85a8883b107428246b3850e5842282c505232210a46f4469ba2de598a26dc7550ff910766bd841d09b51966093814713a9136e2e384db19661a6a26dc6930642171c37a84db0b8e0cb419086b2883b171c6bd86a50d420cb41958859083a0abc44c952f0b821964455876491330abc4639164883b216420588992322107492988c7808e231a484ca9b139629fa463cddb1902347c0179796913335eca8f845508ca155c2a78df11bee198c350832b0eca1a4c19085c70dea37f49c28de290b335ec69a8c810d4a171c19685c10d420cacb5f88590eca37dc157865890b31a4c19085c70dea0cbc34196bf0202347c6fe80f10dd219a457846b3808a095c5c9841d885610a41968321008a107412b86b2905b10b4bec47f38b9e23c23d0c32d06420964b7147078cca496a359c5c70d4a1a4c19683210dea2cf22dfc28304fe43222cec02f24b5152608290e68a130a54283d14f24dd141602184db88160cb461a44d9806e4aea255c5372e511266217846087eb49bc8b49178876f0a6c227952c8763156c43c88590b050e9e17d830123350e8e1a286b2873329141bb8a508707167ca65436d80aa01da1b5ca1f144508de54c8a9c840b1c5495641e7885e10ac20141bb87821d9209cc23b1ffd02f68fb80bd02663dd205ec12f23ed025619c8d0a80db4ffc8044069812a0d5c034833107f206940368201040a61d2036c357012a01a411b80c100da04e4b5480bd015e0cc41fc8199033e06ec1fd87ab0f4206940f3836b06da14a424d847108a214aa1b6d6c10cbe555c13a436b8a0620dc28241f991e2236c16488d683cf0cc419c820d11d2563c4728175895623ca09cc06d06ae0254034833107f2067c0cc81a5046e030428081392d2e5a2cb60817503ce0dac2a481f886d706ec19c820d0b7d07e60fc83871f36040c4fc89f5059228120fcca11149a0b2451c41e786ae0254034833107f206ec0cf81a50182140419c823721120e1c2df81e7042219642a48a53149a28e432190ac82eb0d5c04a806906620fe411b8199033e0694060850100da29440ba84d903f105d603481392d2e06ec0ba8a2483f30dac0818a0882eb) (ReplayFast.packedGroup 6 0x3dd449b890708160c1c9b69092860f24dc483840b060e249c17d86cd12724ab438183cf1f7d24e66bb83d91b2d249e05b8215127224dc483840b124e257c49f908707be3fec07c801d004610bc03c495f860e24dc4838443081e102c21d928107b235dc99d88fb8816423c206853f16760074206802701960334afd81a1131e23ec2508982927f421c74e821f209124e6014801d0b2e07ca493cd7307b2365205bc927016e0c1e36086df0886103c205801d081a10ec013918b28aa48b4190933b0926032a05bc939124e02dc5a48f750c32241c221840f0816103449f895f0ca60f2c31a85f52ae2097cc2f83070f221e3c4c6851b130e128444cc89912f90c1e4cc89a112b2252c2ad834106ee1af4183495f920e24e48f68fbe927f24e48f689071f7e249c3188b490b26110c2078029081a47a41394939a3da2474493890712d224e449e896e927347b4493891d12d202dc48383cb2ae224e44b5893d86c6462a49cc40b081a1e344b1851b12c212844af88998d962262493d1ed1692241c49392b32475249e8f68dc9120d02de8f680b7123a241c2218029258609d449e8939124a1e3c493493d920e24a43c4892492731b7c221840f08761c2499d8e20816f2d24221840f005210ec9618275016e1b7c2f692b3286e1c2471040b7888600a413a91ed1692241c207840d016e25ac2f3888f23de47a4adc8b4d12d21b2c3c6895f12c6146c9ca45e792de25a205bcb4923da179c4838fbf088600a413a8937120e10ec44795b90cb62d342f489730882102c3c787930596263c84380b7278e4a022f3c443005209d4483843b12724c1449f888f2b7224ec32d878f0bce24f2982c77d12754ace22185ed0c654aa6940908707be3fea940c3d907b63fba8f6c937088600a446b835b25792d36221843b0cb6178c3194b49920e2d245a69281079e0d7c1ad91ed255224a2940c90724764c146e4c925123a1e244944b4d96924a047ba89370816424c6e48dcd120e110c207801d0876009c99d90bd07b247b433691010cae1c0c8fd93f5169a24741b080caa3db24941ad89688afb1e1447943078afa21d43e3830696934acc4838f75126e102c8498dc91b9a42f41ec843b081e110c99d91ed169225a44b5866d12de1e34880870312c64cd43b293f50a36257c9cac4a112c14bd62218029257b5ddc95e83faa567241c959923b16932d2497a538d804610ec04c536d87b242f295ec3bb04e94aa63c08926a50316cc7ba89370816424c48392a9217a0f6494052a9881e17048e0c32523814a062078967103624728a7c51b092d3dd62e3844330ca102c49b890711e219d46b985c725024af4207914f247625bc954899510362c147ba8964932b26842ea8994a29f171c49b840b120e23c433a8669212e4cd495e840f25ea0c941ad85c1229e268299ac443081e10ec6cd52f5926e0fea95ec907126e4bd433a92bca5eb241c97a93350dd226a295dd153257626a299ac5c725664c141af89690ba2247297ac5c70886619497a53178b92173449252f59eea172c2e489a89eeb0f3c49b890725ea3dd2982c36325653dd62e3840b081a26a491d89990cea25bc3188d731aee3dd297ac6e9120d4b2e3708703255927ce1a089f2a57b102c8464b318d8616b249bc2c1118e24dc1468b31250210ecc3352bb8ba62492959c44323da1bc43618632a553110c207843b26761c0c9035281881636da93ec90723f65a5c381896e9267110c206863512661c0c90a5261888611041af965907f948ee91d89ab13521e144b4525f804610ec16f80988f071e0c4c789910f0226323c1c78313561e344d847838f0e1e0c4d4497192e225d43c389729f7f25bc4d787791351250e4a1877f129d24de48389372a3e3efa49bc44327fa102c36f86e11a96365c142828d126724dc4988775126525be4b7877d0f1e26ca7dfc28d1f7d4916922877d0f1226d2922c9af0ee626aa4b7c96f0eea25aa91dd21312da1e044b552138f1e1e244d851f78f1e263a8f8c907237b23cc3c088f49c0b38142714feb825e3e5a7dfc443005210347df4f7596621c0cb1e492d829e52d2483c40b21d624b448391251eea02cc8524907881643ac483901f1fd6110c866813127ed24b620590eb006e3fac221892d214a46f4af287d9109202cc20b9735224946f649690a5081643ac8de80b3224946f649690a508864ff48348285219924b6483901f05822f9c8528feb120e43341ff892ca36b103447984b1094a2344afd88e6a33700a400e8023004e23a28bbd2150c6545ae0399852a2c303c48aac02f2475454e2e785d1124d453e2ed89229fd723c44838277081643ac01b901f219a04c404287d910923fac1ff95432149452610385c49fd7103c011843b1fd6459404b92652f762ed45e39127218323b431f88f69fd7102c8758089020a5004148906892a325041c089509243265c49085db13313f7646e837711bd3efe31a863726d648527cdc8e311ea0e3446e4f75a2425b9c892497b84522a4a483d7bb0aa625ec48391131edf11fc472497f8c0241dc9f64907881643ac23b90cd120e48724bdc40b21d523ee4bd88fb12fd25e600e80232d0123ee20684b1094a23ecafd89789edb11fc525417582ea23a247ec4a1095e23f2483c137222610ecabf410b920e25441c3896c801f003c00587ed22da)))) (q (q (ReplayFast.packedGroup 6 0x1104090840b003a1de4497895b09e20dec0638f971176244448d44a58586049408f8907003a009c06680c51a9a247c278878512c212944b1491f8586049400e8027019a1b2c47dc40b081a124a45dc37b11f5040e1618125023e241c00e802712d6247c45d84f1019a241c161811f12d6247c27880b71232049400e80270206031a48cc6cd247d040e48f81250882102c013812112b20dec7cb8103123224460cd81271ff51e163c8878f13190b0e16189371222234c08f89070f0a48ec3c7879109ea26323c2c2c3126e244446989070f0a13d448fc93d131d1e16161811f05bf48ec48342c3926e244446980b7120e0b0c27a8d0b12721e4c3be899285871e141618937023e02dc483840f081600a400e891f03e60b7c36187891241247e4838937248a0b0c48888d30886103c205840d0d8e47a40a0954725511e164838937042a247c3c24921927e169a3c2c2c305be1e2449042c385865a5c16189371222234c05b890711e61e1447a890709ea1b34902892e8587047c48382c324760b0c49b891111a6241c27a893d23ee263249ec7930f2226a2497c92f13261de44c7492f8f221dfc4d942c3925e0b0c48fc8d3122213d449b8907127a247a49cc9af0efe263248fc9250f26247a161c92f0d82234c48884f5058624dc05b890712721a8439e49398d821b7c20592ad1a161c244a181cb20920ddc4aa877f12b524be161892f129a25d449c8ba1125124e649b8341016e241c20581cb20b624e483185e51356268c169866523c924e6483866f135524be1618937120e24bc3c4840b12920e340e59048925f24dc4838789125d0b0e49b891111a602dc4838939081e102c27a82c32f2a26243c8899885870b0c4c4877f1a16267249cc937120e24e44cd8789132d24e6483840b016e100c08f89370586484c49f4937823e238a499c5f103e524462058907016e2e9c488457d8afa241a497c92512432e844b94913881a453a488c8f5117702dc3a048758da216ba3e3c8770cca227a2c0c6c509250b0e207840b05850b7e05b840f08160b7c36189830b4d0b7e014801d28aa07cc5d0897485871b0c2d741d5920e110400e8027122613fc3c2891113ce5fe208fc1d52f76068c0138581078200740d2811f05860fea08fc1d52f76068c0138441033a047c2c0888f088600a413a81d52f76068c0138441033a047c2c0888f088600a416f82728b030754bdd80b70b02154c3a047838946261a2c0c1d52f76068c013801d034a02dc483840b0b022e9c4d589b50eea031c50889b08b03068c22084ff142246f4154c9a9135e1db44d541d591e20ffc05b8443005216043c1874105520b7c92f97bb1a6a075413a8441004e0eec384931b143e2d4c08f42a9816e0aa4221840f005209bc139935f05c22ed438493610be91e0eb5385818b0251548f84581920e16048de46bd888610ec2f3c3bd1cc116062c0835f003a009cbff458186be0ffc154801d00460ff48c095f8861f187449742e3ad560312154c4430052160415497cb05c609ba154c907016e102c47897bb0b020aa487f86652202179c152830e8553241c05b840b11e25eec2c0840f0cde19a488293350bce0c3c1fe82a906be17048a988ec8bcf102c00e8023034a01cc83e4581816e102c84c88f0861f110c207843b266a196c2c083fc8613265c31189aa860f2c1449042c386a6031205bc30905860c1c05b8215126e0c3c1ff4581864a1702187c01d004660648b881a522d50c2616185e71eea102c8808309061e3cf414d88da861f4e34184c2c3060e179c05b82151eea24dc205801d00460c246fd977718660d740398eb086130c241838937088600a4011843b04be0c3c71295a107fd0c3e12f84430c6d0c2618383bd126e470415f42c3860e110c16186330b2622ec22182c30c66164c2cb8307126e1604483878307fe0c3c0d283088b030c1c49b835d06a60c264838783003a009c91280c4858702dc10a8937120e102c18485810d7a0b0c19483212df224ca161c3070bce02dc49b87c705851af618480b70bce1af43e3c2cf11b11af6183835f0bce02dc49b82c392620b0cbbb893a86130c1c49b844300520c241af92bc861324dc18391c1016e08543188f750c32241c207843b0bea1af42e29527077a5ddc60f833f0f8e0c244ce89970eea26623e3c94912961dd44a746bd816e08543188df5060e24dc221840f003a10ec01383c10e06307c1fd832106ba4cec9fa80ca860f0c1c471458180520074b84430983961af42c088750f8e0c2247dc1031f2d179e22189390c6624e420589371aee35cc18380b7042a241c221840f0052007421d933b11f625944b4895f207a07cc8fd870328aa179a4afc1c5039649f44a048fb881624dc6b98d7707fe10ec20784432676241c97a835f06a623ea49cc40b126e35dc6b98f752126110c014840d242a24e4318936a9273241c1838f75126e102c849893912be25cc4b8971123e1257e20589371eea424c2068593120e103c2f591f1135226ac3b689af078247a460f895712920e04843493992ba17ac91d43079eea24dc483840b079e0c1c49c909312be25ba4c1c5eb12e925be18384430c65257e91d85eb12ea1e244b94939927202dc1698307079e241c2218633127f48ec2f589729273241c18383cf24762e7444d96e5124f007401380ca860f) (q (ReplayFast.packedGroup 6 0x23fa375c30f040608bc21d8463085e03a412983630be623d422186330f061ab637586ad13511e0e88e870f91d6187447846ad8dd6267c2e5899681d3090c21d846300e210bc329840d2f7623d4068854d092e0c3c10185f326ba110c20580290046009c35687b30dc20f2c3c1827305fa1c3c98d823301d255d493493aa8f0707140ef81e1051e1e0c33ec99f12d226a44cb867d12911e0e375857f0c3a4472375c9950b92173c4cc46ad803a009c6a94653af7623d4068830f0aae08bc1ad83bd07f117ce207878a8bdb5e4ca85430f8876110c2f9865d0f0608bc47a88f711b623c447680d10ede48f4462887b11521bac475830f0f661ec447986ad0b9e1b5ca85835111ba234417d86d1034a061c612430f8bda0c3a2f9c8f501a217cc3d387a50ca51e0e20791488be723d406888e30f0617cc3d197ba8be7236c47882cb075603443b58443081e10ec47986ad06961e4c32d82070b82171c2f485e30dae57542f9479386961ab4068876b2832237c1be884107c623ac41f9159115223b42e786d68f071e0c068478b8bd217023c1c54d2f751dc635c86ad12951d3e02e84308cfb172c0bd467b878637ea33cc6d10b59194e014801d0046009c2d34647920a077c149461f91e6237c1a586d707520df462445a7a36a23a22bfc99b12ca26640bd8944869f0b0c3b588f511da23cc47588e311b21ab41a586230ab61b5cafb857e823f034408f89b4861f110c207840b0ee21b0c0f086370b4d0c261848935061e24c2184c3090c42187c4cd42dd8aae5eea117c22f11ea0d3c16e45f38b8e23c4068876b081e23ac2f9861d0b8a18f433c434f8b8e0344478876b058210ec23185ef0be217a447588f311da187433d867d11b6225417088a911c60d2c3a742dd881610ec323840f045e206c47688f1047e0b742e785c911e61dc447542ddacb608bc207881b11ea23c4221840b069e0b7446c86370c42190604490fe869f23b44788443081610ec46d865b0c82022488043478c3a23aa117c2c111ae23d43c181fb91e623c4205843b281a176c45288c103f608bc02e8463068e10c20fdc0d10ed6103c18e81fb03fa194c46d88ed11ee2ed431e957a868f503445791f9115a225c2ed86ad069e03443b5843b2f76118c904867d0a9a18f430e88eb0bc243043d3941911c60d1c46f478381a21dac160843b0f16171c47897bb08c61ebc3d185e511c623dc3c188ec8f1710cc46e88d7081600a400e8023087623c4231843100e616c436188eb03e6611a329c40f03f607f446d865311d91e16207840b0d561ad435685af133108be1a7822f240650321a3c34707520df462547838df60ebcc254771881e102c5984719888a557a36ec3a710411b160c08ce4830f0f040c3400f824e003a35fc38b167d1aee2068b0c8d6f176c594458186ba2d5a2bed6cd2b6512961c88bec88d31144c3443e1806e105a1dac4552b410dee2158b8c86870f04bbc40d18e2e03420b8cc5f02e10c1601783b485eb03ecbc242df9d464d32154c5632005059e36f8166845b04d49d241038472593206ace3726cd034611680d123e226a2068c0d106be1b7c06a811f081e49841fe832b06620f041dd86bd255a51544a7895b0b8a1aac361838112ee2e844d7892b134a26744a7861d0686072c4ed40d185be034415489410d72241c4b4895d02062e842f585c70bca24744b289670686072c0fe861d0ab62024336943885e7054c7b842a9a8aa0b7a06ac2c305525eec0d180d5004e00740d280c68587034447142a991e608b6483878111e107fe0ff88da840b466c0d188d283ab0d4c1dd83fc830f110c22083350776081208fc11f120e1d1c15487750ede26c208fc907023e061c06a822d28aa0b0c4a686bf237e5c442e381d512e90b0e483818701aa08b435b876f023e46fcb8885c712e607565d085e503a908b64c0876f12f9075648381d5133626ac4a6892913460d0c0e5863f113e32cc43c41d58db21dbc37d8949132e24944cf82f30686072c2ad81d52d1e261c23487c9103221bc182871f0afd075623b8926830f061c3b787711319061e4d5877b1321047e068890712da1dbc4b440d181a2241c1e7923a81a3034408f89750bd6040a08fc0d1120e266c08f89ab01aa260435d897502062e842e385e5125251544d1834705a607f44a6855b039608b440487c7100d035600e802713ce597c1bd923481a3241c08f80d1058615f406a8187120e1e24207924512fa265c48986530d6e25cc4c3899f17421b7423493170ab62494a2a894905e6072c4f98819103e1f2443887190afd061e48387890d865c04922897d1202244c3c140d18afa241c0688187248a241c3c48bc712e610ec08185e50c21061e08f890681a3241c068811e81ab102c20686c506f6075424940d18afa241c3c4840f081a491449d891712260eac4c386dd01aa12944cb880b0d862494b8091e9068e07ec163890112ae061c17a837d01a20f82252c9070f1225cc5d0892528aa0d1c0fd8949039628e21bdc40b081a13cc2c042c3920e0f3c91d8125003a009c16189e728aa0332161c125003a009cbfc410392f2614a05bc103016e0b0c092801d004e03344f380c4823f047c4d587931321047e3c4878b1319040ea2a80b7823e241c91d8103094a02dc48c82c3023e241c3a088e305f61b349658027024a) (ReplayFast.packedGroup 6 0x3a40ba88f111ee43041d7811f07c605ec59c86a90df21c243a588df118a0de445488d9004603420bdc3291b2638a4b548241246207a42fa41758b66103c20585c725761ab40f185ac823f20ec460883f1152009c1d7810b069602dc03497bb0ed61b5c33f86b10e9618fc0c340e98052009c034801d02e900a6bdd80690f3e23dc08580b70b66009cbdd80690f3e1dac1d7811f005203a438088f111ba43042e785ec823f042c05b876b023e23740bd88c511521fcca85417b804e0ebc085834b016e16ccbdd80690f3e1dac47890c111be173c3a5950b17021a14452838910ee23642da825f03fd047e01383af021602dc2d997bb00d21ea43b588dd0696103c205837710e62e0441f85c70d5a207436485ad038a5242085d7bb00d21ea447940b7af7601a43d488f311e2047c08588ed0dc602dc0bd80272f7601a43cf876b081e103447b88dd11ae0ebca859553115a0e247ee880d11b20bf4384825f0d52236c364833f0d6d05ee21d85e908c505d60f3985f005102debdd80690f3e009c37186cd081e103417d86a90e1202dc37c876b02ea229446088f707de1d2cc2688da82eb01a437186cd081e103417d86a90e5e009c1a5876b08161b5c3588add11c9042ebdd80690f3e042a08fd7bb00d21e7c2e3810b82ea23b2068c0d111d503a646f88f104be0b2c46d40b7875e0ea44ad402991b20b444784027803a238a011c6af0b961b5a00ec0690216239436580b7003a00a4011802711f613c447480e9023e0c8c97a40e98052009c00e802301d201a208fc0690216239436580b7120e0fec190835f259623cc3bb88f6816f01a405b87ad2f7502de1608069016e16a40bd86cb2596047a0c3c40b081a22620bdc10b11c905d620783090b79042e034840f005200742068023004e042c48381750dc21c0c1e0818711d223c40bd878d0d521b04479418780d205d48e588e70782042c38186e1081e10340bd86a90d821284479417b816e0c842d482c107f505d6085811f920e01a447b88f10eea5a9c479410b80d200a400e8023004e1eb43d5817481d31eb43d585a680d3042c08f80690c320c3c068c1e903bd01a611780d100d20b0c21d935d213605ec117810b01a201a416182dd1fe2110c07486d10c664282074c0690586061c3d9840d2f76153424b843b26ba034408580e9045e1104207840b003a008c01391e90926048405c807311ca11fc47e8e8f01e2240a0bdc22f01a201a416182dd2f76153421d935d2136061c20684970216110c20590a10c6605ec368832706460d5c24981790876008c04b840b11f23dbcbf441878876118c068810b045e110c4878633061e428208fc43b00d20b0c231810b01d200a408f87b3121e27aa08fc06905865eec06880e90f4607ca034c10b06a608bc03482dd2466047a034c10b06a60bec074822f081e0fe41998331030e1af403486d10d8e17142fa834e82f7110c2fd863281a303a446b88f501a21dac08580e903ce0d4c11784430882007401188f103f20b3c1de88d9184a544c319870f11d6097c86486b511be0e1c37e88d3040a030c0ca8c3d0346239446a807311a213e426b834d1d921c9c706821b105622f2085c8f501a21dac0bd810b0b8e23cc46e83a303f603a446b88f1059e23640fc88dd11ea0e0412f88de860f06948be41fb82f603a40f9c8d703f623d2085c17b01d2042c1838029003a07cc1a29062821723d4068810b01d2079c00e8023068e01cc1ae82dd045e0fe41de81f8868f10ec1a34361806e5382085c22f21120d3c08588f511ba0e5c469410b845e42240bd80e9081e042c1b085c1066230f47cd4361a576248c4cf85db1341042e11790891f3630f419886bd216e47d461e83c102150d3e074801d004610ec0398347b0a6118a0bdc0e902f60d1c361801d004601dc03985eb0b610d1e0bd843b08c617acc29434581d20cfa0bdc0e9003a110c319822f2c0e05ea19fc8d711ba072c475430f8e1e23d20bdc0e9005200740f984430c6608bc0bd430988860074011843b004e083c5fc865683cf235c47882d311c5077e207840b10e905ee81d88d88217430447840e991ea03441878203045e110c220840f081600a400e840d0876009cbdd84630aae4d742f9865301d210c42e385ef0be218cc3d986e1079605ec1b094e90202094406c830930b21d4486486a9061a1b540fa80bb04be048408586bf1ee6191a0bdc8f111ea0c3c101843b08c617cc329840b01d210c42e385ef0be2079c18481c5069e077c2bf86b501a21dac0bd896712d625048ab95f7068905ee35a8ac702f626844a5838d13b505ee35a80d10ed61b5c0bd88ad128e21c48ab4309838a0c240ef867d0c3a15fa0f3c8f10876118c20580e9086217c4479830f040608bc0748251067e23d421d846301a2102c21885f1088617bc31987850ca61ecc1e585c726ba5eec2a6876b0dae22b444b81e715ba1da431e83470ced079e4538869061e080c11780e904a20d5419088f50876118c068840b086217c422185ef0c661e1432987b30dc2171c3b5840f081a1b548f486a90df223ac30e872912a203443b5861e81d3194c20697bb11ea03442a68497061e080c21d84630be61dac117840b085e01c4074825306460cfc1b183550f661dc437581e72e4e18643b4863d2eae23cc3c198510ced1e0e2e789850952))) (q (ReplayFast.packedGroup 6 0x1e3e4a18a8e8dab296c36a8a9e8baf175c4b2878f0efa2a924b2ca9d0ef22a823c3cb6b0f0e31043c78c048f0f1e243c38781180514365528a070a1a2a0a4b1c3cd045d0df601b8cac80fb0df403e496194d61db4537407d80fa4332188c0a30d0e048203ec07d062122b634381428baf296c52e877514c1175602088ac87331754109c2130bb6175c54b437d94860e641be838d1481257e0de828f03e925765878f9d025e4342492d0a92126249479141d783ae00aa252d0cd026e04b47e243958b4e481a1c8c0db23aa30ec3bc8c0086ff256c5db84a517e60dfc5fb438992ba0e445fa838918090e461ca839117e125765dd8be1071a2f0a4adc3cf17de2eda3f0c049089a509c3f0808c839727744f481cb13ad25665ae926e92af0f34ab8495580164f424a8c7d92416509a4a7d3f124dd08b6390822d07b605149b483a0929b410c13f90c49203053c098890092975114a2449498dd2288a0b0c1611cb5251eb34954e928b239c319494395161e04546485b8966216a085c04902152506580809689571f6c8d4928d0faa2154099814f089a12ac1ce493f8ff61fe43f7916d2b8124f600494b49277122c5ac493992060cf249bc03b114d24d6023947c92630ffc5bd492f87ae5022496c03521b6074c23b93129257537cb9444aba9be12aa494d2272215249e13f8d5a924b3e4c857812f2c1a5662491c91d208209fc8264921923a40fc13f904a923b0a1448e491fa6ca229a48ec27b2111103e0a080f9007a1314051964719d65cec207491b826e2f348d593d4923304dc0978ee4922f5c9c46e876517bd245624084790d11244e2ba836092231954129490f8b4e47ea485c0891c81241e25d812f2b7d241601e80f92e4204ecb21815f24d102468b68090920700ec8d849018a7a4dea179c14f05e523fe21e8a030cb923f60ae834e91f74ac47ff48f9814604eca3a48f7af8659ea47ac3df0a86063a479d1bb25a923c61ef92c091db04ccc18475b8eb61d442ac48eb814a028c26848e98b4e0e061c0873e91cf53f42214237846e176c5c748e5828603322eaca21143a175451148e38b4e1cfa46fc537165514ae3aa854d0a55237619891f522e9236e72d812f1215236614482832111235e0978e5a91ab19fc48a48d384ee5bc2468c71f2611233609b9088917f05140a392791f5508162d88204917b514c5a148bb826604c486a48af837a00aa456c1bd114f028c01548a581c22b5244fc1bd0d0922662548a6a912f1214a104895851e50ba00cc0192bdd1e9630587a490eb120423c886a90e7082c5fc487188e2125a434ce8b2cb63c5a420c56907c120ae742949920e92086342817c903f0a1c7c24819919a210a406c1371a8120262788d9e900f015415f475f8ebe197226dc6c709b51fce0de840c8f8f1cdc5d98b668f6312cc22147abab023932209c57108251e9ebc193aa8f4b1324221479d974e43d2209c47f08251e4e26593708f1704d49ac478589664dc21c3c45b0c0e573c1c34783898a111a3b8c4c50bb11d2e25f85d88e5f184c2bf472b890e123c5a1472986620b7a393c6eb214a0f6c844470f864a19fa381c4bf08b2110a36ac7731541115e309845709ae1b52380c72524f51bf623b92188df30064a9545b98b725b5a375c3d730291b5622b95cf232e110a363c45709ad0ab61568b4f05d9148e2d384d0814f145c29187b8803b007405346bf803a3c4a35ec01d287d1ae600e8b6e8d6f00745fd46b5803a2d7a358c01d16591abe00e96f28d5b00745884685803a4f9a33fc01d1d4919f600e89e281cf00740734677803a568a32ac01d117d035e00e80d68ca70074b7a4647803a61ba31fc01d233d18ee00e8c5c8c3f00748c745fd803a4dba28fc01d0a3d17ee00e8a3e8be700749a445f1803a51922f6c01d0ca902fe00e80be8bc70074b1745d9803a4a122e5c01d294d16d600e92528b4f0074ac6457f803a55ba2b3c01d2b1d135e00e94f489270074a464447803a4682221c01d088d02b600e80ac805700740154387803a181c8cf838716a21a3c2dc908b0acd110600e95da887715d41428360881f08cc9e74273b0ae09ca206c60d16250de600e8379294e223a205c6e32f8d0fe6044900887df04dc7fd43c189821214b0c43bd8b4618ea1d4c13726b50e8e7178866870f0074303845b16fa50da1c0c69109a10de622b928686ef00740519502869f04ecb604207840e178c8fa434d888a2a621a5d3d924cd0d1e0a9844d025e52d21a2cb092bc90cfe367930086674864844430f96a641ec0be4309803a0f1ca5391ee85bb0d540f1973e85971ae4395420b803a082c108802a85871e748f1422f803a4cccc1a876484272a542ec8a9c840b2e448fa8b9283ff3b641108e8a83f712cca7f41f9803a11442658bfa83e700742288547088e4b44935950683cf079c093922a83cf48e47b841df80aa084a0cac7c12125061e6d284511cad05ee13791df28dd05d633190bc823f00bc917410b826624b2074c3d725b9034606890a90cc642b2068c6670ce244ca05bc32725c101a619a840080534ac42fe4027864a0d5416f401d804e241c00e806911c623c4014878f11e61b0496583212d1900a60138907003a238c478877d11ed009ebdd801d00d2110c207840d08761dac3d4879f004e02dc2d9865702160d2c01482fb0d9a) (q (ReplayFast.packedGroup 6 0x469c600c84d108a222441297e1096636ba5fec55308ce4e64246843097f7521c21e957e8dbb050436e4bf9897e114422347b7a3a61eda36ec6dd26e92fde0a2814724f23df21f6c3ed05420b9a5fac14729692fce043810497e305f493c499fa53e4332400c801133d16be34586970b5e37d25f7c1472f492fb6994819290eb21d43df45ab8b56524ca0a4bab8d9e1ada4d6c04327f5058609781608a1745b428549558e9226b20e8c95503a10ec61d89634952f011cb1d495f8996110a4a5c21f04f6252a457c3bf09291bfe02388ae842f0f5c10b46dbabfe051c54b46d982ba0d3ca1a813b06e210f4bdc42f5812e005c17a464d824e396a325cdfb23c2111c1e1944c8c070a3c6fd91e1289e257c59a83c323cd0b1616282cf17564afa2adc64f0c0620a4326864b0dfe156ca09464f8db21b6c32742e5af1e2ffcabe82e497c3023c0c78295079e0baa5ecc12d1cb52f0e0a095e12aae60125ddd08911b204c47fc4bb7808247844af830b0bf52ed61559582974f3f3c2ba8f86972701044534b8f87fe036a5c6c2891cf9266e615899b159d2e0639b8b5696fb4e1cb9292a496cf15545b383f72fb92dee0ae93be96df49ac72b4b6d850e0a24826431b8c1a123418d471385e6598a18dc713004a0c6c7128b6c96d71b2496d4b5f81e23fe25aec02f13d92a6e60590a483e301148f085a3051e06f454d81f08fdf4d0c3f797492a9d2d6638b8b578c1a36aa49ec28512791c4e02192db29a61e1c06647118e221c4a5a4c59f16912d4634393c6969b0a343068c10969351ec4734b3f85122c3259cc289132d2cc6a1085a330852cb625a9826839f0a340e74b29a0aa29e487247138e26110a589c66726620a6c445881726212c3e09a8537161d0eee1dd83bf29ad2c46110857329b92c3e0a78de330c1013e0278f44961b496421b8996960f1cdc2aa8b05891a5782580c03d046601ca563d7d32a312a9623f853f09ce5cb443340af815e0062027d10f2c4a1f548b687dd112220546ec804f221d2a6614189e901012a5e8b79510952b1f0482f4a91a91633b406344d589aa523a4f4c7dd13d21f52547c569280d29661ec8216948709fc996808294832e74a2a8ba52376531251fc6e90ae63132027cddd009d24f60979637000624f2027c04f222128f62b482f6947753049784a398ae20d8250fc29b0cce09fc3f187e911062054ae2839305b1287630995ed2515283e25d84b51f65280e4e68a810952128c54e96b314e927ce01a96c493e327c485d812d1f4927c609b8fea8ebf1d7ca27434d8e6e5ebc1a68360935704fc4d549ef806652e24f6c6632c7127ae13293c093d32054448916d009d279e15c977b1085278e04189d70dcf049c3738f9693bb3cdc4edd0b913663e8a4ebc6e71ff526d60bb89671409208641092789367582c3ea958493634474a3b9064935f0bcc045493f8a7604a2410c4c5008204fc67588208253113425e8129127e5b62481c33b120526ae8e78ceb25fe05f24d4c32f065a016c2da49a5920a3eda4d1c47f29ed1fae20287eb2799142e2858b6493431134085c02f0215142e8ad850b2a21267e110857330352676a759322933712a460c4999968652924cbc1372c820ea24cac6913039217e0a7885e86db03c43eb4207a3ea081c1b6431186e60c424c9c4b511d921b6333860111de538a247c86d2e5112160a396d8863f123c24386b483fb12145a1404f8506199c300829b089e2c6c6a1919322b65444b3e864b03fa4c9402783b9063d1ff614197be8fd71fac3fe43bd85220ef244bc2c1083a0a442138896931f1d244c748978b46225ca3c498f8a721bc23c3c5a32e7d1bc63b58c3f2ee648343788786846b08d48ff95fe920300dcb0e46d3b0ba1d8438684428b6f2a84b4f8a3c8abb051493c896687a72404098982e84f361749068632843b2ff48d98278842f09fc4c74155853619b422587490222497413d967b2e0e1f743ea821d042e2054448916d05b21b4c326951107a61b6c2ae85b702aa0c7a4c8c709240d263e99695e4931b30fcbb98c008d371a6c93749898e4225e24c3d20d187d23a65fe91ab10191e465e784d590da13523bfd1bb18150e46474844281b7036c1c88a590f221dfc62a492587322492164ca0f130e33fc164498794b60b1c51e49838c1a0a3c31b477b860a49ba3b6cc2b185e1db4616475fa3c219ecc2c46f18ece1d84191868d0de10af622d82bd0ebd1dde4c1877b153a1ddc550498395222a343ba8a8a91a310f4c0b42818502234247fc44511fd1fce14787f283ff30cc0ff41f3897e07ca013c359004d259609394b28d3f1a7c4c148bb9176338a2dcd1bb12c90cfe372833e84e711141394095865a0252263c5870b7102a626380a882e30f240b849538082254a4c2d7992cad1a0613f868086270d0418949838d2a2f62369c66d160d025619b809485ff0bfc3694981aea6613a4bec43f24850b261648a3a892b1a140bf40a9815212524b8c13712e125e609b961a8d3b1a3c34e873e92ef0ca419c825892eb304c6078c2a92e729a453585cf14cd25c67cc812f218525be466909a92db0064ae5496b86a607ba4b0c96114d925a604490e492cf259c79d900b028e3e9a4b3c2f31df20524773496591362e940f7494393e227bc3c089ec8f1b2a74550876d153d1dee3c6877b1549) (ReplayFast.packedGroup 6 0x2a7e54e96a3153d2f767638ec518623b325b1ca79221d2cde2ab83f70f6e0a34a9d49598cd25ff23c8c79125211fae14696a08fcb2d64b0f4791a4aa2cda0e4ca7f0fba20d44448287026e1c949d0862b27ca07222aec60d051a4fa4a4993c2859b14fc5254195832a171cb6982cd0f2215743f287eb16663fc23f5cfdb1a0e340c18283448fcb3f7c3cdcb331fdd15760ca8791059a5b4c2ae8fe10f363fc41a287d522da54440a2927905e62fe480b479b806e1e6c671901a8f371f047fc455dada63f7c7368fef007610bc13d96270f361f8c2ae95108f373f7c01a9343010a04944eb84c5014649e46758b5302fa1d14a3a4791859a171c04496d3200d0b3e01d9181049a10bc02a8c4900f50b36b6981410aa61f945ee87eb059a2ccc46387c7214a2fe484e891d0a721e4434d95251f190b36017844f20aa40fc14d93cd152645543f187e92686211c4ac885724de4e7c38b8737059e0b343cd8be68fd71f945ee855302825b4c2e387eb18062ccc5b190a09807113c59988c7212a29fc3ea916d272e051493c81f32fd11fae017844f195a1014601829b279a2a4c3f587e30fd2357c9a18847112249bc1f0939f059e156e23d84830ab5300e69f8d3d060a40ec9374bdd85c6154c0a096d317ba300c7558c3719022fe43e38d051d7530de1718e90980739ec6348e7f05361f1c746866d14b239f25eec2e32da630dc01a8b859d223afc6418c7f15312d8e1438b6296cf3a3c63c8c7b15323aca3f2c55302825b4c2e3863d05825f7c4638d35273255fcad48487087a0224bf18eab0fca2d9ca4e8731241a1ddc6eb8b848fcb113c01796f72686415453f90e6832b06543f2901917ba3f8480394771fe12f7694b89819cde00bc6338ff0807326046598035007226be6978d2d20622a647fb4039930232cc01a897f28ee3fe4143803892ff346468a900f15323fba3f2c97f17ba26bc3f2897f17ba26bc017844f180608949c48bbd17f21572601c63d17f20a345c0860d1fca272cc328c0f1fd926be16088c70c7a492496f858d0b3e26bc6989355088e2fe41468b8108ba272cc058777206926be0178049089e3f848d182250f962ef48b68bf9028a405c93c89ae97bb25fc1338e6e92ff3f84407d01914f2406a1dbc105200d065622781411a822f741db802f032a1e64633909f005e08949c48bbd028a2fe493c97e88f3300bc633903e832b1e64599880f032a42d2407d38914f242523ccc02f089e418c6568c0118ce41121dbcbdd076e25fc3cc8e911a8a3af23ccc553028200ec07c93751ca206a45fd83cf028a226c69a849715aa11dc3cc829b04f6203c911866b0cda440a3ccd0a5211a4e7c4268857213e19a4374909d0e9214e43cc497fa0c63a042a9814101f24dd40d483cf028a40fc14d866b1242203a1dbcbdd028225fc01a8c4718060edc64d8c9715323b5a1dbd477076e3aca601c44f1d2e3a3c74c857518053516a3b8eaa988f154c0a080f926ea06a41e78145188e0a6c13d9511101e1f8c333866b2686579487f4c47a13e311c8504c379cfe00dc62e497f92fe2f762a981410086123492492df252e47449be8c3717ba00bc633903f213e35146bf94409a8b29e48504bdda52e010c2a991d1186e0504246955726fa2c1495792df249218f47408d45160e18c4a2098650da624745ee8ca69a8b4a5c96f85691d222c6c75f4d419a8223e62a981412b52152c6b4803b01f21b740d488f906760cd40bf4d41891a4e62685c02f2ac11e6e25784ad0f35226e44d96e5019134160aa8ec299ff154c2334ce5850e1f5a671cb1b0af6346468a8a9899673f6c58d8fe8995b35246a2903d1532416a635c28d0819319e6198a9298bb39ec7448c6b18ce2a62378c63d1d763b0c3a485390cd21bc262ac74913a52e365c68e88989b371c54c90fe988f0a1c01c908c92ff0a4c201903b145e415483b90648fcb022480640f7807e10ac1a5869701ed1c66144808489375eac8524427828e3e4201cc663007225fa073c04901cd0fb62658446868715a452640e78fca4f32054c1bd0516151c22884bf24d609040209387254a039c4d4859b1b460c2c1f686b701ae121c05280a91ca219fc1a1437f88664774952429f95aa035e06b8100830f4d84605837f219902e62a38451097e49ac0228427051606f435b8e57030e02a45cb94db06860a8414f861b00b64a940158433017222921a1c45109ae151c25f926b17fe311c94193610eb20d0c58f40e78a8e114425f81bd09ae110c38c80e70936486c348873d29b52df61458b7c989710a42ca841e900318342239433286d0ede110866b04fa200400083b69003088414d866b04fa2002610c4c513552fc62a38c2084cf34d401d9297051a2cbc3068b572e4e1ce40bd970b0542099c98d801d17e1312616f83651a0924e60de828b26060b94150829f12710b960de828b05c931065998eac8d63151c6d286b118412d8e2278601080a469c8e188450e2e2d8c4124c3f87b219b416c4b85a42a2cba171c42f0aa62e140a0803b01f24dd4bf1972b27ba0b8a61ec66927052df69688b7c8fd700cc9e687e3108e30f43f54c018ae2300261ec4b32a0930663a486f0982714e426a4c118a722992400c3b705ae002c4008810981f19a49c24c01880a180460091ae980b05040f9cda5090e07ca601c4050c02)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x231c0448d1b11490fe622788f7006a0fe44bf890d084a203c7fc490d9a4a34a48128a991fe50fe647b85c707f224342278425200d2436044900e87f3171c1fc48f79fbe341c6818fe9006e2a640598fda914b1144597860d09ae1aec90a482ba04a2c6c7f945b780720556228980c8073065400681550b6e00e2407cb092f7d16de22884650a624054228900709ab11fc52583ed1ee100e61db8038884b11fc4b74155801a05547f08981101e0b0446384511a462cbc188d4fb26e10556215801388a2118a006c195002600342a58311114a055421284d511ee1094bb68e8089ab055421288f72f6e109401b84d5096a14cc83489892095135614d90790cda296486244258536113c212882b089e39fcb7c8506884b0a6c21797b709aa41646a58d4720ba304c7be803b1a1a057c4864155a0be10945998eb92f6e442c01a863d009e0554889442585361094876863d2f6e43d433687490b6d22960ca8013001a229484d496f880a00d430082870af62b1a452d08d12de4b8a188c8a5062622945a8831104f66044bdf90e486232d4482a847f273e21148b69511028a34341884b5192f2417ca3b910c92f343bcc089056914b423484d903f2776213c3ef97f7211120ae13d85071d5510966209056868751dcbdf910c862341547bf961520bd0aa644d88a5018d00360098195089e10941888b63053620ac1a1827b12f20aa425a85332cf6141c3ea87db22da38b45b291a923265444006814529c617fc5a88c4b08ee51ac6cf4b519cc6328464f804316a24f1a154c82b150e00d459982a892f309ec14d844f0a0e3aea1a1ca870536113c4bc834296a3506c526482b853610a4b8d837b2f6e15a4367858916361354a4c803f00ba20ac6b18d612106304c4868f8702be2d425b1c311032a004c212909d21362a1c29984b521422d6659c9088931758e48444311832a004c212898b06220c4a51fc5071d9d0c4e14d844f062609ecc0885071d790c4e1898e80862318f4215971b06f6061cbe786cf0b1a0c4426ad67b0faa45b48c9804725350c46507829b20be14cc6a78d5120d213549d98f7f02760c42507d061302244524c5c195002610944c5903f1d22427c112896f2741262e84d842b2f9e429481f909d11d24222470c55725c9061e1bd96d1007e5c6c21591db01f24a6c9ee807b00aa24448ee949506460d54565876918c6155c98d8293030d1096470842492f3577c28343439cf63174744802d06862c6a470c54f0fcb114497247998ad2515a212d78b002610943cc87e51666427c46698408fcb5e2c3f298111d791f96bc58e908f335e2c3cc8e80884b065421287e51666426a3f2ce9330223b1a212d0411d060c4e0178c6685533a4c7648c8b190e2a62009c195084a0aa42e3854b0fca02240099055006a438c25a853316ae1c5c4bc90b88393155c9e44013afbe262c0e485331d56439c25a80350582113c300828714fe603c59c85070fba1f546328295100a538c176801311c208548b381cd0af20c4a0e4c44f21f23abc30082870a0e0a540e490c49317416c82c84b50a662ce482447e58552171c20ac08921c10aa62a5898b141e0aa40448415006a15d41f0884f0fbe5fdc23f87e521890aa615490e492b3272cb4e42a9a1c6105415497d512b23aac2188ba5044a2852154c2a921d623a485c42a981f2155c1fb81b102762cbc14682a90819105682a803708fe105442591a920c212d42998b5909bd283e507810521ca00d451f498b9316417c870808921c215d41f0884d10ae442c5b191130cd21ba43a4853916b21e525b1c55707ee5f3c21880f9218606c4092843a954319a43748749153a564c5504a3fa1ce27b485c4a0f820a41523f2c4b50a661f924d3c71d147e15ccb518c4e9317262c4cb806f14f243ba4cbc10521e1262e837806f20ad23be870806f221d109616088c7032a010c5b184252fbe10a4b6d8a4d0a965f3c21084670ad211dc2988791005e262c477980f222e23a486448ef889e419483086010e3a199425a88ef2a91262e892911b20d21ede25a8287132e43323c8cebf1d861e4475d442596c618f4212854b0f6e2cdcc05895920c6448488a88e9218d25664ac8c3d005e012488d83471f7604ec0518b2f16ae517490349599d863a0475d88e91d3d232e534845d0da6238c3c647bb8b3e124496d47b78a961edcc0587bb20c6448488e866512b11eee61e87ba9053113c3788ec31d7e3aec29886e90cd2180438e84b50e92269c41488cb0f29256601a8a0e8f77256483447b7889e18f42ab83f718621edc1768277052a141c75e8ebf1d023aec30085730cc65b2c29988811316538a1f4c7b907d21eea3c7c777241a1e3a507d12117ce44724acca792249109607c978b08560deca4b84e500f65f3cb728053049210945078c03186e23a44ac90c6986f37fc2ae4c03a22a256488d4a0fa0c62564834442588565e2c1bd96d101f25f3cb728acb0a62010cb8d844f0c7a03dc8ed833507d61d845e58103181644848928a0f20d2446c7dd8601050e198c0978153274e10925b1c04316c65f7c21496db149a5f3c2b4905f1d72443c8898601050e1994a994b638c7a300c2a58b63051a30c44e5910d22165a748894c318aae0fdc3db953a96c7417c5b1910c980710acbe791132e3646ec215895922192f9e30082872da9) (ReplayFast.packedGroup 6 0x171c0e28e91090e360c6c08826890f016c30085530282101446c837724461f5423b954b1e6908e601b854b089e08e414d82830a0e324c6478a988473152c2e381c51d2a36246c3882681a3016c01b823901a20fdeb1287dd0faa224428540d180b6180431e83f7090e034485488d92389121e0e2844f028230046c68d8b104d0fde44d805a8473016c2a5844f04720a6c14188b3147d08e62278e95214e42bc0a08c0083c70604043800d02c204f402d882903c6427a09ec06f00b7060404380ad21ce04f402d85c70302021c00681c5015a08e422788d9011a49bc283829b1aea35c4182408d91b2113c63d8c791d3a3a3c5b389e9053600040418a1f011904f602d8181010e003405682390a96113c120813d09a63aac01783f70e8205d425a8533167235ac8664175a18a55a487e413d8302021c006805b0482171c30081c5015a08e42a5844f02ea0fe401783f7027a42ec87a879d05121c1a09ec44f0aa604f44b790cd0cca14e4545413d810e260409e89dc87ef0fdca9d82ed04ee14221fcc181010e02b475541759b863abc6df877b2189016e0c08087015a08e42a5805b02ea0fe425a8533090e232c5ac448791a23a3a0bac05b09a60604043800d015a152c1fc84b50a6605d43a08b39217a4334145871d0dd216e45514175896a155c5458b3902e90fe630090f7288e4312108c63d131d016e11c8181010e02b44b882110aa625744ed805b27825ce4951955884233ab4465908e80b725c44ae80870302003405682390a96276c02087a100b60fe4847405b8302021c05680a30276003402084310aae23642a584c526c64f04b9c95592c8e53ac3848735090e06f4453805b06720c9410886a90dea3664565856901d62c6c3eb8e8e92e325740438181015a08e421897cf11de25c48754981805e5bda4b8c553182125be4419343051222149378eb692bb021c0c080ad0472152c6b490ec929b10bcb9542398302021c05690e70302021c056854b21c60604043800d015a276c48282391b6e103a44ac181010e0034056828b2d4207b236ec5530db918a614d86010cce456c314967d05b255dc91493da8ab7165c44a42c5806e101414d844f279a25ec28382c50fc61fa44238891082e156c9cf49038c1a135c4af868a91ef1804b9848d19d66180433392591d39232e017897b114b372c626489b9d2e20a646c84d8904f0c141bb477b85121dea358c4510d61142e227850a84fb09f458847e1aa3e22923e3c035301d1576a8f855c8db358cc36c47b5807a29023c8c91d12991cee19789028aab15543e345e388a6178a34fcb9d11351a2e1478b268cbf111446845bd8d421a7a079c69301e514360e09492812b0c9404a44a58ad20a9a116c135045901f63da807c82e317cc0b842e1889e2d9210ec4d312e1078e01b8b1b0ae2379c6f58a9882c3091cbf240ad807218f4b6e80ad02c20874b6e8045037a18ec0f1823113520b841fcc3f9005e4f344bd87e326864e4488e43f99d7a0a6c227866b1d763ae475f8b85096a2c6c6a180070b9a209a170c2310536113c2a992df091a2dcc2b486df163622748aa8ca0846310acb8d80f900f607842df8a2c83c718f4b6e88c701e608c40f182e086ef236493741e3808a5b740de863b08565c6c94d80f9256a007c03d86f503c6078456580c5294a155c0d1861730ba1cf454d42318aa635fc5b94161adba18f4bc581f1255e5e2cb6e81c506ee058475e8de71bd64474182939082c308c463f8c831d72058475f828313d2020a1bbd6dd05c3427c74890a1213600bc331898a846300bc4bd41a7897e2dba056c0ad0071067e2d3873a81e71a2c348868d09222efa061d6e523762e5a056c1a709a65b74022863d169a0a2c0ca80c30a9616942c8837f0b7a0fa405680f308421174369819f0462175c46581a3034a19943a08943275e3cca118d121046e4e8409b90cc833f20a475e40f3808a06f431d863d0b2216f4145837f0ad22d3423b8489083603cc3b38791089e067a0d6cad501c2032a0d3c1952dba011431e828b037a030c2d2837f0a9618ec1f4825b07f202b40d3842108ba1b4c75c802f035a06740d181a513ca4ebc4ae865f094a1ba428641ad85de0bac2eb8215052a1f8489741a7851601141bf844f0c7a106c24480f30ece2f740cfca6714d6298c53784a90c8a4552079c33505420bfa056c1bd008a18ecb6e828b01860dfc47b8ad501f603cc05683eb182a067c06692a5014608c41708f9f2afa2ffa056c0f3037a069c02d8377015a06b4af597d7078a2ffa47bc41b22c62b2ca4980f300b602fa1fccb4d091a60a41fc40c3837a0a2c0229387172e07d41188489016a0304061802b00b60cec071948305fd0fa62ab83f707d2452a3cdc4b50a662ce21fcc141051655ac5e184ff0aaa5364c02421d980e07c20cac42b047e597201cc195001a00e41fc821c8b6f022480343f987f22a1c0ca800d0072405480b901b0a6612d459c8ffc87f300e4006819507f208767f09015202e401c23f821c87f33f841fc90150b6e40622d5c60d165e0a342d545b79cde1356c2081371ff90fe680a837b08ee405c10ec91b1ff900e6006819508a200e42db83f91fc223dc80a821d08ca14c426a879b1cd908761fc8fe111ee4054228842f08be14c426a93071fde404c14d866d043a3fea47bc5c70582)) (q (ReplayFast.packedGroup 6 0x10842c48477276653dc02d8ed089c30b0420e9063193a3b5c01a860d165e2d5c088871716323b3a212c0871d8e3b249f985aa85430fe4006844f0c7a10942a084e10a120a8401a954f0faa45b43ed91a9251a150409980870cee11442d786408cef19dc1468b5717c21c5c0a784e708fe43da33bd0ff2df644f22d7cb5710b6142e59786bd16ad1426150906289c304ccb8d837b00a611dc367906329ee5da401a954f0fb646a427384e10e2e12cc221845116ae44f2212c00d010e18f42128267054309342178ea305411096029910c87fb092409183f9089e0ff428585090b5e109475545af8a8239fc23f95b50fb646a490c8e7c8a130fe4300850b0a82048c12483fd0a120b0420e84290b5e55b43e387d50fb62cb48d48043084211dc90c84172bea43122d7c42918da010c52684210b1211dc9d994f700b63a122d5c0891d59142e124812307fa3ae2284c1231d790ff630c800d0c7a0ff412680530b5e0a862178467049a0b0428282a087fb0fe4300863d001a0ff43f8808720c655b43e387d5165a25a416085050c3200fcb8d842b069602447e993071f8d0ff616085050c324434126842f00a616bc23382a19ffe0a843944267811243ba029c2c10a0a014a124c1230492021c044863d059e5b4c7554249801a0fe409180870112021c12484c524f2028c09f8ceb29ca07cc6f08b5328ea00ec0218eb08493439475e808708565dac5d4983882470924091826707fa00d42e383f9165e2d5c2b487170d9216b428494a9026204cc8614509a1c204cc2a0961b096612d42c292d087fb0fe4597856920aa594482f42678492048c00680870c7a171c30685ab1702099cc32843112e509261fe800d07f2048c12482c1083a18345978b571d021c5c01a8c851d720444099854116323aea1fec00d02460924160841d25be49242c685c70c1a2fe45c08b57190a1bc422e933a8493171c31e971b2d9e10ac94b965508a2119c2ac897314d21e8cad641238a160ff402182c1083a171c1fc844f0c7a4a5cb8d837b08564f5c34b856301624f7403d80750e0e0924023936520ca443c01a8133296a05140a381231f6d02c61bd85c701625a1c33b85088e0f198c534450b810e041487385c71651142621585c7142a575cc0044d7903e2e321fecebf14f23a021fcc00d010e00e41fe84d7011240341fc96e9201d0fe600683fd09ae021c1fc80890072346468a81c50ef63fea26bc3f9010e00e41fe800d0a12135a252d4a9274208542e38569283a1292284c44f23c22cbc14a8569257e1f8c42383e1200d135e1fc8049010e00e41fe800d020a403c300866309ae085493187cd268649bc1448ffa89af01049c38ffb0ad21206144953283db08fc26b81ec87f3021c00680390582231c7378d2307f10ff60438039169a021c01c96dd001a40641fe8481001a406c0178663202a58e47fe43fd810e00e4b6e8481038a00341fe8d2d206234bc182926f051240021fec00d20364b7c2b48481001a1804331953305123ff21dec3bd0b4650841488897276e13c419483350dbe1b8469d83fd01b512060068e6f010e030401c447986760ca408043d587aa120423c856f22f5135e2178ea307f112962b484a5086607ba20bd82321990fb622883ec87f308fc020828b037a24e46d69303123d0eee1488b308183010411f837b085601ecbe280c126fd0b167ff868719d50a867ff97db00760a84b4b82ed188a28441dd88e480b7114426b40538852010c2108489149a16242cc980d049a4604bf6846708a201ecbed8ea300aa014c753978d0ab23ffc16f875310fe5c5c02d8bd482231144ba640918d2e158c00e93811605016e1e182ec801b02440c08087001a016c31e81e2815b50149ea409180b60604043800d015a024426980b52dd204420f1c0411bf647840de83c3057e083445387f282235f5426983f6816b0a4411f953b07ed024602d86190a960604043863d001a07140f1811107f202d404882c5214e010401b808723c21d7c14a85692442516a048c0b501223ae205ac55307f20604043800d00b618f40a080410c1a0a3c6fd91e1037a52941e192a5057e192c1858337067208349be80b50acd0fe6048808703020034056805b090e5ba4bea83f79bf62cbc4c889828473174c50a4091810e06040f18037001a02b402d844f0c7a0fdc148823f05d20a54a38804725f615a43f984171a1a024442241e38302021c00680ad00b6152c11c81e30a120fe48708181010e003402d8597015a4fe40a0953f211a3aaca2d87e9102a42e4875827f187d0fe62a5805b0302021c056800d0472078c2848087030202b41fc802f0a1625ec872450b810e0604056908c8a130a4424396e90c7a5f54877895921e9121eb748d6884730604043800d015a016c31e823907ef18341478dfb23c206f4a5283c3100e4c9a11cc2911c6e58fca388db726e5078e0c08087015a152c871413d885e119a068c1372191016e02d8181010e00340e280d1027a04140f18037170a37bc16241e3810e0414850413d81a20604043800d00b610442a5813d09a611fc88b85331496269209ec89501a20604043800d00b6152c31e90a1006e00f40278df11be6154c0de80f90282103c9ba88af035103460c08087001a016c0f1813d01a211fc46c922281a3016c01b80d104720fdc02d80d10472) (q (ReplayFast.packedGroup 6 0x21c0f1803881cf052c02496310f9a4d0c07380a92b2e09c60989088818309c414e800d089e030214ec00d04e202a47f8428b837a4f0409f941f104109c60a580492c621f349a180e701520034acb8bbb24dd096e87897632175076e2288792834f016c354414b815200342278087005e052c12d8039038a069c7f78d1b1a2a34644bf8d1705362c244bd8a93060a01048aa972f201a085407581250b2e25b47288d35299e275c0ed8820834f021c01c942d034d096e0a5802f01e24ce42279155053634d4124c0a92139052e054800d089e052c12480c11fdd0926043803900ba02a431e96dd03e2069e04380392dba00bc054800d135e25ec7f8414b805e02a422780f1305a52b499c91552ac21f3414d81472686423c8538f8f08a2132c9b883772155036e1ef812281830a6c5848506815309240d380c10152052c06d800d010e06f412d810517f22084635425b8b8e10c40de828b2c4e20840bb8967170610343318eb28493036c02081a7029602a406083f9010e0a2c0448eb104825ba495293872ad63a7475983030ad204c414486010492020c75b87dd0aa222249f08da2834f02a40608eb907f20304054814b1a1e3aaa0a5c0db015203045a68ebf029602a412d86010cc649640608e9e8297036cb6e80c11d7a02a61fc80f1005e036c227808701524554ab08295028e47840828fa307f203c4227802f2ac2051493c80a907f203c401780db089e021cc1694ad22aa1f3414a934323c204141b5926f051242ea054c0a901b606f41fc80f1005e0304160844f0c7a021c20e8045169a052c05c863b22aa4ce4ab08295028e3ecc6f283c105fd052e06d8b4d07f200bcc1694ad0f9a4d0c88790c302621c62054c3f901e2036c060800d089e18f404385c70112052c0d396e925e6021c68580a912cd069e0a5829d07f1052e04385c70112036c9798241005e01241fc800d089e052c0d38fa5029a2fd20d3c0870b8e022422783f901b609040a592f3034e43b46dc8dbb01e200bc0e284cb2ac20c140a292cd00fd069e04385c70112036c97983f9089e0c6a0a5d55102461f541e7916d2f69048e078854130c5036e1fc812301e200bc227808701b6052c17381a704e202244f793892ac204140a38bf91f0509c61fc80f1005e003422780872ac2051c4b38bf91f55069e0d382e701b6048c1fc844f016609c40a38f7d14f23ea2138c02f00924e5ca5a87e3024e4d0c53f8f7c834f021c09185c701120b9c0a580db07f203c400686e7297e069c1388b2f2a3e2fe42c38dc50b0a2002173c14b07f2048c14ec0f1005e113cc014271805e416c864828502f75324ac5414b829605ec06d812307f20b9c1b5860d051a2cbc31b840d0d9251ba0a6c13300d9052e22783f90246036c0bd80870b8e022414e800d0636052c13887e102990a760788dbd2d4a33ca138c087218a3e9c876905912ce24f20a6c0f121e25a947d5414b801a3dcc1fc812301e200bc024844f23d652d403f8507028e05340a587db053a3df47d28cef19e23e5c8d4854130c62ce455383d5243105ee06d83f9024603c4227827105ce0dac306828d165e18dc364837f02f50dae043982d132d0b9e1fc812301e202cc0d34271810e048c2e3808901b60fe4227827106360b9c22884cb0a150c6e08594bf026242ea173cb2f0b0e164ca8f80870b8e022406d8dc50d0e1614285427184e2021c09185c70112036c1fc982d21e109c604381230b8e022406d83f9039f03c40d3d1eb0fad036e09181a704e20b9c1fc80f1005e113c31e91552672558414a8145028e49e47db860d051a2e045fc8637039e602c1e38fcd0e620c6c27a957d01b50b9eb6982718246069c13883f901e20304227982d22aa0a54887860d051a143462c4271858210741fc800d27e62144021842908421224526859901e2113ca5f81f9221e5a947db41f9a22e37cc0fc41a787f2048c078802f0092113c0d3836b2da64584138821500be1f349a1955116da49ba138c4290086108c2c485690842122436796d3058210741fc80f1001a3a8c9d98b4300b65b4424e82950c0218f4043850d04e20b9c16f85c528320dcc6228f73028605dc5a381510901127613b87d686ff0a548aa436b87f2048c0788ce520c5069e160841d07f2048c078802f14f260b4a5687d726721f341449343218a413403f84bf0a8e114409281a709f5030602e80c10245096e09196dd01823af433181230c32030400680870c7a096c75c96dd037a011411e80d70582107405c92490c76280a12dc663024618f4b6e828b008a4e1c1bf825b046e2882133c08303ab45a4b6540c187f20034060826709a61504160850506d600f411f828b254a369c0de837f09c218346fd8db505de55e40ea83530cfa00743d68f770aba272424e8e531139099e060800d010e18f4160850504ce0daea4f81ec84cf00f411f828b254a096c1b5826709c237ec5c081d505dd0dae1458da7007a0dfc11f823706d5138616084258a0a07b21fec13105121c7c92842a18262480438c424985121f0c44241238492048c1fc808707fa0a8421281330a82138428485ab006a553c3ed91a90b5e2d5c38b84e72dd611fc7578c7d0fc116be0448eb28b5731b47448e7f0fc211fca7b8e848a133b5c7588b2f08fe2a3a270c54102660b0420e84e108524fcc6508043149a) (ReplayFast.packedGroup 6 0x21c01c81bd0082229c02384d3089e2c248c987e30fd24d0c44188151122020c040813710a2001c31486012751022e00680a91fe2013e10b808b030a021c0fc86db009e02a431e81e3049214ec0a798610fc61f9c9a1928d2cf624bc7bd42498db63ecc5fc8fb0842f013c306808703f2061404580a9001a18f40f1830f042e00ec12498610fc64d0cacb95e507660b9c49142498f2257943ea916d2a22051493c910a842f013c06082170a76053cc3087e30fce4d0c946967b125e39f210bc60d061e3aea0c2c087030a092402780a90c7a085c0f180a90116013c84481312b2e1f543f6916d089e096c228860d17f23e3c22181472a7212ccb24425b8152022c0279089026200ec006825b06d6247414d90a50aa20d3214dc1312b2e1f6c94683d3084e3a1a12dcf8f306e429a10bc0870152013c31e81e3030a0924054803b1af6003404382e721350616027808b08fe15040549089026a56d4a0387db0ad246a4273871705ed013e045825b009e1b6c0c28fb724f20514a8887e3268616fcaf2404f842e022c12d8087006e18f40274217830a4324045847f042d09c6051816f057e0cdc3874217826a48720c2c08b04b6199c300829b089e09c4269803716e22c6c1418d43042e496c0c287dd0aee23dc8ad8815264a1becb998ad284e3022c12d863d010e09c401b804e84e3022c3fe825b84b602a4850425b862602a46bd827104b604940f9425b81520c4c138845104b6022ca5595970fba22248448885214a069c84f4271815209c404383130116180412d84050152003422795970faa2094259838308ee26ac1bf4383a43a022a1bfd09d306e3e321b5cd7b010e410cc1b82e71ef10c4e12d80a903f242ac13880a900760c4c8538451011652acacb90a90fba10bc4449089110a585c85243138152022c227853b04e260dc7c780a3029e00dcacb94b50fba1f6c0058047100a4a34453818d037a03ac82088d90af624b212dc0c10152022c01b8b8483f3343c04541a7885e5eaa046c4510f4a18344c286bb02225dc2045c08d015218f404381e3011602340d381f9062625e412d8bf921c50c4e0608313180e50b475c431386264a5cb8d837b09120dac2288ddb1bbe0e0a1b5ca0f30c260cc82f41f9810e0234054863d03c6023454381a703f210bc12d90e32c4e438212dc08b30c21f8c9a1967b20a907e60468a8703f1069e04680a90c7a021c0f180a9011602340d3825b21c61144306844309960dac3ea96f92cfd0dae227916d0fda1c147d1425b826615040a7986129ee096c3f3928d29bd096e227814f091e61820fcc0c11d55069e054863d010e078c02196db034e5c6c1bd847703f253dc507981108a2353c6a8831083f3069c1bd847700865b6c83194f704f6283c47684510f09069e02196db0625023604580c1015200340d3836b21ce07e4043829b089e199c1418b1b1a8606142b482150c9e23dc2d985cd011a096c8778dc71b9a0a2c4f489e284b710bc2fb41f9810e07e401d825b1b9e43c482d88bf006a09eca8887e326860b9cb36808484b70a6c227866705062c6c6a1818511ee096c2e69063006a22920c2c88d112622449a188172b3a0614041425b83f210bc6a18215163615a4141829b089e096c47b85b30bed096e14d844f111a224c4489343102e5674ab68bf704b50dae04581a721ce0a0c333829b089e59fc3ee88910c9e36cc4f441f99cfe00d45b341a78182069c14e8569163607e40608ebe853b4b7cb8d8eb883f34a5c88741a783f25b74079829d2e3615a42c8837b09120a6c58d90c907ae2c3c09a81a70cd6290a0d3ce27227a388c0d3429d83f25b74060829b053a3b5c86481330cd60f5c521429d962631c463a828313d259fa0fcc29d0a8202a41b5829b010e0a4c86483d7161e592c1bd84890922291c0fc8fb686d75c6c2b48b1a853b0c4c054800d00860304526856918360a4c14e8b1b21910a761eb8b13161e28ac768846907fd022e054808b211a092405492972135022e04580a90c7a021c0f1829c86371144481429d8152113c14e903d006a553c3ea860d22da1fb43828f8b060a4244187c45112bd0c163ed928d0faa21540998541029e24aca7b429d815209246bd814b1afe60f20a5c37b08ee53dc84e408b81520304006814b053a423406080a901163a6494b90aa81175b74054800d0116092494b971b2152079c2b488d904cd092605480c11d21022e02080a91af6030422781bd114e236484480470262020c3ea916d296e022c124814508a2016c265927924da4b4474993b306f50a766bd8087053a3a3c84a903d211e00ec53c956d21261f743ea842f11120b9c7c58127244e1614bd590a5110a4222173d2792782028c09f837103e60c3a14ec29d2492426a0a5c0a9029642340998541015235ec06080f305ce3a646c8971b06f6164423b84890d5253dc02d90b085cf5b7430082e72e363a5c331925921110bfe2288baa85cf15a4073414b818202a40a5908d053b10ac2148e991cf629e474b414b8152052c1739095053a3e2a173c0430846108423b848929ee0b9c02d90a11af618043f88ce71ef24de453c8f9285cf42c47c8829d8c021fc20a5c541015242340998d7b0086108c21085690d9e11dc24494f70296114426586b701ce36420a5c5692162039e55390888183039c05480c10c7a)))) (q (q (ReplayFast.packedGroup 6 0x49c7d1442785060db475d98371cb510967db9837222d108e88590e1081b60dc7d843f9916643821eac283222a22cc87143d3892e20dc7284313810e05dc00797eb13aa051c0a7831312cd09f6338827c87831c94a1d4383807603f41b1807286ff28144fa82d313f50dae255967e869b151c25f92d72cd50cce2a3829c86273f24b738fc6859f1ba454f40e78cde269a048c19f18a500e602184290121003e00790a1010e04140078039069a039a054d7eb059d00e601c800f01520c4c759843101e200bc99c962721f10c4e00780e71d7e4aac01780f12672445a073c00d224502a601c800f2da6439a01cc00f01520ccc01c40a9801e003407380398072003c887854101523afa01cc00f062600e4199c333069b5b248734333801a451c882913706f610ac2a0847729ee4504532854d2d0a453201cc00f0666003c01c85cb00b50c4e007800d0626039e282834d2b025b24073434d80a64412189c00f0072016c18983339cc660b47e0431389960c4cc1694ff21e10c4e7598c9f194210a402186c701232934c15842080b7443c75f89a1222d00e60068edd305a44da007c00f00b600e484f88d9116500e6007803900b6024421783132f664294b13909d07a64222189c05b060b00348514091a1361504ada847f0fb646a41994039801e00e409395ff306e1f643ed920b235253cc02d96051d2634d474a4039801e00e4229809117e6184c2ec857f098a3e444f78e548297114c3b84091801e016c6878e9301e201fc5dd87d680b72fcc0074039801e003401c8bf31f2a3a6c26280492c6227bc3e6938f0a8e42ca01cc00d17e63a6c86b90ac801f024402d800f0072052c2298087060a4d7469a97eb136a439433790ea860b43842a084bb03a72ce485c414b80721414007805b01223e2cac08453010e052c9ae8d352fd63ebc4da866f21c9052e7be956d050e05347d2854109563e9c073840321ca15cc54493b10a9a1c747d74039801e016c048803902960b14747414b80b6560402d8091001e00e4093845302960b1473f956d0faa489c3a58eae82973aac054854121c100e67c58e5900722d6a007c05b2d92016c048800f091a052c093807f03a6560474841d3824e01fc0938e812ada1f5491392ab1d75052e72d80f1005e01fc99c812502623694862400f80b6052c093800f2b02074c03f8e9283a715040548e90801f049c007807f1d7102a609380f1005e4ca45f7400f828e049c021854109761fbc05487fb01e2074c7408ebd006a0a1cab685732c361f743ea871d0e46201400741d388523a04210828719f1052e02d809103a656040a542e7b05a397a0e9ce55305a3e3a0a5c14b1cba00e47c0414bb05a396a05cc51f17c5016e048805b01630034874405b81720decb8d841d001a4a5c24481d30162049c1738d93215a4eb402d814a85cf10ac11f807b135a2782058d6dd08563e547e89173047e0084058807a83a702e494b837b08ee00340e98f9503ce42b4823854109761aca0e9d29706f611dc215808700a65d940e98147002660e20e9c00d1f123f0c14394f711da3f2c25986ac8173074c20e800d010e5b4c0fc8289050e419c170911901724222170c00d0a763ee476080f112c907e6006836d1d81074e00681d303f23f0c76582c5824e01fe01794c900fd074e00681d30faa45b417082c50e2611341828eca85c300340e987db23521f649059111008600342a0813305c20b9c05480f11d810b9e0068e651f12294c7e842e1885211a421084772a8254347ec42c5801a3b4c8968fcb01e2150405442ad8cde4e0a14ec42f2b8d0936078802f2671092659c90c483db480404141cf801a60b47694091839e02440f696c9211a5b2421241ed8122073c28296c9211a07b401d808705ce43820f6c0e708a6184cae784d308a600ec05182a51172082c2b288730b82007493a8bad06e24544581936505da01ac9a840e7885e09348c185f9055a3ffa048c1cf0a0a003404880e703da425a073c5052e364a5c2b480e72dba5c6c2c880f3085608fc03d97c5016226b471482c48123073c00690e90a0a0034b8d92970ad20244073d0ad0a8204cc0734091a52e10acb8d803b00a602441a541cf839e3a4407888d90fad073e0e795810491096e099842108be11dca7b950d2432105a124c00d010e09246e98eb5305a0a2c8794249801a021c0fc8249194a0a2c765424983f2003404380f10fae0a2486a8db1051507e60068541026660b47548289154e59fc2b487db172e46a437e41cf83f2114c124825b039e1dc4756425b810e107412d8eb90537010c173425b81e200bc3eb93390512172c862424983f260b412484d72cfd0926c1685cb042f12ac75d41f9801a021c8748043083a07e4173911083f30034c168ec083a755b4745955120e106162988a3a818303ac4a940a9828e1fbc3fd8bee811746acb3f400f82661fb401a81472c52003c0c794ed03a5013e53f934514a500e60788ce4801b013c0438039015218f40f1804f010e061401c80c1015200340fc808b042e09241a2901b1a4234744f442499612021c8078d1b1a2a34644f480830516275a10bd009006e24320fcc1f92e364a5c2b4882a83f339a473b8b1b0ad20a720c2c04f010e00e4054863d03c60034027808b030a3dc425d8b09025e020c3ea82e120350616006804f0116) (q (ReplayFast.packedGroup 6 0x23b424090be82df02dc00e800f001a05bc22892970b7e0704891813107ae114400681c303be12b490e90e883bf04c404187db251a1f7442b83d708a20034242818f042e05140d3966b1fb21d1c3cb41c381061f6c946800d0316588c0a38217034e3f620e0c5bf001a3e8486490bf028e049cade88b30fb6437c94681a70dd64bb4866416f816e0074007800d03f64a5c2df80e907ae04c404187db251a4b1c0c5853b095a487487d40e99f424314c1b90be816f007400782c1001a03a40ef8451099607b401d80a30b7e22ec10591371c6a38cc86485412cfe0f5c3ee87db106a4a3411692c7229a05142a694d70a4e0da40b7837307420e6c38b8303019611b47538937038206f413181c321020e2419f8b8b016e4ac4a4a420b801a16fc01d80830fba1f6c41a928d2352082c1eb825b028a063c138c5412221096e051803b0996114400694d724da0bf41b4828107420e6c39283032276032c1b9854d08ee149c2368ea7126e06f40e190712766108a105c451001a43542a08d0f217e10ac12d41ed83be021c09f82f883bf0074007800d03be16fc45d81ed041644dc1b591408417003414f80830fb64a348d492c7029e44b490c847708fe0dec87d41ed801a0dbc86a41df81d2021c01d80a3027e49e458a8c21018a2d4c0719473092601ca074c01d001e003407581df09a6150410581ed219221442df80e92cfd07b628180a30a82134c07585bf117659fcbaf81ed0fb605149469271032602ec1eb837b217e105c23f8a7284171504269801d001e00342df967f06d61f6c862928d07ae22ec0c941df81d6007400782c1001a021c01d80a301ea03f42478e111c260db486a88bb07ae020c3ed928d0326062c14f814504e2535c1b8833d0382195410581de891f04fc58a82f985f207ca240c47706f5109e09990d2884b04cc0f64423a26e4ddc87943f9a22253dc88c43d5801a44421b6c283226d073e0e7912c86c310ac4e1429f8a761504896429d9fb24514c1b9108842f3eb44598fd083f7051c0a78fca81e7131409f80a319d627649508c252b960a4a00ec01d001e0b0407988a307fd03ce0fd801d001e085c37580f2842f153426d41fb8e5e0072094c5450a823b32079c5cb00b7050c7b989de80532934ae89378803b003c01490c5058261c41b6801c8053007400780f10a76053cb7787e30fce4d0c946819107ae4e44864401d80b600a400782c118360a4c00e80f32dc23a1412a8ecf0442283200ec00f0052306c02d92972e360dec23b801d025207ec8954129a18a15a48858541026a2a9a00ec00f00b64a5c00e829f221d00760a7853b001e016c1bd8477252e085c42f81291f62003c02d837b252e11dc10b885f0912377cb8d86cf1bb64b24229801d053a00e4a0d83730b4e1d6c38a401d801e00a402d929706f611dc10b814f2e361b3c21582c10526010c04393d729fe291c34b8563233a0074098960f15f5085ea7b90c280b700a400782c118360a4c02d80f31da23abc3e08e8481e70b04043814f13ee05dc98a814b14560f5c1b58ea080b7003c1608293183603cc88b800f010e0a7c02d814b02ee0fe2079c00f05820a4c60d83d501e643141eb813101061f743ed8835251a0d842a08725042e2ce4b2283a10966051470b4361a0d643b42bd836081e714ec0a7836b01e6430a1eac00f05820a4c60d8453010e052c0bb83f9218a0f5c09880830fb64a341ea81a7053a0ffc2988bc5090a19cc7e643f9858214ec0a78b7f0aa21bac49840f38262020c8ff892e805300a407983c1ad923afa079c0292192003c079805b053e5fd487c429f8b7e0daa02dd0c90b7e016a079c00f2192052c7db806b084a43e202dd12b21e214ec0a7892f23fe5792014c029001e03cca7f81bd00b6010431d808713523ae4246814b0982130c0bb8bbf05660ca436f84ed053d03ce07992972e360dec23b94ff037a12cc1e085bf11d90f062c882c107f223641e043f99c06380434384808783120449b8047296e1f8c9a19535218501ae0a3893e8053003c01483f900d659fc25590c507823aba035c00f00520fe40208453037a01ac21185d9084e13b42324427884e113a1fcc2c111b10ace32c8e5a80d7052c4538ead126a3b12014c041001e021c01484d30a8216fc159806b024a06f400e960f2cfe1f743ed84ab106a46a4862870107ae1c942598e17074101ae01482b309a6021c03542b389a6003c7b982b3085e123c24e406b837a01040518937003a583c8e78a9100d645c21b7d67f09564312014c029024a003c2df836f0846020c0de87d5126e45b402394b722150dbe092845302960acc189c29d056f13b42ec42b3801e16fc15980830faa3ed491391148567003c2df808329561f547d1922707a900a6043802905f20ecc18940298082003c04385bf0052108c05183f92e76443421782471d4606f449b801d2c1e4d941b896c08053021c0a5817700820f4cae68453001e0b04189836f085e33d42ec84c10986574450e86a9056e0acc376859b00510dbe5dc88b30dcd085e16083d70e4a04d458b8b2306de2c7202dc13309a6003cc16805b0506085c04144d78a82435c7b68e5a83f707ec476449d82660a0cbaf80830956438cbaa90ea891f150423f8f6d29ee3edc7d9975f2eaa3eea240cfb1024e56f449487d4889f021c0bb896713aa) (ReplayFast.packedGroup 6 0x21c0078001029605dc229806b011e4d74592810b005e051c7fa902f0dd219d454e4147889a0bcc5de8a050bb6281a085c08702ee39cc7348e7905e619d4502408f9ee2042c047900b218a4e240968fe5038652a2047c02f089a0bcc3898bbd0fc60894423808f0c963f7a047c69b07c209dc047410b9cda39ac5ec843b0c96399a035c00100d6042c0a3900b205a2bfc7fa4147805e11341798713177a342c3f18229108e3fbc8d78b5e821739b473b96e71cd101ae0008f71010e0414035400fa52e003a074c4c50885003e229970d001e1104085407f8002401a007c14b08a6003c054842f0666069c043817700023fc480b901b203e0bcc3398b82801f114c3a5800102963dc4007806ba01e402c4d98ffa801f003c0a580011ee20074584834526a61f54035857120562ee4913406b8002406a00ec0011fe1003e0008087076d0006000801d00d6003c03f800d058a3b0203fc00d1f8660b4732400f801e2fe4000801d00d60034170911880d701ac000801d0856003404396cf08a205dc074406b8002007403f800f17f201aa03fc0b1001a109c971911080d7000400e808702ee01ac0a3816e80d701ac21e8001003a021c0bb807f08c901ae035816f803a05bc058406b803a01ac000808702ee051e217800d01d307ec4fe406b801a00740078001010e05dc03580e903f609341ea8147285210fc23240e9803a03a4006801d001e0004043817700d607ec2a88147853a28140a382791415051e3ba876f140e5a8c504407f80fe03a612683d480ff00340fd8551053a03a409883db13aa27ec27a91bf03d901ae0a38569001e000400e800d00fe09341ea806b0c621cdc4e591bb171e0a72035c00d09f213f423b8125280e03a47d6909700d643ea03fc569001a01fc5c091bb053a15143c74147801a007400081fb010e05dc0a389fc849b343c0584147801a000400e856903f6021c0bb800f08ba01fc2a891bb053a1af40f6407f801a109ca5480b0803b6064007807f0a9a0074543854708a6181c0a3983e8417175c890401d801e114c303807f003a093431982630a2a195c28984c922e210c42f2820a849b003c03f84530c0e093413185150cae09c62f0917084c7114c2ec424d80fe098c007420b80fe15342a3800127ea050c7b989e480ff01fcc0c414f950e1eec30384532b9e4b7c246858d26aa13e439b817a80ff003c03f8a8700861eec043800102ee007430384532b9e082c0a78559088626a4351983b0ea21e8c9d986a9140e27fc23884a11401082e007807f150e114c30392df0aa22f7c46e85e283b74b7c2a8817b16ad01fec0c81db08a6156415b801d010e00040bb844f056627bc105807e83b76064043800102ee00742a88143089e196426b824c83831abc31941478a2a2f8cc1d869d0c650076bf59819001e051c00e88a308a6181c0ed81c10c65098e22986070381096e22986070a2e110a0e0c51f17bd00760a3800f08a6181c000801d03825264b8d837b09122f7c3a884d10bb1070600781470002050c00e97eb0c0e114c01d95e72b9e110c351983b0ea21d5c26888eb08de534c06681c126ca191c319424d9f4a10347de4147801e181c2bf8453028e0c4c007810b88a6181c085821788a64d720a3c00f252e021c000817703f2114c10b81a7085e0ffc393824d028e049c57c424d80022d04116c1311f31085e000808702ee1964000800f252e114c3038fa3042e042e0858442842f181c39b85510c6e234c280420b826243120fcc4530c0e5c349ae81350d5e60620f6ca0514121e0450341df8d92157c2d641db8d3a147cc1d41cf8a46110a0e0c4530c0e1a8cc1d879f3031053e0a3814f05ce3ef20bec4530c0e312c40492e482f72f7c46e9570826b114c3038db5122e18ca085c4c308a6181c05b863309d6606205bcbdf0eca197c19891f4800304d400781db001a000405b817b02fa1134760810b222105f600681ce82f704d4007808702f650b414d417b865e0cac0be9298816f003c09a81db016e04d4000800d06f611dc1fc41358002003c09a817b07da00340e090f321f6268475a41c1801a070486b89ef225907060068ed313463b2a0bdc00f17f20034000813521d205be0068ec113de446209ac0b7000202c4000800d1a1e444205bc087098a02dc051813f24f200ec6758451091e2d4c6f0833b051651d205bc4c5088e003a047c569232900060b7800f0c0e114c22184b3011e02dc09a96c90002187cc168eba8003000400740b7811e05bc007860708a6110c26295cf0c3e5b2405b8e011d8a239c017919504ee05ea047c00f0c3e181c2298443096605bc0e0808f026a545c87141c38ad250c2047c1350003053c2a094f70956023caa787f90002537cb2941c1801e187c3038453088612cc262816f2216003c29d814f0262023c3ea959721c1023e226916d10aa023c28882950e8e37da0b7c00f0c0e114cae7861f010e05bc0e080432d9226a447392db08ee53dc86241c1801e187c862816f134642e20b7c00f0c0e114c22184c5218502de1268eb8803b1564c0c400f801e007405b85bf03f102de00e800f001a02dc0b785bf0382070c89b8fd50a82051c3f787fb0909070e007800d003a02dc0b785bf03823dcc04187db251a09c400684851f861c94553943b0ad25c6c7d641c1a1aa3e842a084bb1eda))) (q (ReplayFast.packedGroup 6 0x154c07c819b01a209540a991ef2ae20f2c1a782c904aa021c49241538002003c08580f901a2066c0a38001001e46546fb825f069e155c2eb8255214a0e641bf8fd302a644fa068c00f0002051c068418388a601042d08da103d20e54ab941478aae114c30380e6826b1e9c33c80c88217155c2a984530c0e04d434e983b1b3655c2073cbdf11ba08ba068c28f2329013ea2a8932801f003c2a58000803b1a44715400f803a445c00796e1009e0074007800101ce042cc14911d2142443c11480d12741042e88e802f089a42847db82292cf1039e000807f9e12039a027c01d0782003a00ec01d2dc2003a00ec04f003a427403f8147222901fe00e8ebb001e114c027801d213a0004118810a803b003c0008087030601fc9c881470faa45b4b3195e91bda37a400e94ff221a12cc2998b39218d01fe007804f0306114c000807f034e042c75e41a7800208c475e407f801e013c0c1845305060004338807f0a662c340d3810b1d3d069e338853305062c340008e9f050622ac3da81c280ff003c027818300fe0004229810b115619c47408ec32cf615cc11086e928d21f72085c03f0856042cbb2834b01f24a6c03d805504a6110c1aa8c630d4501fe0c1800f050601fc06181a71d72070e022971b0856081c5168a6b14ce078411c41a7808a114c00080870aa6042c4d48c8516e5060e027800f030614cc25a8b588307427c000909b0aa601fc852980b02fb1ba429c8a8c803b114c2a9801c821710ac95c404f801e000402784d301cf22acb7084530c260a9407388b9250e1594184827481cf5b8422994ff054a22e435188ff10360bb2027c00f00023c2445596e1221a444cc0582ac803b5564074860f1275003e000854b001e039c00e90e30216013c873410b8216439a027c04f21c1042e755908d27221f548b6814b179e3e8a00ed7eb0039039e00790e700023c24007845301ce43b445590fd021614fc124410b896612ec7d3813b014633ac80240e7800223bc027c4b50a66074a00ec00f21ce003c0008f09009e0074224404f80023c2402788ab21ca43ac374866f0e3a042c3da91bb01ce4152027c0011e12438200ec531003a43fc87b90ef096a2ce485e401d8002155c298801d1d6643e48789107005e12d44c490c8803b00042ab8531009e1ba4337801d0e3a1e72085c74118a5013e87a90fd096a2ce4866401d8aae2a7a007c001001e0074027810b034e05f44278182834f37c4602410b801e007402780330f822bfc1419625244651fc3eb97bf0fb211dc2b480eb2416509c10a872f1bb6443482f95f119ea0c3422b404f803a021c00781052142021c082800103b6231c602401d801e070c00e810b034e306c02741a78216445c0d387e32686306c93741a7979e598c0a292791f6d042e085805d08a600040438553008205040be81a707a6213c67a939f0b7e11dc3eb95e12aae13ec44e95cf13521b049aa401d806600043e082832c4a488cbdf87d508ee45b400e906120be2f3c2a995591efd007601996250fb2482ca1382150506488c3eb87d522da03aca3f856908ee5efc000801d221601045e793af1f61007622980010aa6007467a8df500825774af88141061a394435a41c3810e041485087c1207e070c0edc14f109e4ee484d41c38002231c2a9814f109e46bc9cf909f08ee33d402081412bc20f4c27d95d126aa1b0446c889d0fad069e0008041028205f4427939f08ee13ec26085bf0fae03ac06380c9014260820bec7df0b7e49ba00ec0010aa60104af881411ca210cc00e80c6829f1f7c1bb407f9156000200ec0a11781003e007801d1d7e003cbe8801d803a5fac04381051362428200ed7eb029e41dc01b83e1109e1f7cb12800100de01fcbf9400f801e3afc007801c82df1c7429f8d1e803b0074141814f2f7e3ae20a7cf0900010076000806f1d21003e00e800f2b024284085c5bf009f5efc887401d801e0004ac080f9129a2364911847f2fe5003e000803d037a021c07c86130aa605040a59375035215fc5a7849480030004006901d029e042c027801d001e000480a816f09aa3f820b7d4b11fe23ff411481372741013e027814f80020074b709018809f000480d80010216013c7f080010216051cac08ff0828f00bc9c8822912a1042e0008e6f2d920072047cd6f1ee1007600090070216023c00e410b828e114cac0814f165e2d5c45c85c703bd023e047810a829f021c04441478002021c082801d101e042e00780012029023e000880e80ff2364c2d908880d71c743378624801f003c00680012039003e397800f00d6023c00084532dc201fc30380e926ba2c9480c808702ee00bc0a3901680ff003c03f806b2dc2023c000810b1fee40ac81893910faa45b40a587128217003c03f808f009200040a58f711fe208a493187cd0f964d0c8b69391179e40b203fc72f001e01ac000814f02de00bc229810b0c0e05f41de80e92056418c5dc90011ee20a1403f410b80d6053c0a580012da640ac085903082df0004b698e74829f1cbc2e382c1118e01ac0a5845302de181c0ed814e82df000480d8001202e042e0008f7113663ff203fd60b284501ae397800f0002021c03585c702963dc403f8089011e3fc41a287d522da2f3c80b408f800239ba035c0870002003c0a5806b1cea4034815808905e63fdc584869a80d7) (q (ReplayFast.packedGroup 6 0x10bc5344027804e5a6c00080270cd604f47a94027804e19acb58910c804f0004298866b051a19b47aa8f571e72153401d80011ea219b47ab8cc7058218f405580010cd63d4c3368f572f6e3bf4217863d1e1e59ec3ed928d1e5a35741eb971d03263bac07580a3004e0e7c065428d800200fc1468f552db63d4a146c03f241e09f4a4c842d1c1e5b0a13ece0917b5097612e802a84f309e42df827d0582248c306828b9bf611549c9811b088509f6000827f1e5909e613f8ea084eb01045be42718966142a137c3c92a2a0afa09ac61905820604269874107fe1c9c99e8134849b13243858442849310acbe7420d8cda3032055c60d23c237ec14789830cf618d4396931b008202ac10642398a960a345ab8b2f0d925f3c1f495912a7508de04191692b89009e01396a92e7e0bda106d1e1037a19ec015820d057d08c625a972283e32d340f842138c020a248c6420f8d1a16f2103c99f218907ee1098cfb046d07b633386631d2d07a60008f6083c314ec0a495970faa1f6c42a928d0a1e537c90e41d5806a07520efc13714910756143857303aa02120edc4052d224ee20e9c54124e5074613f958a83872c2491141bb81e230a20d3c78b25a64ee20cdc1b3126d00c610f80312416200c0e841878b4601045db80570c05060e2298613054a196c32e851f301215941bc92748213114c94388b90c260a940a5888f256e04242e0417b8c260a4c137414d8da2032a09ad31f219901ae98e843700d503de76d8e972ebe3b1a05ac6752ce502c6ada8344810f04bcae9406d80da0534967404982664b3a002c21f0009003e1eb872504f9003620293bc8003003400780b1010e2a1c0c18049005e03dc0008c3300c61f349a180b52cf64e8409b9052800300040bd40f781ee000605a80b1010e2a1c0078001030601742a582c1118e061c1dd8b37301600340178049223e44648938533068e1ba43c78fb914d61834597845d11cd02d60588001010e2a1c05a8134830f00340078df88307003c0068ec10162021c543800108560decbc580f92f9e5b44c05836101a3226453140b5a52e2ff2043c00f001a43a406880b5009202c4007800d010e4b8c09b818303c6061ca259052830f034497181372112060e05a802f01a24ee442787d3284e0854422916d2f7e09dc97181370002152c86296fd05d1034605a80d103060124007800d02f6512c833418381a203de058800f010e078a068c00f001a43a406880b500ba003c000800d010e02242e393891ad241c2068c0010162152c05a805d001e003414884872dd243ccbea91332276272c2dc85d70eee01040d2819d094a590c67440b5801e0034760800f001a43a406880f7016a11fc0c1939f109e1f7cb3d817a8307003c006906681a30004058800f001a0344879855302820b8c69a937517f61a7cbb9877722110346007800d222203dc01d800101f202d4058855302820b8c5fd82a908ee034207bc001016a003c00680872fbe23e409a90e908fe00042a5800f001a4464833891b219502d6007800d1d8202c4007808703c60004058800f001a02d46fc86dc81a3248491140b1801e003489180b100020344214966701a202c4b6e8429001e000400697cf19fe04d488c912720ce23a486540d18002152c007800d01a2446409a84b50a662ce4006800f219503460688bfd00010346007800d224603dc00080b1001e5e2c1bd971b0d9e10ac006808701a242cc70f8e1d01f2122403d84e504620a4c4cc40d181ee0034000800f01625e2cb8d842b06f611dcb68818311b200fc0c397b701f201ec8ee82dd1596318c068853119d2066a0c3c0f70002003c058978b2e3610ac1bd84772da2060c46c86cf030e4ad407c86f500f64f7456582dd0a62155cae5812501a2066e25a961081ef003c0069123001a000400780b103060b04463842b2f9e5e2c1bd96d12e361d040ca882d01f25a0c07b91db15960fac3b08531181644ec8a287b72109060e94b80b18306003c0584183801e00348918183001e00348748087001a00040078105273211dc9cf884f0fbe05ec5b891228307003c0068183000201bc0bd418385065efc888417b801e0c120a9ce9b2dce3b6209ac00f07a90346007800d14d242b4339913a801f606409a80d1001e00040a9917081cf114c303859501cd054e22985530aae169c9fa85570a9e114c303842902f64b6a09ad819001e00042ab854f01a2181c3198d9f08a6039a068c0d1001e114c30380010886054c2d398190d82154c2a785572e02359467681350191054e3038453088618ccc0c86070a9e155cc3285df0cbd0346000854b01a1042e12f91ef1bed0346c0c800f08a6042c2d38607088600042a9855701a204d609d838081a30004007810b0aa6155c30384530886051c068865f0b76169cae7905123f61cfc0e780c90d26066c97b8371069d042ec0c80d1001e181c3198453088600042ab82710cbd0346000854b3032003c22986070002154c2ab80d10276042c1c8863282170004007855708a6181c48b800f0002034409d87f281a3003c00085570aa6114c30380d10bce069408581350c66307cc0980c8826b114c30385e72b9e060cb93838f0376083c32b855f0269051e3658cec81a3003c3038001028e18cc2ab855308a60344c09890f0191034600786070002051c319810b0aae) (ReplayFast.packedGroup 6 0x1172356d3f101611aae355854b1a1e0e3a355c6ab072a152c1ddc41d071e08cc24a95510fb2482c974822507760d82355c54b04520e3c34dd6692aa11a4609793ee8cfb00dc0178eaa8cf70a0c6b3925a8cf347645b587428cef15cc2ba91068cbb14ccad34067ab2e019c3ec465b8e2e240232cd3b90166213c85286578fbe4e4232ac45529122672327c455088a25f4126852e8c07049c01a827b0c06021231ad2f10d92314a314c6290c7d16be76789931d8d044631f84550c52042e085854b1d750236306811105ee1ccc046410b894a11549b88be908aa603428185af02ba0ed400b810b190a026c1e58445099a619431a92f11692231c3278c988c6b111422a815d0136464420d88fd04be18d2085c63f01ce556c08588fc8b5f140c25286550b5e19542528455301a2fa42d98e9f2d3614c47618721101a219442b8ec10e92517c75e46558d0612922d7c5af0c7d193e760866b270a3b0a2d7c6a317d20aecb7085ae8c8f0a0c9a18883010a5714092954c82e705cc67e46418d7645da318ce3904ee5794bd787d9088a212442086328a571154265816d0a5502463b5871d0cde1ba437780908c530ae4926809b0042015c56895bb02f116f63b181730b79189609287cf0091184e22a86d28c071f743ed8815251a0b64a9e818e8bf359fc8d596ea8bef39c4c128ecc8be70f7c200820c8bcf0a0c997838907b2108a2f0c5330bc1178e4f684228bc3115422883c88bbf00845a583fa8b9b17442ed8c0887970f2c11745cb88b21e922ddc6070c7e0aec32f86af0b751706ab387690b7b0f2c04d45bbab9218ca2d9c0271d9516be2e0865e8b5b198c33283788b575d441b0459b90aa23222cccc3b18a6169c5e545978d96067a209c8630825164e2cd97c08b1719ac5d1439daf3e0e722c4c6cf15f91616157845b24ca026caaa805702d62c7a2bfc5450ce623c2000c001123115de000890a8ae30004434456580021eaa2b1c0011ab9157e0008d328abb000461c454f800232d229ec00119ad149e0008cd28a47000466a451f8002336228dc001197914660008cb68a27000466445118002392a287c0011c9914360008f548a170004665415980020562284c0011e95141e0008f3e8a0b0004792450180023c0a27ec0011e3d13ce0008e3c89cb000465744e1800232ea26dc0011e99135e0008ee489ab000477744c980023b8a261c0011dd112c60008f228957000466844a980023302252c0011c8512760008cc2892b0004662449380023912247c0011c7d12160008c60890300047854471800238ea236c0011e0d11760008ef488af000477c444f80023bb2226c0011ea511260008f56887f00047ae443780023c9a216c0011ed5109e0008f0488470004795441780023cc2206c0011e510fe60008ef687db000477e43e980023d0a1edc0011e810f560008f1a879300047a343c180023c821dec0011dfd0ee60008f58876f000472343a180023cea1cfc0011eb50e6e0008f5e872b000479b439180023d221c7c0011df50e260008f4e870700047b3438180023d8a1bfc0011c910de60008f6486e7000479e437180023c021b7c0011e290db60008ef286d7000478c436180023c321a8c0011e1d0d3e0008f68868f0004727433f80023c42199c001199d0c4e0008cc6861b0004670430980023372182c00119510be60008cb085e7000465c42e7800232fa170c00119990b760008cde85b7000466d42c9844219ac16d41e18896078200cc30d00310b161628ac317ae12bc5e842c5858a2b042548bd2858b128c2508ac4856f1b7c1c1833c85671cdcb1042ad94aa29742508a5685530a7c5388a83095e271a14fc29d14ee12a44e2429d894612844e740f3827e03cc4ef429b8cd60a72145c1311799074eaa887db251a074a072c01f002e0312011c97513365b44281921b01ca30ac5678b8306a212c460e851b185e0ee414586ab0d1e1b3c3658c230eda30b43a688c51152008c36b8c270b8e206c5c8428bada21464289921b065e5b4423686e50d6d09e631e83df0e9214f44c64237850608da0b8c171004e09e4233427d80023cdca4c8f4884f30004b13866b0cce19b42a88f651ed23d7c22580010aa252647a196271ebe33fc7838279024a13cc27a81e12f523bc213cc0010aa233fc78390cd07fe1c9c0988b4082e305c4119c0011e3905c66bf8232804f009c0b8909a84671414bd6417180023ae4b2d8f44827b008486e40af8c7a140c29e8c18804f3ae40138279027a0a3401e9393037a1a1494982b100a21154b5685f3015e05c43fa92772822162c9a04171807a4e4c0de868525260ac402884552d5a17cc418823302e102be01e8051037a00ac94982950cce020cb2787dd042a222403991790ad202ba09ec13d2d62000433386011e1e59ec3ee888922f252042b4971b1e7104f609e80011ea609f4831975121dd04f6000813d052a4a4c7a2413d800204f47a2805105824a4c158828b21c104f63338601235a222c40b82d70442417a013ceb904f204f4013910e851700fc215917e804f1834146828b051a0144013829b08aa4a4cb56829505620aa414f8e091c0e46e410a904e85534134af287dd102a0b641ec83d720e62fa47f1429fa5260a5411082d710224d0caf2429d84421a0214dc28d1bbe2f6c870428d80023d1209eceb9004e))))) (q (q (q (ReplayFast.packedGroup 6 0x152c00188a301ee02347498ecd0ce21ba42fb91bf153902362a58e6f001e228c09d81350a9639bc0a9800f114603dc1188eab025204ec22880030116429438e866f0dd2602c0468090846322cc09d40f78276152c737800301ed054e0a9854708a2117c317843082a711449ae400f80063a442a58e6f027608c42d9967f0fba222400793311d3d003e2a58e6f0b6659fc3ee8835111231cc09d80031db2054c75486711d56003c34083d70e4a0e94bbf8e8b042a0c0c2b492d8846304ec11894db1b4a1c5c09282370106143c76c87dd0e0619c44449744846311dc911810c8277022c75f40038116000c75f410b88aa461401082a301365a5412d400380063b04c0384a481730084072811328c5000e0018ebb094a11549df82850276009c29980b91d7a198c22584a5028a024c0858ec30e3a1d2437482310b361e52085c4a500ae02e40858ebd0cc63214160841d0276009c3008455012a5a6c43f855705d639bc13b92571d3d0a168c384a4817302e4252413b80063aec25291912d7e000c0858b210276184c1428ba1237e4e6a142cec31d82303c75e413b88aa1194160841d012a4644b5f82af24ca102c04d801714f61844ae492f0821b123475540038006129205ccb210215000e2a580b91cde34d42d9862508a20a8c8c2809b004205140b68e5b08ca000c987854d1d85000e25d885d10ce1fb43ef810d2c5a0da4001956504d9042e0598eaa817302cc0c18eaa811b010c2cc863481170234252940b02160474252845501720234306828f1bf6096c59a959b0e22556ca0a808b28da1a2cc3381170dbe32744bb88311615022e252808d23c20ad474880b9050a022c0858e6f02760ca46538ca50be632520c3c74914c104ee046828f2b3612940c38eab0216183412d80b901160acc88d82bf0276163c2d0868726aa2e5497185b2857f042c2a28e6e85670234147959b094a061c755810b1cde115405c82bf027614dc15942bf811a0a3cacd84a5030e3aac6fd8369021639bc306825b0172163c2d093550d0e16cc72d8b952b6a487c18b413b811a0a3c30684a508aa02e409d82b38c9616ca05cc08d0c7a02e42f78564850b023404594191bf504f6305825a811b02340858e6f08e217bc7458455027a3a4408e90630cd6095473e83d704fe0a14188974a850b1154231846514b628843d781fa8117042c737808d08a20c6c23885ef0c1a17f412d85b3096604f47488e7d01164a54746408b8e4209fc045413b821639bc12d86390966196a085c08d027611c4085863d0aca02e2085c13b011a11c4242810b068e07fe11c80aa821704ec287848f0a960edc046847102161dac3a4828f23c237ec4e583c303fe3a4415f827f07b247045e441ff890e0fda09dc5ef02761a0c2d9413b8276152c65584d317d2042c75588db03fe3b5472f847f059907fe01b865c827711540ae83b502765b04051963301360bd400b80570786321433f408d83fe0234528811c83ff023408e81ff011a4fcc08e41ff8b8e15da046ce9f094a1154046813d827a4612046c4471d56042c73781310bde11541428035038a3a4404287dd0fb62054946808d0592328c6528ed31db207fca078ee10c1a042c1598e6e8593023401a84471d56042c737828502623a4404287db251a1f7440a83d70bde11541648c99193a3b3c276860d0567172c2d985512852162415945cb826214dc2fc971d0e2e251472d408d806a111c755810b1cde0a140988e91010a1f7440a83d70bde172c1648c99193a183404685fd061e0ffc1888143162d172e2238eab021639bc1428e9107ae071412a85ef194632940ff85ca8bdf293c05c45cb811a0ffc1888b8889db02e476c850308aa1b4c1ff8edb06221d245e44447882221621bfc1371d3d0bc61788084862302e4188854b1cde0474748837f07be133433686751db10dfe188854b1cde3a4405c811d1db60dfc7704311817204742238347223613b4737810b23225a6c3418eab266e14c42d983b5096a0c42276c0b9088e3b84748811d1db60dfe335837f0e4e296a223c0b9023a3a442238e6f07be13b476c8675099913b674884471cde0f7c33684cd87fe296a223c27701720474748810b10b2143c336810b1d560edc10885530b66356c247437f83020ffa167d2231d55022e2a181330116138a088c5a7234902e608e8607059e18cc05c8110859f0474088854b0c3e228c74886070e2e111c1678703028502e630380b930310b3e1bf83470cea0b3a223c1110a9639bc30f864d11461c9c9904311806e235cad342bd8aa21cdc3184111894a044408e907c84b71154221414793365b444ba411d894a3a4408e83111b3a34d42e58e6f08aa603475584651a1e16cc6468c890c0e0aec31f861f057a096c320833d012e051c00f80170286534a188ce91023a39bc2528455301a3aac18884471a1e16ca223ce91023a129422a846508c64d747378e910c1a111c07486af05ee13b41ff864d0bde2912188c4550c520476252868302163aac2a5811d1d8a5fd4862411d8d063ae40858eab006e5a6c298847f096a587cad28717024a235c0ae83b5003e492c08e8445099e133417e8c8522ed08961128229207d09c6355854b08a20c441c784a502665b3c1ca803704e24bba188c6ab094a1acc228839509521254188971a8d67152c68797bf1612) (ReplayFast.packedGroup 6 0x29625a802f0a66077c2114091814a0e4421180ab026e02441ca843b06c1024609b800309b614240558091096a03cc2f080dd01821f6c8d484e306c20e3c38b829b16ae08ca06ec00309b6142406e80ab014a155c11c8255044a162c11940f38a120374055929d000603043ed928d071e1e2c1dd40c1aaa25fdc1b640ab81ba14240528091096a000c01784d309b618340f8828f2b3602ac28c840d03fe619c2b185e1165502ae147860d23be0a54acd89830e2e12d40178137018202ac11c80f330ce1784b0d40f3896a146c46f83048157139405540dd8712000c04884230a6a12d40178988818309fca0b40a78e2e09dc1d184de814b1424543800309b61424048844b096a00bc29983952772076c5bc884f0bfe1c5c3ef8b3c8123142404883c90a960e3c09992e302aa0e52048c00307921aac1c8408b834e432201cc47702dd000e00184a480535ab42b391648037028c04b809b2d82005c02b82fd0786534c46a401988265bea007c4292d8d001e25a865c8007006c01c80291d5604ec74f8eb90032003c00192db008615a42108213085222040f69639000e3aea014c01b00723ae4014803701160244042813311ae04dc0528e6e8123101400780030fba1f5444497751d2a4cc4862408b806e00a400d8eb9001e022c76890c9026e0bc201cd8071d8100b615c84550136057450e401b8d06006a014c003011616fc46c8e988037601c00d8455001e000c73780290aa2184c1ff8551005a3aac001808b0cfa00e47548edd1d363b8411a867307fa396c2ff80e88073000c04580391d32422485286010cca0ff201cc0030e4e022c01c81871dbd00e63338a5a805b003c001808b1da23a548628ed3223619f4300866707f900a6c03801b0032003c001808b005a096c27d84f9024a1c5c0148ed11d2a08dc7694029803213ec01497b11cb500a609285ff1cde3aac202808b097a00a433e85bf010a1f543ed9789251a0242016ce6f300e006c25984c51cb600e40148e6f300e006c755808b0cfa049c2df80850fb64a340168091ae7a3aa2016ce6f024e0782014ceab080a000c0458e9921123a6c33e81270c02112ca3387188037022c75f802902321a0c7378e5b1d3e0244c0395bd0fb64a343ee8889024e5cf400d402988aa316c0a584c525a2029c0148119005a11542628019001e000c6378d7b25b6028c93c97a9022253ac23a402d98b639bc22a80e90bfe131400c800f0006022c060888b0fbe5894041802d024a04c41d992f107a613fc63b9453022103063138569172e0a4c51840a79cde000c0458e99219209fc1eb813101e500a600180291d3607b43328429093500a633386730ce23b8476c855125c9006e00c800f00063a5476991790ad22e5c20f8e850852075476740198032043400d808b1d7e0a0cb784007800e5dd200cc0190b660dfc01440a598ee1b62014c08b1d7e006c14180190b6611dc01480850fb646a49ea8039801e3aea014c029003216cc00780071d76180423b844b29f100a600c8ec08037006423b800f0006022c74a8e991d361804225801b0b66000c4668003001e3a54a7c80070159003625a844b0c02101401b800d2eea10e43ef8845010a188c20c401b88ee000c0458e9900323a6c300800f1d2a1234755840509e611546bd8c6f273e2114bc48e5b0e5603a200cc477014a029c00c848d1cde00e40144019814e12340528e6f007211dc007801b003216bc33880c113263ae2060ce6f0072006c0078ec50a8223b459f94c28033029405384a5001e000c04598090ab2030464880188183003c05280a71cde60242ac847700721294001808b1326322400c40a7807211dc16740a59156003c252921108b608bc4214029801e000c01440398006022c13b80390a223a6493f827b1d1100e613b800305060a1cbc884f280533a544c98e928037003c0458ed113263b2200cd6dd08aa53fc15c846f114205ec00d8028801f000c09d88d90a9639bc007803908523aac00c808d1a6a124a00cc00f007210a47558091244611dc07b813b16e21f6c94687dd106a4d4c2b487c10cfa11440948019097e1c0ca6d85ff0e2e08dc92d8673014a176477040a588ee152c73794db0a8e396c0458735014a3a2c73e975b116d02962a58e6f08ee536c38b85471cb61144001808b0082279c75483d72eb20e940a28303250606f496a87590586091406b81ac8033152c7378129001e00e42148eab0122488c23b80f702762dc43ed928d0fba20549a985690f82343c2a58e6f027611442d98c89191a3a0c0608ecd0a9a1d5400c8953014a0374920810106ba1ee2052c75527d64f2c29485e5238e029a00cccf5003e028405280e122ba14940fb80190d5103062bf9623003e0302094c54b1cde003c01c84291d560244911847701ee04ec5b887dd106a055c9a58369011a16cc750852b05023b3207bc54b1cde0494099864d1b4a1f3c249409180063a42046c13327dd00e622896170276152c7378003007213cc1a396272ebe124a01cc54b1cde589c01c85b32cfe1f744448ec30276152c73780031e5e5d7c74d40398d7e152c737962702763b0c01c8eab2bca1f6c8d4808d026611fca86408d8a9639bcb13813b00063a4c33983df099900e6007808d1912323401c408d801e04ec2a58e6f00065d7c6378d7b0071003e0a9800f0276)) (q (ReplayFast.packedGroup 6 0x154423340118022500a079c0832c221f7425a8889073e10fc8bc83c081df2ba457385cf15d502b61178c0a815708d41c440a981520e3c02ac5530a9601541988337028203e499381a9040224dc0bf40a9815202b42088055126e03cc100820908fe5efc13b932705d202aa054c0ad0822015449b80f704024c9c1b8949b015102b607780f7006e11fc00080ad0792152c1c740f786620cb419c8337089a10bc47d40ef81de0004079c03b00aa0cc41968339066e0fb407c942b160213f4a3b835081df0154198832d06720cdca5492e30aea0fb41a880f91601037602492e281a7049c09884d6815711740e18456815311744078456814b10bc198832d067204e2044c331064a0cb419c833716d201ea02fc4570a960e8200ac4db072a017c0018d3501520f241c882bd07120054334838f0aa6084200ac3c90722136c1c48749002a0d84a00884f0fbe0a2c211405f872a136c02e808900160af402f409fa7e6002c26d83911702017e1e48aa10711005614885b9139661aa005c009051a002c5fc85088017005400584db0a960e3c96f84230ad20a240988266802b002c26d8a7908a2151c25f80030b8e152c02f80150166115c240809f0fb2482c97482150c3209d204fd26f0512103202fc02f2dce08a432384570f9a4ba200ac5c711b21572005c01500be002404f80a50a8e1f9400540a58a1a0c4c3f0844c813f017c00484db0c02027c22684692dba11241a886650155027e2a387e50721017e00480151a6a1052025c6010cf50056228854b0012136c00192951a6a119422484fd07da19b41ef80f1139a296cafc830680172fe40f44009893a136c001800b001200bc2f180908013002405280910096152c02f80090122029400a804b0266027c85284b108d24b8c1ea409f872202440528015013e02cc06e409f81225b74059839480970cfc1dc83c12dba02cc1d04015814a0244001802f09b61994b1c90c509b60244001802f0cca58e400480a50096027caa781330fba1f6c44491a92522543446c84770ad202cc00a8373172e418a00ac015090210a420f409f8a96017e088845d06e25b742db404b89b60244332871d0c021674001400b89b602443e3809109b629e40048091014a002c2bd80b30782152cb28845c801702940488003005e136c077954f0fba222402f800b042615bc02f80ef005e553c3ed91a90fb2482c099854103a64ba4986812303be48641d682190446012c25c887480bf144c16e82e108d20bca005c003014a0024077809109b6048c3008287005e03bcaa787dd1112017c402800b063a0c5410c81b507c647cc0e6400b81de04cc00583ad03a5017e39185790c55002e017954f0fb64a343ec920b0fba20140998287013e002c02f822307c620fc41e87ff0a82063406980f30e3612e4b0d40f3aa9e1f542048133050e03cc48a961281e70a1c21a84b70f7a06dc0e3886b0e464ec2077c0ed07360ef41dc83a108525f3a076c54b08da0dc423484568017002c060822306820732060d5b107c5027e1a480ed15bd002605284db01221804001802f27220a0c333925924b61f743ec871d11122054402920b0c4e027c00494f1249e59d453c821f05ae0a6407b80c1039a002c02f80f127221f7440a86672cea087c3ec920b005e017c1a4828305ae0a643008805249e027c92d871d24b20f9441f80ef0ffd03060178341018203cc3e240f78a160c342708469066503061a083e5107e2074b5c40098122136c33382830c02000c9c887dd1112189c017925b0e3a4964052854f001215b42b580dd0cce180492c80c081bb0cfc1b5906308d21202060c417002b5b74206400989b6029400180910c02199c92c800902460432004c09100064e443ea84db0c02030425b80a50506199c92c87dd0fda0be440a809f0fb2482c017925b002a04cc1e883dd01ba0b1c07b81b901e61ffc3fb8119001204a441783e7021e0562094c13303a5046625b8407005e017c3de818908d6584a06ec2830cce4e443ee88150c0222243138891005e496c391941701ba21bc2c1847d2439037643b88c101b9005604880032722136c14186670fba205404f86011112189c3ec8849112200bc92d8723002a0eac1d794170c924ee41d8409f852e086c16b40158122136c3338003005e0a0c300925b018204a4052925927221f7417c88890c4e1f649058891102a06e409a883f107621ec46080dd058e0054004809f00be0d243ff401589b6024405280030506199c017860124b64e443ee88151122222431381351076230441f887b01ba0b1c92c840705f21f6490580150232013209ac4db01221804333800324b24e4414187d9241600bc92d871d07ca0d2411380648253029426d80910c02199c001925927220a0c3ee88890c4e1f649058891102a00bc92d871d118621e441e80dd07ca0b1c08cc34900c9030626d80a50006024414186010cce49649c887dd05f2222431387d91092482c4488815005e496c38e871b0e461f24344885310d621bc462887d01ba0a6414b93b90182160c025932f268e0d243df40f7858e03da088c33f0a960db2086d0c50a960fe207bc3dd0f7e03ce076966e81bb199c30082d92f4e0b5a060c02f0f9221ac41d886f0b0608a4a0b932f00be0a6414b83492ec20f92052c091014a000a055c2872ada1f7444487990c4d) (q (ReplayFast.packedGroup 6 0xf241ca84b50a6600dcad381370845002e31e8001001601349cc848d0029013600581410aa6152c2e38001009a010c3dd942d160e4a5c24683d30dde09540878002809b18f40008233009a0e52005c63d0002002c0019297072a0054119804da8ee078c1b0400b8c7a000402e800b009a19ac119809f002901361c783c901e2017403c89cc8003000402692972da6000c02a800b09b61424029805f072203c4331810d079201e6afc8de124f228140a484c280bf0e3c029c0010a12014c20e804d00aa136cb698553092a0e445b98a7906c10156284805300020134b6981090465014e000804d25be15a494b96d300060a0c9c887dd0fb2222490583910ce24bac316838f0e2e154c582400985060fd2000c39500be0e54160804d0012014c000855302820b8c07c805526ea12ac03f8081292a5aac07293268003014c00480010097033c8b840018096014c004804d015202bc06780010706109c21f842d02a619cc0794001819e02bc054805d058200040b880f300f21404227834f046a0e7a03cc0a9015e033c160805d000205c407680a50206515407b803b2e065c0403c86f920da0392081c2df01ef091c2d540f3a4f2308458a8b5308e6597c07a899a81db180401b837106f20ff420b40cf885e0e42057c0a908ce10bc0f4837107720e041bc85ad015d02a607b83908097014c026804b0a8e114424c404b801201343978547097e00dc0f483810cce012a029c009009a16fc1608003244611dc02984530a124664054814b071e4d7469a84c301560f22054c453009a00242a9814109f6578435c83910982154c2a595c706c2010467a855f0e6a164c2f4865e80a7000c2df926f0fba22243ea922308f6120c23b947f080a002c26d80530152154c0a080cf01da578438b95c50a4e14f41cf97a1089d03b62a9955908ee038e2df9222815300dc20283bd0a020d14584844b0c02199c3ea922324b60c6423b871701135ea47b8405389b6002c00180f103020b040299279278204fc58a826f28321d144de89d30c862732029c3c901e214ecb8f84c2809b0004146400980020e54004850d020a04ea004c3950012171c02680a9020a014c02f807f0e2e142401b867105062dd2040c55326ea050407c81a9077e0e9c2a5803b081e48dc0bf873b26ca02840eb81aa80ff154c9ba814101f206a41df83a70a9600ecaf097392fc648dc0bf843d0e760cec05080e3063e5e6ca4a405f820a08ca029c1050a025b9c22e404d872a00240018105009a117428091af0cae213a026c003020a171c2a585530282014c1cf805f009a0d3a02fc141020a1414067836f0082147c29185530a9616fcaf292230fb211dc90595e109f65ec49a3873526aa432422784ad094606fc096863b16a9014e00191af029e213a026c69f02f900260008009072a041427e85050c0a13240a588d909b210da007c0030cfa03c4150400980125b9c1ca40098012000c01d850728ee00dc1b785bf0102488c3ee87d90fb611dc40a8849251a0f842b4800f042a02043ed928d0fba20d4000850d21924b5409883d7060620cc1d283690e2e4f04a6d844f2e7a0e7a007c47700021434a07834f0aa25ec4864844f0d025cf4bac866b073e051441c838280134bac3e69343001207448644009a5d61f349a1939080030004026854b00a6002403f800e80a70004026850900de0e5402680f900025f7c01d805d0a12152c215837b032a5b2408c97cf08ee0d2cc058697020602242d68146809b14241c7800f009a000421596c909a6014c1bd849100bd02262b884d5006a0a1c483405f8266136c1c881d506c208fc044820500f50136000800f000600241c795510fb646a40c183c92c56108a007c0010a920e540598001801e0e54079800f0a120134000800311b2253a000c395071e23640548361046611fc07c803b09a615eca8c95d3109a049409b800111123434b908c6327be057c0ad8e53231206c42ab90cc809b03cc007850911b20134bdf8456809b003c28488d909a6013448281610722000451c8394809b03cc007850911b2000c33e803908fe017c3cd840c807300e409b9223081900e604287d90fb621248d493b927aa017a007c50901e603b40018009071e08cc229828327221f743ed88892352013400788e10721003e1c883890072003a026d3910fb646a43ec920b050600bc338932f04524d1c8db834900c60eac2f3854b0ed60f24173849d096a14cc02683a92dfd03b607984d306f65c6c23b856901da1c7429f813908ba2c249ef88872352158c273413986f65c6c215854b01f201ecb68823323ba19cc4cd40ed87125c6c2b4837b0856010c20880f309a604e422e8b0902b203b4baa84270ac6099a0acc04308560dec09c83bd0a660ef425a8b0906f611dc26985632c2104e62a580f92f6e155c03d93dd2da2354c56540f38466343c07980030012554407887d924164d1c1ca96e1072103ce687839506f65c6c0ac90c90ad2122423b854102660a0cb3f88ed0fba12cc44494ff027203cc16d830905fd05662b4848908ee1504099827f154e264c47685230a3e0e7c25982fe82ab08cc1c483c9124e108a0a9c42d07b608d426a413badce13f209cc28322f104d6152930b250d046629885e108c1044601a839c821f2b6c1148232821b2734331866b0a12027c11940f7885e) (ReplayFast.packedGroup 6 0x344c69b8d3116ba34e206dc001015e008403c8b2108aa02542e1805f08ca155c160841d00720354052965b01b603dc29682a3041e09b404d82eb0b82044c1e7887f0f5a2abc5558aa9156205443108e3481ef53bc00040db800202bc01080791642115404a85c300be11942ab82c1083a5afc01c80d5014a029c151820f01da170433c80f705da0f3c43f87af01b636a47138d311c1247f470c40f7802e007c61a8d530f6503b6000965b0b0214b41764079800201e402f845501aa596c07681810a5a04041f9939a81db017c05280550157155c06740798072029407680a500f202ac07b912281570004b2d8003014a017cb5f80ab00aa03c446781031a1e3422081c44b21ce438430084b528ce554205cc109205902ae000815d039101e6000805f08aa035405380952cb64994157809b081602ac43f8585273a01e4ad791e7017103b6082911680bf000401c805f08aa4994010813481271564067405f80be000401c845508ca024c5bd855881270004b2d845501aa11942c08c5b0a5a4f04176825f05dd017e00080931642029c01c8767014a03b402f8c5b01a6040c08241098166402a082c0b321c5040e0698d5901ef02cc87440d38002596c0019117203603c462a912280bf000407680d3014a00e4053876701262c84b2d800301ee017c08185592c06439c082902d1a1e44aa082c749182e2b9202fc001007203b40698329014a029c3b380931642017a07bc001007203b40698329014a029c3b380931642041402fc6d90002596c001855900be03c42a280f715ca1dd43be8ae306be2b22082c0010072115433281030ab22a2c4e6899d094e2a02081c00106521b6207bc18101e215142ac8ae081db0004076809281e7464400040ed9642029489280e7816643aa069c001014e02ac22a80d5012a0cf46ff800108aa035404a80a701560cf40698b7b1a45034e000845501a60356000805702d2025a069c001014e02ac22a80951f3e0cf400086df0dca024c59080a700721d9c052965b000603c42a280d301aa386c0598dc481ab1d246fc40d395e62b6457a8ae50f022f2c57b40ab8582231a049c00108aa4efc055809301a60354089800105462ffa06dc0db15e22af42e98aec81b7036c55d85cf157d036e2e885db15dd0356000919108aa03a4052965b0d7234449b08b4481a700040ae803908aa15642324093800211548c2800102ba00e422a80952cb6024c62c80cf0ab227ac07440cfad36000205ac0b50cd219bc81b40b5a066199481840ab8002057401c84552cb602ac8c8846508364b7c2ac40afa30e0002055c859000102a600084cf0279029e0008455055605ac04d40a594a2000204fc137005e3812048cbb120ee47348374081a0fe020433b9082810341dc2b9905c80f301e4000407f80020a8c1724079855e0bb202fd011016640da02ad0070166406a029c4af1505013624f8ab680970004265825b02da11649f1852f0c9e15341e392fc8073000422c92c48047055c0004015b00e0002005c9e700030054005800107222a1c1ca80230006012c146805300720e3a025c00100160e4454383950952005422986072b9e03a42618423025a52a42b486330e721764400908b098d008e00a800b0095005600580010c3200541468391012209f4217803708fe008c1c7804d260e0e741e4404d8712000400a828d00460e3c0058619012209f4a1d87210845008e00583910002186400a828d012209f42a587eb2f6e055200ac02300020e5415e800100460054119804d071e0e5426d83890cda0f7c5fc83c904f20ffc11a820d178e49e4261404d8002002c1c88023002a08cc26d83950952152c2a98141079215541c487490a7219b44c386308047002c0008a870721002e00584db009a3c240118055072a0b0422980010c0e573c02687bb25be163420e935526e10156229804d26ba114c000804d0c0e03a401185c7164a34d402a80e725bd01560bb83d507d2259c33a86e9170d008e0118453009a55fc02a8023009a017c00084530c0e03a403c80d3242d01e600084530c0e03a47b883f9025a10ec325836c80bf000c22980010c0e03a401b82bd303214c402f845d07f211b458480b480bf03c4069872717d901560118453009a55fc02a8023009a114c000860701d210441c783c9098607e411982bd0155015601180010882013600584db009a0e5402a828d009a171c23f805300be0e3a029c00108fe4e7c42591a900a5017e00080370c0e114c2a588ab07920e2448b942517c9015614684530002181cae7804d00aa152c01c800301aa22ac0aa403988fe000430384530f62060401b805f0e2e18dc13b803880bf152c01b8b790a660f2202ac28d000211fc9cf884b23520e3c029c5410266023427382770e2e55ca026c28d0002008c30384532d92000c02687b100a60f242998055046622aca58838906c223a42114055800201542b485a312960d8202ac0010c0e4b6c8ca863308ee029a029c0232d92000c000838f0776048c1eb8422809b000c000854b11460e3c1dd80db0711008e26d800b8002186431e800b00460134146809104e20dec603847706c20e3c08883c8809b008c0058001051a0e3c1ca813304e211fc01b950f0791008e005863d0b8e000430c804d051a0244124842b01f2602c1c48669004501362a5800b051a)))) (q (q (ReplayFast.packedGroup 6 0x2e5c07689091406172486740698866475c96a404b8002012c0528b9708ee033cb8d800308aa02f480c80690aa2443406d911480d3011404a8b970186156427484f1088601a405740bd8002012c0528015019e011422a855701861b4c10580010022155c22a819d1046177c04b404b8176029400a8b9701da11dc06785310a06152c69a804b0a9a02f402d81031ee212ec584961080b700441ff86eb00b5029600880a5213e00040088455019e04042ab854d2e36095400a8105054e10cc052804325b65a1c5668323020e124424486df0aa235ec6cc8b43115a096a083c00101ca0314bb7809682030044b8d8255002a0414080980b054d040605280bb8022427a052c01101765c6c12a8015020a033c15380a50c1a0bdc3d49864814b0044b8d8255000630cc05d8101002a033c08282a73016155c052901a820b0004bcc85c300b24592080c01101765c6c0018c3304aa00040c0800308aa03c44dc80d902020d941cc40bb80220004b8d80031866095422a9063020a406407889b901b2040496f92db01760d5c8868133039504160008015223e033c22a854b0aae1b4c88a8a272241040e081854b0aa644a2081d0230a8e40aa07dc0111afd03b6000921b1b3a5b42073c4ad094e2e6206ec0112075034e1b289f88053000422a8028817f000402c820322c9025619680948173004488e8283213d013655a804d157102d600089630796026a059c33b066a05e2052c6711441023e000860f020d01a6008832912ee01a4047409580220c8412c974e811f1b8c37082a7181638c203fd319000101e600095bb013901be0008011241e00fc02896c32e360dec19c807522fe076405f405780222c247f740559b464b52008c00114a2004201cc5452f390046069801100aa00e400082c1118e115404a810900de36dc07d9410807300041608011118e115404a810901a6152c00a806f00aa36dca08965b000600bc01c80570232023c8f589f108620214be787db00fe46a403c80a5101a039a047c00100220fc4125939a80f3081c03c407f8002596c001802f022205d4876405780aa034c008806f0072015c120807e80af02ac047830b00ad023e000845502120b0446380951b6e504202bc04107e208f4479836680ab000422a801102120b04463854b133a015404a92f70002010c22a91850216185c30a801f088a02e202ac0010022010c22a83290546461404d801f00aa2b5cb4d4055800222c4008c00100222c8422a80950072596c15191850136015c02a80f702f20f145ff82570205015600080110216185430b844508aa461402b8017003e0a8c04d808f00aa025459080150b860b0420e8f770b7a602c80f80b508ca03b428e80b31a6202e69d9978d029a4b6a059c6e918a261ac3228bea811f015400a901c80ab000422a82a30136042c30b9185008e0084b2d8003005e00e498687cd268649bc13b837504d9004606980b300020044b5f90e100aa000401c80112d7e01b406980012cb6000caa887db251a00e47d192e71eee0412008c0d3002202cc87080e70002596c001808f2aa2401a047c0390fb646a4047930f1f45023e01c808e8023034c05980391f46000422a92f901a6004469a80012cb6000c017911b274602e2008c01101ba14c429d981920210376000965b000600bc803812701e24e2a008c601200e0004b2d8003005e0042069c0d301ba152c88b40dd8002034c09c965b000600bc09a87d92416406c093911701ba074c9868145152d04d600081392cb6000c017967720350376069910f1a6a445a069c0152246000428180d308aa439c590911d01ba406c08480ab045e44943a4980b30d50376000965b01a6439c590911d08aa04e4001812701e214ec0a487d103a6443c96f924926ba46ec0fd40d380723edc0008455012a034c06e82c10b5204d46ce8173067a1a64370834d1c1d04d66f980010546000422a82c10b52034c04a809b248e000422a809b2cb605140018103042a1194298901b024e5142069c0dd221e000409d876b026a11541918327007234d423280f7128208bc04d801f002e0abc069836506ba02b427a84f129a504ee000813508aa00e4b2d800302764d7469a846520723f5c8a1853101e25c7a09dc0dd221d04d600080dd0d06443a08cc553028256a206ec03901ba000409c813507d60fc4097854b058216a422a8119012a386ca08413980723eda09ac001025e12ec2a582c10b52596c001802f08aa042404a81191c364ee423f95a72b564bdc422837d0a621fb40d790c9028a0e149da41198002596c001802f000d00460938010822302cc87d410f808e5652086d75d0001042600084551769040e00084550072040a083c6a304b5040e8b282ed0136015c0f540f7864e535206dc02f073902be24581fc814f60bc0c640a58166438203cc0b32175017e01780852aa20fba01cc001300e01e405780210072000403c80db01ee029c02f96bf1642029408181332222443453c905e820704cc88740a78002115406a82c1083a029c30d810681ef000422a809501aa017cb5f82c100f21074232855701b603dc052816681ef20c443f40db800201e406d80af0042596c00180f10073000402f845508ca155c160841d16425afc01c80d5014a029c04a965b00060a8c10785c101ee21fc19e82ed06c619e43d940f79a56) (q (ReplayFast.packedGroup 6 0x16d40b9816b04f6071404a801b0026348cadb842f2032244ca848125036624dc34281f303a9006e0049007002705ec2a982e3017e075c9ba4011947a51fa004c045001200c4001804b012a00bc0088013045230cc2d285910b4603c400d848d008637a46f6911d01724d54b1290c708861f743ed83d7026217fc444928d030a064a00dc01b008a00440188003002608a4886401b808a00440188003002608a4004812307ae431a009c01b091a012c20d8477001200c400180af0026013200dc011001200c4001802f008a012c2b480bb02be058411581f10b46056c00d80af007e04cc2a0812303a62a9c3ee87d90fb60eb4444920b235201ac060930c8037012c2b48031000600240088045017607c42d1815b0036030c3178da5039a228c092826701d9006e078802f0a76006c05781ad054205240a2927902c5006e29d8133154e06b2008c0090062000c017894700360044057403f800600bcaa781db02b9006e00d8011001200c4001804b25d21f349a1803f0b4601ba01fc48d008a00c4025810903fa00fc2a891bb129206aa037c00303b6056a00dc0450176004600880090062000c246801b0c5e3694a9b812501ad006e00d8011001200c4001802f0302012c04a806f01d601943e6934303a2589423c94e9219212342c6859f03b901be00d8011091a010c0258095251e54a4037858d0b3e047c0eed35528a617c208fc04300120604025809506760ca43c380cb003e0752037c045006201bc0848009000616fc09c80f1156501be00d8011091a010c00480310006012c2d181bd00de4a3c06b81270459035e2df802f2cd20212037c04b0b221694246804300120604018809501ae0ca41909355117a110a00dc011091a010c02581fd003618ec41b81dd2c11006e00881fd00de006c070848d008600c40018da5024a16fc37f811e83fb012c04a806f0886158400d848d008a2654a7394db092d01be25f88708037123402580950d7a536c0ef4011809600442d180090062000c01785690036417c13d80f100de0744861401b801200c434d8002802300440048031000600bc97487cd2686553c88740118062000c9c887d924164ba4004400b8022002a000c01b000107ee36c800083f3184c00041f78b8200020f8c011044907b62de800083d7180c00041e984b600020f3c655000100b600080110059078e3818000823b004408e41e18b7600020efc99d0001076e008837683b3004448841d7802252520eac9410001073600888d883970e1c00041c9903200020e3c0110e4d06fe00881e68373004418341b780225be20dac011183d06c64118000835f0ed400041ad802242220d5c011214906a6bfd8000834f15f400041a58022315a06cc0d90001067eb198000832b5ab4000418d8bf600020c4cd570001061e926800083074d2c000417fa82200020bed357000105ee62f800082f34cdc00041778d8a00020bad6b1000105ce949800082e3210c000416f8f9e00020b6d247000105ae9c9800081330264000409d813a00020b4c0111f21016602c800082cb116c000416380223e320b0c0111af1057e0088d7c82bb0044855415b802242820acc0112161055e0088ff482ab00446c841538022363a0a8c0111b09053e00890ac829b00447f9414b856200020a3c2b90001050600883fe827b0044200413b80220fea09cc011052504d615a80008233004484641118022094a085c01104a1014602880008213004412a41058022410a081c011208d026e04d8000812f025c00040e7a2ca000206dc16d000103460b18000817b059400040a588b2000204ac455000101be3ee95630fb1013600880db213901165908000801300c40048002807f2b6c36185b1009a039c04a8b9a8063000422a8051085600fc03b970d00dd002600080a500122c8402e804b00f201142d18c33006101e63418000808b0004022969a80c7018c24f84a31391018e53e84ad138d0116000804b00ba00c41148c33008a018c20d85a50a9611544ce8557237602d40cf912118161e340d281a30ce60a7c4a1913114e2137454240638002152c22a804b2b6610842ab8597237602d44b0912080630004008854b08aa2674025803100c6285405f91dd239203444e14063800200442a58455133a012c20d8079017e47748e4825906b60a7c15682d1150100c6000854b08aa267402580310836018c03cca19142e127c25184a1143626e451185571739018e00880bf267e47748e482c48063004450a933f14590026052804b0ad200242d18b0924de00c43ec4009a036002405293910fb22c240258569006300c47f04009adba00240529019000200449c887d924161f744448619161200bc025856908aa19c48db82292e2a0a5403185ff008e096c4f381bd00f100260258569014a002480e40a5817a040400084552dc2012c15d91f5014902f600880bd1fe104060088ff0817b004402580bd02021654850410180022fa4008854b01da012c8dd909d0002004422a854b016a42943a4986b213d03b600890a2817b004485180010d0600042a58455009615a494e80bc8187004484e40bd8022429405a80af2522220484e866512aa5dd2057c011213502962a588ab016a1984000409589462e7a034d32b0001012ea2b8011009602948af8015020a01145cb80692e360a9c05f91c9054e) (ReplayFast.packedGroup 6 0xc6044809500ba00c42a88737176602944004031819e00c405dc4eb003500c602e81cb0a8e07e403c81411816006c6ff8030814b161c6cc40898dc60224047c09500ba2002044c6e30d4a182401881e8810f34d4022901680f701141a287dd11122c2433397670e2e180491184770faa1014bc4808880c701144074061808a070a029c1b10279013e02e8095032a551404b404b8362012a022c079003100b604a8045042e08ba00cc019005a152c02881af00de025405580b5009e014c013911080a7152c00c80ab005a01440d78095012e014c29f80090076030c03980bf003612cc01b95a7024a2a4447586950d1a06a46d04053a23614cc23f8a4b1f7500b600c81810191006600c910f0032017404a808f010e014408c809701a237cc03080d300a600b403d406180a206bc0318691014a052401e806080c7152c00c8df3012a01440ca803700ba0164031812f02fe0524003815904f641d2031c051035e018c052408788fe021a047c47f006e106442591a92b86021c00c854b00a206bc7e4821d2df5021e071800e80c7025405e805900ba01440a481af1a0205fa027c607011e02ea016c0ff00d10066031804f001e01440d7802d08fe152c00c8169010e041200cc063009e003c02881af005a11fc00c821d2ba5018e04a804f001e014404b80d1023201740a480fb00d1018602881af012a065423f805d018601cc05f837d02fe04bc67b4019805a01440d7821d005a006483180d3021d014e07780ed02d9013e3fe802d9bbe0164094800f0506488c09a93910fb2482c019805d012a2a54016804f01d64bdc03080470329013e02080950a96077c23b80630aae052c0108047009e018414e80528297065404b81970f4d04d6094800f27221f6442491af221904a608c8027028e4442087c03b0186000a016c181019201e400797bf28fe5f3c534874114da00b430e91390cda44da064c0c9001e043c004874f01e5043e00d84b30c1a00cc2ad8079019e14c4087827704f618dc38b8b7920bd043e04a80ab016a05c403c860d00b25794a3f87d90ad2482c17b869d0b4e414439f85c5039e1b040d7810f0be902f609a80bd0135049e29f8b788193152c0078b09244634d423f901480bb033c02e80790aa20cac2a386a10eca0c8409e86930de6175c6fe405d824e017406481250012310c3498321019e04a42a5855703425f3437982a882530c8419788b5138a03c490e8d1680bb0174093c051007616d202ec0090192310c190832f05f60c0402e8041019622d40d080ce80bb00246218321065e0bec180809500ba22d40658017012e0514093847f0252345a093c8c71aaa06ec693405d86420cb402e88c70a965f340938d55043e30a42518a18824f152c190832d00ba231c004847f1b82351c6ca853311d2087c50d85571ba903260048c430d420cb419086a705f602540a5854b033e579c06484d1002e010401d80eb0036025c02e819902b6049c23f8e0b0f823552093c8c714ea049c50b414b8012310c190832f05f60c0406480cd116a00ea02cc0590296039a0adc8c71852351a0a4c03d01fe03e209bc0332b4d03f607e80f981f201ca014c05101fa00a2095c0950976218409581452a42014404b412785a6295208fc0950f0504761ae88b481af00f406b80d300ed046604a80510131042e028803b04ba0262084c0510076025c04c807580ee2ddc001405d80ba042a001c075000501de03b800280e701cc001407b80f6000a07fc0ff000503d607a800281fb03f400140f98486000a038c071000503be127800281db08ec00140d7848e000a069c42f0005030e07c8002807700ec001403d807a000a028c051000503060f09818816f10f405b405b8302016a056c76b0159013e2f5804e80cf019c00740bb82ca60ea052d077174d010e0518042807300e43694035814a00d205cc6df01a5028604a935c80eb014403a407780a201da039c05100e501be0ba811c80d7152c06d8f70809b00246db404b86b604f2024c1ad026e04c40a64045812a07dc30b870d03d1010e00f80a103a900e612681ec806b145429085ed0135008e01a830e801f003c2a580c30046003c01f803301f602bc0fd8007025e058a011c079001f017401f84110086040401c815b008a058c01192790186051400781ac808b00fc0218101024e57fc3ed928d25ce34d40614043807e02bc6878100807303c401f80950f06010c0b181ab024e57fc3ed928d007206b2021c2bd007f002408c403581b602940c1826b0135003e29d800e8063111404a94330382119200dc60d03d1004e0048c29000605cc14a8013003603cc217803121ca00d4bf890e6806b002404a878326ba3e8c875867507be15140f54031802630a4001801b01e610bc13d80952bca1f04a3b87db223a4a343c182bd1f6a44840939622803730a40018175002630a4001816b028a09ec004834321c2150421240139852000c028803b0b6a02540ca816b006a09ec0e280090026006c2a581a702f606bc0f380f901a210bc05f8111056e0d5401890e121c63e8c299890708ee03240cb8ad48063152c01a8031221a3ed486c91148063071405f811106aa00244898575024a3684064868f0d9e206c077401b8026014401d85b502e605ac13d8009202a401c69195b7085e4064489950903360122009c0510076))) (q (ReplayFast.packedGroup 6 0x5c13b876b003e06f4a2a81f4803f1dac04a801f007a003c00080170ed6008403082d10da9004e000876b00420044009803d03ca00e4007401d8dbe0d640bf4013802e09dc00992a500221dac01094550bad004e008876b004200044058c0a802302543b581b1008200441ad813a8023002c04a81b10ed6005c13b805900ba4a941a98053003202b2000c00b005a005c008800f161200743b5801300b6002c3a0800b024a02546fd801b0152046c9fa88310001004e005802d002e00440078b0907be00743b581410e82016c4ef8dfb022e006a008c01704ee00740168717001202540288097028a004401f8057002604cc47a87fb25121fbcbd1802f19e606246e2402f80ba02540288097007a046404780fd00d1004e0058027002643ca008c01704ee00bc008801300f5004600b802d005e01941ef801d01ae00243b596a30022151401a401180161b940088e53055900d6005801d005e005c016806507be01ac01e809500a2025c3b580d72d46051403980a71ee6062401a85590eed01ce07584af00e6012c52e406b812a014404b8145032a00f402e939f10964a340c880eb00e6029405f808f067901960058b09029900be01b809500a2025c00b802d0e2e00bc584847f0a7e292c5f2806b02ad00be38b854302665cdc0999740803b005c13b801300ca01f400e802d0e2e01e40078aa500f5007600580090ed60074017802d0e2e005c03f8b0928765bb203fc00b024a1dac00781bf00f605bc23f853f0ab229ca03ec065006e005c13b8013005a1c5c00d84b300fa002c38b827f04f62c24a1d904c80fb003c093807b8016009c0a74079801609ec584959728761f6c838928d2c02009a032c017001206da016c76b002e002c00c854b04ee002404a81b70b4e47ec9039587035e00b2010c095004100e601c8064803f0d7c0294017803e005c3b58095036206d406781b1034606740dc80e5012d018601c8a5e803f007c00b854b012a1dac05a8c0b0016005c2a5876b012a02d400f8019007e03cc5d0806100cb1b5451282d314bd01863b5854b012a02d401cc6d50f121dbc530401f801602543b5801f0d82238a00fc01f002d00be0058b3a803f1dac04a854b006a175a00bc00b002e02543b5802f00ca007c01c85a70e7e1b042eb403980ca1dac00f80cf0072003c60580f30daa2e8403082d30f12289201cc09500a200e404b406580161dac04940618ed6297c3b7801f14c1015606981088073145c0438118806b5a644ab809a805f1dac0a0402d801602543a090510c1a073a00bc02d002e28da016c0950ed6008605a801f812a00e401a9818802f28c43b787750efa28d451996a71455004e03f8021030d004619483350279002e0058089002602840088017024a02540e380f1243a565c23b87d90fb6482c94696312c024a9c0c58047223605140f194db013a59ac2d386512fcd004e00780888023002400890e7007e02249c887db251a1f6490582830016005c092800921720f5c0789601254e004c0c9818b21d6438c82a8531028a20e487480650cce0854044802f03c612fc2ff801e8017002c0048079200d007e020808924de1f74444862724b615a438b8054801701e400f8089001e0044016807b00164072016c0790022406a00fc13f002f01e40448061012a34d402180d9116a0d5c194805d003e03a49e0872b04d6033400b8098803f01e40448061012a34d4021801f01b222d4194805d03aa005c01094d304e61cac0f4401f80c2022403c809501b222d41b283570646047400881391a6a007c0209021008600b404d94d304c2097c22184ef09d201f2030c0b7011203c4030408784c207a2030c06100f209dc02e8009012a004409c81f30086010406384772446401a03dc07b010d007e04a84c501d209941308121003e026205bc095002202dc2d380bb137e1b34050873c817726dc03c80bb071627040508140817702240078011014243348648673139902de4db89d117e202dc4df83970142025403c80b513a602ec37d84d306821dcc16540b797e227444db809500f2028405b8393017705044e040b7816a51544e98baf139d0186044800f002201842df89ba80c3022403c800f001200442df89d9016e02ec51480a1028228ac1c58ffb2e8e018205dc0a1011201e400780110b7e02dc004809502821ac4a2a8a2b016a28cc51b8779202612bc03040b781e2022603c8088815b01340bf40898112033a047c03d113d022608c8547012a022404740a5807a03e2047c051012a065404b81d5204203dc19d80df0232017404a8051021200ec0c680d303b201ca044c0e904d64f02018c03b00e500465fc808f002202840e38181028200c4004809501121bdc05680f302f2039c0609799014a284c05f89830221029652d85cd2241023e008818100620c9c0798009012a05e408f81d4802302240088031014a025403c8d35014202d40a0877f223500c604482f700621b7c2c3808e8023022402e801100621b7c3068b6103d1004600880cf0a0602ea056c095015a302c0fc875d0c0e098c05b955c817701e42a88141012a0224306986501d202b460583cd039207e2008c0cf0aa201e40048095011243348098011206a1e0c7b8812d0876260c7f64011819e1544866808900f21544004901300de06ac13f8010814b0bdc044c0bb019d) (q (ReplayFast.packedGroup 6 0x348c0034001800a0494000800b000e043403c40078006003c00080110056002401d88a7014600a401e8030800b001400380150022004a003c053000b005400095970fb21f6c424928d000e00340028913234e022c00f807c800b0024008804100d600bc29d8004801b001c00a80090022565c3ed91a9003a11fcb7d90db205a15ec7f240078022005402080072b2e1f6c9468b09008e026a003c01b0002002400a8037002e051c03d847f001a001c0ac400d80360004004814700f60a1c082800d0205005e000800f002e002c0c3807e802f00540048037010a1f6c8d4847f2df6436c082857b02b10026011800380060094000800901a65f3c98380b3003d002600180ab002a00e400b8019007e0024036802100d2010c03282212fdd008600a801900da005c009c0090026007602085410042020a00cc015002e0064911847f01224d4a00cc01501ba005e00c804d002d006600c801d116637b400b401d850603ec00b4019802a006400b8061011634040aa804502562c2200cc015002e01840458045011a34da00bc01b0002005a00ac01500aa010400a803f0032033c2988133004256d200ac0030082006406785310156007400a8133016200868ff8004802b006c000801d00de002c00a807100f251dc00b8048803b014c0208019019e14c409980050ff64d0c4f9808304fe006c00080350112005a00cc0030156004c00180ab009e000c05580630201000e00d80010006006400b400380060074022804b00660082001c00100a200ec00d8025000200e4020801d008a02640138077000600b4039821501d609ec09980571026017a028c0590c1a014406740598002034c0e2801d0132020413d83e1109e1f7caf2801c80a3009400e8045010e145c0f440478a820012020c145004900e614a801a8057003c04b4025801e009200dc0010231003e0288001801e007400d800f000200aa007c0151eee003c015801b27220a0c3ea97bf00b221b4033402b801e010401c800f005601060298045009d00e60dd8038805706f400d93910fb64a343ec920b0506014c022922301e258c4974947f008e08542b4804117264b540158093011e194c070805b093e2ab201ec0950079005e02e8016801300240d2402780ba01d2000c0010cb1002e005802680db002c004806c8123002400580908137002cb764099800206aa040c0090002020204bc0950329024e0058f72811f002c0a14005800a063a045c00b1c1d02260048d96810f002c2ac407f8016053a03ec00b226101e60058e1280e7002c0008e1480e3002c899406b801641aa034c00b001243c2033c00921c50076000801c80cb002c00490ee80c300246e8405f800a062a02dc0050325016600490e880af001416a4055801602ba029c00b00124382027c00b2029012e0008fec8093002c83840438012002c82b40398016417a01ac009209100ce0008d6c805f002c7f1402d800234ea012c095012d006e005800900360094870800b008a4054016800b001e06ec0788ddf012a0174005986720c641340988066805b002c016855b20bd00b60dd800e804b003c00886ad000a00240088123200d00460058009000202ac008401b8012439c005910f0036022c007401b808a406a002c005030200b401783cf006600d41eb801b012a017401f803b0232014401c80250056010c451807b011a005c06e4039801600fc0a8815505125f22012c025005e00ec0148031009200e40624049801600bc0128029006204641048005030200b41e78033006a0f5c00d809500a2025c0ca803b00ba00240a1811301aa05f48f380f9019604e456e84f712b500f601281070073522ca424029807603d4014401b8016025402880970076046402e80091eee03cc021887300560124104801b2b3e2a4407a802900e202e45858152806b002c04a802f00a2025c01d802d001200140c083cf035a00d47bb80f30086006cacf8a9101ea00a40388831148900d6005802f007601440028181012a025c0d680350072010c015811904d200f40a1811503d100f604a8005005e014404b81ad030200b41e78033006a00e401d8043005606f4004800b219207342018a2f13b204cc04840398016060428180db02ee16fc9a74035801600ec08c805100ba002404a8181021604e405180fd00b2005c0a18f73009e1b7c72989e48067002c00f806f02cd00be002800f07ae002485c800b000a003c1eb90c31a1e0012016c1c700090086000800b0356017404a8d0f20e651dc89a81bb00a9007e02e809500a900660008dfe802300648754005800a004400580010032007600490ea802302ac002c00b0002001401f81ab029a3ddc0ab80491fcd001600880cf000a0d143ec8849003a4ee400f401d801600447fe80cf000a14c400e9014803f000400585dd2051007625a801c800b000400580092012033c809854d201612d429880111ffa015c59c809f00be403c38b838d0fba201417b89830ad200147ef401d806604dc1c98b78802f00ec02880fd031900467fe800b0022009c00a902680230044009c009200d004658497c88003005c00082770022183431b4011802e037400f8013002e09dc02e809500b202f400886df003a05fc1b181ee80231dac01080010022302a00fc013002e09dc00080950ed6007c0108c0b00a6012c4b5401f8026) (ReplayFast.packedGroup 0 0x3c00185d50022001409280010266)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37965 : (runProg 6 (evenMask 217) (s37965,get4 s37965 0) p37965).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1081 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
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
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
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
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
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
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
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
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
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
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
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
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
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
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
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
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [58] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 51] [58] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 29] [58] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6151 := (m.poolC false [6, 46] [58] 0 0 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6155 := (m.poolC false [6, 51] [58] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 63] [24] 0 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [58] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 33] [24] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 33] [58] 0 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 29] [58] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [58] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 45] [58] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 29] [58] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 63] [24] 0 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [58] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6479 := (m.poolC false [23, 51] [58] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 51] [58] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 51] [58] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [24] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6673 := (m.poolC false [46, 51] [24] 0 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6699 := (m.poolC false [51, 63] [58] 0 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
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
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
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
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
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
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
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
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h6 h8 h35 h36 h38 h44 h72 h74 h85 h94 h99 h102 h104 h108 h120
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u70 := (R u6 Z247 6)
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s37965 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3489,(R Z7440 u94 94),(R u1 Z3 1)⟩,⟨(R u91 Z964 91),(R (R Z4776 u8 8) u72 72),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1657,(R Z5734 u120 120),Z1657,Z1657⟩,⟨(R u37 Z2703 37),Z6654,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R (R (R u6 (R Z270 u5 5) 6) u8 8) u38 38),Z3810,Z7564,(R (R (R u6 (R Z270 u5 5) 6) u8 8) u38 38)⟩,⟨Z1110,(R (R (R Z4879 u8 8) u72 72) u120 120),Z1110,Z1110⟩,⟨(R u44 Z2129 44),(R (R Z5994 u35 35) u99 99),(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨(R u57 Z2916 57),(R (R Z6797 u35 35) u99 99),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z616 u108 108),(R Z4108 u120 120),Z7764,(R Z616 u108 108)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5067,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2381 u102 102),Z6284,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨(R u57 Z3118 57),Z7078,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z777,Z4616,Z777,Z777⟩,⟨Z1507,Z5221,Z1507,Z1507⟩,⟨Z2564,Z6469,Z2564,Z2564⟩,⟨Z3275,Z7314,Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3570,Z7474,(R u65 Z26 65)⟩,⟨Z1002,(R (R (R Z4795 u8 8) u72 72) u120 120),Z1002,Z1002⟩,⟨(R Z1760 u102 102),(R Z5774 u36 36),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2768,Z6689,Z2768,Z2768⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3839,(R (R Z7657 u35 35) u99 99),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u85 Z1176 85),(R (R (R Z4900 u8 8) u72 72) u120 120),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u44 Z2226 44),Z6020,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2941 121),(R Z6833 u94 94),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z669 u69 69),Z4292,(R (R Z7793 u35 35) u99 99),(R Z669 u69 69)⟩,⟨(R u91 Z1378 91),Z5099,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2418,(R (R Z6315 u35 35) u99 99),Z2418,Z2418⟩,⟨Z3174,Z7113,Z3174,Z3174⟩⟩,⟨⟨Z816,Z4700,Z816,Z816⟩,⟨Z1524,Z5394,Z1524,Z1524⟩,⟨Z2585,(R Z6512 u94 94),Z2585,Z2585⟩,⟨Z3294,(R Z7351 u94 94),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3619,Z7506,(R u74 (R u65 Z69 65) 74)⟩,⟨Z1028,(R (R Z4826 u8 8) u72 72),Z1028,Z1028⟩,⟨(R u101 Z1898 101),Z5850,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2813,Z6738,Z2813,Z2813⟩⟩,⟨⟨(R u74 Z501 74),Z3881,(R Z7696 u94 94),(R u74 Z501 74)⟩,⟨Z1201,Z4957,Z1201,Z1201⟩,⟨(R u101 Z2307 101),(R (R Z6134 u35 35) u99 99),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2973 121),(R (R Z6854 u35 35) u99 99),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u74 Z710 74),Z4428,Z7846,(R u74 Z710 74)⟩,⟨(R u27 Z1395 27),(R Z5138 u36 36),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u44 Z2448 44),(R Z6357 u94 94),(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨(R Z3208 u94 94),Z7135,(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R (R Z4740 u8 8) u72 72),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u91 Z1586 91),Z5452,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2644 u99 99),Z6550,(R Z2644 u99 99),(R Z2644 u99 99)⟩,⟨Z3322,Z7385,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3745,(R (R Z7534 u35 35) u99 99),(R (R Z163 u8 8) u36 36)⟩,⟨(R u85 Z1072 85),(R (R Z4858 u8 8) u72 72),(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u104 (R (R Z2059 u72 72) u102 102) 104),Z5960,(R u104 (R (R Z2059 u72 72) u102 102) 104),(R u104 (R (R Z2059 u72 72) u102 102) 104)⟩,⟨Z2858,Z6775,Z2858,Z2858⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z4007 u8 8) u72 72),(R (R Z7735 u35 35) u99 99),(R u91 Z554 91)⟩,⟨Z1232,(R Z5038 u120 120),Z1232,Z1232⟩,⟨(R Z2351 u38 38),Z6167,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6883,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z754,Z4524,Z754,Z754⟩,⟨(R u91 Z1428 91),Z5178,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u121 Z2519 121),Z6390,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3258,Z7167,Z3258,Z3258⟩⟩,⟨⟨Z922,(R (R (R Z4758 u8 8) u36 36) u72 72),Z922,Z922⟩,⟨Z1627,Z5492,Z1627,Z1627⟩,⟨Z2676,(R (R Z6581 u35 35) u99 99),Z2676,Z2676⟩,⟨Z3382,(R (R Z7402 u35 35) u99 99),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3509,Z7447,(R u1 Z9 1)⟩,⟨(R u91 Z973 91),(R (R Z4782 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5744,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u101 Z2732 101),Z6660,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3816,(R (R (R Z7634 u35 35) u94 94) u99 99),(R (R Z321 u5 5) u8 8)⟩,⟨(R u6 Z1115 6),(R (R Z4883 u8 8) u72 72),(R u6 Z1115 6),(R u6 Z1115 6)⟩,⟨(R u74 Z2152 74),Z6006,(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨(R u57 Z2929 57),Z6803,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z639 u5 5),(R Z4152 u36 36),Z7768,(R Z639 u5 5)⟩,⟨(R Z1331 u10 10),Z5082,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨Z2392,Z6296,Z2392,Z2392⟩,⟨(R u121 Z3138 121),(R Z7084 u94 94),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z796,Z4652,Z796,Z796⟩,⟨Z1511,Z5316,Z1511,Z1511⟩,⟨Z2570,Z6475,Z2570,Z2570⟩,⟨Z3279,Z7318,Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3577,Z7478,(R u65 Z33 65)⟩,⟨Z1008,(R (R Z4800 u8 8) u72 72),Z1008,Z1008⟩,⟨(R u104 Z1856 104),(R Z5780 u36 36),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R Z2777 u38 38),Z6696,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u65 Z447 65),Z3860,Z7674,(R u65 Z447 65)⟩,⟨Z1181,Z4906,Z1181,Z1181⟩,⟨(R u44 Z2233 44),Z6112,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2945 121),(R Z6837 u94 94),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z674,Z4308,Z7833,Z674⟩,⟨(R u91 Z1382 91),Z5103,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2431,Z6327,Z2431,Z2431⟩,⟨Z3180,(R Z7118 u94 94),Z3180,Z3180⟩⟩,⟨⟨(R Z825 u72 72),(R Z4712 u120 120),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u27 Z1554 27),(R Z5404 u120 120),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2589,(R Z6520 u94 94),Z2589,Z2589⟩,⟨Z3302,Z7358,Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3635,(R Z7512 u94 94),(R u1 Z89 1)⟩,⟨Z1032,(R (R Z4840 u8 8) u72 72),Z1032,Z1032⟩,⟨Z1958,Z5855,Z1958,Z1958⟩,⟨Z2828,Z6744,Z2828,Z2828⟩⟩,⟨⟨(R u74 Z508 74),Z3887,(R (R (R Z7702 u35 35) u94 94) u99 99),(R u74 Z508 74)⟩,⟨Z1208,Z5005,Z1208,Z1208⟩,⟨(R u101 Z2316 101),Z6149,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2977 121),Z6871,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z728,(R Z4456 u120 120),Z7850,Z728⟩,⟨(R u27 Z1400 27),(R Z5151 u36 36),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2464,Z6363,Z2464,Z2464⟩,⟨Z3219,(R (R Z7141 u35 35) u99 99),Z3219,Z3219⟩⟩,⟨⟨Z896,(R (R Z4744 u8 8) u72 72),Z896,Z896⟩,⟨(R u91 Z1596 91),Z5463,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2648,Z6554,Z2648,Z2648⟩,⟨Z3341,Z7389,Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z175,Z3750,(R (R Z7538 u35 35) u99 99),Z175⟩,⟨(R u85 Z1081 85),(R (R (R (R Z4864 u8 8) u36 36) u72 72) u120 120),(R u85 Z1081 85),(R u85 Z1081 85)⟩,⟨(R u57 Z2067 57),Z5974,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2864,Z6781,Z2864,Z2864⟩⟩,⟨⟨Z560,(R (R Z4024 u8 8) u72 72),(R (R Z7739 u35 35) u99 99),Z560⟩,⟨(R (R Z1250 u72 72) u120 120),(R Z5043 u120 120),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨Z2356,(R Z6249 u94 94),Z2356,Z2356⟩,⟨(R u44 Z3069 44),(R (R Z7059 u35 35) u99 99),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z761,(R Z4540 u120 120),Z761,Z761⟩,⟨Z1447,(R Z5183 u120 120),Z1447,Z1447⟩,⟨Z2541,Z6397,Z2541,Z2541⟩,⟨Z3263,Z7171,Z3263,Z3263⟩⟩,⟨⟨Z927,(R (R Z4762 u8 8) u72 72),Z927,Z927⟩,⟨Z1632,Z5507,Z1632,Z1632⟩,⟨Z2683,(R (R Z6586 u35 35) u99 99),Z2683,Z2683⟩,⟨Z3388,Z7408,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3546,Z7451,(R u1 Z16 1)⟩,⟨(R u91 Z982 91),(R (R Z4787 u8 8) u72 72),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1712,Z5751,Z1712,Z1712⟩,⟨(R u101 Z2740 101),Z6666,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R Z326 u5 5),Z3824,Z7647,(R Z326 u5 5)⟩,⟨Z1134,(R (R Z4888 u8 8) u72 72),Z1134,Z1134⟩,⟨(R u74 Z2163 74),Z6010,(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨(R u121 Z2933 121),(R (R Z6820 u35 35) u99 99),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z644 u5 5),Z4180,(R (R Z7785 u35 35) u99 99),(R Z644 u5 5)⟩,⟨(R u27 Z1362 27),Z5086,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2406,(R Z6307 u94 94),Z2406,Z2406⟩,⟨(R u121 Z3149 121),Z7090,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R Z802 u8 8),Z4668,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1515,(R Z5376 u36 36),Z1515,Z1515⟩,⟨Z2577,Z6484,Z2577,Z2577⟩,⟨Z3283,Z7338,Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3598,Z7483,(R u1 Z38 1)⟩,⟨Z1016,(R (R (R Z4809 u8 8) u72 72) u120 120),Z1016,Z1016⟩,⟨(R (R Z1868 u99 99) u108 108),(R Z5787 u36 36),(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨Z2797,Z6700,Z2797,Z2797⟩⟩,⟨⟨(R u74 Z489 74),Z3866,Z7679,(R u74 Z489 74)⟩,⟨(R u85 Z1186 85),Z4919,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u44 Z2242 44),(R Z6125 u94 94),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u57 Z2949 57),Z6844,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u6 Z685 6),(R Z4356 u120 120),Z7837,(R u6 Z685 6)⟩,⟨(R u91 Z1387 91),Z5126,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2435,Z6336,Z2435,Z2435⟩,⟨Z3192,(R Z7124 u94 94),Z3192,Z3192⟩⟩,⟨⟨(R Z829 u72 72),Z4724,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u27 Z1565 27),Z5410,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2593,(R Z6528 u94 94),Z2593,Z2593⟩,⟨(R Z3311 u120 120),(R (R Z7364 u35 35) u99 99),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3661,(R Z7519 u94 94),(R u65 Z115 65)⟩,⟨Z1036,(R (R Z4847 u8 8) u72 72),Z1036,Z1036⟩,⟨(R u104 (R u101 Z1986 101) 104),(R Z5863 u120 120),(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨Z2847,Z6764,Z2847,Z2847⟩⟩,⟨⟨(R u27 Z518 27),(R (R Z3976 u8 8) u72 72),(R Z7719 u94 94),(R u27 Z518 27)⟩,⟨Z1216,(R Z5018 u36 36),Z1216,Z1216⟩,⟨Z2325,Z6156,Z2325,Z2325⟩,⟨(R u121 Z2981 121),Z6875,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z737,Z4472,Z737,Z737⟩,⟨(R u27 Z1404 27),Z5159,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u104 Z2475 104),(R (R Z6368 u35 35) u99 99),(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3239,Z7158,Z3239,Z3239⟩⟩,⟨⟨Z906,(R (R Z4749 u8 8) u72 72),Z906,Z906⟩,⟨Z1614,Z5473,Z1614,Z1614⟩,⟨Z2654,Z6560,Z2654,Z2654⟩,⟨Z3355,Z7393,Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z187,Z3776,Z7555,Z187⟩,⟨(R u85 (R Z1092 u69 69) 85),(R (R Z4868 u8 8) u72 72),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u121 Z2102 121),(R Z5985 u94 94),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2872,Z6787,Z2872,Z2872⟩⟩,⟨⟨(R u44 Z583 44),(R (R (R Z4036 u8 8) u72 72) u120 120),Z7756,(R u44 Z583 44)⟩,⟨Z1254,(R Z5051 u120 120),Z1254,Z1254⟩,⟨Z2367,Z6255,Z2367,Z2367⟩,⟨Z3100,Z7067,Z3100,Z3100⟩⟩,⟨⟨Z768,(R Z4564 u36 36),Z768,Z768⟩,⟨(R u85 Z1487 85),(R Z5188 u120 120),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2553,Z6453,Z2553,Z2553⟩,⟨Z3267,(R (R Z7298 u35 35) u99 99),Z3267,Z3267⟩⟩,⟨⟨Z932,(R (R Z4766 u8 8) u72 72),Z932,Z932⟩,⟨Z1649,Z5601,Z1649,Z1649⟩,⟨Z2693,(R (R Z6590 u35 35) u99 99),Z2693,Z2693⟩,⟨Z3446,(R (R Z7425 u35 35) u99 99),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3563,(R (R Z7457 u35 35) u99 99),(R u65 Z21 65)⟩,⟨Z992,(R (R Z4791 u8 8) u72 72),Z992,Z992⟩,⟨(R Z1737 u38 38),(R (R Z5764 u36 36) u120 120),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2753,Z6676,Z2753,Z2753⟩⟩,⟨⟨(R (R Z349 u69 69) u72 72),Z3830,Z7651,(R (R Z349 u69 69) u72 72)⟩,⟨Z1157,(R (R (R Z4894 u8 8) u72 72) u120 120),Z1157,Z1157⟩,⟨(R Z2219 u108 108),Z6014,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2937 121),Z6826,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z656,Z4244,(R (R Z7789 u35 35) u99 99),Z656⟩,⟨(R u27 Z1368 27),(R Z5092 u36 36),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2413,Z6311,Z2413,Z2413⟩,⟨Z3160,Z7094,Z3160,Z3160⟩⟩,⟨⟨Z809,Z4684,Z809,Z809⟩,⟨Z1520,Z5382,Z1520,Z1520⟩,⟨Z2581,(R (R (R Z6497 u35 35) u94 94) u99 99),Z2581,Z2581⟩,⟨Z3289,(R (R (R Z7344 u35 35) u94 94) u99 99),Z3289,Z3289⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3613,Z7487,(R u1 Z45 1)⟩,⟨Z1022,(R (R Z4814 u8 8) u72 72),Z1022,Z1022⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z5820,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R Z2804 u102 102),Z6712,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R u74 Z497 74),Z3875,(R (R (R Z7688 u35 35) u94 94) u99 99),(R u74 Z497 74)⟩,⟨(R u85 Z1190 85),Z4945,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u37 Z2284 37),Z6129,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u57 Z2953 57),(R (R Z6850 u35 35) u99 99),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z694 u10 10),Z4380,Z7841,(R Z694 u10 10)⟩,⟨(R u91 Z1391 91),Z5132,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u44 Z2441 44),Z6344,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3201,Z7131,Z3201,Z3201⟩⟩,⟨⟨(R Z852 u21 21),(R (R Z4735 u8 8) u72 72),(R Z852 u21 21),(R Z852 u21 21)⟩,⟨(R u27 Z1572 27),Z5432,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2621,Z6545,Z2621,Z2621⟩,⟨(R Z3315 u120 120),(R (R Z7368 u35 35) u99 99),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3668,Z7526,(R u65 Z126 65)⟩,⟨Z1040,(R (R Z4852 u8 8) u72 72),Z1040,Z1040⟩,⟨(R u101 Z1999 101),Z5894,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R Z2854 u120 120),Z6769,(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨(R u91 Z544 91),(R (R Z3992 u8 8) u72 72),(R Z7724 u94 94),(R u91 Z544 91)⟩,⟨(R Z1225 u8 8),Z5028,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2342,Z6160,Z2342,Z2342⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6879,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z750,Z4504,Z750,Z750⟩,⟨(R u91 Z1424 91),(R Z5174 u120 120),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2484 u108 108),Z6384,(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨Z3247,Z7163,Z3247,Z3247⟩⟩,⟨⟨Z913,(R (R Z4753 u8 8) u72 72),Z913,Z913⟩,⟨Z1621,Z5487,Z1621,Z1621⟩,⟨Z2662,(R (R Z6577 u35 35) u99 99),Z2662,Z2662⟩,⟨Z3375,Z7397,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z191,Z3786,Z7560,Z191⟩,⟨Z1106,(R (R Z4874 u8 8) u72 72),Z1106,Z1106⟩,⟨(R u44 Z2118 44),Z5989,(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨Z2881,Z6792,Z2881,Z2881⟩⟩,⟨⟨(R u74 Z602 74),Z4056,Z7760,(R u74 Z602 74)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5062,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2376 u102 102),Z6269,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3105,Z7072,Z3105,Z3105⟩⟩,⟨⟨Z773,Z4592,Z773,Z773⟩,⟨Z1502,Z5199,Z1502,Z1502⟩,⟨Z2559,(R (R Z6457 u35 35) u99 99),Z2559,Z2559⟩,⟨Z3271,Z7308,Z3271,Z3271⟩⟩,⟨⟨Z936,(R (R Z4770 u8 8) u72 72),Z936,Z936⟩,⟨(R Z1653 u94 94),Z5675,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2697,(R (R Z6596 u35 35) u99 99),Z2697,Z2697⟩,⟨Z3469,Z7431,Z3469,Z3469⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3491,(R Z7441 u94 94),(R u1 Z5 1)⟩,⟨(R u91 Z967 91),(R (R Z4777 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1658 u94 94),Z5735,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u37 Z2712 37),Z6656,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38),Z3811,Z7565,(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38)⟩,⟨(R u6 Z1111 6),(R (R Z4880 u8 8) u72 72),(R u6 Z1111 6),(R u6 Z1111 6)⟩,⟨(R u44 Z2131 44),(R (R Z5995 u35 35) u99 99),(R u44 Z2131 44),(R u44 Z2131 44)⟩,⟨(R u57 Z2918 57),Z6800,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z621,Z4112,Z7765,Z621⟩,⟨Z1307,Z5072,Z1307,Z1307⟩,⟨Z2382,Z6293,Z2382,Z2382⟩,⟨(R u121 Z3132 121),Z7079,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z778,Z4624,Z778,Z778⟩,⟨Z1508,(R (R Z5273 u36 36) u120 120),Z1508,Z1508⟩,⟨Z2565,Z6471,Z2565,Z2565⟩,⟨Z3276,Z7315,Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3572,Z7475,(R u65 Z27 65)⟩,⟨Z1003,(R (R Z4796 u8 8) u72 72),Z1003,Z1003⟩,⟨(R Z1761 u102 102),(R (R Z5775 u36 36) u120 120),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2771,Z6690,Z2771,Z2771⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3854,(R (R Z7658 u35 35) u99 99),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u85 Z1177 85),(R (R Z4901 u8 8) u72 72),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u44 Z2227 44),Z6022,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2942 121),(R Z6834 u94 94),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z670 u69 69),Z4296,(R (R Z7794 u35 35) u99 99),(R Z670 u69 69)⟩,⟨(R u91 Z1379 91),Z5100,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2424,(R (R Z6316 u35 35) u99 99),Z2424,Z2424⟩,⟨Z3175,Z7114,Z3175,Z3175⟩⟩,⟨⟨Z819,Z4704,Z819,Z819⟩,⟨Z1525,(R Z5399 u120 120),Z1525,Z1525⟩,⟨Z2586,(R Z6517 u94 94),Z2586,Z2586⟩,⟨Z3296,(R (R Z7353 u35 35) u99 99),Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3620,Z7507,(R u74 (R u65 Z70 65) 74)⟩,⟨Z1029,(R (R Z4827 u8 8) u72 72),Z1029,Z1029⟩,⟨(R u101 Z1899 101),Z5851,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2815,(R (R Z6739 u35 35) u99 99),Z2815,Z2815⟩⟩,⟨⟨(R u74 Z504 74),Z3882,(R (R (R Z7699 u35 35) u94 94) u99 99),(R u74 Z504 74)⟩,⟨Z1202,Z4958,Z1202,Z1202⟩,⟨(R u101 Z2310 101),(R (R Z6135 u35 35) u99 99),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2974 121),(R (R Z6855 u35 35) u99 99),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),Z4444,Z7847,(R (R Z721 u70 70) u94 94)⟩,⟨(R u27 Z1396 27),(R Z5144 u120 120),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2451,(R Z6359 u94 94),Z2451,Z2451⟩,⟨(R Z3209 u94 94),Z7136,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R (R (R Z4741 u8 8) u36 36) u72 72),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u91 Z1590 91),Z5457,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2645 u99 99),Z6551,(R Z2645 u99 99),(R Z2645 u99 99)⟩,⟨Z3326,Z7386,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3746,(R (R Z7535 u35 35) u99 99),(R (R Z164 u8 8) u36 36)⟩,⟨(R u85 Z1073 85),(R (R (R Z4860 u8 8) u36 36) u72 72),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R (R u104 (R (R Z2060 u72 72) u102 102) 104) u120 120),Z5965,(R (R u104 (R (R Z2060 u72 72) u102 102) 104) u120 120),(R (R u104 (R (R Z2060 u72 72) u102 102) 104) u120 120)⟩,⟨Z2860,Z6776,Z2860,Z2860⟩⟩,⟨⟨(R u91 Z555 91),(R (R Z4008 u8 8) u72 72),(R (R Z7736 u35 35) u99 99),(R u91 Z555 91)⟩,⟨Z1238,Z5039,Z1238,Z1238⟩,⟨(R Z2353 u38 38),Z6237,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7056,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z755,Z4528,Z755,Z755⟩,⟨(R u91 Z1429 91),Z5180,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u121 Z2523 121),Z6392,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3259,Z7168,Z3259,Z3259⟩⟩,⟨⟨Z924,(R (R Z4759 u8 8) u72 72),Z924,Z924⟩,⟨Z1628,Z5493,Z1628,Z1628⟩,⟨Z2677,(R (R Z6582 u35 35) u99 99),Z2677,Z2677⟩,⟨Z3384,Z7405,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3510,Z7448,(R u1 Z10 1)⟩,⟨(R u91 Z977 91),(R (R Z4783 u8 8) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5747 u120 120),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u101 Z2734 101),Z6662,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3817,(R Z7640 u94 94),(R (R Z322 u5 5) u8 8)⟩,⟨(R u85 Z1122 85),(R (R (R Z4885 u8 8) u72 72) u120 120),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z2160,Z6007,Z2160,Z2160⟩,⟨(R u121 Z2930 121),Z6804,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z640 u5 5),Z4156,(R (R Z7782 u35 35) u99 99),(R Z640 u5 5)⟩,⟨(R u74 Z1347 74),Z5083,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2398,Z6301,Z2398,Z2398⟩,⟨(R u121 Z3142 121),Z7085,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R Z798 u8 8),(R Z4659 u120 120),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1512,Z5320,Z1512,Z1512⟩,⟨Z2571,Z6477,Z2571,Z2571⟩,⟨Z3280,Z7333,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3579,Z7479,(R (R u65 Z34 65) u69 69)⟩,⟨Z1009,(R (R Z4802 u8 8) u72 72),Z1009,Z1009⟩,⟨(R u104 Z1857 104),(R (R Z5783 u36 36) u120 120),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R Z2778 u38 38),Z6697,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u65 Z450 65),Z3861,Z7675,(R u65 Z450 65)⟩,⟨Z1182,Z4907,Z1182,Z1182⟩,⟨(R u44 Z2235 44),Z6113,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨Z2946,(R (R Z6839 u35 35) u99 99),Z2946,Z2946⟩⟩,⟨⟨Z675,Z4312,Z7834,Z675⟩,⟨(R u91 Z1383 91),(R Z5105 u36 36),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2432,Z6328,Z2432,Z2432⟩,⟨Z3181,(R (R (R Z7119 u35 35) u94 94) u99 99),Z3181,Z3181⟩⟩,⟨⟨Z826,(R Z4716 u120 120),Z826,Z826⟩,⟨(R u27 Z1558 27),Z5405,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2590,(R Z6522 u94 94),Z2590,Z2590⟩,⟨Z3303,Z7359,Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3637,(R (R (R Z7513 u35 35) u94 94) u99 99),(R u1 Z90 1)⟩,⟨Z1033,(R (R Z4842 u8 8) u72 72),Z1033,Z1033⟩,⟨(R u37 Z1972 37),Z5856,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2829,Z6745,Z2829,Z2829⟩⟩,⟨⟨(R u74 Z509 74),Z3888,(R (R (R Z7703 u35 35) u94 94) u99 99),(R u74 Z509 74)⟩,⟨Z1210,(R Z5013 u36 36),Z1210,Z1210⟩,⟨(R u101 Z2317 101),Z6151,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2978 121),Z6872,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z729,Z4460,Z7851,Z729⟩,⟨(R u27 Z1401 27),(R Z5152 u36 36),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2465,Z6364,Z2465,Z2465⟩,⟨Z3233,(R (R Z7142 u35 35) u99 99),Z3233,Z3233⟩⟩,⟨⟨Z898,(R (R Z4746 u8 8) u72 72),Z898,Z898⟩,⟨(R u91 Z1597 91),(R Z5467 u36 36),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2649,Z6555,Z2649,Z2649⟩,⟨Z3351,Z7390,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z176,Z3756,Z7552,Z176⟩,⟨(R u85 Z1083 85),(R (R (R Z4865 u8 8) u36 36) u72 72),(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R u57 Z2074 57),Z5975,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨Z2866,(R Z6782 u94 94),Z2866,Z2866⟩⟩,⟨⟨Z565,(R (R Z4028 u8 8) u72 72),(R (R Z7740 u35 35) u99 99),Z565⟩,⟨(R (R Z1251 u72 72) u120 120),Z5044,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2358,(R Z6250 u94 94),Z2358,Z2358⟩,⟨Z3074,Z7062,Z3074,Z3074⟩⟩,⟨⟨Z764,Z4544,Z764,Z764⟩,⟨(R Z1469 u21 21),Z5184,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2542,Z6399,Z2542,Z2542⟩,⟨Z3264,Z7172,Z3264,Z3264⟩⟩,⟨⟨Z929,(R (R Z4763 u8 8) u72 72),Z929,Z929⟩,⟨Z1640,(R Z5581 u120 120),Z1640,Z1640⟩,⟨Z2687,(R (R Z6587 u35 35) u99 99),Z2687,Z2687⟩,⟨Z3390,Z7409,Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3548,Z7452,(R u1 Z17 1)⟩,⟨Z985,(R (R Z4788 u8 8) u72 72),Z985,Z985⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z5757 u36 36) u120 120),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u101 (R u85 Z2742 85) 101),Z6668,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨Z343,Z3825,Z7648,Z343⟩,⟨(R (R Z1147 u70 70) u94 94),(R (R Z4889 u8 8) u72 72),(R (R Z1147 u70 70) u94 94),(R (R Z1147 u70 70) u94 94)⟩,⟨(R Z2164 u108 108),Z6011,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u121 Z2934 121),Z6823,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z647,Z4184,(R (R Z7786 u35 35) u99 99),Z647⟩,⟨(R u27 Z1363 27),Z5088,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2409,(R Z6308 u94 94),Z2409,Z2409⟩,⟨(R u121 Z3150 121),Z7091,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R Z803 u8 8),Z4672,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1516,(R Z5377 u36 36),Z1516,Z1516⟩,⟨Z2578,Z6488,Z2578,Z2578⟩,⟨Z3284,Z7339,Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3602,Z7484,(R u1 Z39 1)⟩,⟨Z1018,(R (R Z4810 u8 8) u72 72),Z1018,Z1018⟩,⟨(R u37 Z1879 37),Z5789,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R (R Z2800 u102 102) u120 120),Z6702,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨(R u74 Z491 74),Z3868,Z7680,(R u74 Z491 74)⟩,⟨(R u85 Z1187 85),Z4937,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z2276,(R Z6126 u94 94),Z2276,Z2276⟩,⟨(R u57 Z2950 57),Z6845,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u6 Z686 6),Z4360,Z7838,(R u6 Z686 6)⟩,⟨(R u91 Z1388 91),(R Z5128 u36 36),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u44 Z2436 44),Z6337,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3195,(R Z7125 u94 94),Z3195,Z3195⟩⟩,⟨⟨Z830,Z4728,Z830,Z830⟩,⟨(R u27 Z1566 27),Z5411,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2594,(R (R Z6533 u35 35) u99 99),Z2594,Z2594⟩,⟨(R Z3312 u120 120),(R (R Z7365 u35 35) u99 99),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3663,(R Z7520 u94 94),(R u65 Z116 65)⟩,⟨Z1037,(R (R Z4848 u8 8) u72 72),Z1037,Z1037⟩,⟨(R u104 (R u101 Z1987 101) 104),(R Z5869 u120 120),(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨Z2850,Z6765,Z2850,Z2850⟩⟩,⟨⟨(R u27 Z524 27),(R (R Z3980 u8 8) u72 72),(R Z7720 u94 94),(R u27 Z524 27)⟩,⟨Z1219,Z5021,Z1219,Z1219⟩,⟨Z2329,Z6157,Z2329,Z2329⟩,⟨(R u121 Z2982 121),Z6876,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z739,Z4480,Z739,Z739⟩,⟨(R u91 Z1421 91),Z5163,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u104 Z2476 104),Z6377,(R u104 Z2476 104),(R u104 Z2476 104)⟩,⟨Z3241,Z7159,Z3241,Z3241⟩⟩,⟨⟨Z908,(R (R Z4750 u8 8) u72 72),Z908,Z908⟩,⟨Z1615,Z5478,Z1615,Z1615⟩,⟨Z2656,Z6564,Z2656,Z2656⟩,⟨Z3359,Z7394,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3780,Z7556,(R Z188 u72 72)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R (R Z4869 u8 8) u72 72),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u121 Z2106 121),(R Z5986 u94 94),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2874,Z6788,Z2874,Z2874⟩⟩,⟨⟨(R u74 Z592 74),(R (R Z4040 u8 8) u72 72),Z7757,(R u74 Z592 74)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5053 u120 120),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2368,Z6256,Z2368,Z2368⟩,⟨(R Z3101 u108 108),Z7068,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z770,(R (R Z4576 u36 36) u120 120),Z770,Z770⟩,⟨(R u85 Z1493 85),(R Z5189 u120 120),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2554,Z6454,Z2554,Z2554⟩,⟨Z3268,Z7301,Z3268,Z3268⟩⟩,⟨⟨Z933,(R (R Z4767 u8 8) u72 72),Z933,Z933⟩,⟨Z1650,Z5606,Z1650,Z1650⟩,⟨(R Z2694 u120 120),(R (R Z6592 u35 35) u99 99),(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3458,Z7428,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3564,(R (R Z7458 u35 35) u99 99),(R u65 Z22 65)⟩,⟨Z995,(R (R Z4792 u8 8) u72 72),Z995,Z995⟩,⟨Z1752,(R Z5765 u36 36),Z1752,Z1752⟩,⟨Z2758,Z6680,Z2758,Z2758⟩⟩,⟨⟨(R (R Z350 u69 69) u72 72),Z3833,(R (R Z7654 u35 35) u99 99),(R (R Z350 u69 69) u72 72)⟩,⟨Z1158,(R (R Z4895 u8 8) u72 72),Z1158,Z1158⟩,⟨(R (R Z2220 u99 99) u108 108),Z6015,(R (R Z2220 u99 99) u108 108),(R (R Z2220 u99 99) u108 108)⟩,⟨(R u121 Z2938 121),Z6827,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z660,Z4252,(R (R Z7790 u35 35) u99 99),Z660⟩,⟨(R u27 Z1369 27),Z5093,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨Z2414,Z6312,Z2414,Z2414⟩,⟨Z3166,Z7108,Z3166,Z3166⟩⟩,⟨⟨Z810,Z4688,Z810,Z810⟩,⟨Z1521,Z5383,Z1521,Z1521⟩,⟨Z2582,(R (R (R Z6500 u35 35) u94 94) u99 99),Z2582,Z2582⟩,⟨Z3290,(R Z7347 u94 94),Z3290,Z3290⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3614,(R Z7501 u94 94),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1025,(R (R Z4815 u8 8) u72 72),Z1025,Z1025⟩,⟨(R u101 Z1894 101),(R Z5847 u120 120),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R (R Z2805 u102 102) u120 120),Z6734,(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩⟩,⟨⟨(R u74 Z498 74),Z3876,(R Z7691 u94 94),(R u74 Z498 74)⟩,⟨Z1193,Z4947,Z1193,Z1193⟩,⟨(R u37 Z2285 37),Z6131,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 Z2954 57),(R (R Z6851 u35 35) u99 99),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u74 Z698 74),(R Z4408 u120 120),Z7842,(R u74 Z698 74)⟩,⟨(R u91 Z1392 91),(R Z5134 u120 120),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u44 Z2442 44),Z6348,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3205,Z7132,Z3205,Z3205⟩⟩,⟨⟨(R u65 Z859 65),(R (R Z4736 u8 8) u72 72),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1580 91),Z5436,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2627,Z6547,Z2627,Z2627⟩,⟨(R Z3316 u120 120),(R (R Z7369 u35 35) u99 99),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3670,Z7528,(R Z139 u99 99)⟩,⟨Z1041,(R (R (R Z4855 u8 8) u72 72) u120 120),Z1041,Z1041⟩,⟨(R u101 Z2000 101),(R Z5910 u94 94),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R Z2855 u120 120),(R (R Z6770 u35 35) u99 99),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u91 Z546 91),(R (R Z3996 u8 8) u72 72),(R Z7725 u94 94),(R u91 Z546 91)⟩,⟨(R Z1227 u8 8),Z5029,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2345,Z6162,Z2345,Z2345⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6880,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z751,Z4512,Z751,Z751⟩,⟨(R u91 Z1425 91),Z5175,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u57 Z2490 57),Z6386,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3251,Z7164,Z3251,Z3251⟩⟩,⟨⟨Z914,(R (R Z4754 u8 8) u72 72),Z914,Z914⟩,⟨Z1622,Z5488,Z1622,Z1622⟩,⟨Z2665,(R (R Z6578 u35 35) u99 99),Z2665,Z2665⟩,⟨Z3376,Z7399,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R Z192 u72 72),Z3787,Z7561,(R Z192 u72 72)⟩,⟨(R u6 Z1107 6),(R (R Z4875 u8 8) u72 72),(R u6 Z1107 6),(R u6 Z1107 6)⟩,⟨(R u44 Z2119 44),Z5991,(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨(R Z2884 u40 40),Z6794,(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨(R u74 Z603 74),Z4088,Z7761,(R u74 Z603 74)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5063 u36 36),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2377 u102 102),Z6272,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨(R u57 Z3106 57),(R (R Z7073 u35 35) u99 99),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z774,Z4596,Z774,Z774⟩,⟨Z1503,Z5211,Z1503,Z1503⟩,⟨Z2560,(R (R Z6458 u35 35) u99 99),Z2560,Z2560⟩,⟨Z3272,(R Z7309 u94 94),Z3272,Z3272⟩⟩,⟨⟨(R u27 Z941 27),(R (R Z4773 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R Z1654 u94 94),Z5677,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R Z2698 u120 120),(R (R Z6597 u35 35) u99 99),(R Z2698 u120 120),(R Z2698 u120 120)⟩,⟨Z3470,(R Z7434 u94 94),Z3470,Z3470⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3495,(R Z7442 u94 94),(R u1 Z6 1)⟩,⟨(R u91 Z970 91),(R (R (R Z4780 u8 8) u72 72) u120 120),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5736,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u37 Z2714 37),Z6657,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R (R u6 (R Z272 u5 5) 6) u38 38),Z3813,Z7566,(R (R u6 (R Z272 u5 5) 6) u38 38)⟩,⟨(R u6 Z1112 6),(R (R Z4881 u8 8) u72 72),(R u6 Z1112 6),(R u6 Z1112 6)⟩,⟨Z2148,(R (R Z5996 u35 35) u99 99),Z2148,Z2148⟩,⟨(R u57 Z2923 57),Z6801,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z622,Z4140,Z7766,Z622⟩,⟨Z1329,Z5076,Z1329,Z1329⟩,⟨Z2388,Z6294,Z2388,Z2388⟩,⟨(R u121 Z3136 121),Z7080,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z780,Z4632,Z780,Z780⟩,⟨Z1509,Z5282,Z1509,Z1509⟩,⟨Z2567,Z6472,Z2567,Z2567⟩,⟨Z3277,Z7316,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3574,Z7476,(R u65 Z31 65)⟩,⟨Z1005,(R (R Z4797 u8 8) u72 72),Z1005,Z1005⟩,⟨Z1762,(R Z5776 u36 36),Z1762,Z1762⟩,⟨(R Z2774 u38 38),Z6691,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3858,(R (R Z7659 u35 35) u99 99),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u85 Z1178 85),(R (R Z4902 u8 8) u72 72),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u44 Z2229 44),Z6024,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2943 121),(R Z6835 u94 94),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z671,(R Z4300 u120 120),(R (R Z7795 u35 35) u99 99),Z671⟩,⟨(R u91 Z1380 91),Z5101,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2429,Z6325,Z2429,Z2429⟩,⟨Z3178,Z7115,Z3178,Z3178⟩⟩,⟨⟨Z822,Z4708,Z822,Z822⟩,⟨Z1526,Z5400,Z1526,Z1526⟩,⟨Z2587,(R Z6518 u94 94),Z2587,Z2587⟩,⟨Z3297,Z7356,Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3632,Z7509,(R u65 Z71 65)⟩,⟨Z1030,(R (R Z4836 u8 8) u72 72),Z1030,Z1030⟩,⟨(R u101 Z1901 101),(R Z5853 u120 120),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2824,Z6742,Z2824,Z2824⟩⟩,⟨⟨(R u74 Z506 74),Z3883,(R (R (R Z7700 u35 35) u94 94) u99 99),(R u74 Z506 74)⟩,⟨Z1205,Z4963,Z1205,Z1205⟩,⟨(R u101 Z2311 101),(R (R Z6136 u35 35) u99 99),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2975 121),Z6869,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z724,Z4448,Z7848,Z724⟩,⟨(R u27 Z1398 27),(R Z5149 u36 36),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u44 Z2454 44),Z6361,(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨(R Z3210 u94 94),(R (R Z7139 u35 35) u99 99),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨Z883,(R (R Z4742 u8 8) u72 72),Z883,Z883⟩,⟨(R u91 Z1591 91),(R Z5460 u120 120),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2646 u99 99),Z6552,(R Z2646 u99 99),(R Z2646 u99 99)⟩,⟨Z3331,Z7387,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3747,(R (R Z7536 u35 35) u99 99),(R (R Z166 u8 8) u36 36)⟩,⟨(R u85 Z1077 85),(R (R (R Z4861 u8 8) u36 36) u72 72),(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R (R u104 (R (R Z2061 u72 72) u102 102) 104) u120 120),Z5969,(R (R u104 (R (R Z2061 u72 72) u102 102) 104) u120 120),(R (R u104 (R (R Z2061 u72 72) u102 102) 104) u120 120)⟩,⟨Z2861,Z6777,Z2861,Z2861⟩⟩,⟨⟨(R u91 Z557 91),(R (R Z4016 u8 8) u72 72),(R (R Z7737 u35 35) u99 99),(R u91 Z557 91)⟩,⟨(R Z1248 u72 72),Z5041,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R Z2354 u38 38),Z6245,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7057 u94 94),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z758,Z4532,Z758,Z758⟩,⟨(R u91 Z1430 91),Z5181,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u121 Z2529 121),Z6394,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3260,Z7169,Z3260,Z3260⟩⟩,⟨⟨Z925,(R (R Z4760 u8 8) u72 72),Z925,Z925⟩,⟨Z1629,(R Z5503 u120 120),Z1629,Z1629⟩,⟨Z2681,(R (R Z6584 u35 35) u99 99),Z2681,Z2681⟩,⟨Z3385,Z7406,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3512,Z7449,(R u1 Z11 1)⟩,⟨(R u91 Z979 91),(R (R Z4784 u8 8) u72 72),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5749 u120 120),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u101 (R u85 Z2736 85) 101),Z6663,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3820,(R (R Z7643 u35 35) u99 99),(R (R Z323 u5 5) u8 8)⟩,⟨(R u85 Z1125 85),(R (R Z4886 u8 8) u72 72),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u74 Z2161 74),Z6008,(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨(R u121 Z2931 121),Z6805,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z642 u5 5),Z4160,(R (R Z7783 u35 35) u99 99),(R Z642 u5 5)⟩,⟨(R u74 Z1353 74),(R Z5084 u120 120),(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2401,(R Z6305 u94 94),Z2401,Z2401⟩,⟨(R u121 Z3143 121),(R (R Z7086 u35 35) u99 99),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R Z799 u8 8),(R Z4660 u120 120),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1513,Z5354,Z1513,Z1513⟩,⟨Z2573,Z6479,Z2573,Z2573⟩,⟨Z3281,(R (R Z7334 u35 35) u99 99),Z3281,Z3281⟩⟩⟩,⟨⟨⟨Z35,Z3589,Z7480,Z35⟩,⟨Z1011,(R (R (R Z4803 u8 8) u36 36) u72 72),Z1011,Z1011⟩,⟨Z1860,(R (R Z5784 u36 36) u120 120),Z1860,Z1860⟩,⟨(R Z2779 u38 38),Z6698,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u74 Z486 74),Z3862,Z7676,(R u74 Z486 74)⟩,⟨Z1183,Z4913,Z1183,Z1183⟩,⟨(R u44 Z2236 44),Z6121,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u57 Z2947 57),Z6842,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u6 Z679 6),Z4328,Z7835,(R u6 Z679 6)⟩,⟨(R u91 Z1384 91),Z5113,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2433,Z6333,Z2433,Z2433⟩,⟨Z3186,(R Z7122 u94 94),Z3186,Z3186⟩⟩,⟨⟨(R Z827 u72 72),(R Z4719 u120 120),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u27 Z1559 27),(R Z5408 u120 120),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2591,(R Z6524 u94 94),Z2591,Z2591⟩,⟨Z3306,Z7360,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3639,(R Z7516 u94 94),(R u1 Z91 1)⟩,⟨Z1034,(R (R (R Z4845 u8 8) u72 72) u120 120),Z1034,Z1034⟩,⟨(R u37 Z1973 37),(R Z5857 u120 120),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2830,Z6746,Z2830,Z2830⟩⟩,⟨⟨(R u74 Z510 74),Z3891,(R (R (R Z7704 u35 35) u94 94) u99 99),(R u74 Z510 74)⟩,⟨Z1212,(R Z5014 u36 36),Z1212,Z1212⟩,⟨(R u101 Z2320 101),Z6153,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2979 121),Z6873,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z732,Z4464,Z7852,Z732⟩,⟨(R u27 Z1402 27),(R (R Z5153 u36 36) u120 120),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u104 Z2469 104),(R (R Z6365 u35 35) u99 99),(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3234,(R (R Z7143 u35 35) u99 99),Z3234,Z3234⟩⟩,⟨⟨Z904,(R (R (R Z4747 u8 8) u72 72) u120 120),Z904,Z904⟩,⟨(R u91 Z1598 91),(R (R Z5469 u36 36) u120 120),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2651,Z6556,Z2651,Z2651⟩,⟨Z3352,Z7391,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z181,Z3757,Z7553,Z181⟩,⟨(R u85 (R Z1089 u69 69) 85),(R (R (R Z4866 u8 8) u36 36) u72 72),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u121 Z2093 121),Z5976,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2868,Z6783,Z2868,Z2868⟩⟩,⟨⟨Z570,(R (R Z4032 u8 8) u72 72),Z7754,Z570⟩,⟨(R (R Z1252 u72 72) u120 120),(R Z5047 u120 120),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z2359,(R Z6252 u94 94),Z2359,Z2359⟩,⟨Z3093,Z7065,Z3093,Z3093⟩⟩,⟨⟨Z765,Z4548,Z765,Z765⟩,⟨Z1470,Z5186,Z1470,Z1470⟩,⟨Z2547,Z6400,Z2547,Z2547⟩,⟨Z3265,(R Z7296 u94 94),Z3265,Z3265⟩⟩,⟨⟨Z930,(R (R (R Z4764 u8 8) u72 72) u120 120),Z930,Z930⟩,⟨Z1641,Z5587,Z1641,Z1641⟩,⟨Z2688,(R (R Z6588 u35 35) u99 99),Z2688,Z2688⟩,⟨Z3441,Z7410,Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3550,(R (R Z7455 u35 35) u99 99),(R (R u1 Z18 1) u5 5)⟩,⟨Z989,(R (R (R Z4789 u8 8) u36 36) u72 72),Z989,Z989⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5758 u36 36),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u101 (R u85 Z2745 85) 101),Z6672,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z3828,Z7649,(R (R Z347 u69 69) u72 72)⟩,⟨Z1148,(R (R (R Z4890 u8 8) u72 72) u120 120),Z1148,Z1148⟩,⟨Z2209,Z6012,Z2209,Z2209⟩,⟨(R u121 Z2935 121),Z6824,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z648,Z4224,(R (R Z7787 u35 35) u99 99),Z648⟩,⟨(R u27 Z1364 27),Z5090,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2411,Z6309,Z2411,Z2411⟩,⟨Z3155,Z7092,Z3155,Z3155⟩⟩,⟨⟨Z806,Z4676,Z806,Z806⟩,⟨Z1518,(R (R Z5378 u36 36) u120 120),Z1518,Z1518⟩,⟨Z2579,(R Z6494 u94 94),Z2579,Z2579⟩,⟨Z3285,Z7341,Z3285,Z3285⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3603,Z7485,(R u6 (R u1 Z41 1) 6)⟩,⟨Z1019,(R (R Z4811 u8 8) u72 72),Z1019,Z1019⟩,⟨(R u37 Z1882 37),Z5793,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R (R Z2802 u102 102) u120 120),Z6704,(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩⟩,⟨⟨(R u74 Z495 74),Z3873,Z7682,(R u74 Z495 74)⟩,⟨(R u85 Z1188 85),Z4943,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u37 Z2278 37),(R Z6127 u94 94),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z2951 57),Z6846,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z687,Z4364,Z7839,Z687⟩,⟨(R u91 Z1389 91),Z5129,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2438,Z6339,Z2438,Z2438⟩,⟨Z3196,(R Z7126 u94 94),Z3196,Z3196⟩⟩,⟨⟨(R u1 Z833 1),Z4732,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u27 Z1570 27),(R Z5412 u120 120),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2616,(R (R Z6534 u35 35) u99 99),Z2616,Z2616⟩,⟨Z3313,(R (R Z7366 u35 35) u99 99),Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3665,(R (R Z7522 u35 35) u99 99),(R u65 Z117 65)⟩,⟨Z1038,(R (R Z4850 u8 8) u72 72),Z1038,Z1038⟩,⟨(R u104 (R u101 Z1988 101) 104),(R Z5870 u120 120),(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨Z2852,Z6767,Z2852,Z2852⟩⟩,⟨⟨(R u27 Z531 27),(R (R Z3984 u8 8) u72 72),(R Z7721 u94 94),(R u27 Z531 27)⟩,⟨(R Z1222 u8 8),Z5022,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2339,Z6158,Z2339,Z2339⟩,⟨Z2998,Z6877,Z2998,Z2998⟩⟩,⟨⟨Z742,Z4488,Z742,Z742⟩,⟨(R u91 Z1422 91),Z5165,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2477,Z6378,Z2477,Z2477⟩,⟨Z3245,Z7160,Z3245,Z3245⟩⟩,⟨⟨Z909,(R (R Z4751 u8 8) u72 72),Z909,Z909⟩,⟨Z1618,Z5481,Z1618,Z1618⟩,⟨Z2658,Z6566,Z2658,Z2658⟩,⟨Z3372,Z7395,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3783,Z7558,(R Z189 u72 72)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R (R (R Z4872 u8 8) u72 72) u120 120),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨Z2112,(R Z5987 u94 94),Z2112,Z2112⟩,⟨Z2877,Z6789,Z2877,Z2877⟩⟩,⟨⟨(R u74 Z593 74),(R (R Z4044 u8 8) u72 72),Z7758,(R u74 Z593 74)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5055,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2371,(R (R Z6257 u35 35) u99 99),Z2371,Z2371⟩,⟨(R Z3102 u108 108),Z7070,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z771,(R Z4584 u36 36),Z771,Z771⟩,⟨(R Z1496 u94 94),Z5190,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2557,Z6455,Z2557,Z2557⟩,⟨Z3269,Z7303,Z3269,Z3269⟩⟩,⟨⟨Z934,(R (R Z4768 u8 8) u72 72),Z934,Z934⟩,⟨Z1651,Z5636,Z1651,Z1651⟩,⟨(R Z2695 u120 120),(R (R Z6593 u35 35) u99 99),(R Z2695 u120 120),(R Z2695 u120 120)⟩,⟨Z3462,Z7429,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3566,(R (R Z7459 u35 35) u99 99),(R u65 Z23 65)⟩,⟨Z1000,(R (R Z4793 u8 8) u72 72),Z1000,Z1000⟩,⟨Z1754,(R (R Z5770 u36 36) u120 120),Z1754,Z1754⟩,⟨Z2764,Z6682,Z2764,Z2764⟩⟩,⟨⟨(R Z352 u69 69),Z3835,(R (R Z7655 u35 35) u99 99),(R Z352 u69 69)⟩,⟨Z1167,(R (R (R Z4898 u8 8) u72 72) u120 120),Z1167,Z1167⟩,⟨(R (R Z2221 u99 99) u108 108),Z6016,(R (R Z2221 u99 99) u108 108),(R (R Z2221 u99 99) u108 108)⟩,⟨(R u121 Z2939 121),(R Z6829 u94 94),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z665 u69 69),Z4272,(R (R Z7791 u35 35) u99 99),(R Z665 u69 69)⟩,⟨(R u27 Z1371 27),Z5095,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2415,(R (R Z6313 u35 35) u99 99),Z2415,Z2415⟩,⟨Z3172,(R (R Z7109 u35 35) u99 99),Z3172,Z3172⟩⟩,⟨⟨Z813,Z4692,Z813,Z813⟩,⟨Z1522,Z5387,Z1522,Z1522⟩,⟨Z2583,(R Z6509 u94 94),Z2583,Z2583⟩,⟨Z3291,(R Z7349 u94 94),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3615,Z7502,(R u65 Z64 65)⟩,⟨Z1026,(R (R (R Z4822 u8 8) u72 72) u120 120),Z1026,Z1026⟩,⟨(R u101 Z1895 101),(R Z5848 u120 120),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2806,Z6736,Z2806,Z2806⟩⟩,⟨⟨(R u74 Z499 74),Z3879,(R Z7693 u94 94),(R u74 Z499 74)⟩,⟨Z1194,(R Z4948 u120 120),Z1194,Z1194⟩,⟨(R u37 Z2291 37),Z6132,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z2955 57),(R (R Z6852 u35 35) u99 99),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z701,Z4412,Z7843,Z701⟩,⟨(R u91 Z1393 91),Z5135,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2445,Z6353,Z2445,Z2445⟩,⟨(R Z3206 u94 94),Z7133,(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R (R Z4737 u8 8) u72 72),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u91 Z1584 91),Z5441,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2641 u99 99),Z6548,(R Z2641 u99 99),(R Z2641 u99 99)⟩,⟨Z3317,Z7383,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z141,Z3742,Z7530,Z141⟩,⟨(R u85 Z1069 85),(R (R Z4856 u8 8) u72 72),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u104 Z2042 104),(R (R Z5918 u35 35) u99 99),(R u104 Z2042 104),(R u104 Z2042 104)⟩,⟨(R Z2856 u120 120),Z6773,(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨(R u91 Z548 91),(R (R Z4000 u8 8) u72 72),(R Z7727 u94 94),(R u91 Z548 91)⟩,⟨Z1228,Z5033,Z1228,Z1228⟩,⟨Z2348,Z6164,Z2348,Z2348⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6881,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z752,(R Z4516 u36 36),Z752,Z752⟩,⟨(R u91 Z1426 91),Z5176,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u57 Z2499 57),Z6388,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3252,Z7165,Z3252,Z3252⟩⟩,⟨⟨Z918,(R (R Z4755 u8 8) u72 72),Z918,Z918⟩,⟨Z1623,(R Z5490 u120 120),Z1623,Z1623⟩,⟨(R Z2673 u36 36),(R (R Z6579 u35 35) u99 99),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3378,(R Z7400 u94 94),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R Z193 u72 72),Z3789,Z7562,(R Z193 u72 72)⟩,⟨Z1108,(R (R Z4876 u8 8) u72 72),Z1108,Z1108⟩,⟨Z2122,Z5992,Z2122,Z2122⟩,⟨(R Z2885 u40 40),(R Z6795 u94 94),(R Z2885 u40 40),(R Z2885 u40 40)⟩⟩,⟨⟨(R u74 Z605 74),Z4092,Z7762,(R u74 Z605 74)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5065,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2379 u102 102),Z6277,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨(R u57 Z3112 57),Z7076,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z775,(R Z4608 u120 120),Z775,Z775⟩,⟨Z1504,Z5214,Z1504,Z1504⟩,⟨Z2562,(R (R Z6459 u35 35) u99 99),Z2562,Z2562⟩,⟨Z3273,Z7310,Z3273,Z3273⟩⟩,⟨⟨(R u27 Z945 27),(R (R (R Z4774 u8 8) u36 36) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1655 u94 94),Z5693,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R Z2699 u120 120),(R (R Z6598 u35 35) u99 99),(R Z2699 u120 120),(R Z2699 u120 120)⟩,⟨Z3472,(R (R (R Z7435 u35 35) u94 94) u99 99),Z3472,Z3472⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3508,(R (R Z7444 u35 35) u99 99),(R u1 Z7 1)⟩,⟨(R u91 Z971 91),(R (R Z4781 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5737,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u101 Z2729 101),Z6658,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z300,Z3814,(R Z7633 u94 94),Z300⟩,⟨(R u6 Z1114 6),(R (R Z4882 u8 8) u72 72),(R u6 Z1114 6),(R u6 Z1114 6)⟩,⟨(R u74 Z2150 74),Z6005,(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R u57 Z2925 57),Z6802,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z637,Z4148,Z7767,Z637⟩,⟨(R Z1330 u10 10),(R Z5078 u36 36),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2389,Z6295,Z2389,Z2389⟩,⟨(R u121 Z3137 121),Z7081,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z783,(R Z4636 u120 120),Z783,Z783⟩,⟨Z1510,(R Z5307 u120 120),Z1510,Z1510⟩,⟨Z2568,Z6473,Z2568,Z2568⟩,⟨Z3278,Z7317,Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3575,Z7477,(R u65 Z32 65)⟩,⟨Z1006,(R (R Z4798 u8 8) u72 72),Z1006,Z1006⟩,⟨(R Z1763 u102 102),(R (R Z5779 u36 36) u120 120),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2776 u38 38),Z6692,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u65 Z443 65),Z3859,Z7673,(R u65 Z443 65)⟩,⟨Z1180,(R (R Z4903 u8 8) u72 72),Z1180,Z1180⟩,⟨(R u44 Z2230 44),Z6028,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2944 121),(R Z6836 u94 94),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u6 Z673 6),Z4304,(R (R Z7796 u35 35) u99 99),(R u6 Z673 6)⟩,⟨(R u91 Z1381 91),Z5102,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2430,Z6326,Z2430,Z2430⟩,⟨Z3179,Z7116,Z3179,Z3179⟩⟩,⟨⟨(R Z824 u72 72),(R Z4711 u120 120),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1553,Z5403,Z1553,Z1553⟩,⟨Z2588,(R Z6519 u94 94),Z2588,Z2588⟩,⟨Z3300,Z7357,Z3300,Z3300⟩⟩⟩,⟨⟨⟨Z88,Z3633,Z7510,Z88⟩,⟨Z1031,(R (R Z4838 u8 8) u72 72),Z1031,Z1031⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u102 102),Z5854,(R (R u101 (R Z1904 u69 69) 101) u102 102),(R (R u101 (R Z1904 u69 69) 101) u102 102)⟩,⟨Z2827,Z6743,Z2827,Z2827⟩⟩,⟨⟨(R u74 Z507 74),Z3884,(R (R (R Z7701 u35 35) u94 94) u99 99),(R u74 Z507 74)⟩,⟨Z1206,Z4988,Z1206,Z1206⟩,⟨(R u101 Z2313 101),Z6148,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2976 121),Z6870,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z726,Z4452,Z7849,Z726⟩,⟨(R u27 Z1399 27),(R Z5150 u36 36),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u104 Z2463 104),Z6362,(R u104 Z2463 104),(R u104 Z2463 104)⟩,⟨Z3211,(R (R Z7140 u35 35) u99 99),Z3211,Z3211⟩⟩,⟨⟨Z887,(R (R Z4743 u8 8) u72 72),Z887,Z887⟩,⟨(R u91 Z1592 91),Z5462,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2647,Z6553,Z2647,Z2647⟩,⟨Z3339,Z7388,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3749,(R (R Z7537 u35 35) u99 99),(R (R Z167 u8 8) u36 36)⟩,⟨(R u85 Z1079 85),(R (R (R Z4863 u8 8) u36 36) u72 72),(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R (R u104 (R (R Z2063 u72 72) u102 102) 104) u120 120),Z5973,(R (R u104 (R (R Z2063 u72 72) u102 102) 104) u120 120),(R (R u104 (R (R Z2063 u72 72) u102 102) 104) u120 120)⟩,⟨Z2863,Z6779,Z2863,Z2863⟩⟩,⟨⟨(R u91 Z558 91),(R (R Z4020 u8 8) u72 72),(R (R Z7738 u35 35) u99 99),(R u91 Z558 91)⟩,⟨(R Z1249 u120 120),Z5042,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R Z2355 u38 38),Z6248,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3052,Z7058,Z3052,Z3052⟩⟩,⟨⟨Z759,Z4536,Z759,Z759⟩,⟨Z1446,Z5182,Z1446,Z1446⟩,⟨Z2537,Z6396,Z2537,Z2537⟩,⟨Z3262,Z7170,Z3262,Z3262⟩⟩,⟨⟨Z926,(R (R Z4761 u8 8) u72 72),Z926,Z926⟩,⟨Z1630,(R Z5505 u120 120),Z1630,Z1630⟩,⟨Z2682,(R (R Z6585 u35 35) u99 99),Z2682,Z2682⟩,⟨Z3386,Z7407,Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3545,Z7450,(R u1 Z15 1)⟩,⟨(R u91 Z980 91),(R (R Z4785 u8 8) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5750,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u101 Z2738 101),Z6664,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3823,Z7646,(R (R Z324 u5 5) u8 8)⟩,⟨(R u85 Z1128 85),(R (R Z4887 u8 8) u72 72),(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u74 Z2162 74),Z6009,(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u121 Z2932 121),Z6819,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z643 u5 5),Z4164,(R (R Z7784 u35 35) u99 99),(R Z643 u5 5)⟩,⟨(R Z1355 u94 94),Z5085,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2404,(R Z6306 u94 94),Z2404,Z2404⟩,⟨(R u121 Z3144 121),Z7089,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R Z801 u8 8),Z4664,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1514,Z5361,Z1514,Z1514⟩,⟨Z2574,Z6480,Z2574,Z2574⟩,⟨Z3282,Z7337,Z3282,Z3282⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3591,Z7482,(R u6 (R u1 Z36 1) 6)⟩,⟨Z1014,(R (R Z4807 u8 8) u72 72),Z1014,Z1014⟩,⟨(R u104 Z1863 104),(R (R Z5785 u36 36) u120 120),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2784,Z6699,Z2784,Z2784⟩⟩,⟨⟨(R u74 Z488 74),Z3864,Z7678,(R u74 Z488 74)⟩,⟨Z1184,(R Z4917 u120 120),Z1184,Z1184⟩,⟨(R u44 Z2239 44),Z6124,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u57 Z2948 57),Z6843,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u6 Z680 6),Z4348,Z7836,(R u6 Z680 6)⟩,⟨(R u91 Z1385 91),(R Z5123 u120 120),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2434,Z6335,Z2434,Z2434⟩,⟨Z3187,(R Z7123 u94 94),Z3187,Z3187⟩⟩,⟨⟨(R Z828 u72 72),(R Z4720 u120 120),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u27 Z1560 27),Z5409,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2592,(R Z6526 u94 94),Z2592,Z2592⟩,⟨Z3309,Z7361,Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3641,(R Z7518 u94 94),(R u1 Z99 1)⟩,⟨Z1035,(R (R Z4846 u8 8) u72 72),Z1035,Z1035⟩,⟨(R u37 Z1974 37),(R Z5858 u120 120),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2831,Z6747,Z2831,Z2831⟩⟩,⟨⟨(R u74 Z511 74),(R (R Z3975 u8 8) u72 72),(R Z7718 u94 94),(R u74 Z511 74)⟩,⟨Z1214,(R (R Z5017 u36 36) u120 120),Z1214,Z1214⟩,⟨(R u101 Z2322 101),Z6155,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2980 121),Z6874,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z733,Z4468,Z733,Z733⟩,⟨(R u27 Z1403 27),(R Z5155 u36 36),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u104 Z2470 104),(R (R Z6366 u35 35) u99 99),(R u104 Z2470 104),(R u104 Z2470 104)⟩,⟨Z3236,(R (R Z7144 u35 35) u99 99),Z3236,Z3236⟩⟩,⟨⟨Z905,(R (R Z4748 u8 8) u72 72),Z905,Z905⟩,⟨Z1606,(R Z5470 u36 36),Z1606,Z1606⟩,⟨Z2652,Z6558,Z2652,Z2652⟩,⟨Z3353,Z7392,Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z182,Z3775,Z7554,Z182⟩,⟨(R u85 (R Z1091 u69 69) 85),(R (R (R Z4867 u8 8) u36 36) u72 72),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u121 Z2096 121),Z5984,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2870,(R (R Z6784 u35 35) u99 99),Z2870,Z2870⟩⟩,⟨⟨(R u44 Z574 44),(R (R (R Z4035 u8 8) u72 72) u120 120),Z7755,(R u44 Z574 44)⟩,⟨(R (R Z1253 u72 72) u120 120),Z5048,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨Z2361,Z6253,Z2361,Z2361⟩,⟨(R Z3099 u108 108),Z7066,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z766,Z4552,Z766,Z766⟩,⟨(R Z1473 u21 21),(R Z5187 u120 120),(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2548,(R Z6449 u94 94),Z2548,Z2548⟩,⟨Z3266,Z7297,Z3266,Z3266⟩⟩,⟨⟨Z931,(R (R Z4765 u8 8) u72 72),Z931,Z931⟩,⟨Z1642,Z5596,Z1642,Z1642⟩,⟨Z2689,(R (R Z6589 u35 35) u99 99),Z2689,Z2689⟩,⟨Z3443,Z7424,Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3551,(R (R Z7456 u35 35) u99 99),(R u65 Z19 65)⟩,⟨Z990,(R (R Z4790 u8 8) u72 72),Z990,Z990⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5761 u36 36),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u101 (R u85 Z2746 85) 101),Z6673,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R (R Z348 u69 69) u72 72),Z3829,Z7650,(R (R Z348 u69 69) u72 72)⟩,⟨Z1155,(R (R Z4891 u8 8) u72 72),Z1155,Z1155⟩,⟨(R (R Z2217 u99 99) u108 108),Z6013,(R (R Z2217 u99 99) u108 108),(R (R Z2217 u99 99) u108 108)⟩,⟨(R u121 Z2936 121),Z6825,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z654,(R Z4240 u120 120),(R (R Z7788 u35 35) u99 99),Z654⟩,⟨(R u27 Z1367 27),Z5091,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2412,Z6310,Z2412,Z2412⟩,⟨Z3158,Z7093,Z3158,Z3158⟩⟩,⟨⟨Z807,(R Z4680 u120 120),Z807,Z807⟩,⟨Z1519,(R Z5379 u36 36),Z1519,Z1519⟩,⟨Z2580,(R Z6496 u94 94),Z2580,Z2580⟩,⟨Z3288,(R Z7343 u94 94),Z3288,Z3288⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3604,Z7486,(R u6 (R u1 Z42 1) 6)⟩,⟨Z1021,(R (R Z4812 u8 8) u72 72),Z1021,Z1021⟩,⟨(R u37 Z1885 37),Z5799,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R (R Z2803 u102 102) u120 120),Z6710,(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩⟩,⟨⟨(R u74 Z496 74),Z3874,Z7683,(R u74 Z496 74)⟩,⟨(R u85 Z1189 85),Z4944,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u37 Z2281 37),(R Z6128 u94 94),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u57 Z2952 57),Z6847,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u6 Z691 6),Z4368,Z7840,(R u6 Z691 6)⟩,⟨(R u91 Z1390 91),Z5131,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2439,Z6340,Z2439,Z2439⟩,⟨Z3198,(R (R Z7128 u35 35) u99 99),Z3198,Z3198⟩⟩,⟨⟨(R u1 Z840 1),(R (R Z4733 u8 8) u72 72),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u27 Z1571 27),Z5431,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2618 u35 35),(R (R Z6536 u35 35) u99 99),(R Z2618 u35 35),(R Z2618 u35 35)⟩,⟨(R Z3314 u120 120),(R (R Z7367 u35 35) u99 99),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3666,Z7525,(R u65 Z125 65)⟩,⟨Z1039,(R (R Z4851 u8 8) u72 72),Z1039,Z1039⟩,⟨(R u101 Z1998 101),(R Z5871 u120 120),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R Z2853 u120 120),(R Z6768 u94 94),(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨(R u91 Z541 91),(R (R Z3988 u8 8) u72 72),(R Z7723 u94 94),(R u91 Z541 91)⟩,⟨(R Z1224 u8 8),Z5026,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2341,Z6159,Z2341,Z2341⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6878,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z749,(R Z4500 u120 120),Z749,Z749⟩,⟨(R u91 Z1423 91),Z5171,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u104 Z2481 104),Z6382,(R u104 Z2481 104),(R u104 Z2481 104)⟩,⟨Z3246,Z7162,Z3246,Z3246⟩⟩,⟨⟨Z911,(R (R Z4752 u8 8) u72 72),Z911,Z911⟩,⟨Z1620,Z5485,Z1620,Z1620⟩,⟨Z2660,Z6568,Z2660,Z2660⟩,⟨Z3373,Z7396,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3784,Z7559,(R Z190 u72 72)⟩,⟨Z1095,(R (R Z4873 u8 8) u72 72),Z1095,Z1095⟩,⟨Z2117,(R Z5988 u94 94),Z2117,Z2117⟩,⟨(R Z2880 u40 40),Z6790,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z596,(R (R Z4048 u8 8) u72 72),Z7759,Z596⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5056,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2374,(R (R Z6260 u35 35) u99 99),Z2374,Z2374⟩,⟨(R Z3103 u108 108),(R Z7071 u94 94),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z772,(R Z4588 u36 36),Z772,Z772⟩,⟨Z1501,Z5192,Z1501,Z1501⟩,⟨Z2558,Z6456,Z2558,Z2558⟩,⟨Z3270,Z7304,Z3270,Z3270⟩⟩,⟨⟨Z935,(R (R Z4769 u8 8) u72 72),Z935,Z935⟩,⟨Z1652,Z5661,Z1652,Z1652⟩,⟨(R Z2696 u120 120),(R (R Z6594 u35 35) u99 99),(R Z2696 u120 120),(R Z2696 u120 120)⟩,⟨Z3463,Z7430,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3568,(R (R Z7460 u35 35) u99 99),(R u65 Z25 65)⟩,⟨Z1001,(R (R Z4794 u8 8) u72 72),Z1001,Z1001⟩,⟨(R Z1759 u102 102),(R Z5771 u36 36),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2766,Z6684,Z2766,Z2766⟩⟩,⟨⟨(R u1 Z421 1),Z3837,(R (R Z7656 u35 35) u99 99),(R u1 Z421 1)⟩,⟨(R u85 Z1175 85),(R (R (R Z4899 u8 8) u72 72) u120 120),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u44 Z2224 44),Z6018,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z2940 121),(R (R (R Z6830 u35 35) u94 94) u99 99),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z666 u69 69),Z4288,(R (R Z7792 u35 35) u99 99),(R Z666 u69 69)⟩,⟨(R u27 Z1377 27),(R Z5098 u120 120),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2416,(R (R Z6314 u35 35) u99 99),Z2416,Z2416⟩,⟨Z3173,Z7112,Z3173,Z3173⟩⟩,⟨⟨Z815,(R Z4696 u120 120),Z815,Z815⟩,⟨Z1523,Z5390,Z1523,Z1523⟩,⟨Z2584,(R Z6510 u94 94),Z2584,Z2584⟩,⟨Z3293,(R Z7350 u94 94),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3616,(R (R Z7503 u35 35) u99 99),(R u65 Z65 65)⟩,⟨Z1027,(R (R Z4824 u8 8) u72 72),Z1027,Z1027⟩,⟨(R u101 Z1896 101),(R Z5849 u120 120),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2811,(R Z6737 u94 94),Z2811,Z2811⟩⟩,⟨⟨(R u74 Z500 74),Z3880,(R Z7695 u94 94),(R u74 Z500 74)⟩,⟨Z1199,Z4949,Z1199,Z1199⟩,⟨(R u101 Z2304 101),(R (R Z6133 u35 35) u99 99),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z2956 57),(R (R Z6853 u35 35) u99 99),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u74 Z704 74),Z4420,Z7845,(R u74 Z704 74)⟩,⟨Z1394,Z5136,Z1394,Z1394⟩,⟨(R u44 Z2447 44),Z6355,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨(R Z3207 u94 94),Z7134,(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨(R u65 Z866 65),(R (R Z4738 u8 8) u72 72),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1585 91),Z5443,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2642,Z6549,Z2642,Z2642⟩,⟨Z3321,Z7384,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3743,(R (R Z7533 u35 35) u99 99),(R Z162 u8 8)⟩,⟨(R u85 Z1070 85),(R (R Z4857 u8 8) u72 72),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R (R u104 (R Z2058 u102 102) 104) u120 120),Z5957,(R (R u104 (R Z2058 u102 102) 104) u120 120),(R (R u104 (R Z2058 u102 102) 104) u120 120)⟩,⟨(R Z2857 u120 120),Z6774,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R u91 Z550 91),(R (R Z4004 u8 8) u72 72),(R Z7728 u94 94),(R u91 Z550 91)⟩,⟨Z1229,Z5035,Z1229,Z1229⟩,⟨(R Z2350 u38 38),Z6165,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6882,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z753,Z4520,Z753,Z753⟩,⟨(R u91 Z1427 91),Z5177,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u121 Z2516 121),Z6389,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3257,Z7166,Z3257,Z3257⟩⟩,⟨⟨Z920,(R (R Z4757 u8 8) u72 72),Z920,Z920⟩,⟨Z1626,Z5491,Z1626,Z1626⟩,⟨Z2675,(R (R Z6580 u35 35) u99 99),Z2675,Z2675⟩,⟨Z3380,Z7401,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38),Z3799,Z7563,(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38)⟩,⟨(R u6 Z1109 6),(R (R Z4878 u8 8) u72 72),(R u6 Z1109 6),(R u6 Z1109 6)⟩,⟨(R u44 Z2128 44),(R (R Z5993 u35 35) u99 99),(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨(R u57 Z2915 57),Z6796,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z608,Z4104,Z7763,Z608⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5066,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2380 u102 102),Z6280,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨(R u57 Z3117 57),Z7077,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z776,Z4612,Z776,Z776⟩,⟨Z1505,Z5215,Z1505,Z1505⟩,⟨Z2563,(R (R Z6460 u35 35) u99 99),Z2563,Z2563⟩,⟨Z3274,(R (R Z7311 u35 35) u99 99),Z3274,Z3274⟩⟩,⟨⟨(R u27 Z954 27),(R (R Z4775 u8 8) u72 72),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1656 u94 94),Z5700,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2700,(R (R Z6600 u35 35) u99 99),Z2700,Z2700⟩,⟨Z3479,(R Z7438 u94 94),Z3479,Z3479⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37965 ok37965)
