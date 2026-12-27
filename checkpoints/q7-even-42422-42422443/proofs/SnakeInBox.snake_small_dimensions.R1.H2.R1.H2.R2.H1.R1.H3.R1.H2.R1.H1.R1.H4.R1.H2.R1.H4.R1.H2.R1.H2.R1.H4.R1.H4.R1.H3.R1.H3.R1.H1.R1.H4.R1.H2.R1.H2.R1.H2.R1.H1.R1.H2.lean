import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib
namespace Q7.Orbit112466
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
def fstPort (b : Bool) : Nat := if b then 0 else 52
def sndPort (b : Bool) : Nat := if b then 3 else 56
def common (b : Bool) : List Nat := if b then [1,2] else [48,60]
def exclL (b : Bool) : List Nat := if b then [4,8,16,32] else [20,36,53,54]
def exclR (b : Bool) : List Nat := if b then [7,11,19,35] else [24,40,57,58]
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
    (degree : ∀ p ∈ [0,3,52,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit112466
namespace Q7.Orbit112466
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

end Q7.Orbit112466
namespace Cert112466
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
end Cert112466
namespace Cert112466
open Q7.Orbit112466
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,3,52,56]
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
  if b then [13,14,21,22,25,26,28,31,37,38,41,42,44,47,49,50,55,59,61,62]
  else [5,6,9,10,12,15,17,18,23,27,29,30,33,34,39,43,45,46,51,63]
def which (s t x : Nat) := if x = 1 ∨ x = 48 then s else t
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
end Cert112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 3 52 56 = [1,1,2,4,6,6] := by decide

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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,3,52,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit112466
open Q7.Orbit112466 Cert112466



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
private def s30063 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3211577) (lf 90117) (lf 90117)) (node (lf 88521357582479) (lf 837768490630152220) (lf 88521357582479) (lf 88521357582479)) (node (lf 12685107373) (lf 1080977167783477326) (lf 12685107373) (lf 12685107373)) (node (lf 15638257865) (lf 990888684977258516) (lf 15638257865) (lf 15638257865))) (node (node (lf 1384593) (lf 3457387) (lf 1384593) (lf 1384593)) (node (lf 11879653541) (lf 7527082316872943042590) (lf 11879653541) (lf 11879653541)) (node (lf 7047094345) (lf 81370504740884) (lf 7047094345) (lf 7047094345)) (node (lf 17114734831) (lf 7674692296060883664922) (lf 17114734831) (lf 17114734831))) (node (node (lf 5436088337) (lf 1144001175226662917) (lf 5436088337) (lf 5436088337)) (node (lf 97318524477583) (lf 981879282807259180) (lf 97318524477583) (lf 97318524477583)) (node (lf 936862535504150670) (lf 5903633720499123699724) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 8121147495) (lf 120957419634726) (lf 8121147495) (lf 8121147495))) (node (node (lf 10805780631) (lf 1035941172919189582) (lf 10805780631) (lf 10805780631)) (node (lf 9002857885867424759972) (lf 1116991671688151092) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1126020317460381850) (lf 6125039686479826386958) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3293443))) (node (node (node (lf 1597573) (lf 3227973) (lf 1597573) (lf 1597573)) (node (lf 11208532131) (lf 1144016568389681180) (lf 11208532131) (lf 11208532131)) (node (lf 1548465) (lf 119852807929940) (lf 1548465) (lf 1548465)) (node (lf 892971) (lf 990910675210141716) (lf 892971) (lf 892971))) (node (node (lf 11476787339) (lf 3375481) (lf 11476787339) (lf 11476787339)) (node (lf 11611234443) (lf 8043708244528061857822) (lf 11611234443) (lf 11611234443)) (node (lf 99739700883462732043010058) (lf 138003474546720) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 132507192074449) (lf 6494001599448057430048) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 3422724115) (lf 837765197128482862) (lf 3422724115) (lf 3422724115)) (node (lf 62125695672361) (lf 9297969756748374245422) (lf 62125695672361) (lf 62125695672361)) (node (lf 132505178579145) (lf 7674566187574735667212) (lf 132505178579145) (lf 132505178579145)) (node (lf 16712130777) (lf 846777889176649784) (lf 16712130777) (lf 16712130777))) (node (node (lf 102815008776339) (lf 126452763508822) (lf 102815008776339) (lf 102815008776339)) (node (lf 135251876954262) (lf 9371873833230728282170) (lf 135251876954262) (lf 135251876954262)) (node (lf 6107619407) (lf 792711603903922190) (lf 6107619407) (lf 6107619407)) (lf 3244303))) (node (node (node (lf 1220741) (lf 3457359) (lf 1220741) (lf 1220741)) (node (lf 11611218085) (lf 136347495596060) (lf 11611218085) (lf 11611218085)) (node (lf 46734412161093) (lf 1144052852273938516) (lf 46734412161093) (lf 46734412161093)) (node (lf 2056395) (lf 6789140491931134230550) (lf 2056395) (lf 2056395))) (node (node (lf 112711552868493) (lf 3383707) (lf 112711552868493) (lf 112711552868493)) (node (lf 90673421238057828838834188) (lf 1144001175227121694) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12249124497688531386380) (lf 891816086956720188) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 974947) (lf 7674692299359418548256) (lf 974947) (lf 974947))) (node (node (lf 83417800140907063963435012) (lf 98964972683316) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16174686353) (lf 981880382318886958) (lf 16174686353) (lf 16174686353)) (node (lf 119860928987282) (lf 7674692288364302270476) (lf 119860928987282) (lf 119860928987282)) (node (lf 2072827) (lf 7674737355146901635140) (lf 2072827) (lf 2072827))) (node (node (lf 33537051025429) (lf 1144034161180262490) (lf 33537051025429) (lf 33537051025429)) (node (lf 12416622761) (lf 9298276008120105762874) (lf 12416622761) (lf 12416622761)) (node (lf 15906709669) (lf 6789077440436839301140) (lf 15906709669) (lf 15906709669)) (lf 3391773))) (node (node (node (lf 204817) (lf 3408225) (lf 204817) (lf 204817)) (node (lf 8486285992611741450374) (lf 1135043453861691420) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 127007486189767) (lf 9371981937213971415130) (lf 127007486189767) (lf 127007486189767)) (node (lf 1941709) (lf 7231844337501482516506) (lf 1941709) (lf 1941709))) (node (node (lf 113811198697611) (lf 126452897726492) (lf 113811198697611) (lf 113811198697611)) (node (lf 8707709976289488486540) (lf 810742496698466348) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8707854109071898132620) (lf 6789041407241773760524) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1728691) (lf 8560262115688654241824) (lf 1728691) (lf 1728691))) (node (node (lf 10268893331) (lf 1144016568860000314) (lf 10268893331) (lf 10268893331)) (node (lf 33538930286643) (lf 9371783757939645825076) (lf 33538930286643) (lf 33538930286643)) (node (lf 8120901717) (lf 990873291411587086) (lf 8120901717) (lf 8120901717)) (lf 2089087)) (node (node (lf 2214846487) (lf 810742494416699420) (lf 2214846487) (lf 2214846487)) (node (lf 1126003273486450842) (lf 1135019264605601868) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 131407277777063) (lf 6789122476433113088020) (lf 131407277777063) (lf 131407277777063)) (lf 3260711)))) (node (node (node (node (lf 286727) (lf 3326265) (lf 286727) (lf 286727)) (node (lf 87971601793174) (lf 98961818288156) (lf 87971601793174) (lf 87971601793174)) (node (lf 12685058221) (lf 8855419053356566134862) (lf 12685058221) (lf 12685058221)) (node (lf 136904835915945) (lf 990893083023835156) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1646761) (lf 3408241) (lf 1646761) (lf 1646761)) (node (lf 15637815465) (lf 9297969747952281223198) (lf 15637815465) (lf 15637815465)) (node (lf 14564270279) (lf 138003474448404) (lf 14564270279) (lf 14564270279)) (node (lf 16040911055) (lf 120956614328346) (lf 16040911055) (lf 16040911055))) (node (node (lf 11879456911) (lf 783720902088310828) (lf 11879456911) (lf 11879456911)) (node (lf 131403384938639) (lf 1135001672419557420) (lf 131403384938639) (lf 131403384938639)) (node (lf 1071970524325265550) (lf 5903651734897633214476) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 7986798679) (lf 7231970450385677025328) (lf 7986798679) (lf 7986798679))) (node (node (lf 12416393365) (lf 1144027564110495822) (lf 12416393365) (lf 12416393365)) (node (lf 9002857885867424645268) (lf 9371981916323250487348) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 138553297944780) (lf 720654009865863182) (lf 138553297944780) (lf 138553297944780)) (lf 3178761))) (node (node (node (lf 1204363) (lf 3162439) (lf 1204363) (lf 1204363)) (node (lf 12013887651) (lf 1135019264605519900) (lf 12013887651) (lf 12013887651)) (node (lf 1515681) (lf 138546787303508) (lf 1515681) (lf 1515681)) (node (lf 811083) (lf 990876590483390486) (lf 811083) (lf 811083))) (node (node (lf 7453250302387237781643) (lf 3473785) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12550758563) (lf 9298086841542593069086) (lf 12550758563) (lf 12550758563)) (node (lf 13758980235) (lf 972867686110003236) (lf 13758980235) (lf 13758980235)) (node (lf 16175177937) (lf 6936768493214165762080) (lf 16175177937) (lf 16175177937))) (node (node (lf 12013707411) (lf 95666437799982) (lf 12013707411) (lf 12013707411)) (node (lf 11216124826914795094032) (lf 9297996778346138517550) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 8855378520966094717072) (lf 7674584201973245181964) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16712114393) (lf 972878680487870520) (lf 16712114393) (lf 16712114393))) (node (node (lf 120409073868947) (lf 136348502523990) (lf 120409073868947) (lf 120409073868947)) (node (lf 1405189058262892584) (lf 981886979388653626) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 8523538511) (lf 846754799432466446) (lf 8523538511) (lf 8523538511)) (lf 3178773))) (node (node (node (lf 188423) (lf 3490133) (lf 188423) (lf 188423)) (node (lf 1368103) (lf 126450683002908) (lf 1368103) (lf 1368103)) (node (lf 11953868503918762827780) (lf 1135026961187029078) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 1941613) (lf 828744798969462806) (lf 1941613) (lf 1941613))) (node (node (lf 918828891447050372) (lf 86870344319004) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 95119232770189) (lf 9371927861033094037534) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724082829) (lf 138003474776124) (lf 114912724082829) (lf 114912724082829)) (node (lf 811059) (lf 891800691847708704) (lf 811059) (lf 811059))) (node (node (lf 810731505810817156) (lf 1116991672560844852) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 3959840803) (lf 1135002771931185198) (lf 3959840803) (lf 3959840803)) (node (lf 12544308436063486623764) (lf 120955674804236) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 2072701)) (node (node (lf 33537319477261) (lf 1144040757645852677) (lf 33537319477261) (lf 33537319477261)) (node (lf 1531963) (lf 927853679196356684) (lf 1531963) (lf 1531963)) (node (lf 16443285669) (lf 990874391325884436) (lf 16443285669) (lf 16443285669)) (lf 3178785))) (node (node (node (lf 598041) (lf 3514795) (lf 598041) (lf 598041)) (node (lf 3825541159) (lf 6862963501421172195358) (lf 3825541159) (lf 3825541159)) (node (lf 1035937878814244998) (lf 9372063008604333998182) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15906480301) (lf 990879889286758426) (lf 15906480301) (lf 15906480301))) (node (node (lf 7600842263877932630150) (lf 138547391594524) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 26941189349415) (lf 9150422824656682041388) (lf 26941189349415) (lf 26941189349415)) (node (lf 44535523106831) (lf 7674485122781442850828) (lf 44535523106831) (lf 44535523106831)) (node (lf 8121131093) (lf 7674638258362913259556) (lf 8121131093) (lf 8121131093))) (node (node (lf 1253401) (lf 112159246434380) (lf 1253401) (lf 1253401)) (node (lf 33538930286613) (lf 927840485056823348) (lf 33538930286613) (lf 33538930286613)) (node (lf 14564262040) (lf 6789077437138304417806) (lf 14564262040) (lf 14564262040)) (lf 140204511772910)) (node (node (lf 17044242358287) (lf 1035922479140667420) (lf 17044242358287) (lf 17044242358287)) (node (lf 1548349) (lf 9372026965513663807564) (lf 1548349) (lf 1548349)) (node (lf 1108016365787996358) (lf 7969714097152671875092) (lf 1108016365787996358) (lf 1108016365787996358)) (lf 3391789)))) (node (node (node (node (lf 548875) (lf 3473723) (lf 548875) (lf 548875)) (node (lf 1318945) (lf 1144013269854748700) (lf 1318945) (lf 1318945)) (node (lf 1135011022429913260) (lf 8855473096552094679118) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 16712016073) (lf 990895282047123476) (lf 16712016073) (lf 16712016073))) (node (node (lf 1812045835) (lf 3506545) (lf 1812045835) (lf 1812045835)) (node (lf 3154485291) (lf 9297996769550045495326) (lf 3154485291) (lf 3154485291)) (node (lf 15638012101) (lf 846761398985261082) (lf 15638012101) (lf 15638012101)) (node (lf 16040714415) (lf 990906277566218266) (lf 16040714415) (lf 16040714415))) (node (node (lf 14026940557) (lf 927836090164428844) (lf 14026940557) (lf 14026940557)) (node (lf 1071953480082866318) (lf 9371981911925203976236) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 7583965263) (lf 7305604284502109274124) (lf 7583965263) (lf 7583965263)) (node (lf 2089207) (lf 990895283926171696) (lf 2089207) (lf 2089207))) (node (node (lf 14564139161) (lf 131950321729620) (lf 14564139161) (lf 14564139161)) (node (lf 16577405079) (lf 9372080995515052818484) (lf 16577405079) (lf 16577405079)) (node (lf 1040475) (lf 8560009904213916385294) (lf 1040475) (lf 1040475)) (lf 3293449))) (node (node (node (lf 1597587) (lf 3342663) (lf 1597587) (lf 1597587)) (node (lf 88253503491431971867082756) (lf 981897974504865820) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5033730115) (lf 1117012562409111636) (lf 5033730115) (lf 5033730115)) (node (lf 109412288176133264657432618) (lf 6789122477532624715798) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 42333143965709) (lf 3375485) (lf 42333143965709) (lf 42333143965709)) (node (lf 26941055131661) (lf 1116979577060229150) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698504387) (lf 96763667529776) (lf 14698504387) (lf 14698504387)) (node (lf 16175145137) (lf 990888685782564896) (lf 16175145137) (lf 16175145137))) (node (node (lf 14161207443) (lf 1080959577006932014) (lf 14161207443) (lf 14161207443)) (node (lf 132503030849709) (lf 927837186521940014) (lf 132503030849709) (lf 132503030849709)) (node (lf 1728595) (lf 792710504392294412) (lf 1728595) (lf 1728595)) (node (lf 16712016057) (lf 120958896029756) (lf 16712016057) (lf 16712016057))) (node (node (lf 981886983952621714) (lf 139646903238742) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 11511308765289616048152) (lf 1135009369000951866) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 729169) (lf 120955809021966) (lf 729169) (lf 729169)) (lf 3326229))) (node (node (node (lf 1237127) (lf 3277145) (lf 1237127) (lf 1237127)) (node (lf 10847144907794660253702) (lf 139646433148956) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 918844288368394372) (lf 1135033558256894038) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 8389501005) (lf 7674692293861860409366) (lf 8389501005) (lf 8389501005))) (node (node (lf 81604190059559036492267526) (lf 98964972404764) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 130304007577765) (lf 9372026940224896368670) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306960662733) (lf 16846127166) (lf 130306960662733) (lf 130306960662733)) (node (lf 2056437) (lf 1044923081460006944) (lf 2056437) (lf 2056437))) (node (node (lf 98966248267908) (lf 927843786745823290) (lf 98966248267908) (lf 98966248267908)) (node (lf 12148170915) (lf 9372026949020989390894) (lf 12148170915) (lf 12148170915)) (node (lf 5973401671) (lf 990910674673270796) (lf 5973401671) (lf 5973401671)) (lf 1711436586065690684)) (node (node (lf 10478020865789331144716) (lf 1144046255808168048) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 94905178124558541550665754) (lf 1080976068271833164) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 134155989450916) (lf 693635710636474388) (lf 134155989450916) (lf 134155989450916)) (lf 3178789))) (node (node (node (lf 1253511) (lf 3424615) (lf 1253511) (lf 1253511)) (node (lf 7046766629) (lf 6862972508620426952734) (lf 7046766629) (lf 7046766629)) (node (lf 4899528773) (lf 138001326563388) (lf 4899528773) (lf 4899528773)) (node (lf 7584211023) (lf 990883187821690906) (lf 7584211023) (lf 7584211023))) (node (node (lf 1140973581) (lf 774706006252159006) (lf 1140973581) (lf 1140973581)) (node (lf 26941189316623) (lf 9150503889449974857772) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912858300615) (lf 5903624713299868942348) (lf 114912858300615) (lf 114912858300615)) (node (lf 7852433461) (lf 846766894060372004) (lf 7852433461) (lf 7852433461))) (node (node (lf 5972893719) (lf 1144026464464650316) (lf 5972893719) (lf 5972893719)) (node (lf 93091568025198314593337364) (lf 9298086853637220974644) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1794139) (lf 990874390923231246) (lf 1794139) (lf 1794139)) (lf 16980582641)) (node (node (lf 2080595983) (lf 918829986595848220) (lf 2080595983) (lf 2080595983)) (node (lf 33539064438813) (lf 981897974504915022) (lf 33539064438813) (lf 33539064438813)) (node (lf 66528037642343) (lf 7674584206371291693076) (lf 66528037642343) (lf 66528037642343)) (lf 3457327)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3350935) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10805829785) (lf 102260353220636) (lf 10805829785) (lf 10805829785)) (node (lf 69823216607263) (lf 9372026966613175435342) (lf 69823216607263) (lf 69823216607263)) (node (lf 909421) (lf 1044916484390240276) (lf 909421) (lf 909421))) (node (node (lf 10403029131) (lf 3424627) (lf 10403029131) (lf 10403029131)) (node (lf 3959775243) (lf 9150503881753393463326) (lf 3959775243) (lf 3959775243)) (node (lf 1663051) (lf 138003474497562) (lf 1663051) (lf 1663051)) (node (lf 13577312605488510992464) (lf 6789140497428692369440) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 7674638256168252850316) (lf 1080958477495304236) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 26941189365801) (lf 9372080991117006307372) (lf 26941189365801) (lf 26941189365801)) (node (lf 132505178595533) (lf 6125039685380314759180) (lf 132505178595533) (lf 132505178595533)) (node (lf 13872496543863466164312) (lf 7969876242132420296752) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 50031738724379) (lf 139647037456468) (lf 50031738724379) (lf 50031738724379)) (node (lf 135252279705766) (lf 8486430117691059191866) (lf 135252279705766) (lf 135252279705766)) (node (lf 712735) (lf 7305658328797149446158) (lf 712735) (lf 712735)) (lf 3244301))) (node (node (node (lf 172037) (lf 3440973) (lf 172037) (lf 172037)) (node (lf 99517413499043) (lf 1135020364117164060) (lf 99517413499043) (lf 99517413499043)) (node (lf 14161600707) (lf 1117024657037197396) (lf 14161600707) (lf 14161600707)) (node (lf 1941675) (lf 7674566193072293806102) (lf 1941675) (lf 1941675))) (node (node (lf 81000834017446539126980612) (lf 3473789) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 33538124849165) (lf 1035914782559617054) (lf 33538124849165) (lf 33538124849165)) (node (lf 42336231399437) (lf 138003474677808) (lf 42336231399437) (lf 42336231399437)) (node (lf 974965) (lf 7969822190140798730272) (lf 974965) (lf 974965))) (node (node (lf 1220629) (lf 837768495663366196) (lf 1220629) (lf 1220629)) (node (lf 11879686313) (lf 9371873826633658515502) (lf 11879686313) (lf 11879686313)) (node (lf 5704933395) (lf 6936804511016068513804) (lf 5704933395) (lf 5704933395)) (node (lf 1024123) (lf 990910677894496316) (lf 1024123) (lf 1024123))) (node (node (lf 18143888236565) (lf 1080983766262743130) (lf 18143888236565) (lf 18143888236565)) (node (lf 1515673) (lf 9371927876426256826426) (lf 1515673) (lf 1515673)) (node (lf 193519952724000) (lf 7969930266636251168782) (lf 193519952724000) (lf 193519952724000)) (lf 3277079))) (node (node (node (lf 204807) (lf 3440987) (lf 204807) (lf 204807)) (node (lf 11745419427) (lf 1135033558256893980) (lf 11745419427) (lf 11745419427)) (node (lf 98531217785703672605851654) (lf 1144046255204073558) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16980517101) (lf 120956345892886) (lf 16980517101) (lf 16980517101))) (node (node (lf 96217938927759) (lf 112159112134684) (lf 96217938927759) (lf 96217938927759)) (node (lf 130303739076749) (lf 783720898799976492) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886822541) (lf 5460875833932270125068) (lf 130305886822541) (lf 130305886822541)) (node (lf 2023635) (lf 7969930276531855818784) (lf 2023635) (lf 2023635))) (node (node (lf 10256777027746147745798) (lf 102260353220615) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1466515) (lf 7600896326860307644468) (lf 1466515) (lf 1466515)) (node (lf 103367511405016791359471638) (lf 6789068429939049660430) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 16980484317)) (node (node (lf 34636831121435) (lf 1144052852743716988) (lf 34636831121435) (lf 34636831121435)) (node (lf 103916399648923) (lf 981896874993303628) (lf 103916399648923) (lf 103916399648923)) (node (lf 108203214782563847118798918) (lf 990876590349172756) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3309861))) (node (node (node (lf 1253509) (lf 3309929) (lf 1253509) (lf 1253509)) (node (lf 11342766245) (lf 8486285987109820284958) (lf 11342766245) (lf 11342766245)) (node (lf 5436416069) (lf 846754801915494414) (lf 5436416069) (lf 5436416069)) (node (lf 8523735119) (lf 6936804518712649908250) (lf 8523735119) (lf 8523735119))) (node (node (lf 2214731789) (lf 86870344777758) (lf 2214731789) (lf 2214731789)) (node (lf 34637770711055) (lf 9371873825534146887724) (lf 34637770711055) (lf 34637770711055)) (node (lf 131405666967695) (lf 666609714825691148) (lf 131405666967695) (lf 131405666967695)) (node (lf 16980549813) (lf 7969930278730879074340) (lf 16980549813) (lf 16980549813))) (node (node (lf 3825475609) (lf 113258623844430) (lf 3825475609) (lf 3825475609)) (node (lf 101716973625493) (lf 1144013269855010868) (lf 101716973625493) (lf 101716973625493)) (node (lf 1126020867820241098) (lf 6493947546356924235790) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 139654890193136)) (node (node (lf 4228112407) (lf 1080959575597105180) (lf 4228112407) (lf 4228112407)) (node (lf 68723570810925) (lf 1135020364117213262) (lf 68723570810925) (lf 68723570810925)) (node (lf 13282196222757367775272) (lf 6936768486617095995412) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3424565))))) (node (node (node (node (node (lf 155653) (lf 3227961) (lf 155653) (lf 155653)) (node (lf 87421577519247) (lf 918833285130780700) (lf 87421577519247) (lf 87421577519247)) (node (lf 16980091067) (lf 1117005965339312206) (lf 16980091067) (lf 16980091067)) (node (lf 15638257833) (lf 828743699457835028) (lf 15638257833) (lf 15638257833))) (node (node (lf 1646737) (lf 3539307) (lf 1646737) (lf 1646737)) (node (lf 12416524453) (lf 7600869293167915466782) (lf 12416524453) (lf 12416524453)) (node (lf 7047159881) (lf 936830092997951508) (lf 7047159881) (lf 7047159881)) (node (lf 16175194319) (lf 7969840201240773361690) (lf 16175194319) (lf 16175194319))) (node (node (lf 5436219409) (lf 1144001175697211422) (lf 5436219409) (lf 5436219409)) (node (lf 131403519221927) (lf 1035922479141011500) (lf 131403519221927) (lf 131403519221927)) (node (lf 8781587041621250719886) (lf 6936651388628737638412) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8121147479) (lf 6936804530807277813808) (lf 8121147479) (lf 8121147479))) (node (node (lf 12416393367) (lf 1080977169192976462) (lf 12416393367) (lf 12416393367)) (node (lf 9002857885867424759956) (lf 1135006070466068532) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 139103053766861) (lf 6493974567954688507918) (lf 139103053766861) (lf 139103053766861)) (lf 3416479))) (node (node (node (lf 1138823) (lf 3260741) (lf 1138823) (lf 1138823)) (node (lf 11476967587) (lf 927853678659469340) (lf 11476967587) (lf 11476967587)) (node (lf 1548449) (lf 126450683002964) (lf 1548449) (lf 1548449)) (node (lf 909411) (lf 5903651740395191353366) (lf 909411) (lf 909411))) (node (node (lf 13624270987) (lf 3408249) (lf 13624270987) (lf 13624270987)) (node (lf 11745452195) (lf 8486430102297896402974) (lf 11745452195) (lf 11745452195)) (node (lf 13893214411) (lf 846766896543399972) (lf 13893214411) (lf 13893214411)) (node (lf 16175194321) (lf 6789149504627947126816) (lf 16175194321) (lf 16175194321))) (node (node (lf 1812127763) (lf 918829990421299246) (lf 1812127763) (lf 1812127763)) (node (lf 62125695672337) (lf 7600896323561772761134) (lf 62125695672337) (lf 62125695672337)) (node (lf 132505178579089) (lf 7969714092754625363980) (lf 132505178579089) (lf 132505178579089)) (node (lf 136905775456473) (lf 7674692312553558081592) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 120407194820755) (lf 131950321729622) (lf 120407194820755) (lf 120407194820755)) (node (lf 1515577) (lf 102260353433658) (lf 1515577) (lf 1515577)) (node (lf 8523571287) (lf 7674638246268285353998) (lf 8523571287) (lf 8523571287)) (lf 3260687))) (node (node (node (lf 1351813) (lf 3375445) (lf 1351813) (lf 1351813)) (node (lf 12148088997) (lf 138546787287068) (lf 12148088997) (lf 12148088997)) (node (lf 97926090784102505085681668) (lf 1035947767908483158) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 2056363) (lf 6936714444521079078934) (lf 2056363) (lf 2056363))) (node (node (lf 774698310208405636) (lf 3408255) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 97318390292645) (lf 8855419026968287068190) (lf 97318390292645) (lf 97318390292645)) (node (lf 12249124496039062568972) (lf 936852083230507068) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 974931) (lf 7969840204539308245024) (lf 974931) (lf 974931))) (node (node (lf 83418980732527781374738436) (lf 98965106901044) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 8855234388183685070992) (lf 1035923578652639278) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 48933972254741) (lf 7969840193544191967244) (lf 48933972254741) (lf 48933972254741)) (node (lf 2089211) (lf 7969930297422576746566) (lf 2089211) (lf 2089211))) (node (node (lf 33537051025421) (lf 1080990361923141637) (lf 33537051025421) (lf 33537051025421)) (node (lf 16711622837) (lf 9372062984415078187066) (lf 16711622837) (lf 16711622837)) (node (lf 16443580613) (lf 6936651393026784149524) (lf 16443580613) (lf 16443580613)) (lf 3440925))) (node (node (node (lf 335889) (lf 3440993) (lf 335889) (lf 335889)) (node (lf 1384489) (lf 1144050653250650140) (lf 1384489) (lf 1384489)) (node (lf 127007486173379) (lf 9372026973210245202010) (lf 127007486173379) (lf 127007486173379)) (node (lf 1941677) (lf 7305631313796454940698) (lf 1941677) (lf 1941677))) (node (node (lf 113811198828687) (lf 131950321729564) (lf 113811198828687) (lf 113811198828687)) (node (lf 8707709974640019669132) (lf 9297969755648862617644) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854107422429315212) (lf 6936615359831718608908) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1126035163149123762) (lf 6789194542823244169252) (lf 1126035163149123762) (lf 1126035163149123762))) (node (node (lf 10671562903) (lf 927853682350473292) (lf 10671562903) (lf 10671562903)) (node (lf 31339638579221) (lf 918833285802065972) (lf 31339638579221) (lf 31339638579221)) (node (lf 8120901705) (lf 5682272792713718054926) (lf 8120901705) (lf 8120901705)) (lf 8523800639)) (node (node (lf 34636831121423) (lf 837764092583575580) (lf 34636831121423) (lf 34636831121423)) (node (lf 1126003273486385306) (lf 1144026463994560588) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 135805324288199) (lf 6936696429023057936404) (lf 135805324288199) (lf 135805324288199)) (lf 3309863)))) (node (node (node (node (lf 548871) (lf 3359035) (lf 548871) (lf 548871)) (node (lf 87971601793166) (lf 1080962874132037660) (lf 87971601793166) (lf 87971601793166)) (node (lf 16980091061) (lf 9150566958536455831630) (lf 16980091061) (lf 16980091061)) (node (lf 16712081641) (lf 846758097967349780) (lf 16712081641) (lf 16712081641))) (node (node (lf 7379454317793767374980) (lf 3441009) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 15637881001) (lf 9371756724247253647390) (lf 15637881001) (lf 15637881001)) (node (lf 15638012103) (lf 846759199962005526) (lf 15638012103) (lf 15638012103)) (node (lf 16040911023) (lf 990899680496353306) (lf 16040911023) (lf 16040911023))) (node (node (lf 14026940559) (lf 810742499852582956) (lf 14026940559) (lf 14026940559)) (node (lf 792729753094504590) (lf 1144008871808516140) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 1712209) (lf 6493947545257412608012) (lf 1712209) (lf 1712209)) (node (lf 16712130791) (lf 7305757426680649449520) (lf 16712130791) (lf 16712130791))) (node (node (lf 14563877013) (lf 8926183508) (lf 14563877013) (lf 14563877013)) (node (lf 12416606359) (lf 9298239976024551850036) (lf 12416606359) (lf 12416606359)) (node (lf 16913244364) (lf 7674566188674247294990) (lf 16913244364) (lf 16913244364)) (lf 3211529))) (node (node (node (lf 1335435) (lf 3211591) (lf 1335435) (lf 1335435)) (node (lf 801734203301724323) (lf 1144026463994478620) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 1450145) (lf 139646433149012) (lf 1450145) (lf 1450145)) (node (lf 811051) (lf 6051252714582900473878) (lf 811051) (lf 811051))) (node (node (lf 1155085) (lf 3506553) (lf 1155085) (lf 1155085)) (node (lf 12550758539) (lf 9371873817837565493278) (lf 12550758539) (lf 12550758539)) (node (lf 13893198019) (lf 846767996055027750) (lf 13893198019) (lf 13893198019)) (node (lf 16175177905) (lf 792721499508572192) (lf 16175177905) (lf 16175177905))) (node (node (lf 14161191059) (lf 95666572017710) (lf 14161191059) (lf 14161191059)) (node (lf 11216124826914660876304) (lf 9371783754641110941742) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1080978823360118928) (lf 990882087370522636) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 136905641238745) (lf 7969930289725995352120) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 120409073868939) (lf 138547391594582) (lf 120409073868939) (lf 120409073868939)) (node (lf 1405189058262892568) (lf 1035930175722405946) (lf 1405189058262892568) (lf 1405189058262892568)) (node (lf 5839118367) (lf 7674692289463813898254) (lf 5839118367) (lf 5839118367)) (lf 3195157))) (node (node (node (lf 319495) (lf 3359063) (lf 319495) (lf 319495)) (node (lf 10846892702916925472774) (lf 131948912230428) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 112713432342723) (lf 1144034160575987798) (lf 112713432342723) (lf 112713432342723)) (node (lf 8389533805) (lf 846759197478977558) (lf 8389533805) (lf 8389533805))) (node (node (lf 918828891648401540) (lf 94567060045852) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 103915460059277) (lf 9298194927933650157598) (lf 103915460059277) (lf 103915460059277)) (node (lf 121509793849485) (lf 1044938474623098940) (lf 121509793849485) (lf 121509793849485)) (node (lf 679987) (lf 936836688792502304) (lf 679987) (lf 679987))) (node (node (lf 83572884127876) (lf 1144013270325116980) (lf 83572884127876) (lf 83572884127876)) (node (lf 3959840787) (lf 1144009971320143918) (lf 3959840787) (lf 3959840787)) (node (lf 12544308434414017740820) (lf 1044912086343729164) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 1711436586065756268)) (node (node (lf 33537050976269) (lf 1144040758115811430) (lf 33537050976269) (lf 33537050976269)) (node (lf 34638710399003) (lf 9371873843126332932172) (lf 34638710399003) (lf 34638710399003)) (node (lf 134156258181316) (lf 5903651739295679725588) (lf 134156258181316) (lf 134156258181316)) (lf 3211553))) (node (node (node (lf 598057) (lf 3539297) (lf 598057) (lf 598057)) (node (lf 7046766631) (lf 774706003098042398) (lf 7046766631) (lf 7046766631)) (node (lf 1035941177416278150) (lf 9372063014101892137072) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1957999) (lf 990882088310046746) (lf 1957999) (lf 1957999))) (node (node (lf 7600842271574581174406) (lf 138547525812252) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 34637904994347) (lf 9297996777246626889772) (lf 34637904994347) (lf 34637904994347)) (node (lf 5436465167) (lf 7969633027961332547596) (lf 5436465167) (lf 5436465167)) (node (lf 8121131061) (lf 828752495550857252) (lf 8121131061) (lf 8121131061))) (node (node (lf 1677910037) (lf 1035940071326973957) (lf 1677910037) (lf 1677910037)) (node (lf 31339638464533) (lf 8486430114392524308532) (lf 31339638464533) (lf 31339638464533)) (node (lf 16644776088) (lf 6936651389728249266190) (lf 16644776088) (lf 16644776088)) (lf 2089213)) (node (node (lf 34636696870935) (lf 1116987273641295900) (lf 34636696870935) (lf 34636696870935)) (node (lf 33539064504365) (lf 9372062994310682837068) (lf 33539064504365) (lf 33539064504365)) (node (lf 1108016365787996326) (lf 990879888884105236) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3440941)))) (node (node (node (node (lf 286739) (lf 3506491) (lf 286739) (lf 286739)) (node (lf 2214846493) (lf 918836583665713180) (lf 2214846493) (lf 2214846493)) (node (lf 34638576082975) (lf 9298194954321929224270) (lf 34638576082975) (lf 34638576082975)) (node (lf 16712016041) (lf 936830091722735636) (lf 16712016041) (lf 16712016041))) (node (node (lf 5033271307) (lf 3539313) (lf 5033271307) (lf 5033271307)) (node (lf 3959791659) (lf 9371783745845017919518) (lf 3959791659) (lf 3959791659)) (node (lf 14564335817) (lf 1130506870898262042) (lf 14564335817) (lf 14564335817)) (node (lf 9372026984762097385646) (lf 990910675612794906) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 11879587985) (lf 94566926155820) (lf 11879587985) (lf 11879587985)) (node (lf 1071953480082833550) (lf 9372026947921477763116) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 7583965261) (lf 7674539165976971395084) (lf 7583965261) (lf 7583965261)) (node (lf 2023655) (lf 8560136023695180660784) (lf 2023655) (lf 2023655))) (node (node (lf 1269787) (lf 136348368306260) (lf 1269787) (lf 1269787)) (node (lf 12013854871) (lf 918836584336949306) (lf 12013854871) (lf 12013854871)) (node (lf 745503) (lf 7674584203072756809742) (lf 745503) (lf 745503)) (lf 3326217))) (node (node (node (lf 1597603) (lf 3244363) (lf 1597603) (lf 1597603)) (node (lf 10773096719422698307588) (lf 1035941170838618140) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 13356277955) (lf 1135026961187029076) (lf 13356277955) (lf 13356277955)) (node (lf 1958125) (lf 6936696430122569564182) (lf 1958125) (lf 1958125))) (node (node (lf 42334217805837) (lf 3391869) (lf 42334217805837) (lf 42334217805837)) (node (lf 33538393350181) (lf 1134993975838146590) (lf 33538393350181) (lf 33538393350181)) (node (lf 14698504331) (lf 936845486160740400) (lf 14698504331) (lf 14698504331)) (node (lf 132506789224625) (lf 6936804522011184791584) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12013756563) (lf 1116988374025961518) (lf 12013756563) (lf 12013756563)) (node (lf 11879702697) (lf 8486430111093989425198) (lf 11879702697) (lf 11879702697)) (node (lf 5839167571) (lf 7674638245168773726220) (lf 5839167571) (lf 5839167571)) (node (lf 16711884985) (lf 7969885255928744820796) (lf 16711884985) (lf 16711884985))) (node (node (lf 981886983952621706) (lf 139646433148935) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1515701) (lf 1144016568389910586) (lf 1515701) (lf 1515701)) (node (lf 729121) (lf 7305793436785970806798) (lf 729121) (lf 729121)) (lf 3162391))) (node (node (node (lf 1368199) (lf 3293529) (lf 1368199) (lf 1368199)) (node (lf 10847144907794593103878) (lf 1117012562409111580) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1630279) (lf 1144040757645852758) (lf 1630279) (lf 1630279)) (node (lf 8389500973) (lf 7969840199041750106134) (lf 8389500973) (lf 8389500973))) (node (node (lf 81605370651179753903570950) (lf 98965106622492) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 130304007577741) (lf 9298275992726942973982) (lf 130304007577741) (lf 130304007577741)) (node (lf 121510062301325) (lf 138003474939984) (lf 121510062301325) (lf 121510062301325)) (node (lf 2007251) (lf 990899680899006496) (lf 2007251) (lf 2007251))) (node (node (lf 1237015) (lf 102263507550266) (lf 1237015) (lf 1237015)) (node (lf 12148170899) (lf 9298276001523035996206) (lf 12148170899) (lf 12148170899)) (node (lf 5973401623) (lf 5534689832924518449166) (lf 5973401623) (lf 5973401623)) (lf 14020088513050675347516)) (node (node (lf 1302559) (lf 1135043454465704056) (lf 1302559) (lf 1302559)) (node (lf 94905178124558541550600218) (lf 1117004865827668044) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 134156257886372) (lf 7305604288900155785236) (lf 134156257886372) (lf 134156257886372)) (lf 3195173))) (node (node (node (lf 1384583) (lf 3457383) (lf 1384583) (lf 1384583)) (node (lf 3825606697) (lf 7527055295275178770462) (lf 3825606697) (lf 3825606697)) (node (lf 5436416071) (lf 846753702403866636) (lf 5436416071) (lf 5436416071)) (node (lf 7584210991) (lf 6936768489915630878746) (lf 7584210991) (lf 7584210991))) (node (node (lf 2214731791) (lf 810734803271188510) (lf 2214731791) (lf 2214731791)) (node (lf 34637904994319) (lf 9298077842039919706156) (lf 34637904994319) (lf 34637904994319)) (node (lf 114912858300559) (lf 6124985642184786214924) (lf 114912858300559) (lf 114912858300559)) (node (lf 2040053) (lf 7674692301558441803812) (lf 2040053) (lf 2040053))) (node (node (lf 2214797333) (lf 1144026464598868044) (lf 2214797333) (lf 2214797333)) (node (lf 93091568025196665124454420) (lf 9371873829932193398836) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12765696388194831515674) (lf 8559964868217642598414) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 2072825)) (node (node (lf 4228112411) (lf 927837185984806940) (lf 4228112411) (lf 4228112411)) (node (lf 68723570860077) (lf 1035941170838667342) (lf 68723570860077) (lf 68723570860077)) (node (lf 62129454243913) (lf 990882087907393556) (lf 62129454243913) (lf 62129454243913)) (lf 3211569)))) (node (node (node (node (lf 1138821) (lf 3547567) (lf 1138821) (lf 1138821)) (node (lf 10805829777) (lf 1080966172666970140) (lf 10805829777) (lf 10805829777)) (node (lf 1432213954964602910) (lf 9298276019115222040654) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 893027) (lf 990899680093700116) (lf 893027) (lf 893027))) (node (node (lf 11476770955) (lf 3506547) (lf 11476770955) (lf 11476770955)) (node (lf 11745468587) (lf 9371864810638310735902) (lf 11745468587) (lf 11745468587)) (node (lf 5302231115) (lf 846764697520144416) (lf 5302231115) (lf 5302231115)) (node (lf 13577312605488510992432) (lf 6936714450018637217824) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1204243) (lf 1135001673023848492) (lf 1204243) (lf 1204243)) (node (lf 62125695688749) (lf 6862999539014284247086) (lf 62125695688749) (lf 62125695688749)) (node (lf 114912858316945) (lf 6493974566855176880140) (lf 114912858316945) (lf 114912858316945)) (node (lf 13872496543863466164280) (lf 7969930285327948841008) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 50031738740763) (lf 119855693643862) (lf 50031738740763) (lf 50031738740763)) (node (lf 135252279705750) (lf 8855364999165921312826) (lf 135252279705750) (lf 135252279705750)) (node (lf 1040463) (lf 7674593210272011567118) (lf 1040463) (lf 1040463)) (lf 3260685))) (node (node (node (lf 303109) (lf 3457357) (lf 303109) (lf 303109)) (node (lf 11611185315) (lf 1144027563506122780) (lf 11611185315) (lf 11611185315)) (node (lf 14161633475) (lf 1144046255204073556) (lf 14161633475) (lf 14161633475)) (node (lf 2056431) (lf 7969714098252183502870) (lf 2056431) (lf 2056431))) (node (node (lf 81000834017453136398098436) (lf 3506557) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 90673421238059478307651620) (lf 1080950779504410654) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 44535388872717) (lf 846777891659677752) (lf 44535388872717) (lf 44535388872717)) (node (lf 958563) (lf 990893083829141536) (lf 958563) (lf 958563))) (node (node (lf 29139004497941) (lf 918833288956182580) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879686289) (lf 95663283666990) (lf 11879686289) (lf 11879686289)) (node (lf 6107619411) (lf 7674674273965792755724) (lf 6107619411) (lf 6107619411)) (node (lf 1040507) (lf 972891874627551294) (lf 1040507) (lf 1040507))) (node (node (lf 18143888236557) (lf 1144034160575987717) (lf 18143888236557) (lf 18143888236557)) (node (lf 2039993) (lf 9371981919621785370682) (lf 2039993) (lf 2039993)) (node (lf 843875) (lf 990906276760911886) (lf 843875) (lf 843875)) (lf 3293463))) (node (node (node (lf 598023) (lf 3473755) (lf 598023) (lf 598023)) (node (lf 127005338427555) (lf 1144040757645852700) (lf 127005338427555) (lf 127005338427555)) (node (lf 98531217821732469624815622) (lf 1135043453861691478) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16175177933) (lf 6493974574551758274586) (lf 16175177933) (lf 16175177933))) (node (node (lf 113810124972175) (lf 5637373959) (lf 113810124972175) (lf 113810124972175)) (node (lf 6936768500368374268044) (lf 783720898934194220) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130306960629901) (lf 5903597691702104670220) (lf 130306960629901) (lf 130306960629901)) (node (lf 2023603) (lf 990906277968871456) (lf 2023603) (lf 2023603))) (node (node (lf 10256777031044749778950) (lf 102263641784378) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 12550824099) (lf 837768492509249588) (lf 12550824099) (lf 12550824099)) (node (lf 5973401685) (lf 666610814337318926) (lf 5973401685) (lf 5973401685)) (lf 16980484285)) (node (node (lf 2214846491) (lf 927828389891653660) (lf 2214846491) (lf 2214846491)) (node (lf 103916399583387) (lf 1035940071327055948) (lf 103916399583387) (lf 103916399583387)) (node (lf 108203214782563847118798886) (lf 6051252713483388846100) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3162407))) (node (node (node (lf 1384581) (lf 3342697) (lf 1384581) (lf 1384581)) (node (lf 11879653543) (lf 9297942726354516951070) (lf 11879653543) (lf 11879653543)) (node (lf 5973286981) (lf 936826794463068174) (lf 5973286981) (lf 5973286981)) (node (lf 8523735087) (lf 990893083426488346) (lf 8523735087) (lf 8523735087))) (node (node (lf 3288473613) (lf 86870478995486) (lf 3288473613) (lf 3288473613)) (node (lf 91277957943850287122169894) (lf 94563772039212) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 113813078204559) (lf 7674512144379207122956) (lf 113813078204559) (lf 113813078204559)) (node (lf 2007221) (lf 990906278237306916) (lf 2007221) (lf 2007221))) (node (node (lf 5972959257) (lf 113255469662215) (lf 5972959257) (lf 5972959257)) (node (lf 134702591025301) (lf 981883680853770292) (lf 134702591025301) (lf 134702591025301)) (node (lf 1126020867820241050) (lf 693632412101591054) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3162371)) (node (node (lf 4228112399) (lf 1116988373152940060) (lf 4228112399) (lf 4228112399)) (node (lf 68723570810909) (lf 1144027563506171982) (lf 68723570810909) (lf 68723570810909)) (node (lf 13282196226605859799080) (lf 792714902438805524) (lf 13282196226605859799080) (lf 13282196226605859799080)) (lf 3473717))))) (node (node (node (node (node (lf 548869) (lf 3277113) (lf 548869) (lf 548869)) (node (lf 720663361889681550) (lf 927840484519739420) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 103916399665325) (lf 1135020364117229646) (lf 103916399665325) (lf 103916399665325)) (node (lf 132506789404841) (lf 7674674278363839266836) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1384601) (lf 3285391) (lf 1384601) (lf 1384601)) (node (lf 15637749925) (lf 810734800117071902) (lf 15637749925) (lf 15637749925)) (node (lf 13490512069) (lf 972858890016981012) (lf 13490512069) (lf 13490512069)) (node (lf 16175194287) (lf 990895282449776666) (lf 16175194287) (lf 16175194287))) (node (node (lf 9731956877) (lf 1144001175226662919) (lf 9731956877) (lf 9731956877)) (node (lf 131403519221903) (lf 1080958476085805100) (lf 131403519221903) (lf 131403519221903)) (node (lf 1071971074416656526) (lf 675616914080448524) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 8523800679) (lf 7969822198936891752496) (lf 8523800679) (lf 8523800679))) (node (node (lf 14563877015) (lf 1135020364721520718) (lf 14563877015) (lf 14563877015)) (node (lf 9002839869819446395028) (lf 1144013269855027252) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14832845004) (lf 6789122473134578204686) (lf 14832845004) (lf 14832845004)) (lf 3514795))) (node (node (node (lf 1204359) (lf 3293509) (lf 1204359) (lf 1204359)) (node (lf 12013838499) (lf 112155958018076) (lf 12013838499) (lf 12013838499)) (node (lf 12416589985) (lf 131948912230484) (lf 12416589985) (lf 12416589985)) (node (lf 909387) (lf 6936669408524805292054) (lf 909387) (lf 909387))) (node (node (lf 11476885643) (lf 3424633) (lf 11476885643) (lf 11476885643)) (node (lf 12550791339) (lf 8855364983772758523934) (lf 12550791339) (lf 12550791339)) (node (lf 13758980291) (lf 936838889090973732) (lf 13758980291) (lf 13758980291)) (node (lf 16175194289) (lf 747685503234785312) (lf 16175194289) (lf 16175194289))) (node (node (lf 10134659219) (lf 927837189676056622) (lf 10134659219) (lf 10134659219)) (node (lf 11215841098488869093392) (lf 837765193840148526) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1080978823360118984) (lf 990879888347234316) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 136905775325369) (lf 7969840217733447778360) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 120407194820747) (lf 136347495612421) (lf 120407194820747) (lf 120407194820747)) (node (lf 66524279119913) (lf 1116994970223018042) (lf 66524279119913) (lf 66524279119913)) (node (lf 8523571279) (lf 990888684574605326) (lf 8523571279) (lf 8523571279)) (lf 3293455))) (node (node (node (lf 1613957) (lf 3424597) (lf 1613957) (lf 1613957)) (node (lf 12148121765) (lf 139646433132572) (lf 12148121765) (lf 12148121765)) (node (lf 11953832472922519257092) (lf 1080983764853276758) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1663147) (lf 6936768487716607623190) (lf 1663147) (lf 1663147))) (node (node (lf 918813498284261508) (lf 3441023) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 97318390292621) (lf 9150566932148176764958) (lf 97318390292621) (lf 97318390292621)) (node (lf 12249124497688531337228) (lf 972880880249536572) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 974899) (lf 990895282852429856) (lf 974899) (lf 974899))) (node (node (lf 83418980840614172431630340) (lf 1035926877187244037) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1466419) (lf 1080959575597432878) (lf 1466419) (lf 1466419)) (node (lf 12544308436063486623812) (lf 990895281510252556) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2056411) (lf 990906280519008326) (lf 2056411) (lf 2056411))) (node (node (lf 18143888187405) (lf 1117019159478976517) (lf 18143888187405) (lf 18143888187405)) (node (lf 16711622825) (lf 9372080998813587701818) (lf 16711622825) (lf 16711622825)) (node (lf 16443580581) (lf 675621312126959636) (lf 16443580581) (lf 16443580581)) (lf 3490077))) (node (node (node (lf 598033) (lf 3473761) (lf 598033) (lf 598033)) (node (lf 2751782949) (lf 1144052852273938460) (lf 2751782949) (lf 2751782949)) (node (lf 927851487757353094) (lf 9372063002007264231514) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 16980484301) (lf 7674566195271317061658) (lf 16980484301) (lf 16980484301))) (node (node (lf 6420178585566483398790) (lf 131950455947292) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8707709976289488437388) (lf 9371756731943835041836) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1695823) (lf 639588117061419020) (lf 1695823) (lf 1695823)) (node (lf 2007157) (lf 6936768495413189017636) (lf 2007157) (lf 2007157))) (node (node (lf 10671546515) (lf 112159112200268) (lf 10671546515) (lf 10671546515)) (node (lf 33538661834773) (lf 9150503893848021368884) (lf 33538661834773) (lf 33538661834773)) (node (lf 103972048106303450790821912) (lf 5903633721598635327502) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 14093884496544902529086)) (node (node (lf 2214846479) (lf 927836086473162780) (lf 2214846479) (lf 2214846479)) (node (lf 9224218816401005428890) (lf 9150566957436944203852) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 135805324288167) (lf 720657308400746516) (lf 135805324288167) (lf 135805324288167)) (lf 3326247)))) (node (node (node (node (lf 155659) (lf 3391803) (lf 155659) (lf 155659)) (node (lf 87971601760398) (lf 1116991671687872540) (lf 87971601760398) (lf 87971601760398)) (node (lf 16980091053) (lf 9298140911126400680014) (lf 16980091053) (lf 16980091053)) (node (lf 16175145161) (lf 7674692292762348781588) (lf 16175145161) (lf 16175145161))) (node (node (lf 1138699) (lf 3457393) (lf 1138699) (lf 1138699)) (node (lf 8560118009301034123428) (lf 7527109338470707314718) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14027399365) (lf 138003474464790) (lf 14027399365) (lf 14027399365)) (node (lf 17114718415) (lf 990900780007997466) (lf 17114718415) (lf 17114718415))) (node (node (lf 10805715085) (lf 837764097616855084) (lf 10805715085) (lf 10805715085)) (node (lf 1071953480082866342) (lf 9150566939844758159404) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 5436465229) (lf 6936669403027247153164) (lf 5436465229) (lf 5436465229)) (node (lf 2040055) (lf 7674692308155511570480) (lf 2040055) (lf 2040055))) (node (node (lf 12416458905) (lf 126450682986501) (lf 12416458905) (lf 12416458905)) (node (lf 12416508055) (lf 9372026952319524274228) (lf 12416508055) (lf 12416508055)) (node (lf 745559) (lf 7969714093854136991758) (lf 745559) (lf 745559)) (lf 3227913))) (node (node (node (lf 1597579) (lf 3260743) (lf 1597579) (lf 1597579)) (node (lf 1351717) (lf 113255335444508) (lf 1351717) (lf 1351717)) (node (lf 103366442483872) (lf 1035947767908483156) (lf 103366442483872) (lf 103366442483872)) (node (lf 1007691) (lf 6125039690877872898070) (lf 1007691) (lf 1007691))) (node (node (lf 42334217674763) (lf 3187075) (lf 42334217674763) (lf 42334217674763)) (node (lf 6862972516324592599178) (lf 86867190644766) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14698537163) (lf 846773493613166640) (lf 14698537163) (lf 14698537163)) (node (lf 132507057660081) (lf 7674638256163890004000) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10403111059) (lf 1035923578652311557) (lf 10403111059) (lf 10403111059)) (node (lf 11879702701) (lf 918829987267182638) (lf 11879702701) (lf 11879702701)) (node (lf 1080978823360086160) (lf 747674508118507532) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 136905641107641) (lf 936852081955291196) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 837756402512576650) (lf 138547525812310) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 11511308765289616048152) (lf 1080966172667199546) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 8523538463) (lf 990895281644470286) (lf 8523538463) (lf 8523538463)) (lf 3277077))) (node (node (node (lf 581639) (lf 3424599) (lf 581639) (lf 581639)) (node (lf 88859811084653856798556166) (lf 136347495612444) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13758931139) (lf 1080990361923141718) (lf 13758931139) (lf 13758931139)) (node (lf 7584194637) (lf 7231970436092025864214) (lf 7584194637) (lf 7584194637))) (node (node (lf 43432789811215) (lf 95666437472284) (lf 43432789811215) (lf 43432789811215)) (node (lf 103915728511141) (lf 9371981904228622581790) (lf 103915728511141) (lf 103915728511141)) (node (lf 121510062301381) (lf 114355853721662) (lf 121510062301381) (lf 121510062301381)) (node (lf 111830139851395718072385586) (lf 972865486348337184) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 810731505810817156) (lf 1144013270459334708) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1482931) (lf 9150566940944269787182) (lf 1482931) (lf 1482931)) (node (lf 12544308436063486509076) (lf 7969930265536739541004) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 14020088513050675347516)) (node (node (lf 10478020867438799962132) (lf 1135039056419192944) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 34638576115739) (lf 112155958083660) (lf 34638576115739) (lf 34638576115739)) (node (lf 134156258181284) (lf 6493947549655459119124) (lf 134156258181284) (lf 134156258181284)) (lf 3244321))) (node (node (node (lf 79791760605869320014184452) (lf 3359079) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 3288670245) (lf 9297933719155262193694) (lf 3288670245) (lf 3288670245)) (node (lf 1035941177349128326) (lf 9372081028500401651824) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7584211047) (lf 6494001596149522546714) (lf 7584211047) (lf 7584211047))) (node (node (lf 7600842271574514024582) (lf 139646903238684) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 26941189349391) (lf 9371783753541599313964) (lf 26941189349391) (lf 26941189349391)) (node (lf 5302181903) (lf 990869992742436876) (lf 5302181903) (lf 5302181903)) (node (lf 8389566549) (lf 7674674287159932289060) (lf 8389566549) (lf 8389566549))) (node (node (lf 2214797335) (lf 1080976069681348684) (lf 2214797335) (lf 2214797335)) (node (lf 33538661720085) (lf 8855364995867386429492) (lf 33538661720085) (lf 33538661720085)) (node (lf 136354006106264) (lf 675618013592076302) (lf 136354006106264) (lf 136354006106264)) (lf 2089209)) (node (node (lf 2080595991) (lf 1135001672419213340) (lf 2080595991) (lf 2080595991)) (node (lf 33539064504349) (lf 9372081008709192351820) (lf 33539064504349) (lf 33539064504349)) (node (lf 1108016365720617126) (lf 6493992585651732906004) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3457325)))) (node (node (node (node (lf 548883) (lf 3522875) (lf 548883) (lf 548883)) (node (lf 2214830097) (lf 927843783054671900) (lf 2214830097) (lf 2214830097)) (node (lf 69823216705583) (lf 9150666037728258162766) (lf 69823216705583) (lf 69823216705583)) (node (lf 136905372803241) (lf 972858889278570516) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1812062219) (lf 3359091) (lf 1812062219) (lf 1812062219)) (node (lf 3959808043) (lf 918821191174160414) (lf 3959808043) (lf 3959808043)) (node (lf 15638077641) (lf 137999044558874) (lf 15638077641) (lf 15638077641)) (node (lf 1974385) (lf 6125057710773940551712) (lf 1974385) (lf 1974385))) (node (node (lf 14027071633) (lf 94566926172204) (lf 14027071633) (lf 14027071633)) (node (lf 1071952929991475342) (lf 9298276000423524368428) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 7583965257) (lf 7969687071156861091852) (lf 7583965257) (lf 7583965257)) (node (lf 2039929) (lf 120958090723376) (lf 2039929) (lf 2039929))) (node (node (lf 32437673631771) (lf 138547391594580) (lf 32437673631771) (lf 32437673631771)) (node (lf 16577257623) (lf 9371864826031473524794) (lf 16577257623) (lf 16577257623)) (node (lf 712783) (lf 6789149494732342476814) (lf 712783) (lf 712783)) (lf 3178765))) (node (node (node (lf 7158066364012550996100) (lf 3375437) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10773132748219717271556) (lf 1080977167783411740) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 14161584323) (lf 1144034160575987796) (lf 14161584323) (lf 14161584323)) (node (lf 2056429) (lf 720658407912374294) (lf 2056429) (lf 2056429))) (node (node (lf 80999653353768227677749252) (lf 3416479) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941055082509) (lf 1144001175227105310) (lf 26941055082509) (lf 26941055082509)) (node (lf 8043708269824413548682) (lf 936845487771353136) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16174948529) (lf 828750296527601696) (lf 16174948529) (lf 16174948529))) (node (node (lf 14161240211) (lf 1135002772535476270) (lf 14161240211) (lf 14161240211)) (node (lf 11879702673) (lf 9150512897748741242926) (lf 11879702673) (lf 11879702673)) (node (lf 6107603027) (lf 7969786150348663422988) (lf 6107603027) (lf 6107603027)) (node (lf 136904835801273) (lf 7969930291925018607676) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 981886983751221386) (lf 139647037456470) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 16711622837) (lf 9150566947541339553850) (lf 16711622837) (lf 16711622837)) (node (lf 663585) (lf 7674728318260832927758) (lf 663585) (lf 663585)) (lf 3211543))) (node (node (node (lf 1630343) (lf 3359067) (lf 1630343) (lf 1630343)) (node (lf 11745435815) (lf 1135026961187029020) (lf 11745435815) (lf 11745435815)) (node (lf 56630687948871) (lf 1117024657037197398) (lf 56630687948871) (lf 56630687948871)) (node (lf 7315497005) (lf 990895282181341206) (lf 7315497005) (lf 7315497005))) (node (node (lf 81605370723245044590043142) (lf 102263507337244) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 103915460010125) (lf 9372062969021915398174) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306155323533) (lf 120960775381080) (lf 130306155323533) (lf 130306155323533)) (node (lf 2007219) (lf 7674737335355692335136) (lf 2007219) (lf 2007219))) (node (node (lf 10256524826167014998022) (lf 102260353220613) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1532083) (lf 9372062977818008420398) (lf 1532083) (lf 1532083)) (node (lf 48934106488855) (lf 5903624714399380570126) (lf 48934106488855) (lf 48934106488855)) (lf 1711436585663037500)) (node (node (lf 18144022454295) (lf 1144050653720461432) (lf 18144022454295) (lf 18144022454295)) (node (lf 94905178115550791936065562) (lf 1135019264605585484) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1892455) (lf 7674539170375017906196) (lf 1892455) (lf 1892455)) (lf 3227941))) (node (node (node (lf 1646727) (lf 3178857) (lf 1646727) (lf 1646727)) (node (lf 7046832169) (lf 783713202218582046) (lf 7046832169) (lf 7046832169)) (node (lf 5973286983) (lf 120955675107340) (lf 5973286983) (lf 5973286983)) (node (lf 8523735143) (lf 7969786158045244817434) (lf 8523735143) (lf 8523735143))) (node (node (lf 3288473615) (lf 837756401035460638) (lf 3288473615) (lf 3288473615)) (node (lf 61027123601455) (lf 9371864818334892130348) (lf 61027123601455) (lf 61027123601455)) (node (lf 131405666967751) (lf 6493920523659648335884) (lf 131405666967751) (lf 131405666967751)) (node (lf 16712114357) (lf 990895283120865316) (lf 16712114357) (lf 16712114357))) (node (node (lf 3825410069) (lf 113258623828046) (lf 3825410069) (lf 3825410069)) (node (lf 103915996995749) (lf 98961818550324) (lf 103915996995749) (lf 103915996995749)) (node (lf 121510733439131) (lf 5903651735997144842254) (lf 121510733439131) (lf 121510733439131)) (lf 2072817)) (node (node (lf 34636696838159) (lf 95663283355676) (lf 34636696838159) (lf 34636696838159)) (node (lf 68723570860061) (lf 1080977167783460942) (lf 68723570860061) (lf 68723570860061)) (node (lf 62129454243881) (lf 747678906165018644) (lf 62129454243881) (lf 62129454243881)) (lf 3244337)))) (node (node (node (node (lf 1204357) (lf 3178821) (lf 1204357) (lf 1204357)) (node (lf 88521290481808) (lf 1116994970222805020) (lf 88521290481808) (lf 88521290481808)) (node (lf 12685090977) (lf 9372062995410194464846) (lf 12685090977) (lf 12685090977)) (node (lf 1007725) (lf 7674737328758622568468) (lf 1007725) (lf 1007725))) (node (node (lf 13624254603) (lf 3539315) (lf 13624254603) (lf 13624254603)) (node (lf 11611234467) (lf 927828390294700062) (lf 11611234467) (lf 11611234467)) (node (lf 5167996995) (lf 137999447212064) (lf 5167996995) (lf 5167996995)) (node (lf 13577312605488510795824) (lf 738678303980027936) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1543675923) (lf 1144008872278605868) (lf 1543675923) (lf 1543675923)) (node (lf 62125695688745) (lf 810743596210094126) (lf 62125695688745) (lf 62125695688745)) (node (lf 132505178595529) (lf 6936696424625011425292) (lf 132505178595529) (lf 132505178595529)) (node (lf 13872496543863466033208) (lf 990906279042613296) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 50031738707987) (lf 119855827861590) (lf 50031738707987) (lf 50031738707987)) (node (lf 1107986675349635222) (lf 9150512904345811009594) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 647199) (lf 990883187016384526) (lf 647199) (lf 647199)) (lf 3162383))) (node (node (node (lf 565253) (lf 3490125) (lf 565253) (lf 565253)) (node (lf 12148056227) (lf 5772050460) (lf 12148056227) (lf 12148056227)) (node (lf 945866985711370435) (lf 1135043453861691476) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 1958091) (lf 990879889018322966) (lf 1958091) (lf 1958091))) (node (node (lf 95117487743115) (lf 3539325) (lf 95117487743115) (lf 95117487743115)) (node (lf 90673421184014633310388236) (lf 1116979577060245534) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 12249124497688531386436) (lf 103360737296444) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 958547) (lf 8560118000500578123808) (lf 958547) (lf 958547))) (node (node (lf 46731190542357) (lf 927840488210939956) (lf 46731190542357) (lf 46731190542357)) (node (lf 16174686381) (lf 1116988373153251374) (lf 16174686381) (lf 16174686381)) (node (lf 14698569923) (lf 990893082486964236) (lf 14698569923) (lf 14698569923)) (node (lf 1007707) (lf 120960238354494) (lf 1007707) (lf 1007707))) (node (node (lf 33537319477275) (lf 1144034161046044762) (lf 33537319477275) (lf 33537319477275)) (node (lf 16711622825) (lf 9298239979323086733370) (lf 16711622825) (lf 16711622825)) (node (lf 811075) (lf 990910674807488526) (lf 811075) (lf 811075)) (lf 3326231))) (node (node (node (lf 204805) (lf 3539291) (lf 204805) (lf 204805)) (node (lf 15503515811) (lf 1135039055815114780) (lf 15503515811) (lf 15503515811)) (node (lf 98531217821735768226848774) (lf 1144050653250650198) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16175177901) (lf 6936696432321592819738) (lf 16175177901) (lf 16175177901))) (node (node (lf 96217938911371) (lf 9060401180) (lf 96217938911371) (lf 96217938911371)) (node (lf 8707709976289488486564) (lf 9150368781461153497132) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8707854109071898132676) (lf 6124958620587021942796) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2056403) (lf 8560226086891635212320) (lf 2056403) (lf 2056403))) (node (node (lf 10256777031044682629126) (lf 1080966174076698682) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12550824083) (lf 8855274923874838855732) (lf 12550824083) (lf 12550824083)) (node (lf 66526426882133) (lf 7674512145478718750734) (lf 66526426882133) (lf 66526426882133)) (lf 16980353213)) (node (node (lf 18144022421519) (lf 86867190202396) (lf 18144022421519) (lf 18144022421519)) (node (lf 102816351084699) (lf 1080976068271849548) (lf 102816351084699) (lf 102816351084699)) (node (lf 108203214782563297027211302) (lf 6125039689778361270292) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3211559))) (node (node (node (lf 1646725) (lf 3359083) (lf 1646725) (lf 1646725)) (node (lf 12416524455) (lf 9371729702649489375262) (lf 12416524455) (lf 12416524455)) (node (lf 7047028805) (lf 138003474399246) (lf 7047028805) (lf 7047028805)) (node (lf 7449731119) (lf 846761396502233114) (lf 7449731119) (lf 7449731119))) (node (node (lf 5435957261) (lf 1035914782559158277) (lf 5435957261) (lf 5435957261)) (node (lf 97318524510375) (lf 1116987273641623596) (lf 97318524510375) (lf 97318524510375)) (node (lf 131405532684431) (lf 7969660049559096819724) (lf 131405532684431) (lf 131405532684431)) (node (lf 2023543) (lf 6936768496512700645414) (lf 2023543) (lf 2023543))) (node (node (lf 5973155865) (lf 113258758062158) (lf 5973155865) (lf 5973155865)) (node (lf 103915996881045) (lf 1035926877187522612) (lf 103915996881045) (lf 103915996881045)) (node (lf 1126020867820175514) (lf 990876589946519566) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 3195139)) (node (node (lf 88521357615255) (lf 1135002771930857500) (lf 88521357615255) (lf 88521357615255)) (node (lf 68723570745373) (lf 981897974504931406) (lf 68723570745373) (lf 68723570745373)) (node (lf 16175145191) (lf 7674638249566820237332) (lf 16175145191) (lf 16175145191)) (lf 3522869))))) (node (node (node (node (node (lf 90119) (lf 3309881) (lf 90119) (lf 90119)) (node (lf 720663361889681550) (lf 98961684070428) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 139100906021037) (lf 1144027563506188366) (lf 139100906021037) (lf 139100906021037)) (node (lf 136904835915977) (lf 7969822183543728963604) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1646745) (lf 3375473) (lf 1646745) (lf 1646745)) (node (lf 12416589993) (lf 9150395795362336374814) (lf 12416589993) (lf 12416589993)) (node (lf 14027399367) (lf 120956211978260) (lf 14027399367) (lf 14027399367)) (node (lf 17114718439) (lf 8560136011600552755226) (lf 17114718439) (lf 17114718439))) (node (node (lf 10805715087) (lf 1144001175831429150) (lf 10805715087) (lf 10805715087)) (node (lf 96218744414351) (lf 1116987273641639980) (lf 96218744414351) (lf 96218744414351)) (node (lf 1071971074416623758) (lf 990874390789013516) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 8523800663) (lf 846773491130138672) (lf 8523800663) (lf 8523800663))) (node (node (lf 10805780629) (lf 1144027563976278094) (lf 10805780629) (lf 10805780629)) (node (lf 9002857884217955877012) (lf 9371927873127721943092) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16913244378) (lf 6936696425724523053070) (lf 16913244378) (lf 16913244378)) (lf 3383707))) (node (node (node (lf 1335431) (lf 3342661) (lf 1335431) (lf 1335431)) (node (lf 11476983971) (lf 1117004865827602460) (lf 11476983971) (lf 11476983971)) (node (lf 1515697) (lf 136347495612500) (lf 1515697) (lf 1515697)) (node (lf 909355) (lf 693636810148102166) (lf 909355) (lf 909355))) (node (node (lf 13624369291) (lf 3449251) (lf 13624369291) (lf 13624369291)) (node (lf 11745452171) (lf 9150512888952648220702) (lf 11745452171) (lf 11745452171)) (node (lf 14698520779) (lf 936838890701586468) (lf 14698520779) (lf 14698520779)) (node (lf 132507191877809) (lf 8560036935707285307424) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10403094675) (lf 95666437783598) (lf 10403094675) (lf 10403094675)) (node (lf 11216124826914795126800) (lf 837765193974366254) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 941365585509941392) (lf 738667308863750156) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16712114409) (lf 990895284463042616) (lf 16712114409) (lf 16712114409))) (node (node (lf 120409073901723) (lf 136348368306262) (lf 120409073901723) (lf 120409073901723)) (node (lf 1405154423310975000) (lf 1144016568389894202) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 8523571231) (lf 7674674275065304383502) (lf 8523571231) (lf 8523571231)) (lf 3326223))) (node (node (node (lf 122887) (lf 3473749) (lf 122887) (lf 122887)) (node (lf 6641602578041397330052) (lf 119852807929884) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 11953868501719538221060) (lf 1117012562409111638) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1126030764565676202) (lf 6936804516513626652694) (lf 1126030764565676202) (lf 1126030764565676202))) (node (node (lf 7527046280383705464964) (lf 3473791) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 103915460059301) (lf 9298140884738121613342) (lf 103915460059301) (lf 103915460059301)) (node (lf 121510062301387) (lf 120958896332860) (lf 121510062301387) (lf 121510062301387)) (node (lf 811091) (lf 882793492458749984) (lf 811091) (lf 811091))) (node (node (lf 99516071190675) (lf 1080962875541815348) (lf 99516071190675) (lf 99516071190675)) (node (lf 3959857203) (lf 1116988373153267758) (lf 3959857203) (lf 3959857203)) (node (lf 12544182333624451366932) (lf 936825693676224524) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2056379) (lf 990910679236673616) (lf 2056379) (lf 2056379))) (node (node (lf 33537319477269) (lf 1135033558256893957) (lf 33537319477269) (lf 33537319477269)) (node (lf 16711622809) (lf 927853679062138956) (lf 16711622809) (lf 16711622809)) (node (lf 15637979301) (lf 7969669061156398088212) (lf 15637979301) (lf 15637979301)) (lf 3522845))) (node (node (node (lf 335897) (lf 3490145) (lf 335897) (lf 335897)) (node (lf 3288670247) (lf 6641602572536254922782) (lf 3288670247) (lf 3288670247)) (node (lf 8486430125394151096454) (lf 9372081016405773746266) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16980484269) (lf 7969714100451206758426) (lf 16980484269) (lf 16980484269))) (node (node (lf 7600770206283894702214) (lf 136348502523932) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1433647) (lf 837764094462738476) (lf 1433647) (lf 1433647)) (node (lf 5436465223) (lf 7305550241306580729868) (lf 5436465223) (lf 5436465223)) (node (lf 8389599349) (lf 792723698531827748) (lf 8389599349) (lf 8389599349))) (node (node (lf 711652314142883974) (lf 112159112216652) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 33538930286629) (lf 9371864822732938641460) (lf 33538930286629) (lf 33538930286629)) (node (lf 16644776136) (lf 6124994650483552600078) (lf 16644776136) (lf 16644776136)) (lf 17114783983)) (node (node (lf 4228128799) (lf 94563771711516) (lf 4228128799) (lf 4228128799)) (node (lf 1126002723126591642) (lf 9371927886321861476428) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 128108608413863) (lf 7674566191972782178324) (lf 128108608413863) (lf 128108608413863)) (lf 3375405)))) (node (node (node (node (lf 286731) (lf 3440955) (lf 286731) (lf 286731)) (node (lf 87421510402190) (lf 1135006070465789980) (lf 87421510402190) (lf 87421510402190)) (node (lf 139100905971885) (lf 9371927887421373104206) (lf 139100905971885) (lf 139100905971885)) (node (lf 16175145129) (lf 7969840197942238478356) (lf 16175145129) (lf 16175145129))) (node (node (lf 1006739467) (lf 3482023) (lf 1006739467) (lf 1006739467)) (node (lf 1400875) (lf 837756397881344030) (lf 1400875) (lf 1400875)) (node (lf 14564270277) (lf 1130491477735243802) (lf 14564270277) (lf 14564270277)) (node (lf 17114718383) (lf 7969930273233320935450) (lf 17114718383) (lf 17114718383))) (node (node (lf 11879456909) (lf 918828890909671468) (lf 11879456909) (lf 11879456909)) (node (lf 8781442908838841073806) (lf 9371927868729675431980) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 62127843434573) (lf 693631312589963276) (lf 62127843434573) (lf 62127843434573)) (node (lf 17114783975) (lf 7969840213335401267248) (lf 17114783975) (lf 17114783975))) (node (node (lf 14563942553) (lf 126452763508820) (lf 14563942553) (lf 14563942553)) (node (lf 16577405095) (lf 9372062981116543303732) (lf 16577405095) (lf 16577405095)) (node (lf 745551) (lf 990879888481452046) (lf 745551) (lf 745551)) (lf 3260681))) (node (node (node (lf 1335443) (lf 3293511) (lf 1335443) (lf 1335443)) (node (lf 29140078338083) (lf 113255469662236) (lf 29140078338083) (lf 29140078338083)) (node (lf 4765294659) (lf 1080983764853276756) (lf 4765294659) (lf 4765294659)) (node (lf 614443) (lf 6493974572352735019030) (lf 614443) (lf 614443))) (node (node (lf 24740957921293) (lf 3219847) (lf 24740957921293) (lf 24740957921293)) (node (lf 1417261) (lf 1080950779504394270) (lf 1417261) (lf 1417261)) (node (lf 13893197963) (lf 1130506872374657072) (lf 13893197963) (lf 13893197963)) (node (lf 16175145169) (lf 7969786161343779700768) (lf 16175145169) (lf 16175145169))) (node (node (lf 12013723795) (lf 1035923580733145134) (lf 12013723795) (lf 12013723795)) (node (lf 97318524526737) (lf 9371864819434403758126) (lf 97318524526737) (lf 97318524526737)) (node (lf 1080978823225868432) (lf 6936768482219049484300) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 16712016089) (lf 972880879511126076) (lf 16712016089) (lf 16712016089))) (node (node (lf 981871590588432522) (lf 139646433148933) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1405189058262794264) (lf 1116994970223034426) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 8523472927) (lf 972855590743687182) (lf 8523472927) (lf 8523472927)) (lf 3293461))) (node (node (node (lf 1171591) (lf 3211609) (lf 1171591) (lf 1171591)) (node (lf 10847144904496058220550) (lf 138546787303452) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 13758963909) (lf 1117019159478976598) (lf 13758963909) (lf 13758963909)) (node (lf 7584194605) (lf 7305757412386998288406) (lf 7584194605) (lf 7584194605))) (node (node (lf 43433863667727) (lf 95666571690012) (lf 43433863667727) (lf 43433863667727)) (node (lf 97318390243469) (lf 9298239963929923944478) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724033677) (lf 118753900298302) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023669) (lf 120957016981536) (lf 2023669) (lf 2023669))) (node (node (lf 98966046916740) (lf 918836587491065914) (lf 98966046916740) (lf 98966046916740)) (node (lf 12550840499) (lf 9371927869829187059758) (lf 12550840499) (lf 12550840499)) (node (lf 48934106587207) (lf 990906276626694156) (lf 48934106587207) (lf 48934106587207)) (lf 1711436586065756220)) (node (node (lf 10478020867438799962124) (lf 1144046255673950320) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 94905178124558541550665770) (lf 1035940071327039564) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 129757942939812) (lf 6936669407425293664276) (lf 129757942939812) (lf 129757942939812)) (lf 3277089))) (node (node (node (lf 1187975) (lf 3408231) (lf 1187975) (lf 1187975)) (node (lf 3825541157) (lf 9371720695450234617886) (lf 3825541157) (lf 3825541157)) (node (lf 1646665) (lf 9372081032898448162936) (lf 1646665) (lf 1646665)) (node (lf 8523751535) (lf 747682204699901978) (lf 8523751535) (lf 8523751535))) (node (node (lf 1187857) (lf 139647037456412) (lf 1187857) (lf 1187857)) (node (lf 34637904994343) (lf 918828887755554860) (lf 34637904994343) (lf 34637904994343)) (node (lf 100949364581849158054887438) (lf 5682263784414951669772) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 8389566517) (lf 990893084097576996) (lf 8389566517) (lf 8389566517))) (node (node (lf 3825410071) (lf 1117004866700378188) (lf 3825410071) (lf 3825410071)) (node (lf 64324987297813) (lf 9150512901047276126260) (lf 64324987297813) (lf 64324987297813)) (node (lf 136354006106264) (lf 7969669057857863204878) (lf 136354006106264) (lf 136354006106264)) (lf 2089201)) (node (node (lf 34636696870927) (lf 1144008871808172060) (lf 34636696870927) (lf 34636696870927)) (node (lf 68723570860085) (lf 113255469711438) (lf 68723570860085) (lf 68723570860085)) (node (lf 1908841) (lf 738671706910261268) (lf 1908841) (lf 1908841)) (lf 3522861)))) (node (node (node (node (lf 548899) (lf 3244351) (lf 548899) (lf 548899)) (node (lf 10625473221738958618640) (lf 102260219002908) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 69823216705567) (lf 9298239990318203011150) (lf 69823216705567) (lf 69823216705567)) (node (lf 9150666052579047833768) (lf 120956211675156) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 9597722763) (lf 3391859) (lf 9597722763) (lf 9597722763)) (node (lf 3959775267) (lf 8043699237328807100446) (lf 3959775267) (lf 3959775267)) (node (lf 15638143177) (lf 972862188551864346) (lf 15638143177) (lf 15638143177)) (node (lf 62129454063665) (lf 6493992592248802672672) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14027202705) (lf 1035922479140667397) (lf 14027202705) (lf 14027202705)) (node (lf 1450033) (lf 9372062976718496792620) (lf 1450033) (lf 1450033)) (node (lf 114912858317001) (lf 990876589812301836) (lf 114912858317001) (lf 114912858317001)) (node (lf 66527500640313) (lf 7674728336952530599984) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 50029859676187) (lf 139646903238740) (lf 50029859676187) (lf 50029859676187)) (node (lf 101167016493206) (lf 927843783591706682) (lf 101167016493206) (lf 101167016493206)) (node (lf 1040471) (lf 6936723447322287325198) (lf 1040471) (lf 1040471)) (lf 3195149))) (node (node (node (lf 106501) (lf 3391821) (lf 106501) (lf 106501)) (node (lf 10773132750418941878276) (lf 1117005965339246620) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 13624729795) (lf 1144040757645852756) (lf 13624729795) (lf 13624729795)) (node (lf 1941707) (lf 7305631311597431685142) (lf 1941707) (lf 1941707))) (node (node (lf 81000833945388945089052676) (lf 3441021) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 33538393350157) (lf 981871586225864734) (lf 33538393350157) (lf 33538393350157)) (node (lf 1679437) (lf 972874283179769904) (lf 1679437) (lf 1679437)) (node (lf 8892402629997261095088) (lf 7674674284960909033504) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 7748434236364146507923) (lf 1144009971790233646) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16174686383) (lf 9298086850338686091310) (lf 16174686383) (lf 16174686383)) (node (lf 5704933443) (lf 990888684440387596) (lf 5704933443) (lf 5704933443)) (node (lf 9187586568371679461560) (lf 990906279847919676) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 8043618172539877081226) (lf 1035947767908483077) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1515689) (lf 9298140900131284402234) (lf 1515689) (lf 1515689)) (node (lf 5973352481) (lf 990900779202691086) (lf 5973352481) (lf 5973352481)) (lf 3227927))) (node (node (node (lf 139271) (lf 3391835) (lf 139271) (lf 139271)) (node (lf 15503532199) (lf 1144034160575987740) (lf 15503532199) (lf 15503532199)) (node (lf 98530627489893313900199942) (lf 1135039055815114838) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1974509) (lf 8560136009401529499670) (lf 1974509) (lf 1974509))) (node (node (lf 81605370723245044522893318) (lf 102263641554972) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 130304812884133) (lf 9372080983420424912926) (lf 130304812884133) (lf 130304812884133)) (node (lf 121509793800333) (lf 120960775577688) (lf 121509793800333) (lf 121509793800333)) (node (lf 2056439) (lf 990900780410650656) (lf 2056439) (lf 2056439))) (node (node (lf 84023517438318590189256710) (lf 102263507566650) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1466531) (lf 9372080992216517935150) (lf 1466531) (lf 1466531)) (node (lf 5839052823) (lf 6124985643284297842702) (lf 5839052823) (lf 5839052823)) (lf 16980549853)) (node (node (lf 18144022454287) (lf 1144050653854679160) (lf 18144022454287) (lf 18144022454287)) (node (lf 94905178124557991190806554) (lf 1144026463994544204) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 57731273252903) (lf 7969687075554907602964) (lf 57731273252903) (lf 57731273252903)) (lf 3260709))) (node (node (node (lf 1187973) (lf 3260777) (lf 1187973) (lf 1187973)) (node (lf 7046897705) (lf 783713202352799774) (lf 7046897705) (lf 7046897705)) (node (lf 7047028807) (lf 138003474382860) (lf 7047028807) (lf 7047028807)) (node (lf 7449927759) (lf 990888685379911706) (lf 7449927759) (lf 7449927759))) (node (node (lf 5435957263) (lf 927828393717252126) (lf 5435957263) (lf 5435957263)) (node (lf 34637770743823) (lf 9150512896649229615148) (lf 34637770743823) (lf 34637770743823)) (node (lf 114912858267791) (lf 6936642381429482881036) (lf 114912858267791) (lf 114912858267791)) (node (lf 2072821) (lf 936838887815757860) (lf 2072821) (lf 2072821))) (node (node (lf 5972893717) (lf 113255469662213) (lf 5972893717) (lf 5972893717)) (node (lf 103916265447573) (lf 1116991671688134708) (lf 103916265447573) (lf 103916265447573)) (node (lf 121510733373595) (lf 6125012664882062114830) (lf 121510733373595) (lf 121510733373595)) (lf 2040049)) (node (node (lf 2080563215) (lf 1035923578652311580) (lf 2080563215) (lf 2080563215)) (node (lf 33538661785629) (lf 1117005965339295822) (lf 33538661785629) (lf 33538661785629)) (node (lf 13282160193960348811304) (lf 6789194534027151147028) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3309873)))) (node (node (node (node (lf 1335429) (lf 3195205) (lf 1335429) (lf 1335429)) (node (lf 2617548835) (lf 1135009369000722460) (lf 2617548835) (lf 2617548835)) (node (lf 1548473) (lf 9372081009808703979598) (lf 1548473) (lf 1548473)) (node (lf 893003) (lf 990906277163565076) (lf 893003) (lf 893003))) (node (node (lf 10403045515) (lf 3252619) (lf 10403045515) (lf 10403045515)) (node (lf 12550774955) (lf 927828390428917790) (lf 12550774955) (lf 12550774955)) (node (lf 6107537483) (lf 120957017284640) (lf 6107537483) (lf 6107537483)) (node (lf 13577312604388730732592) (lf 990882088712699936) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1812111379) (lf 810743599364210734) (lf 1812111379) (lf 1812111379)) (node (lf 62125695688721) (lf 8855247898978539700270) (lf 62125695688721) (lf 62125695688721)) (node (lf 132505178595473) (lf 720652910354235404) (lf 132505178595473) (lf 132505178595473)) (node (lf 16712130793) (lf 990910677089189936) (lf 16712130793) (lf 16712130793))) (node (node (lf 85232590831888008332066826) (lf 126450683002885) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 135252279607446) (lf 9298086856935755857978) (lf 135252279607446) (lf 135252279607446)) (node (lf 1040415) (lf 6936768483318561112078) (lf 1040415) (lf 1040415)) (lf 3211535))) (node (node (node (lf 1155205) (lf 3539277) (lf 1155205) (lf 1155205)) (node (lf 99517413531813) (lf 131948912214044) (lf 99517413531813) (lf 99517413531813)) (node (lf 1613893) (lf 1144050653250650196) (lf 1613893) (lf 1613893)) (node (lf 1958059) (lf 8560009908611962896406) (lf 1958059) (lf 1958059))) (node (node (lf 112711552835723) (lf 3359103) (lf 112711552835723) (lf 112711552835723)) (node (lf 90673421238059478307651596) (lf 1134993975838162974) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12248998395249496195084) (lf 882808887701962812) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 958515) (lf 846764695037116448) (lf 958515) (lf 958515))) (node (node (lf 46732801187861) (lf 98964972666932) (lf 46732801187861) (lf 46732801187861)) (node (lf 16174686377) (lf 1144009971320127534) (lf 16174686377) (lf 16174686377)) (node (lf 14698569875) (lf 846753699920838668) (lf 14698569875) (lf 14698569875)) (node (lf 1007675) (lf 120960775290942) (lf 1007675) (lf 1007675))) (node (node (lf 15944730714125) (lf 1144034160575987719) (lf 15944730714125) (lf 15944730714125)) (node (lf 16711622809) (lf 9372026955618059157562) (lf 16711622809) (lf 16711622809)) (node (lf 811043) (lf 5903633724897170210836) (lf 811043) (lf 811043)) (lf 3244315))) (node (node (node (lf 335877) (lf 3318163) (lf 335877) (lf 335877)) (node (lf 15503581351) (lf 1144046255204073500) (lf 15503581351) (lf 15503581351)) (node (lf 98531217821735768159698950) (lf 1144052852273938518) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2072813) (lf 720660606935629850) (lf 2072813) (lf 2072813))) (node (node (lf 113810124955787) (lf 126450682527749) (lf 113810124955787) (lf 113810124955787)) (node (lf 8707655931444491223180) (lf 6862999537914772619308) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707800064226900869260) (lf 6493893502061884063756) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2056371) (lf 990910676015448096) (lf 2056371) (lf 2056371))) (node (node (lf 87421443301523) (lf 1116994971095728186) (lf 87421443301523) (lf 87421443301523)) (node (lf 1482805) (lf 9297996781644673400884) (lf 1482805) (lf 1482805)) (node (lf 8120901719) (lf 7969660050658608447502) (lf 8120901719) (lf 8120901719)) (lf 9335178535360133824700)) (node (node (lf 34636831121431) (lf 1144001175226662940) (lf 34636831121431) (lf 34636831121431)) (node (lf 1126003273486450858) (lf 1117004865827684428) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 131407277777095) (lf 6493974571253223391252) (lf 131407277777095) (lf 131407277777095)) (lf 3227943))) (node (node (node (lf 1253521) (lf 3391851) (lf 1253521) (lf 1253521)) (node (lf 15637749927) (lf 6862999530218191224862) (lf 15637749927) (lf 15637749927)) (node (lf 5973352521) (lf 846758100450377748) (lf 5973352521) (lf 5973352521)) (node (lf 16175194343) (lf 7231970438291049119770) (lf 16175194343) (lf 16175194343))) (node (node (lf 3288604689) (lf 1035914782559158279) (lf 3288604689) (lf 3288604689)) (node (lf 97318524510351) (lf 1144008871808499756) (lf 97318524510351) (lf 97318524510351)) (node (lf 1071971074416656582) (lf 990873291277369356) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 8523817079) (lf 990888686185218086) (lf 8523817079) (lf 8523817079))) (node (node (lf 10268893333) (lf 1035941170838618117) (lf 10268893333) (lf 10268893333)) (node (lf 6936804533563976614036) (lf 1080962874132316212) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9224362949183415074970) (lf 6051252710184853962766) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3227907)) (node (node (lf 88521357615247) (lf 1144009971319816220) (lf 88521357615247) (lf 88521357615247)) (node (lf 12685107381) (lf 1035941170838683726) (lf 12685107381) (lf 12685107381)) (node (lf 16712016103) (lf 7969786154746709934100) (lf 16712016103) (lf 16712016103)) (lf 3178809))))))
set_option maxRecDepth 524288 in
private def p30063 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x39e02780e6818f00fc06340cb807e032a0a6c041029905460208150848f010c1234451808a11421efc74707bd0f863a383e087c71d1c1f143e58e8e0f927b2c7391ec91d7e3a0875ea103013c840505d8cae4172833c65d20cd1dee3bd8018a113039405090878146191a842c46908721b8a25ac43b096a00a42a050838cea176a840c10b09e6028c07342fd85fa0e6283fc7050e0e314283ec59b0b2e301283dcd491c2e071476750798372071468b50778d06128c2825075a08e00bc0968261074141ce0118025035d0efe38683bf02c60e6a3c3c7390f0d41c614a8fc2a0df1c348314fc3882a3f0a836c03f00860fa4835904112720fe4486506b867a0b927e1c67b1c331ce470c474d8e721d3272dc33d053e0b7a3fdc7fb0fdb223c3f64ddf9cb6377c0df8d1a8e9f1ce43a74f5b852a3d6a70cc74d117f3f0c45f4841911e21026a5ce191a9607147685069901634740df8e5c901706e40e28d0c8f0f1e1c4055067807e010c198829b05bd416e37a905aa0cb36141b58d54a0b70104021834d20b5414e829806ca0c70eec1cc50618cfe17aa82fc35507314176379860b0b95416e1dd8384a0b319d42ec478d913e1e3403650578306022a3d9c8ad0f65225e45a88970d99213e42787ab915e1eaa82acae507de2bb2829d0450f1541463fb885f0f49413e08e8156a0971d0c825904d8b1a163c2c88c06a0971d143a19049a092312c2ca8c0ea093165c2cd8bfc9f73200c3fa47979f721e5a823c05100a60e8244cc8a711321b323cec8ad0f3941164578796a087063c089808aa0830fcc1f7890aa07f0454045503d9086152281dc06d04661f4c3c547d5913e1f520d9c191011506c60d98029036140e61a0833f011540de19890358d0a0c42819c3a1073204b40c18166a04b1d142be857b0c7a40922bfc57f0c8e14fc29e82a1053a00d2818c35d06b63faa426c8a7109940be08b808a878f1cfc0cc83c6902b206c40a502d865a0c32815c32d062121ce4478872917f22fc40587658e761d9436283cea0533dfc45850278d360c5c18650258db21da2811c6350c663d227e6c5bb1f99408608480e6a03f0a947f3501d88aa176280dc2a51ec31d1c2018f60a03319540598f789f970d547e550178a32140a80ac49101153d4e3a38f4f07ca3d4c1ad835d1fe51f3e3e7878f8f1e01b27a7c7470c8a0aa41558f4e8f9b1f34401c89f1005404e429880790be201a808c163011522064408630a01f19742568ffca01b1a141864fef8e8e1b841ad835d1fde1602459c53d00691e0e3c188b2a017143c34e47878f0e22c43a65009854a191a803cfeb0c8d4016071850490ab230442a4f778e8e06ac2598f7720071d1c15581ab07c93ea604180870439219e3418fa88f0b1e144334f598e8e3d627abc12d035d15ae3a38f568acf159c043856a87cf1d1c1f350018c7e3ffe3a38f488e9719443a54ffd8d06191a7fdc4af095600d23a5c73b0e963f447fcc73b0e0a19d43b245dd8b7617727fbc4a31fb91d5637687549feb09fc13c85cc90fb1e1c43e86308ea71d4c31888b1118221f242bc8b510ad3fce2598fee9fe3029c0d48fef896200d27f6c29f1ec53fae25484a500693fa601881ae9fcf1d1c1aa83e69fcb22e441dc88f10753f8e327850f093602cc2604fe18d363f7e45988b511113f763348fa89fb719bc7ecc73b0ec93f5e37b865f0b993f560718fd3854a0c427e8cfc3117d3f3e1aa84031f9521c6453887085f70a4418d82fa90ff21fc3184fcd88aa17727e5c63f0c760f7a7e4c64b1f8f1ce43a54fc58a161a627e1c8c111611fc644787f09f8303b4075802900fe059a7dfc70d07761cda3c7c8850f1d3ef61ac86e302620e6a1c4c0530bc20c0c130437f86fe1b541c44fbb8f563ee645787ca9f6f03e410b4fb5825604a4371405f80c6017c04880b49e970d3c1ef4ee1869a0e6a0a4c041069a0d640a44e0780821bd40a843658e263d2a1b0c36106c60d9479243619c1e0d847034edd9dba3b842408ed89dbb120c23f8edc9f6701040c4808a9f6308841238faf8df60e0a21bc055086e128c2324fad80a60a6c14e82609f573b2423b8ed09f531d1c14f86469f4f1a2425186469d2b099c1368e9485b300fc16c84d5018d3e96029827d01153e8e09381489f4309cc1d34f9f824e06240a44f9d853619a47cdc4a70c8d3e66357852e9f2f0154245808a9f2b00fc7c9c12706f205227c8c0c3018a19a416e40c3807e030a3e9c8af0fa53e3e212841d1e0d00060088007000201b422b8789105322b441443c787aa1b2c2b943c5878a0f1c0454f8d892a022a7c5c1a71ee93e26092814e9ecf1d147b34f879eba18bc2614f8580fe15a27c1c6910a113e060d181a500693dfe460880a9efb0ee42b74f7b8432058c106452b84060e82292c525010614aa7bcc50d093613027bbc6e10b013d367a685809eeb1d1c14f840107c53d7632a8f5c9ee7199c20682e09ee30d3c1c34f6f8e8a129c2bf4f6d8e76105c0ca83f105260f4a7b5c3550dc53da622680349ecf12b42bc4f658dde194c1fc874c9ec71d1c7b0c35507bd3d7e461880d916a20327aec0b305813d6e1a383ce9eb30d5415283de9eaf0d541f0487f916a21fa7aac8c1117d3d4e2bf86e107c93d4605981ce9e9f15fc7a6c53d0a7e00d27a5c68b04be17b27a4c7110ed1) (ReplayFast.packedGroup 6 0x10cc23784511d4a3b3423d8ec708fe4592752c06b0322062c75a8de522da3b2c239847909023b247638ed11cb6179c2ea8ea50b8e3a741b5821f22e708d412787d18fb61f428b7c7a90fb6093a8b6d16f22d945c63d98158a2df1cbc2b3516d88de3b447d5847d22d73b1c2199162a2d3023c06980b7208a1e7a8b3c07f0a4d458e8b18450a2cb3b2c8b1c4cd1d9d45861ac8034a2771abc29647bfa2761e820cfc123033e055c3db87bea2bf1f8c128515d812e041407347659eaa3dfc3b2515b9fb245667af83cea2af026c8aac1110189454e25685809fc33f847e351518e1a0e628a7c1dd02da44fc09187a10f6e055a80ac045202945363c7806d0f7220c40ac801508ad452e2c88b40a293156c8a3cf350b6a3b0a8a2c7911141450e0918154a28303d40798eaca27f0254069513d820203dc6c14f1988fe11e478c513b8f6e055289cc7130bd944de33d82951c3144d610f824e8bf720cc2fd51338a7614cc61a51319d623c7c2db8f1ca25f44b45c786f1187d44b637486eb16f142b637790ac9cb7121472d512b908a2312894c21f0461449e1fe91258ca61d42891c18b02a1448614f83e2a23f063c2b48083043944762ad813f223714cc2a45119821a032a88bc1410f561ed288ac6890c8d444e04c81aea22314345ee510f86aa0e6a886c4030ad5442e373874ea2131bb48464c398abe156c61c510784be0e82882c6510ea1440e4578261005606ba844c3b52111440609f81d0a1ff01fc0a550fd827e297a87dc3ef112942261a69088a1f3100485e50f78dda1d3a87ac701113143ce1ab8260a1e30a6c17050ef85360c42876c6fb0dc543ae18b8211085943a614d8646a1cf142c26f50e587b21b8a871cffb0c8d43863fa88030761423e37d908ea1bf0b8c26b85d2a1bb1bec2e550db8d1e1da286cc6531f8d429637790a4a1af194c1fe82baa1ab09142e650d3854a42ca868c3fb219f1bbc3a750cd8f2222c23e7c7cf042d2ef6373904e971719141704b5d96ba2e2c1f68bbc96bb0fec1fa8b5ca1970204042821ca19301fc29750c7869e0e0a857c3fb215d431612290c38cc6174a860c07f0add42fe3488646a17b0a7c1ef50bb85260f521b1c827108a22642a483630e3942e605080eca16f0a7c85950b58136030a859c3ff1e9542c621a8450a15f04fc0e64fd19fa21d32112c225048d42b609f83fb0a961d3442488baa15710cc23250a98e9a40a41e850a7825a059a852c3fb0e99428e376904ea143110c40c806c913b227484fc71910d2228284ec661089e172a835c65f20d5426e04f80e4a1331e0c45150978fee1e2a84ac1890299424e15283dea123027c076508f848a0e02846c6530e99422e3be879ea1131bd41c1508382b241d63d98780a0d71bdc2e55063813e039a82cc12d03590cd619a833301153d461098f50a09f19447e35033821603aa80ec11504393f0619d833901153ec637485610e313e4e3c587f706553e462af87189eb70a2430b4f4d821203aa280c63d0a01396e21984689183157438c457f8e8a15fa45ac04f211122be1ac9074878f127c1e348ada08e40ca453c7451e9922960218fb0913f00fc7c8489d8e12407244dc5bb2105202e0e3880a912b1cfc7ad488f8092413a446c5bb20b1221632e906a9107197472d488186aa418a17dc67305f521de0288fc090db06247c943d38e7e0f4a0a0c039028117662dd85d8846700ec1194235807608d2118c03b0461111601e8444888700f42214447807a111a05cc037017102d601b80b4816f00dc05b40bb806e02ea0acc04902b1055e024815682bb01240ae415b8092056a0aac04902a9051601c814481a3011c06840d3808e034a06bc04701ad035602380d4849b012c126424f8096093a125c04b0495094e0258252889300f42244237807608da128c04b04a1050e01c814288b3013422c445b809a116a22bc04d08ad117e026845e88bb013422e45db8b76176a3f4c8b50fd11f0645a87c0906f22d441b479191821e42434c8c110d9212e460884a9047221441147e1910a1f823ebc8850fad1e6e442879a905b221443b47a3910a1e8a410c88510591dfe44f877e9037227c41047df913e1f7a3dbc89f0f6d1ff640d87fc8fdf206c3f747c790361f1a424c869109120f6434883c8f8b21a43e2487b911e220243cc88f1119211645388a48ff3229c3fc4827914e211240cc819104d217e40c887a90632064418483390be21e23fbc85f0fed1f8e42f87e28fb3217c3ec477d915e1df240fc8af103d1dee456877a8fb722b43ed46cd913a1b323c9c89b0d991e4644a86cc8c63220c31844a190661282036c79300d91e2e3c8806c8f131e2c03647818f1201b200cc78100311dfe3bf80188efb1df400c43cf8e7e0f3a1ebc73f07ad0f4639f83d087ab1cfc1ea47518e721d422b9c73d0ae540860279020a0ef146483b5037853640da1c4c27b07113f563488fd49e971d1c7a54f9f80823e7a7d1c0411f450b6608882d89f2b06247ca426180a60982234c05508d111b602a846c88cf0154233446580aa1192235c05508d51da63a187689e931d0c7a4457d8e8a15f22bdc7450af516063a285808af31d142bc40c9807e0322062c03f0189053e020814e829701040a540e9809e03a2076c04f01d93e260208f8882cf01440b340eb809e03aa072c04f01c9)) (q (ReplayFast.packedGroup 6 0x472a97ac1dd03ae39140968e72a5e7150c978c4511e114bbe219848508a14bb62678526a5d7123c2b452e981fa12ec05b52e78e2e4b8a972c091016d4b8e2148f02a5c311cc22b52df8516022a96ec155075e4b6e40387baa5b307f485352d7811e03c406952d5a396059a969c1d91e0d1f3610b87cd075d4b4665781d303ba47246cf52cf812e041406252cd89ca13dc785842f2597155c22b52c9850a3e5a481c9071206022a942c12725094636026918ca58f0074012808aa58b006c011808aa5873ed40a552c180fe020c2b752bf912e21bc2ee52bd89ae114295dc70b08d14286026842f21413e6624a8f98a573078492452b78d1217aa95ace5b0e16159a8d4c17323514ace04d809d0c8d4ac617c80d0a45709e491552af89d2034a956c0810112031c955c02d08a14aa60f4913ea4df00e493752a7807205dc23f926ea54b08048e452a3885e175c22c52a1811e12ec05c529f830a429a94ec10501854a6e01f810d01154a66162929789e613e432348a188e210bc22b8443103e20aa425c7030a661ba438e88a1109615628c3c40f230d0bfe17f83050c8d141e2378083103a141c25b80c4a52b15540ab5293823e0dac0a05291856a02e2947c04b251b1e2c945c807074d4a263f1824ea50f09bc1d352858316052a7c2c0831f094a0e130802b01c94a06132821f046949fe14582830b990016410878f000a115a93ec65b09c53e3608b8f8ca4f7125429484b7088949e601e847b0f1d49de246916299df0254068437b86f6490a405c80b19de06f467b527581e6453a939c82908b149c60b5811d02a9004e0098230a4df1e3c3d68142a4db041404b80e4a49f493c10b526b808600fc171525f8f1e1c5c92f5269812202d2933c18b0add49961c192610735498e167842ca4c305fc092814aa4bf20141d6423f810a08fc0a8525d89a6031292dc02300de031292cc09701d1495e43d881107a949560c38150a4a70734409c7c510254946093814ea49f1f243d98154a49b00a4062524b89ee119a924c16d02ad491e41187b891a7036c28248d191a2234c0455245919a233c045524383120542146c25505190f46461880d07a14676088919ca12f425c19252418222149a91fc4950d66045c296523d8dee1d7a91dc66f0dfe3f6286ac6fb21a948e62cb8ba8a0270ebc8098564a46f1e2c4038fa0a46b18cc31c831090a311d4217854308b615944108850901317e442f8809075d48ce33185caa4630ffc2b5522f830a12242b6522d895a1412915c221048d48a608780c2a44f0be477e522586aa1c4c1cd43df86b60aa41ef52238ba60a142e552218cc211342e9521f8cd20b8a90ec18b1f45112e32d85210896137a90dc6b508594866083909a841f0144027820ea42f069c7f792169167191415488b30af1485e0d3921507cd3fbe3708feea42b191415482ab114d484e3408ffea4231c341cd520f8302059a906cfc72133426438c51eda3da1a62905c76b13f9482638791a0913b19c42dd85f11139481e3468f4890d321a44585205917221e434c52038d1a1da27f7c58109663fba900c5ef0d3127d62cb89f4a3ff02641f151fd834e0f827b5c7471ed547ee14f84011ec547e637d824523ef10241c051f5834e454a8f9c261073147c60d3856aa3df0d4c7da8386a3db211444551eb826a1502895d12b1fb147a62ff8736a3cf1d0c388917ca3cb19bc32685130d31478e2f783170d35478638986e2964b091416e82e30676031256cc64b15b21d447e383f50dda2c9256cc64b15b20fa43a84ad98c961d447e383fd0dda3fb456c51df848a198c16e48938fde224a26ec66109ba138c2e581110c26184404551dd87ea1d428edc6d90e6d476638683b51dc1475e37783ef0e99435633190d4a3ab1bb47e351d38a4a14bc0858508a3a304bc09887238e561c8c37151cf9f6a46ea8e6c2f9049544562348465086e44528e5c131025e1b8a8e4c097020a030c062915d01ca4656251869123291e9e22b88310f4d471e345830ca38b00ac083820104b203928e1c18502cd47062a191bf823a051226dc6330c7a137a265c4db0996191a8dec141074e201c3d7519388e210bc0a19193088546ee0c3814aa373175c12651b78cc617328dac5d7049d46ce2eb824d08ba20c43f251b1806e03f43c051af8bc611a28d6c18d020e40528d5c1c5028546a608f81b90285469e1bc814ca34b1bec2e951a390621ef2283c543085e110a280c5010a0d46863438768a33f045c297519d89a614ba8cdc1550026092a8ccc6330c7a13828cbd1970ac2157c57d519795fa156c58351958cd243a28c9c8190f6140ee01d85f3207546463ed824aa31f0224040852c9fc3192c7f0518d88ee1e328c5c34d22a14626389868b04be17aa8c3c6670df31be43af44c989921354323439f84de00ec024816f0f1d0e5e1cf86db072d45ae0bb811d0aaa05627d5c06100c61c5c1d64ed189ee03a2752c46f1d4a3b447d5848108fa45ac765518583ee38d28c1c1330dc5460634487130bd545fe08e8142a2fb0d34371517b8b8a3ed28bcc7230ad945de3bf879901713b1e093814a9d4b3b1c7668ea508de1cbc2b75163899a1142764c11f037e050a763c47b1d8e11d4764843308fe3b2c2379162a2eb119c2fe852ca2db02640625165814a06ba752cea51d9a11ec76384751d92) (ReplayFast.packedGroup 6 0x31426993170916367c25b8f0d1e123c2c95cc0f7214147460c08caf0b8e3c242a18f0f23a24c328c9cdf9074a3914921917521da3aa40c084f500be046c0148025003a171c9378f0901de022c7cb84951e163c348c980fd096e4be2921c17702ea3c3c8d5d30f1e0545d6018804d00963c2c9218efca1db4c741d28e45004a007487691751e1a12540b0808aa2eb0e9472285b71e1e061424b9174a1db37e41d28e4509ea020c03f90ed1e1a45d42db8f0ea2eb0e947228caf1da143b6077807f010604b473981b902e6017c08d8caf0216367c023926f0a863c3c768d1d10add13d61d28e4508de171c784847b1e1e06142b443a59bf2017c08d8029003a00c40b583a51e16122c2e38f091da211ec23c8f0f1e1a445475491ab1f2e4ca43dd87e309ea367c27b846701d217542f382e704a23bf227ac16b08f63c3c00e811b006211e4786848b222a3aa48d58f9726521ee43d187b5235e0194014802f195e110469782d922ea139427884f52552191c73982c9026a04cc8768246a2eb122c01891748883023c22051ab83c211e4786806502d6042c0888d9f1a5e023c220879f0f6a034c2ca92b88883071403290450f5602dc22091aaa22b063c08a92c69da30e9478585c71e12122c6fc816b009200e402f8025005e3b4488a807f01de1e043c687b30f324c3c97b8ea9253604540838d2f1e1a367c95082af264a091a88ac16b009200e402f801d00623e5c99487b9222a1e3a994c18f1d524bde08d81e102a944560c78ea9091604040798f0d1b3e13dc8ba4ed1874a3c2c2e38f09091637e40178f0f25ee091c99485c10a86122c0b580490072017c0148031195e4cb4224881f0f123b44164911501893b4669782e101fa03c414d8f0d1da2367a996c029096e031469784bb1f323c32994c54302d6012401c805f02360094077878100da49bc3d9881908924cb49948ea8a65b01fc94d81151a5e12ec7865329838a34bc98fd2d102a94bde2e28df9074a3c2c2e38f090a8605ac024803900be00a400e835f06a609148e083830f5a208c3c7844901de12dc7cb80c7031a34bc07c8ea8a4f703f478640cd8aaa012402f811b00521ea43d688290f661e3c22b929501de13940668cef83a64bfa1d2c3a508e24c721d2cdf902d600e41d28f0f0b8e3c242ab8ceea2f7134c7884cef885e125c024805f0236009400e81590f6a1ee440f88210f1e115c07784e50116063c75481011e1a1abc93d43a590a24c720a3c16b0092017c014849509223c3478491b10a0e34ba02fd2f71c8a017c78182771e26051c2458f0b092e3c3c2aa84911e1210bc24a8f0d00d6019c08d81590f7220842738456828f017c78182771e2609bc77282691dfa4bdc722806b00ce018c131811b005e00c465783a5024e04ac8bd8e730d9e17948f082e708d23c1c2e085c71e1607ac784842f02aa1ed43dc881f0f46111467784b71b3e0c1c9678d2f05c212ec1238f0d028e042c96343a580be3c0c13b8f1304de3b946578df90b8e3c242e283a506b24c7c994932b8e46159a994c05f195e1b647de531f80be3c0c13b8f1325ee391403580311e1e2144923d1a91e1521462a1842f22d6491c22343a580be3c0c1378ee504ee3c4c2e38f091bf209a477e92f71c8a019c2ea85e71e164ca4787931f0aaa0e94428532980be3c0c13b8f130bfe159a993c18f25354c961a98faea3c300bc130835923c14c8e16484cb01894c7e217806b00ce47042a187ad1046111a8f7c1ff239109c601480c280bf00c402f8ee504ca09c477e8f1323de490e2f391a8a3df017c77282711e264c3c7858f0f02364bdc72280670aaa05643da881f208a017c77282651dfa0e3c1388f1306b247bc98f8f09085e490c03593218a86111a98fc063006232bc24884510b8612dc7da86e31bf204d47398f1109ae34bc98dc1bf25c947be02f8ee504ca3bf41c78caf0df647ba02fd2f71c8a019c08d803100be1c4c1c78efd04d63c4c9878f0f23523c2c2aa81590f6a1eac40f931b06be0de46fc91c1263b171c784531b80d6171c784842f088e150c921d2431bf146a624584688b9310a4754405f995e0d648d4805f0dc61bcc97b8e4500ce046c2b38f0f25a6172478486f71e221ed440f806b06f637e42a18449096e162a02fcf0725ee3914131802f0da604ac09a8df91ce607ac02f8f0f263648cc1da8566a46748cc123531b8322123c98cc7330ad9017e03392f71c8a046c0aa87b50f5600a402f835f2382050478481b91d524c5c788405f80ce4bdc722811b02aa1ed48228263005200bc12382af0cc6172c788805f262b16cc754405fa62e017c98a5317837e4c569888d2ea62734bc7889311821a493e26b80c4a3530d6497b8e4500d6019c08d8029195e45ec6fc924f0b8a171c3718f09026a39cc0f581550f6a1eac40f930f1e1e150c8d48ec908923aa4984d3091a5d4c3e0c88735261b125c2b652d38aa60562927ccaf22f637e41ac92f71c8a019c031811b0b8a1b8c09a8e731f1e3aa40dc92d3249d4bde657930d1e060e341c88efd04d6099478992f71dc94c36657826904de09dc77e8ee51e260e5497b530b804a0074246903ea61312dc983c10d01894c160dc8ea8a6071cb48e54fbb82823eec10b5301821a030a97fc0e71b3d4bf6367839107054bee25b84bb25f3031469752f78b8a))) (q (q (ReplayFast.packedGroup 6 0x3aa4080878f0f5a46343cc80310e6a021c03f81911e061ebc7848a070e623b42503c1c5140d3b460008ea90202051c6fc811b005e00c40a0835f06d63b9412382af0176281e69792bd1e211ebe6fc8039009a0044789847700be051c0808789103e00a43d747359bf200e402680111e2611dc02f814700023aa40808789103e00a439a92c7091e3c243d7c42f25f6111239ac0830ad100063d78f0b0e6a391402480111e2617247868481031e051c6fc803900be32bc2ab84e70002123c784842f08ae20a4418878123621ef407b8d2f111e367c0e991c88003139c2ab804900be009400e929b011634bc0778107236200046cf879d03ee4aba3d7c7351c8a01240088f130b923c34240818f028e017c012801d09124a6c0458d2f01de041c8d88d9f0f3a023c0fb84eb01a51cd60c787351e1612242b44735825a39cc0088f130b923c340c781471bf200e402f8025003a00c42f28f09091e43b494d808b1a5e03bc048918d0f3202dc398c4b708a11796026812d1ce6120401c805f0bca34bc0df809101fa414c97445e5825a39cc0c7803900be32bc08684e7043a4a940e98d9f01ee46343d0913e8b93124c88a43a5874a4c0c2b643a58e4a15b20a3cdf902ea3c0c0b985c8815f0e3477e40119bf2009400880af02e605dc75491551e1d02be00880af074a3b946fc81470bca3c3c24b856f004a45540c281911c8a3c0c1b5811b02821ea43d9931f1d51179600880af1bf2046c018872b02861eb441185e5096e455c784847b089117966fc80af22ea0044018872b249a017c08d80ef02224a9c7864147802202bc1d28ee51bf200c40a385e51e1e1cae2a18f091e22124495e45e58e2a017c08d85e4828f0e9405787311bf23b94781837f06d6281a008cdf9015e45d4697814700221cac78781771efa046c0a187ad00be3b443d792c71e1e03e407e80f11d523c3439a8d9e9efb017c08d846f092a49ec9374ed1823605dc0a187ad22ea017c07787afa4f2170c784472b8236125c39585c31e121ebc722816b02861ea43d9856d02d64ca23d7c49722ea017c08d8025003a061404580ef0f5e49bc238922f1e151ebe0ba91aa802337e49218d2f028e02bc6fc811b004a00740a1801101de03e407e80f11d523c346cf8495222a022c787873583021ebc39a8f0a8f5f39143d487b322d51cd601880cd89ee1192008cd2f028e02bc08d8df922ea0e94772805f006249bc2378011096e033423d92f0819b37e41d28ee5015e34bc0a38011096e45d408d805f24de11bc0a187a90f6600c478792f108de00c4657847108f23c2c78691af222a472c75492f71c8900468ba811b00be49bc23781430f5e201c3d6879b004a00740188caf016e0044048808f1ce6367c09681350266391437180cd1e1e46bc78584731e1a042c04581911e06178e1b59286819b046c02f926f08de050c01c8031254e03347868f0b09ee178c2334147a2ea02bc1d28ee51bf200e402f811b004a00c40a38f0f02ee150c7848f110922114425b84cd1e1a03f423f878f0f121eb48228141016e0dac0478f031b3e46b42db8ea8828f02bc1d28ee51bf2125c65781471c8a0614768414780be046c0b581470e2a179639a8f0306d605043d788070759051e0b584970236051c0a0836b1efa3c0a0a3c4970f521ecc994856c827b063c2b740af874a3b946fc8caf015e04f409f8cef232634bc0df8e731e2204b409a81331c8a051c2f28f0f031e0b922f2c147009200e402f8031195e150c9798f09099a3c342e180fd08fe1b8c3c787890f721f4c9408efd0bca45ac92351938052009408680c522aa3c3c2a18f0922af135c7885155892e4c9a677c031195e3aa40dc81c51ce634bc788812d026a04cc7228147046e4cac78745638222134c8ab889e846f150c97984d71e1102be1d28ee51bf200a467790ed1c8a02bc75481b9038a39cc6978f11026a04cc96882371e1e158c8c9847f08f63c3478484cd22a9464e0b580491e3300e45b2c05f0236182e3c787b902a9158e077810122da134c7864237995e1c8c0b5811b0ade4ca40c887b51e061eac1b58144815f37e467790ed1c8a0e947728caf1e3239cc09a8133015e4b1c11b8f0f05cb1c8c2b74237822a3c34077816b009200e402f811b08fe1e3c3d6814506d64b8a057cdf9074a33bc8768e45232634bc788816b00923b9401c805f023601fc0c7818d1e1e3c0c1bf836b028a1eb43eb80af046d033623a80cc815f017c05780b30f1e49e423f8f091e1a133429785630c162d9216dc2db0c720b928c9c16b1dca017c08d8029004a4a6c08680c3031e063444f82af1e1e3c0c1b581450f521eb43d987d722523bf47d685e722d63c2a78cd0ed1c8a05ac02f8029004a06fc6978f112536043406180c509a64c5c0c7818d055e12dc7868f091e1e3c0c78c836b23821eb43eb88230462005c22150ed804a04b473981b9037e3aa46978181253533be041846f0916125424b84911e163c347878f0902ee051c722812d09ea4c147394147892e3c3c0bb84911e12122c785842f092a3c342378083023600a42aa814710521ecc970929509ca13a467744f58072017c0148caf025a39cc0df8d2f254a03146cf84b725710e966fc803900be00a40128caf074a39140968e7309ea43b47548181248647448c981bf1a5e3c4494d810d254a) (ReplayFast.packedGroup 6 0x460938e73024a39140838d9f03d2024401b80ef0092017c0088f0b255e1e843c681711f0a3c3a008c1271ce6049472281e9006e012402f803100223c3c0b887810f3a44fc2728464802300dc0928e450092049c739812b0252017c0188caf09d64aa43d0878d02de3c0c1bd926725761b8a003c0111e1e1224785848f1e1210bc237808300163c3400081251c8a00a497d84291e0605bc2228557000e207205bc7250e5a3ed2008cf7d001700040c381251c8a017c012801d0b920454787808b02e212542438f131e16155400387ff24aa0d7c97383b107663c0a003c001024a391408d91708003017c08d8029004a00746fc803900223c4c0a380011e1e120c16c812d1ce608dc05b8181000e3c3408a930b01163c2424385431e160134850926f096e06fc97c400785b202dc0c080011e1e37e400385431e12002c02680471e16367c2428107258d002e0148df905b204b473980b700023c3c00385431e123c4498b823700223c4c24181470072017c0188789208a002c041810d25e634bc057c4b725c9002e6fc811b00520b640968e73016e000478780070a863c247889317028e0044789848300be08dc01c878f0f5a05041af8789208a1e043ed879d0302009400e802f0116493c2428d2f1e16024405a82af048e3b941b5822f1e063c1c0058d9f0402039417391b9015d002e0f792ae800f02dc11b82d9025a39cc0088f1300023c3c24181471bf200e402f8029195e001c87681bf010634bc7889307254a493c25b8d9f1e12011c3c4881f0891001e16c80b7030208dc0088f1300023c3c24181471bf2017c08d8029004a00749378143009a011c003800b0f5a3c2c6cf879b1046041c04584851e124ba49848442816f00047878ea90f5e37e416c812d1ce63aa40dc823700223c4c0008f0f0906051c01c805f023600c40af8d2f0122141c24680cd0f1249bc82280b725e50336018804d008e3c2c0668d9e8a0f08dc0088f1300023c3c24181471bf2017c08d8f090a86236c937415f9bf20b640968e731d5206e411b80111e2600047878483028e017c08d8029004a007408885071e12150c937804d008e3c2c6cf848709ee022c0af80e68a0f0444429423785b200047878df90062141c2a18f091e221544754810101f23c34697848d046d1546077802903024c2c92788508a0f17ec78580ef05b2004478980011e1e120c0a38df90236009400e8507011643b40c18f030e2e15442b2450785b244542fd8f0b05b204b473980111e2600047878483028e37e402f8029091a3c2421791631a5e141c414918d08b6175c77e838d1e061c5c809518d80023c3c2fd916b8aa23c2a8b1c0ef01f203c47648ea91b3e1ea410080e7105213942a88456a22b32bc786810101fa03dc7548d2f254a367a829c5431e123c4424292ef046e1334428d27b1a5d17ee0008f0f006217ec75485b701e63c346cf884f890e03322fdc2d901de0004787818120a64b1a16cc0011e1e051c6fc811b1c8a0b642fd8f090a86154c0a191710f5117ee16c8e4500223c4c0008f0f028e37e408d85530bf63aa442781430f521ecc0f0888e909f120c4278553009200e402f811b091a3c340809082909f3c4401892f3099a1eba2fdc02926262144785848505b2391402480111e2600047878483028e37e401c805f023600c44278f03031a4b1c07781070f1249bc6cf90450bf5213e78584850906017c08d80310e2e1594979884f1e1a3c662668f10909f012488a45658286213c2b2485185b2391402480111e2600047878483028e37e402f811b005200c4428916b0f6a1ecc3d581431e22493c69791b11e1a123426692f290a700a48ba4851890600e402f811b0062020c077810d020e46349378d2f1b3e1e642fdd2f3011e02de25b80b685b3391402480111e2600047878483028e37e401c805f02360b6478585551e323aa44288f090bf603bc841485180023c3c0088f13090621446fc45fb80223c4c0008f0f0906051c6fc805f0062458c786930b091a063478187171e221334979852f0aca1a542fd8852a2eb133c06251638052458c6979169a49e3c428b1c0111e26000478780490906051c02f811b222b45c48d84f199e323c3a16cc0011e1e0b64829c4871efb16c47864f198052281c3d7c5b71e190b6672282d900023c3c0a3811b25a50b6601884650092004478980011e1e120c0a38df90072017c01487b90f1e03bc2d88f0d09ee367c0788d2f22f60312000c2d91e1a00042da8ea885b30b647858489002200a401887af021613dc233918901d11ebe00082d91e16051c00887af1e253b4622884b7099e45a469747af9d52367c07992f5008e00c40148df9140e122402f8f110f5e11f48b18f088f5f00e43e747318d2a149216cc0011d52051c0088f131bf200e402f87311e1a124c16c8e45025a061473992c701de042c8c68d9f0f424bd4276913e85b300a46fc80011d521cc47868a070926051c0088f1300be046c012801d005e32bc0f08ed101de03e4079808b1a5e05546cf81910f761ed478187e30f5605041af836b1dca0b6412382c9252e49641738f1906121eba78cc4930992149a768c0011d5207846fc80111e2611dc02681471e31281e0e28d2f1e22044492e47af9dfa175c12847358e521c848e54731809a017c0088f1308ee051c6fc80390002)) (q (ReplayFast.packedGroup 6 0x39140268237024a37e401c805f047e005c22b88290f0203cc75490cb000108fe0268237000e39140928df9007204b473980010102017c014825108ba115c2eb842f1e263c24142828b1dca3c0c11f878f0f161eb43ec929305b206fc697423f8002020401480f701e208fa128c0071c8a04b47398095009a08dc0928df900720004040805f023600a441588290efa1e0421780f701e23c2411fcf0d22ea34ba11bc0071c8a04946fc8001010a0224657817702ea3c3c1d28f02845f4b6c0aa4007800202240038f0f028f02142b4413786b204da057c465256e11a200ec1352305001e2a980071d5202bc00e8f02815f02bc7878171023605643dd8807015e3c3c0b88001010a017c1d383af06be1c5c78982851dca0dac0a88df88253000404480310a864bcc78c8f08815f02bc781816f000e3aa400080850102022402f811b043a074c0ab87bb100e0ebc38a856e815f001c754801d9f1e000413e8efd05063b9410f828b1e260074044805f006202bc3dd87e3049e46d48e685d51e16492c6cf40af823605640ae816b03d637e40938e72803b3c3400e816b1bf205bc78180071d5202bc0938e73023605740f58f8e815f00041418ee504fa3bf43dd87d925020d7c92a40658cc2173200ec0490002020402f811b005200c40328df9024e04a40958e73001602bc00e814702ae1ee43d9878f236200ec69780c3047e3b920a3c001010200a40e981e925fd0076057803100ca37e4094812b0016049c73980490002020402f811b005232bc272801d1e12051c0ab87b90f661e8c3c7800523624aa401d8f0b1a5e030c0628d9f1dca13f427d84d90592191a0a3c12703da39ca00ec0af0092017c08d801d02bd02be01880651bf204a4095800b0002020402f811b005232bc07e80f71a5e367c8e480c3259e074c15784b702ae1eec3da87d9103e02bc77e82791dca3c449278f09088a005c11940af823632bc07b8d9f01fa34bc0328df92392074c0ab87b910421eec3ec87e30002020401480c3055e021402f80af09ca3c449278f09028e3c2c27e93231dca44a41af8150828f10bc97040af8002020401480c30112017c018925905ce0a6c128889f0baa0a14233814680cb001c75480010102022402f811b0062019405780fd01ee34bc6cf915d24b2074c17381570f761ee43f18807104208dc77e82510496175400b84671e16139c97040af80ca012405787b90072017c3c78001011200c424084731e263c2c301846680cb00e4024800100be08bc3eb80650f1e1204789827f050a0a2c77e8ee51e06087c1d8c36b046901960038ea9195e03f407b8d2f1b3e01948f78e7280cb03dc6cf80fd1a5e019411787d71042001c75480010102046c01481ed02ae1eec4038f11249e3c241d882371df90ec600080810052030c15784e5195e0ec4772828526463c4c27e92a31e150ec602f837b843e08ca172c001010200a465780c326463c4216cc36b22520abc06142378002022402f827d04f209fc7818ee51e260dac1d68fab0e2a04f4787422f8f7202be08d8158800f012402f811b006205b40038e73026a04cc0938df9007202bc78681010016420a0afc7b902b102be0038e73024e37e4099813502da012408d802903c2281c92487b50f721eac0a180af045e00e400080850102022402f85431e1e3c448c785270ade134c30a8d2f1e2603e423e878e815f05b40148a070f7220840f0803900920004042808900be00c465784e5015e367c0798ed10f1e3c2423d847d019b3c3c1728f12815f13dc78580cd1e1211c496640119e321142003c11b03aa49243dc88210022367c0038f0d015e01940af92cd045f0334784415f81f2057c697419f843e092a0afc001010202248bd8526828f3c2c2eb8f12815f001c786804902da046c0ea92490f7200446cf80010112017c01880cd1e1200f43c7847108fa3c2c78984f708ce18148c74007809205b408d81d524921ee400387b5208a0004044805f00620404788801d1e124af469780af08a1007601e84790f1d001e000808100be00a401881b9037637e46978f11025204ac8b480c51e12134c01e8f0d0202001a008c11b03aa49243dc816d00920004040805f005200c40798011037206ec6fc8d2f1e2204a40959169018a3c24269803d1e1a001e005878e800300040a38f0f0316001c2b44011812a03cc0b681d5229e163c0cf4007800e3aa400e8d9f01e600447868001024a39140b681271ce60754024805f0236121c249848d1e163c3c784929524f21ee200ec0111e1a042c00080111e1a00747878147800e4c5200ec025003a062c249808a819b00c493b8f108023001c7548001024a39140938e73025604a402f811b005200c400580111a5e051c01e8f09019a04148b440cd8002001c7548101024a39140b681271ce6075408d8d9f02be3c2c3df80cc82bf051c01e8f09006212142288147007a3c2408d805f0002049c73981251c8a001c7548031025204ac005801122ae34ba0a3c031000204a4095800b000e3aa408081251c8a05b40938e7303aa01245b241418912022a066c095255d002e237848108e63c4c0058f0a802300dc080816d03aa0124305400b995e11e40668f08800f00040958129004a00c4657818700163c3400392c7253634bc008848108f211cc7898f091e1603362e191af0dc5) (ReplayFast.packedGroup 6 0x8f47b4514f8ba6488c12348ad86aa407c0d5853d115a096401a50058d22401242dc2a507cd18c6251865b20ee3bf427043c7893e18c443d881510b60f1a8a6c099019145060c18166a27f1a2c18691e30bd544f62f7869a9e970a947a5512981b6140288ac12502cd43b6151825904553fce253857c86a71b841a98ff30b01437e2bd857d0a7e12cc01a50dd8a7a12c42bc50c58e7e495a813c68b2312097c2f79026995f22c43138caea1830a6c32e8646a1570d948c490a189161192433c65d095a219a1ebc73b0cf60a5420a887b1022216c1eb86cb0ae5026e064809b23fd42163f788bc9fa33f447ec5029a3ae40a487d50838b764afa81dc5f52075137637984dca0a7198486f400388ea000a81fc26f251511060b9844091670aac4595013890e15a27d5c17523792276384889c9f3301548424e4f8df6393a189c1e906253e3e0b69286909715744254f8d8b2248e2452c279114900160b880048baf01442eb45518766154226cc58309b13df607d92909e3305c494a4f1381ee4a82428c49722f11e6e247856c8953122c42844a5892a1e6a008c4a90021112e252844a9e1f06248d34f0d876a462a785c0f722813c26081913c91371c1444d488f82d6223a446c70511192206386888090db01044364efd812e4a72768c1871d8d3aa608292589ce71bec8624e57890a42aa728c69101c60c52396c3530e59393e12290c509ae487a726c33121e133be40a88bd0e9d32be7bf83ce96cb183484e4b33a5de17a230cc6190c42456a143c34d076647e20d9c2870365281e140824680cb0194228415f88fe040c3c041598222032a002c55502460562001c04d0aaa4534002800302bd236e86e8246913f1bcc2e64853854e0c2484348518bce119a411c6830d6e18dc28248218cba1ada3dfc10f02511ebe084909a8e4b18fc3228508827b1c9409e8e4d08f6159c72947ad8222134c8b64725827a393423e8e5708f61cbc729413d827a393c23b8e5708e6394423a8e5308de1c947cc872f21811c9609e8e4f08e61c9472847ab899e4bba3d4c10b01d1035e08880d68e570a247c640a5814e0294323413d8e5604f23d3c11705121acc1a147a3822a14ba3cdc6b31eb512060889174827b394423f8e5308de120472b813d0b6a38ca09ec72f02791cb61a880348e574bbc392c4cd1ca9185621992768c17042c29345fb8d06128c2f2c65b0c8d175e0c0903e8b930bfc2e1c1091169159624d84bc8ac73f7c34e4551869a47da189d2a902461efa185c3130c7e0c2a283c68d0d1e1a1c59944fd8b7619b443e44f58bfe462226cc4a70cca15e4369875e8893197c91e44438daa1d7a02fc70d00bd0e963a284d525650b961aa805e85b3041c83142c98db20e6a11fc3b31dc108de36a839a828b0434094c099018503363b0877880bf0eec1cd40178c96475a008c0bf054202a2005c479085e139c965400782d645fa000ccaf0002022404280071c8a002c78787350ad9002e005855b001645ac01880110002022423482570002022401884690e2602ba008c031000e3914000808908d2175411b81251bf2017c08d827f050a0a2c77e8ee51e06087c1b5916f0289002e11b80071c8a04946fc80390002022402f811b002e3c2c00580111e2609fc142828b019a3bf47728f031e1e012c1b58129028a1eb43c785b11e1a3c44357919d231e34bc27b80f11b3d04a600080111e2609fc77e804b002e3c2c0668f0f001608dc0038e45024a37e401c812d1ce6022402f803120a61cac97987891a5e12dc822931a802308fc78481291e1e000404480310b62004478642518cae173211fc1291e1e001c72281251bf2150c21f85ef002e3c2c0008089006208fc12880af0d9e309c38b8f0305061742128c1291e1e001c72281251bf2000413e82791e063b941bf871706d62e0211fc0310002022400b8f0b08ca11a434481291e1e17bc0058237000e39140928df9023632bc38a92bb0aca472c2f582d90dea09f47728b7506d63c0a094c0171e16001c7228001010a02240188caf0ada4aec37991ca80170004042808900163c4c241823e801700c40038e45026204bc0058f0d046e04946fc8001023609fc142828b1dfa3b94781836b019a3c3c09481450f5a1f5c94040d7899e031a066c0071c8a04bc0988caf0e4648ba00bc0071c8a04bc0988001010a0224657801708ea11dc0664017846e001c72281251bf204b47398001010200a406b8efd04f209fc7898017037206fc7548f111a5e4c5c2b18f091e1a13d42a185e51e1d005e0038e45024a37e400080d71dfa09f478182791dca0dac11b812d1ce6017c94987a90f5a20a43eb80170002020401484e509da367c12880e6802f115c00b823481af0b2478180d71b3e08dc0038e45024a37e40968e730002046c65782e5050a3b941b583a5252605140df8cef254a34ba1d2c00105ca0a14772821f01ae367c040802904a20394173805f23221ea2172c0d71b3e0004040802904a2039c07282e709ca017c78985d708ba457c41742d9800e39140928df9025a39cc0df82e51a5d0b2606b8d9f00520004040825101ca0b9c07384e500be0a0c1458ee51e26087c8d94251800e391400080850112080475485b3047f15a478740d7800e39140968e73012a09440e98f0709da0be411f80d7002e1e9a128c4ed000e)))) (q (q (q (ReplayFast.packedGroup 6 0x4a8a9cec5110d394ce6289864d0d394b8e337869895e71934579467f8cfe4ce2871c68321c5488632892e289c718f42714e4f9c9e09149ce82a12442109c9d553ad8326454a874c74121d145d614d917485bb0a6c16e51af81c60cb4877c69121dd0cc614d868506620c32590c199235d0b461f68b2085870b0c1688646a7571cb484753a98c860c4298fc6e9263d4e9e1fb93a585220c6c91153a38cae124637d8490a74318647e850e98d2243a29cfc29106360af29cec2451ce6135c16d539b87e2488a1b8c13f07da0dc29ccc787079d49263749248a0571a3c815539780fe0d0a9cac18d0439477e19691dea7271b4c2bc5391805e06b212dc2a304b54e3e14a887ca3bf0a6c8ef538da4a2053c1ae83e0a7171cfc14991ff893647fa667c5330aba333c44c53898be217629c3c0a503694516374853322894e167af923aa6131c4c984531f8a664c7a983c099260d4bce42288270dd215349798718a70745c47fa808524fe059c1cb5381882a48ea9bfc4191fb14df63ae8cd49027204c0e853798e064de28adc4150cf60a548ad537b814a06b21e8c195082e0f447ec53798dd214cc2ae879120794dde0718691200a19141885375869a0ecc1cc52a9a4964aa29b9c1e51b5121f633e849b10f94dc619b830aa6df038c106536d8c7e0b82250c77f09414dae32b85caa6d309641cc53678dc245842588580a16722dc1c1c8270a910dfe1aa837f07fe0ecc86990b30d9e1c4c1ef863907063fd49308396a6cb0cb416f53638cba0b822eec6750bb93f0e1f982930ca63f0a9b0c41526850dfe8fd835507fe0ecc11f839924c20dfa457c8af025a0edc1cd535f87fe45a297fc085076e4bfa9aec34726b70a541ea42438df6090c1c2523784e648da6d7c3f50e9d033e20980cf1b5d4d661f99108912b0fbc44a50cd868e43348eb517985360cb48bc5357a60a22da8b8c24722d645c29aac41320514d4e13d8342a2c30d5c8b0526b8c8a12c4259926b00694d463ae8d5089234664248437586ea1b8a1c3c04300820e1a9a7d31b1a851a063408f48a22b05fc88a534d8b0a461a9a5c0c9229a0aac7f34243848608f4130534981c60c2a9a3c1a710b54d1634185190d6d4d0e33d8fd8a0c31c4c830534184f2098299fc7450d0a3e728b1cff922c6230a677c20d0412027c074489599de225299ec6852011430634290c0a6770f6c32346318a3218c299cc5fd0d6d138632d851909c14cde28c93358946137a999c4071fd94cc628886712369445e08e816b222d34260e58d08a65f21cc95e484b82a60e8c42545e98d0e17a28a2c703228a2302874c66721d14cb679a875d1e8d4cae2858500a6531bdc32f85d2a333011402185d28923466424852498a6649227f8d02104b23fc2992c71307314c8e2fe9188a1eb16ec87a531f8aba230498ed2f30a891ff63fe88bca6374acc0645317a2a21b848a9435386a20d4a98ac1990ae54c4e5a7825f18c14c2634485e8a60b1bb439c924f8a66493a37ac5ef0de94c0e3bd87948337066c0ca8a56a27f49848ec425b84b644fa37ac70d0dea0ed439b52ff82ce0e6a97dc6f3229d476e36991daa5f306fc69252f7827e252a97ac1a71fcd4bce2f7843f0b954bc636a86db0e6d4ba62f792e78cc2227a971c49b10f517b602980550bd94b8632282de8fc3092c3f087b8a37319b48dc52d3916e1d3a968c49f09814b360c9901ea597069c80052bf8442098295ec66d0be21c042ed4405869e101484752b98cc6173a312c6250981445e88b8154a55f00e401e854aa55317c4380871aa54f19842e7500186aa4002927c5bb249d3ed67da814e80331f8c00c50ed86ae43b2951c4ad0af94a862878564a53b00740d65011895a401206cc20b0412036480852958526488a949c8490f250dfe452837e889b00cc226914e91831ba446051918dd246428b1c6e922c54a4631783d4a50f1a442568646a503097c1cc439d8e26097c1ce527b8976387a937c69109fd230638188c0a4cf224c34e525d837239ea92cc1991591495e9308208a49f1c2444c524b84920e8c1cc51638b761c048b152498aba1522923cd9103ee38fa921c68f1e9148f60ca819b14a912468d284910b9948e60168031035936860f28da0886b10d4248c49108a1138625184e09f37196c7cd52238166195415f52159c2235140e28ec4a3ff195443d51f99c7607dc6c651f79b0e07dc71951e383963b128e8cd8f03ee38f28e6c1e103ca35aa6b4cd691c6207dc6c24d6983c207946b451c79b7e07dc6aa51c199b607dc68051bd853e0d3c20283e4a01719c480551b98be21a6a7b4c6fb1ed13ffe3468ffea00340041f351b590f21a728d9ce7b1d7606ec69e51af893e15ca8d6d2b3018946ae08780caa34f19cc34d4f698cc2172c7b485cca33308f401a5193a29e45ac2284fe9805a3fa28c8c7030aba1c728c7ceb11c0206e473b518d831605328c5c27d04c1460e3478ffea2ff18f42c0517b822204a28bcc25f238d441e3899106a2eb0b8496790eea2df0144027820c8a83122c8b7443b8876150287ed0fd1719418e77e906302164662810c30d20420c528b8c6170b9945be91186170b9545ae8a78089092245aa7facff504c145ae12385cca2d33d8c31f8f48a2c71cf429a8896a2bf021413e814b07093fbe90a8fef07cd455e071820a9ed3) (ReplayFast.packedGroup 6 0x14c02786450c7a0c522d7c053009e0144a5585ad084b0c2c1cb8425041916b62d688fb0b5223da2d6c5ad0b5e25f2a55c05500a6013c3488725062916ae2d589b4a6a704249a954a9821652a242dc1a106ba216aa54c48709ee14a2a53d1230df64b0a9ffca1927fe165c51053ffa7fe529650a859514314fde2c593f70b0d528e27684eb1e8152860c79490a5cb061c10e5289843e018c94447e18fc205523cbc1bb25c902ee3cb80baa93f0a2c80a549d85163ecaa4dc7e30f4952661f9874ca92f14cc2a552d983024b62a4ac18f0439524e086821ca923124c2b4548f8d6a467aa46c75d0b15522e1af8f88a913134c0ac5487821a030c01491baa90b0ecc7c440b5812203ec05a548391461c622f1c1750bc55206101909aa8ff1ffc1d352598d363f7ca23419b833649644ef42178f92085aa3ed3c917222d841fa8a10a7934f241fd83ed17894f2653283ef1441415682a8bc527922e4282ad05507f20fcc5b0547b810614840625479a0ce2472a3bc27f04c13f4e19b8fd2a8eb0dac7d552f787761de277ac36906d63bd2476d2f711d943f687e8c3aa8e7298c5c7813f187d51c65c88a65027e3102a37c0f902e6071410b4fd38d0a3f4aa36c4930add51ae74f8eb1056a3492a34c0db2252045410654678cc617fc44f54658ac21c72a31c6510dce17c4902904ea8c31b9c9f6544b895a512aa2fc68d0946142280bc68300aa013c25190168e1f1a1c38785eca8bb4014a2293baa1bf43747c090dea8b30feca2347fd87f643443fe8372a593010c96451fd869e47f2635c5970b2231124e8cc6b13a25164a2dc5970b3e2aeaa2ccad12833166462c49d198d6074c4e89419034e083c90b85971345422e84580d2a83331aca0c8bbea6574cac2dc4c6b98d65152a2bc5b11d955156a2a859d0b2a2aeaa2ad207154a16646004c6ba59631ac9038b9a98d74b2c2ca8bac93a32efc56889d1139e485a62ac0c501961974959414180aa05023afc6670ebd305660a8c6b0b2e315260ad207182a165462a545387e60a4c20a94518cf63862a27c6d90dc24f82a26c1c51a7d512e3468508a89304fc71051d38a7a118c8e952678c9a19cc18d92672445204e1a3813f10260f521c1c13f0705456637d840b069a4562a22c48708d120461fa881111725114a134fcd8e123f323c3c25d2271124629e853f0c6e124230fc4af01be1422262c78707a912fe262861f097d45661d983809c333864a2486bf22b151267ec86b91c31511e325874ca177066485d54458d7e1d32a21c19326b532be14d8caea8830d6c15483e6a87f0d5437d83b307fe0e02a1ec7c511753f3633b8fcca877107c1cc5439896210f29d0c6f1027e0dca816c651214932be347902c8c3318649d08caf0e9950de2b0855b18b950d6104809f041950ce37d804300820e129e5c51b11a5124625984a70921479e37d91e684870d341d9823f24c2090a8afc27922bd1f562da8f3a8463128c9e5400984da0c943fa87d50f1a002411854318ede3112873d0e70b7150be3b78acea85b22e443c93b89f231c0c7c84e4d8cba39329c7c73f271d50ae04080e4a853088c1565427832a0f52a12c59918bd508e631858d18b15086528941f8b2a28ea16cc1ff05b150762ce8c0ea837054c2ac54198b2e2eb27e2cfc52009505e2cb8a8ea82b165c53b5413882a29eaa08c59715714dfe33d937ea81f0b0407d82ba842b08540e6540d82aa4a2e94587baa817165c55e54098b36300aa03c7071499501636a86cf0731446e2ad911aa807191427d8314a1530c5c1884fd18a66156c2a247d78fae2012362c3f5032a3f4436290a8a3fb0ffc8fe54018ab6316a9ffc6cf24054ff62c58f669f7705cc7dd524b98ca163462e517fa2fe3d2238dc8b7108a22e443987010dca1b5436785db24961c6a9fdc6851f354fe632591d4a7ef129c2c053f58daa1b3c94048bf8cf60a5420a83f5117e36ba9f9c04d009617729f8c039007a153284fc701213e226a9f7c685066e1ada9f6c7010c9617c490648698c964af44348fc6a7d704fc2b08548a7d31a3427f53e7813e41629f2c09f03594f8e7d487a2a6c70cf49b141b7825a027c0db52df892a4b7a5ddc4ad27752eae386873697332e645dd859717552e665d592070b2a2e62121c24307314f860b183b90735474e21e848d23a54f7e1519286a7bb063c045848927b7124c280519b805600bc0da47b78f6e1f7c8cd53d9811e03429ebc6e3003a15d40da53d5859a48aa9e9c1871f454f4635292b2a17f0a9485f46258c4a1a6299ec747267936be3768dae9f3b1d147ce51e3838a478a226c66108994a1e3a292869f371d147cd467f8cae19fa8efc40923bd177638285dca66f196c99b43638dd60d8a947c03b251d0b7619682dca79f0fb41f88ae4a79b124c29345e98e1e17a242ecefd1cb64cda42cc85910ba226440a862b07a94f2e28c84fea7930fac58c4e4f8812393a60fc595183d4f1e2c193c58cca1be29d8c5610dd2225c9d853c3904e211498f53c18a6a14cc62553bf8cbe46629dec5fd0b9d4eee0718f828df3102c37c45658a1a15928f6c66d0be247b29dcc6710a221a629dbc66d0d314ed621f85ef20d54ece56585f1159d47b68f68fb0a7631e444518843263b4c747d8500b8c9a402a9d7c55f184130a62af8c288233036c08c53ab8b16)) (q (ReplayFast.packedGroup 6 0x244e3b7894a921b07140dc8d0a92170d541d048f3827e158471048d5a94636d42738db2878f1cf41e346e59bf634c40e28eaa870f4efc1c38597135516be1a3915a88cb15dc0da4387884a0e1c46a88cd08ca24247b8891f1eca22dc42288f288cb0e1c37284650cde16bc18d8fe111e317bc46cc043008a4a9a2d7c38711aa23343b085af12292356478943311b20e1c37284650c9619bc46a893912161c6c1f4891291ab0e1c7a186f311e22364232864b11ea24344af8953070e119432588f111ea1b94337891307d2511c46a88b7027e209c92489569227011433080430b9e17bc01f82db062e3f8247ac3ef0e3523c646c838708ca10940218045124e24844848669133639cc2e78933123e17bc00b88b7108a23c226fd2e109bd236621282af11b2249c4909359116e2114a1988f3884a249c1c3801f0086011433092fb0b9e24cc2f788f1918224a246cc3870dca1194325866f0086011418d94331d6622e443c8661227a173a372c6e51e85233601f8043053e100490f4883827e492238dc41511b10e1e232864b084a1c6c1c38923129e105446c902907d23cca1c3c4650e360e1c03b807d0d2a14bc3a4842500f201ec4419433123e162c4669244910750cc232864b0cde144c38d8387214622e443c869d0dda0c5c03b807d0d2a14bc3a488831272162c46a88cd827e386a441c4650c9600fc021841511b2220c1f482da870f11943258425124e254c20a88d920520fa41c3893e8e3710942cb892908ca165c325866f1316259c8518513117221e434e91fb0636245233cc40105b511964788465084a010c02286792866417432b85cf20ce24fc4c989271226174c2f7898f1eca19ec38d4883a08241c233cd4330cba19e4328846511e6220c46688f5079241b489b48f588ca00fc02188f4910723cc33c8425123e1bbc32e8651007e010c441833d20da248416f8347051e4e62479c465127519e62328679286623c448988f31277109401f8043124e105447ac88312a523ce82d8425127e249c833898f1ff2230c40690fb23f6254a478c4651321236614a94508cf350cc33c484b87e6386233cc67911b21194212884b12623f0c4d1484b807e01144b29337109625d246cc6e70dde2522466c6ef127d19e62328777132111964a387770cf2119437f8707134d232632b90668cf300fc02288c3101a1e0c85188c9266e19e2464d433084a248c49d90fb1eca253c8fd890e8cf3230c3c186ed007e010c87b83e9110a43642cd891088cb23244668679082a50cc39d8079008200fc022807d08ca4cdc4b7894f127647ec48788d90ada259c7b285330aba22dc642836288cb1d842cd89630b2e1192466c425007e011449193370b36249233cc425007e01149a18fd9124619e499b8924919350cc3a48425008212dc4649343123e233409f858b1c2d232685188b90fda50cc2128077008200fc00d89b926fe105486188f301ca232447a813f07f647ec47882910166488c1798cd8a18726e420a8749295a165c25b895725ea069c322858b0af926e685188b7104e50cc2128933123e233409f92491251251ea198947218622c47bf8425126243ec4d1c9d11372168c4d150fb882a43ea861c42512621bb48d290c312314696212893100863f0c7b2895d287e251a861d1fb12ba22fc4714f718082010c37d83ff1ee1419e02180452779416e32d865d121d236646c813f12753d0e02180450cc2174a7a0c66f0d35266e021804513353cce1c3893a9c37010401f804519fe49ec70d4eb39eca1d341f989389d330cdc7ea4e1d9bd2348c0df8e669b9f192c3a849cb83da35924dece9906da3aca4d0cdeb25f239a24cdc6f3218526062108fd492f333dc6f181bb1b9d23e607187251ca1115638085f11f61109603d807900ee01f49218425011611544cb8455084a23e4045495181c61a44188830b0c8a097ca2e48f98b2e262a425c5a913151dc63b8858a8b5f165c48e4465936200fc02293370b3625e222ac455084a022c021804524864efc23289b112ce26ac33091990b9e469437985ef1282269c2d789a10c2e19d4833871b1eca24522d7d3bf0cc246643798043008a173c2fe877888cb109404584550b2e00fc0218045248625c433091990b9e1bcc4ea84650c2e4cdc2ca898688cb1b541b293f5220e114c425445591f210940458021258a4b1c25b899b08aa12b4808945d231217f42974455a77e12dc0108043008a490c8558455136225e44d589a10cf211944d190670cae41749d189152332173c4d38951128111969df89ab0ca219e402180450a1e428ca3188b92402269a22ac02108ca42ac25b8041248616bc4c389cb08aa260429489cf1e82143c70e854311da3d0c82d856c93034efc4ec8021008a419ca3c865720ba4e8c8cc856d13aa252c36a855d07f24d1c2088f328b5f4efc2d489810b5e26124a8c5ef0e363d922d7d0a3116e4c141a2934712a20d1c2d7893c9337490c4de899b136126f692185970b1a26f2a56c597133716444cd4f41930e12dc0228529139e143c7a048f9884a022c92194ad1206165c47c52018de621e490085d0a7db15849f654ad884a022c2cf92430b3226c29dfc6f7277d50ce1a685af876650ca1c3c6fb069a0e1a212d243009e01542d78425131252ac7c14425a48616bc029804f00a216ac2128902a957) (ReplayFast.packedGroup 6 0x257e00d8f4e8aff006c2bf495d803640e24abc01b1ea5254e00d8ffa929f006c7f548a78036229a4a5c01b1f49252600d8f96806b006c01a408b8036022a1e2c01b0789251e3a387450361250613382731b2924fe15b82b31a5124f6347868704c124ee00d8493205d24e60b78154926f133c12092ac92271bec48949358df6457a499c6dd05d124c63a390be925f194ca4c49298dde5162493c4a327952496348940290d31b9c43443718de20dc2233c10b08cd0116257804492470c049a9419f84ca067a490c711047d247607893d892371bec86345518df615421c0c6fb070124660ff921886670ccc12a830a92270d34932491184da4a3a487c70123d924262b093ae86e30d1c1b848958dde2252483c63724d5000e0b8800291e3193495048ed853640aa474c01b092e0a2482148e386fa4f5246cc5c511ab179c7cc4885859e1efa17bc4bb05ed21f61fe83f9142121067b5929c8c431e0c406834723ae18841e7479787420e6409891408ea71bc488e4679803606ac31e84ad1fe117a64c4859d120d0e1637d83848bcb17942b0855b15791796556855f1561153600d8fbd200d03ae84080eb01ce14b429380a10d0a17922a3c59b0b1e2b22277c01b25bd137e13682ef033d136e01b80fd0f1512e623c803d020205e43c4446789ee039a1dec3bd22a1109604180810c2d0e1e1cb90f307350dbe249948e85ef03e43cb42ed807200dc67842e98316529a158c3af02af4b6c0ad40e185e60bc478040a99b4a36741778db080fb193c148831b057501ee00d86df2062402203cc02d006206d203bc17102ad011615380e10151010e2a686bd0a8d010600d805120ad006ea19801a807f18cc31f82e280431fb445c8750803f360c17c8ea0803701dc03e8679110a0e1c2968045007e006c010801f12d9008601083870eda006c48993bf0086274c4b786ef0c9623c40204043804201dc03e8679110a0e1c296876d0036109403c8043008a01ec17482b10bde0bb449185110b9e15bc4b286630ac20d0c487831b1e350bb61c3876d00420ba447882b085d301dc03e8679110a14b49df842500f2010c325864f126a246c28882e9132a15bc2b08ef88563244c3758021277e01049dc888b108a3e444d54041a85a3f1a010c07700fa19e444283870a5a006c01f804512c6007e26d8f48803719e44898885277e109402180450036261449289830dde19443398513209e007c45c891110f2245434c401f8cf2109400d8925110a260c33993bf130a194448986ef0e7201dc03e84b70a5200fc022807b055e0a441fc831b068634cc78b8cb309721d4a00dc01b084a2214498867112264efc49a850f003e24243288739093601dc03e8679096e14a40218f65117220ec43c84c10d3a0ac415a8ca510f5007e1c39209084a221400d89310a1e19c449793bf084a24d4a31899b1265006e00f850d00ee2214212807b00420d0c03e8679096e14a400d80e9007e010418d84df056a0bb467440418caa0a4403b8885084a01ec01083430cfa126c03e8679096e14a448993bf0082010c65a8dfd1dd232cc1b7836d10fe47fc44488b90d3a1d344e6401f804222149df8919003e246a176c03f1a660bcc6a3402185da13ac03b807d110a19e425b8529070e006c21280e9007e0084022920908ce235425d84e719cd0bb644282ed122601dc03e8679096e14a400d842501d2010426f82f71aba0db41b58dab083e369a17bc2ed09be22149df89cd0ca2244c377873900ee01f433c84b70a5213bc17982f70bd221f44588fc68bd3244c0208c8319660db42108cc289df22149df89cd0ca201dc03e8679096e14a4489902912ba238c1fd84011e59137e44293bf139a244c37787390cfa01dc03e8679096e14a400d842501d2010c6528d93209e22e491082f71ded0bb603b807d110a19e425b85290036109407480430a1e007c1748ca5194e364c77b864d05e60bdc805887d110d0ba600d8077084a19e40748913008200fc02182e91aba0bb416d8e0d084e0d9c70242ed8842384c1798dfc85d3244c1b6836b05d23c8c01f8d3b277e108c47481c51d6d0ba601f8043083e109c16d401f8c9a244c39c86ef1f8e143c326867d093601dc03e88850cf212dc294838700361094074801f00f622e4458884110f21a7434c85ef05da13bc63d845310fa17a417482611b350bb6287864d05e60bb4666887c870f19e44898885277e0e1c03b807d13b2273c4c386ef0c9614b428884df12e2413c45c887911b24ee226fd3bf070e27643258425126e19cc01f8043008a3f2445c88790d3a0c5c18d891d0cd2137a46cc387084a24dc02180450bde23642e789710cc6402c18d891c919b1bbc7e44679870e481c33c8961277e27644898885139e192c37791d7116e209c4cb89b111da446a33cc387110a481c4e793bf13b2192c48986ef084a24dc3398679124224744668971209e144c2b14921a77e0e1c4ec864b084a24dc3398f65117221e434e869b0a2617bc46c89708cf30e1c2128937062e0c6c48e803f008619e248fc64b26a924562f792b892270e1c4a59207127a16544a048c98e22417a442c885084a007c03d86571192466413086d50d9e50ea442c777070e22143b789d4910b0e1c489876f007e010c4428387123a4efc4ec83f9070e01e4020807d132e15bc2b088ed1c1d))) (q (q (ReplayFast.packedGroup 6 0x245c1bf8b8e922f1dac48b837f1421245e8fd89170ed6144c2b08925129a1bdc32f892d0b72084c4b28a8a925b218c4138845263e2e12492c9170ed61dcc28985610eea1bec8fe89250eb224b40598945108e219445485b904264c7c56049458c9a20ec43c84bf276a1892496caff16262c5c53785130ac2084c2dc8863104e211498f8b0a924b100c22449178ed6245c1bf8b66922f100c26c48fda36a231a46fc6650cce237c0ac87591e6d237e3ac8d4491a7021c864489f8c9a144c9db4867a8ba19144a982591ca1215e2cb883f8b223122411c5fd26d513ee12f84fa8ffb047ca3a47fb899e11423f0c0f124d10016024800508ea41d2310c3ef0c4119e6152901f295619e23dbc6f30dc51cf6331889e8c070d341c0400f84ce1edc3d080d1001a003c3f045eb83164baa27dc6892272118c0718315054e0a8c4b8803502ca441a257c48709ee182a05ec0bd241202f42c7858d0e22480c5ff40bd8b22163405e8c528957158498e43c7847a3fd20cec279257d02f682687130ff616442c9858d0d122b04255846108c612bc62c86730c062f8c289864d09f62c2c8fd8bb3052a067462f80bd0bd64dd42f78b850d323f7c8eb40bda3f62ecc38986890bda1e1c4b18be30ae2097412b808b01b6086c1068165071a00d421680bd07d210245288f890b120f1c64f8c75038a321a0cec58d0b222c2c8fd8bb30e261a242f685931582118c3c3846112c62f8c3268513093e26bc4d9840d0ffa067444486990bde4bbc835419d893e1cf442b883710fe4b4436385bd0b7e15cc5908091016a067498147fd8e7a1a74444885710fe1b1c6588cad079615ca27dc67306361934289858d0b221a74444883709f64b42301c5910b1a164c56084ab08c6118434489270e2617b43c3808b04ae180c2f54787a7c23dec06f8970895f13c456084ab08c6118438986890bda12bc300808b02c64f8410c8605a86a25c2300c51f11a513ee0598a50818f4acc06344f184ae181483044af8956118c23087130d1217b427884fb095e25c42fe882327c22572255d3090bfa4c24344913904fe187c38985ed0956128c49384ff092a022c0b1857127c208644b8835500f20822255d3090d1244e413f861f0f0e1c4c2f687fd01b620d427f84ab12e24f84300808a906b125429747fd8a1214044a9849502ca51a429747fb8b2616442c68c53209a2d2c38986890bda46241b2825f08c62b044a880e31ca2249428282a70e5625c49f04019809600640cf40218ca20ff40108f5c8fdf495488c8cfc8d97086c10c808a8d7b19543f6883b01663e1a34dc31b234d01ee43c877518b219b43278403136a197c3b98c5d0be24ee434d8699180e0c6c2898b4b17c6424c348807a8d27045c91f909d0a5919f60a6802f048d169e06480cb005243fa2a5c6610e8e191c7ee82ab089a00d2294c6ef0ff9130e3a986f10a664a4a202c09903590dce2468528857b0af44e48597133d0af615e876b138d0d3e1b987fb05810af615e89170ca6237c1fe80370076266c3a688b90fda0b04148892d05262e6445d87c500724b340e842bd91be47ec5cc82bd007600e48ef89450dde0d1c3fe42bd857a25fc01b892d069e25ac3288f79106a20ec45c904f177a1aec37789c5271e25141e1840517310d3e2a589c5069e1db44e4434f8986270c3258669069e0af44bf892d0cfa1d842d28693136e1d142538f8b0c8e2e641478415132638622a5c4c313861b9c7e488b7104e26342b093f089871dbc4e482bd0b3625fa1a7c2bd12fe167447e42bd806e00f41a785a712d6194415e8995136d0af64c684ad0b4e25ac328834f057a270c3418037007600f401c86ed0e9a22e445b883b0fda209c3fc84bf0986152c285862f0d960b041b98917128a13fc9778e728b4f169c4db82bd13861a0c35e8653122e3e7449688df10ce2e644c69207117e272235ec98d0dda00f41a780390e9a22dc4139497133d169e4c6834f0dda14d4957882725a50d3e46f83fd07f60fd448b8945216e2e6215ec2bd069e1af215ec8df0b4e25ac15e89b70c9600dc01e80390ea222dc45d88270f8a07440c99153131a14c4376854a869f169c4b582bd136e0fa44c98b99053e237c1fd8945069e400c3318b248b4f1fbc5cc89930d2a1fbc5cc85a7136e1d14325883f122e46544c8892c907f00dc01d83f3132d1fbe41f87ef1172266c4c794468fdf1fb4251864b0cc224c449687ef107f47ec48b47ef806e00ec9cf46bd931e245a15ec6950b4e2e643258037007600f424f84c3106a20fc41d88550fde22e44d1904f07d21af43778573128a064c1a791bd07ca245c14782a5057a0c6c49645a79326169a4d1c74d13371bb44c6499387ea237a2d3c9c30c9600dc01d8993125a169c48b899785260b043f688b9221226322d3c9c30c9600dc01e85a712d6265624f87511fca130a2d3d1950e8627242d391af11f9264e3258991a40e1c6c4e4498f87fa237a0a0c1eb02de24e496d8fa08037006c0a0498b80363fba4c3c01b21bd261600d93dc9307006c87149758036393a4b8c01b22c125be00d8f8092db006c9b3496780363da2456c01b1159259600d921681b3006c06c435380360d4a2ebc01b0bad1cb600d872c8367006c0d948b3803622ca395c01b0e55137600d84dc866b006c19a496380363f024b0c01b2061) (ReplayFast.packedGroup 6 0x1b8a68dcd1b1b6534a66948dbf02de3782234c46927d1346e07f8d1a9b67346c08180fb1a4133ce75581f91c5d272e67989ca820b1c441c340d3812a034a04bc711240e041404b8db29b4703fc6d14dc79b8e368a6e0c1731b81371e0818dc69c371f4c11a4d638092358a70cc05304f6022a6d3cda71c820db472349bd937a0da41b58e9a9b4f0da41b58e429ac7011c6b24d5d84ee369a694c17502e605ac7184d0b9aba34a24e4c04f139133ce6798d0b03c6077c6b14d1b9a3603e40808d329a37346c07e8eac9c17254c7c14cdf99be360c0788d1a99d333a470580fd01ee336a705cd2101e2362a674c0f9020203cc6744dc182f205b46e04da39e163c246d140d7891a035a66fc0f901e6337a6fec64b0dce496206bc11101ad374613981751ba137ee34585ec842f05cc10b430f854e421c1874dd1a1c20c926e3c0f51b15121602a8485011536d607a80fb19b536ce86d80e89b570f0c3bc421782ee05ac71d40d381a61e7410b417b82da05ec6e340d7a58a035a6d3c48324bd1cd639a81669aaf0bbc1798d569b4b04442974141824605026cec66313731bcc2e5427d8e821d1413e89b90b0e32826cdc41f073536562cb8cd38b1a295a4dcc7450e82161c66945df9372177a669c5b519a51b4636f86d7073519060c792ea8c6b1d143a0858684fb1b7c36b86410c7618d4368904b09fe14140838d9504020e6c1d0818d04fa252c4a484850b9536563a28743134d364e2c9941c9a47348c0e18e669abb09ac13b8ea29a533a9c1348ebc90030da41b68eea8a97061400d445d8aaa3c648d1845c802709bc7c787ff10021ecc3e9801302a9100e5ad8b85082a2c721eecd29080606841ee83df0dee1dd432f87731ec24ccc7e786450a9601cc0298055227245c2694c40308920f742c183df0dee1dd432f87730e8e47ec8868f6122ca00743899171219634a21eed1fb07b934ee4e88c6a901725e40e4880a87bb100c2b5840308920f742c24d29a4fe10b450382890b990f76201865f0dee0f7c8a79193006245ac858901b0eea1dcc3a381a71ec20f7437187132705343e1b290ab1cae00cc8a74cf18382070c6784979a0d225e2685ce271cbe07746bd400f85e2003a679c1db139733cc0f889ca99e735d40fb8e2299cf16445234cd9836a50e401a4ccd91ae0fcc4754cb58c9a21e441d84bd276a1a62659c6fb0e2645f2277c18d022a13ba658c29b194f198c323484b8526212a1bac6fb06e932963299452993f088c1234c85805205940724c83822212349764c7b892a44ea63ac12d22812ef68e5920e964b063c2b44ab78e724332255c6e909552a860429396953f374472f81c51a1d27667678e1703723a224ebc19b15252756148851324cd245e48b85910b2e2c024e9cbb3139f16345dc49cd837e06ec6f249c98212022a4e3c05100a60e5a4e2c5ef23c9270e029827f01152706109819524a6509a4d8c3f111bd24fe49f89b0937316442cb8b7a8bbf2e1c2c68b848b4b168c2d28a2e8a9f153c68f8ebf039637922a7c54f038e177a4dbc5130a1a28d24d9c08301120d0a4d8cef3056a35024d7c0e32469269e4d3859f0b32164c62549a7934e2b244d5c58d1581269e2cb8591156d268e2ce8599180d267e4cd8aab0b2a2b024cdc59f0b36165c54f4997a09a41224caceb51d3a0dac6f249938b3616442cf8aa0828f02240a349919636106453f498f8d0648b24c6c3ed0b5d25fe7788f2106d6382a4b5c577035d153ea268e0a87c3105444a435d852a10541e942a9869a0ed41c2409b8e0621c442290f50bb2153c38c407b87ee2bb2000c37f0002026c3b58b871ec247ec31c82a915ca2de437b914f0ee610fc5c7912f00f506861ae81a107c125863749464924b2c4c2898af48003100c224835f0136161449280008bbf37940e48cf88a8337740e48cf280031dac04d84030ee600041af947314c61dd460a89d7271a11242c28541162e0fdc6fc8f5906362d522a0c40307be1dcc37b87750892197c3a085408003100c1ef896b0001150614f90f91ee61b841ae8961017e132c26b80350b9610f42ef8540800325fc2018449013616143b9876b06be44bc37b87750cbe3d848fd8fcb1eb219148a7843f108201ec61d8999148a2cfc000854a80f71dac29a85610a8a211c2c6807b017925fe20184490136161437b877506be1dac4e08c6314ae3d848fd8fcb1eb21914587854b169e00061fb831b000125ae2018449013616141af89258806109c1ef87730dee1dd432f87411ec247ec7e58f590c8a453c8b5844d140e01941448f5b06861c4c0378fbd0a951a7e32685130d3d245e58788418b1a2c2a04dc40308921dac4208583122e100c3ba875923f62f5c61d8513148a2bfc05983f7124a257459f9287013614946a0495d8522499a492c28f054a499c59f48418b061dac420910d034e2f8c2cc8a9a9083245c49288410ed6100c3ba8773182a144c7b091fb1eb20a3c58b895d16a9210649286f7108125761fb926690831dd41e489d1122e1bc409f85610cbe2514431864d0a26243c2dc8211042621048b7896490831dac3a088411599251641392f30d861522492c5830ed61d0451586f70eea1dcc52f8a630c9a144c4878a5b108344340d381ab0aea1c4c42049178ed6249448b837f16f124963b5877506fe2e3248bc76b0ee6)) (q (ReplayFast.packedGroup 6 0x157c59d452b9366467a032c06512ae06a44598f6280cb01947fe4521a7a248a21dcc1c71c4108a61d98912844750a41568229070101961dc8ff307721484291865b094e1d1486e85790d461abc0fa86d30a7e029401a829d044604a4032927c87731dd43a283b91d4e3fec86e857d1d8a15ec25986d30db214ac961857f1d6616922bfc65d067a2e2c6e0857e9d4f0ee495145a59d4e169482a43b987723fec76387750e8a437476286a90d4602942958d291e7a3a9e1d98ea69e7b169442bd3c9142116962cb859b145d14aea3d92408773147434184ad0e8a43742bc86a90d5e07d437086d90a7e029442b80350446089c29585a4876f0ee41db808a95bf0ff456f4a0187e60fe45004b299e7e3cf42db8ece93fb27f45488419165127f620b941285a327f41688b28a01750dc61590098abe156c61f4ed58e8a12b476a80c8a00f0a8c9fd4ec59e7216cc76250039e723b142db8f369ffb3ff42d985b51e8d3ff676f85b11db53fee04391669fe30a7401a4fef824e4dea7f5c745201d215e3a284ad25461a0c2bc813526f5034e07980d28e4b215c62f858d0e493f9632888f49d37042c9e641f58d4607d2064c65d1ff9027677e80c902b202742824e6f994206ec63b4df59d3638f26f1cde31b1d34b65f4850d1831337669682ef05e63372696cd2d19c935de6fa82ef05e635da6facd7b05e239ba6abcd571bea0bc46ad4fd9805643b407440eb821603aa0fac6a90c8d07be0f781f51c513f0e3298fc29f9f194c1a38fc3852613127e0c6830a113ede7db8eb101f634927dbc0ff01f234da6eecddd05de37927d2c18b0f35225620988949f3b013c02a85008c0b097401a439b8c0a0e6a7cbc51f01153e3e32d93449f0f17fc6ce4f8380564e427c0c19309890c161828f4c9ef3144c2888bca9ee7192c38d45638c96158c6e74f7183e23622217c42f08e2116a4b6c581096625b264ed3b315a51f9e3f3807c992b1f2ca374c8f992a323c0f98c9c91ff24149f988fe9ed3276c2cf8a3a9ec304b48894f5b92e20e6a4c9c5930b3e295a2a3c54713262aaa3cbc6e10f2d268e8e691f688cb167c4d140a7814e1192300c6830c011a6e327869a9ea7192c9dc4f4f84ca44d20dbc203036d3d160b591be9be304346f84f438e22443a499c187292505ee0b9817a8ff712343fd437b84ca0dea118c6830461184e36c89328483184c120493d84f224f22a6c9c70a993cce14d9364801300ec00446258c9a1892362c4170d893c8e37493ec9e4319b4a3149758df625d264ac1db03ce325277ccc891df2328278bd1d103ce078472c4eab83b607946be4d939326364a6d0cda11d553c563a886ed21653b2e75184eb1d95035617980f501aa41441924f0b8e8e4392784cd01056a38aa781cb3f0b2e2cea696c2f11a591c9642b8c668b531b7c17445a5815e1c9411545a18b42169451885a9148d16865288a570b4228ea780d15d24da4b3c77e84a321d10c36319863906193bfe4b89324828705cc0a14ef983723262673cce71b2a2942673cd9519cd3ace77c8eb31bd606f46ec4eb39df2071c7594ef99c223b140dc8e8499c703cc07c8ce29def33240de8c989de71efc6944df39c2238241b38df29ddb05cc7044225850248ac112906e8e531ca43bc4ee9838a31da120c2410e7905260a4839a9d97358467681bf1af90f8e7ba90b507c5399e73381db03c238a26fbc10b213537c692691ba9bb7376c7a24db58476174a6b9cd73248d337e6da8cde9bb713b46dd4cfb99f637547798e6499f7376c77981bb19f5376e6f88de69a4334846ed4ded993e191a6a3cd471d95377e5448a6707e629fa486c90d1bbd34866908df706ce37b26dac0ff1b693a760df81c11a89371e33482e089c718cc2714da39b46371a00cc21f0031003e07a800e9b9b373474e8ec49c3f06ec6a74cf184e61f3a4d0ccf1134103867488e1f03723b6a054c0e101523ba478a4ea39c3e353c0df8e909c27202c85a84ca9a8f351c0e28e129ae707940f08d72801f05bc0074dcd9b9a35140dd8e849b9b06f47514cf59dda3ac2486cdcd121a06ec67a4ef3837207146894de39bc63582776cd37038a3802775c1411e213ba617c8efe9dcb0d347d74ee3a45608941cc4ed5853a261a75ec29d114d3ace0e08e689d4f1cb47d74e378eda159a690cddb06da0da4771435186a20e12684c04d009238da49ec221127933c683c8dd9037633fa4bccde703963482405c80b12f233c46848dca9b9b24346e649c9838e072467d428985122722751c1c91a2d3a7669281c31cd13a6e68381c51b9102ee05d8fb69ce7298450e83ef1419399e71e8ecf03d639a2070c0e10151394617782f31b010b4e69081c31cc90b1616282d30c8d393e70681b91d012e2e31b8b8a9b8318cc9b64d299b8234a46f548978dd6225ca414dc1a42a07240e38cfe9a53478c6924a239b8234a24dbc695136e14445114df9891211aa6f8c1bf1a41378e0e28cec9bc30d341c2428d938e0a34045450392a6140a6edcee51e060dac6fc4a6994d20fbc53649bd937a376c6f083671bc536ce6f88db31c1a0dac7794e419b1613b476a4df19b660da41b38df095e7192c3278af29c63192c9028e049aff26540fd90651afd381637794468f9b05e43e64db39dda38141b68f229b33013402580471b310b3614082cd044a) (q (ReplayFast.packedGroup 6 0x2b6414e906f04420b7c26b8daaa0cb10e42364eb19d6239dc0dd8d36a0c33aec92e8e088beb382475d81c51a7902763418efd20ee027218ec0b317cd04ee27d892b0c0902c649488bb0f8a22e443986ef0cde073c0e680b1027617d4177831d113617cc3c045f59fc2158c2f985f52361415e37386ef170118163899309256e118c302502d9eca40b457a504187f60ff45704fe3a05a3d945774eff845a4ba23c9c8bb0dde429430d8792855344fc1544af1a24a442c8828af09bf72e441fb8b18990f2e0c1fb8b0897db01e48f542bf8c9e0c6c14882be8d7715749bc8c87224633521ebc199093e0f5c35d857290b3216427f4b2183fa4842571c3ed07e22b8a303c4610c0e4c2256cc96f114d1b1e385860920810ede23083b70d8d14ee0cc8c5f17da2e44381853b16424f2482b48f98dce1c6242cc4610d8e036c1db44fb8e2613ea2ecc66d0be24af42ec824908a623e23c3c8b1068e06647bf935a8d931bfc4c646c781b6037c389846308c21e1c77f82570115186656c8619068e2dfa360c2491e1913ee6fd84fa8ae71b1c36086c910b215ca58fcb67050e2bd248ac6ff268523c61a39060912f0d1c44b450f8ce2192c28788f11fc61a6421f89151615091612294668c330fd456c861922b61bbc58f4ad987ea192c7ed871b11861e0c56c482d905a17e2830c13f26f12d661fd83f516b1396e99b8e5b0461417e229850b095a4fa27afc4151ebd3f9e21f90ac9eeb197414f8f8b1eea0cf42008fe705c1416e2038f6290b7216c99e944120b541764cb85870c613f9e2c4925b260e00fa4afc95f1fcd416e25984b1295600d24b2c1a7041e2592433c4fb10cd415e1a386eb10b31cfc42c4b218a762c8242ec65b20ee217411843a5866e038c9bb83331ef60e92828c249269137f62f88dfc86bb10549c2835c956f1bbc55b504f8b16261a826c96f22a5412e9fb857aa0934adc984825d08c625ba70fc70b0de647a21d0c34d074134a690e8d289b9f3b6c70f8e9099f304fc78a475587ea192c3aa4a9f8776271a45ec815117a373a4e6ca9f139a347c0dc8cf89f0b160c7f94f5fa6863d7c1ae4147828e3e142b4801b27b50e6e8b7839a9aaf0c9466ecd57038a3372821d2cf1341410612b92b6a07309cc06a50318666022a817c3e7082118de3a286370c7a129c8d64e2383da397c0fc8e22a0571c443b7920316ed406e5f785611805403e4e38f5a862703c41894e5982f6085c6f44aaf9b9e43dc5574c2998521584a004db385060e5a614cc29187933de01c803719ed35c65fb855f17dd2e96141824683df26f42db8db283af075c0f74b77810e01fc296494b974a157c5d141ef979a15845ef41e983de36c472c81e91d1107be0f78d7d03d635c2353c6a70ac2156c5c046a796ea157c5bb460f8c1e183404545c9a1021ab435385c8815f252c0574ddf94d2377a21bce57086e49f27eec70d11653e5e1cb870d2422270c36a87369ef3119c016884e8997134c13e84ca9ee748b48a985010d1214f48d491da83db07b40f98e3483af157c2ad8bd281a7075c0694e758e8a12b475e80c8818f043c16280c69c0f345474182b71ce929a653483eb07f22a421a9c3531f5d36ee1a692611f5d36d61fa8f729b57198c6da4a41876608e430147a78d5610b23afd2f708590b9638682e48a3b0fbc7b943b98dde0d1c262403f807e0ee44d38ce724ae3aca1e0c55b14990ee67fe83c10eea00fc1dc87a71ef10ee67fe8ec507821dcc01f81110a3a04a43af91870daa0ee226ac4d514810ee667385df07720fb480590bd1f1913562af8a3c899304442648158878300fc1e084d51ffa3e5c35a8779134e36ec0bf8e071b553e5e26a83c1007e10b4a428dbb9d66339a6d5c1630e563efa392cdbb1b79132685a84c889ab0f0401f8209134d0f0601f83c11ffa135467392611a511356096809922f647ec0da43c1807e13540938ec51ffa0f0467389a7132e1c94a1a820d094613e41fe81b51fba245a1e0c03f09aa3ff41e089968a3b049c04c917b036a42dc92843c18782486c4698ec687833e7c6d583c10a3a147c7d944d5807e13547bccd2919cd13567fe8ec5007e3de48bd84d519ce0ee44d389970b6608347cb8ca1253136ee6dd85b71b1d0ee61dc8ede9ff73e344e94f978a3210b479e8778941f35442d98d24817703e405d43a58a3a3e5a061ca1f141e0fac4f64065874a030a01fcffd007e0194271857c807f112401f4f3d8a36145c1e2403f807e0eec79e42378d9e08da01fc449007d29762cb859f13b920d69c9875e8f4f3b1c92893c511a500fe01f8ffc8d27299443e89ee807f00fc032842d0ef21c341de8693034a43744c3897126d11a4e032803f085a1de41de8f590e1a045c41a87450de61a4c330869114b90ef608b87a706864bc413d83bc89c7129c2568524807f00fc7fe433b87da2e7a01fc0650ef210b43798663065a0ce419d874523f61c3441a8fbf003a1cac2ff895702c64dec20284e30b8e00fa5aed3c916c20fd45c84a5da47202949bd812d1eb520d62928835095a476c2bc4a1b8d2232c238fc7270e3e1b8a505cb5d141629741f78a1a9ef304448b64f3d80ca1de2696cf791a593a9e1ab8d5d8e1a1eda59ec3f31525255e386838691671bec8be46af9e7e16cc76745a582fa35722bfc57f0ac2156c5a3457f967a) (ReplayFast.packedGroup 6 0x2fe044807901b602fc3b98965040a2b845c18b5b128632941468b1c840b1dcc4b28411040a26b45d8820f051b038c3488bbb202208661998f7b124e121c045420f8ee62d24107907f131908163b9896508220b5486886ef11721fb443c820501c61a445dd9011124e0154243850b1e7a08645d68b05068e194c14984c50666064c36580d8843319bc2b18e31062e17bc9a4842d2456086414642058dde25943b982050c960c741a388f515b60a4c7c082c4863b2b9c1de8b2685d73bfc03e40bf8ee602fa008c6690e8a128c5c18b49135a2ec44c6907f19b23e9c0088ebc85a30b441fd83f5163502263bb808885ab4104643423b83de2b8c5af41ef87ee0fb41fd8aea81131dcc04480790b1207bc06d8c6b047646bc208883f208216445808bd90a2602cc228423b847616445bd423b907e23344588f7f0b222d0487d8ba883df022403c83c923f6036c69d883f0bbe19bc7f188b910f207bc7ea8317267208ea0f7cfe303de08ee2c88bd883df22e43f6859116024e9c5a040db8b2e01e2044c07901121dcc9d58193034e104406d8597040a19bc57981ef15c22e0c5ad8403109508165828b4518ae32945d641ef95e607bc5848c8717c227545a441ef87f61bbc7f188b90fda07bc1a3871b098a0a4c56d41ef95ce2e4c9d28b2681b72eec808848703dd02263b9808881630a7c0d391f5080e1b841f2408980f24eac0d391af0112165c5c18b7f16b636d458e408980f24eac0d391af0b2e02245d88be118ae2d244d683ed0cde10544c682950dfa41fc3b29049110e2712044c0792756069c2cb91af07f643444588f7f0162022406d40b1968a43ec5d64089a1a222c47bf88b910f220ec37783fb235e064c3258089068e43ec2628b2d0c5e144c8f284bd0bde10fc6ce40898c9619bc86888b910f221cc37783fb235e06940d181a703260abc39d84e517262c9c4aa895912b6479499c85ef04ea0c7c1dd8605173216ec3a585f305d60bbc43d85dd0de6198c12091b7093a115c7df895704760b5441788292246080c7fa87f71aae02c203cc77700f21dcc1128089040a135c18e8c5f170a312c5858c591eca22e445887ed10f23dfc1de8b4b1eb22ecc1a390ba89af1dcc1128411063a317c5c28b0b18b23d9445c87ed10f20ef44c08b4a877b01f477f869a863b16343b98c67161e2e1c6258f65116e209c3a98c34840b01e43b98225011216241de82050b1a318c5f3831d0a2611466a281591e6d0f162c6831d863a2c3a102c07901121dcc1de820508210ef662f8b8518962c2c62c8be30c9640b40598513117220ec96842259bf621f41fd8ae4840b260403c80890ee6162421084230e4a02a48a6925119ea245c2c6831b18c502a62c4934b09ae0822044c0790e8a12b43b98965082241543bb80891766317c5c28b0b068e0a4c3778653098a064c9d58581254614fc29e814f0152517416240898ee62594208808901c61a445dd901100aa121c0f789271ef640c20f7c7a3233e1d7a044c77312ca4154208870d0776081410782c524a207bc04489b3070e07f43af41ef877607bc10d821925b22c947cb41ef87761dcc3af8225154215a41de9149228e07bc5bc42c5841e0eec4e38773095a1d142c086d30dc2513c8379211058a020c04489b30a2e09843af91c5130a3dca162c70d1f3215a47df89c30a3644a2107c3bb138e1dcc34486070d8e249c36583430ebd08163b9896520aa104406dc70b275503063798611213902a636c86890c0e17b449383c51c261b643698b250d96182439b40798ee61ddc8fd8b5d041e46bc03c8bb318be2e146258b4b18b20a5432583470dde06642624079a3f6083c1dd870d00f2030406a91af07761c34054824101b502a68d7872507761c342108423048202a206dc9c7070e1b2c0b189630ebd035637986111b3a123c39b40a9938e0e1c7c481630116036c0548261233627648c782f31ac2363c0dc8d7c8183083c2c34079841e0eec4e3870d0d12181c36386cb00f21d7c4b193e10dbe0d641ab8953058a161c01f8d291b9901e68fd820f0d8e181c1dd870d0842161c06a89c70d960abc27281d30182494403c80df013233d42fa907b2072378a03cc079138e06d40b28f5a81831b2c1028151011603044d0420582c6082206ad1fb041e10842c386c70c0e0eec38682af01aa01e42288f8681ab271c36584e503a608142b4815101162684830918f01b6369413980d4840b4f840b186d50dbe08147da90428e4b16345a740d58e4a2ca406a91308e7b4b3c26bcf891341083e3bb80be828f013c02a8fc0817f47ec05f401181be004205fd1af09ae02fc107870d0776271c3798241070e4b6410181630ebe051c4b186111f7d1c2e1dd870d034a162c9fe90dd0dc2513c8078b210406051c762420f834a1a2438585ed19b241241dd872f0b1600fc86e8971164102fe25693ab0b024a8c369853f029e02fc14e823b20a502fe25685810a7a19a495180bf101610ac170820f05422b6205fc4ad09a602fc7ce88a689af46bc210841f084645bc26b873d19b21c343798241070e080c0b181471f7e1844045851b0182046266cc669034a068c25687450d123e9c14e898712de15d42318cd9099a13fa39ec42322de162c9fe89870da608ec6d584350e79135e8b784ad27561604951820b0cd21b4c370853d01be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ec3758bb3068e0a4c09d8c4b03320b141ea413b98ba2c2c2b3900b185602a414f8be281533e142c1809da4a223ca044c0890136083c03c801120ba04ec48b858905aa164404e8bd90166351463b84110846108474c80a91a4a34dc6a48b4107b616d46a782f30d524a5c6764219894616444ce820501c61a449dd8219200908c62c88c46841f01e4008809b027612b44b28089028e08c41078ae117062d6c65283a5163908c604e84ad0c02051c1189077076e396a107c2eb12ca104416a93ab0326083c375835d01662f847e78b9286bb02742c58d44841f12b40a38965074a083a175c4ad028e25945838ae70dfe26341d28ada82770b545858c5f170a194c09d900b18564f0467c413b970a317c3778b0b0ca60b544b28bb3068e0a4c26281932756402c09d409b8b2e026a06dc3f515bd026e008807901b6026c2ef858d01b6000403d82eb0abe2ee439f8567186a23c49be8cc4813701e400880db01364174044409b80f2004406d809b06c2159c175855f0002161466b8cd5139e23c42c68c348137004403c80db0b1208942b39009013610449a583c51aa1036e4b280db0ace402409d84d90b063e1492884231ffa45ec18ecedf1c420714507413b8ace08942088779013a396c28c867f0856451a06dc96501b6159c804813b16c22b945b393cf053f02cc16583831a8504ee4b2877500f604ec1ae829e80f74f3c03d429fa01233141c18d43053e0c745ca4383a23205648a3435d82764024165829f172a2f5c39f8347027e1d7435d429f81660a7a165c2cb229a4d42165c75d25450a7e5898aff124a2bb43a9873f11e2211c3148623196904ee8978beb178630fc58b947301664f3c14983470ea619541a78843045a3dfc32f86f71fae174c1ea84352759036e11289650822026e2b3858b20123ce2008c09b0eea004205fc0e3206d004609d809b0d0601e419e91af017e3e3c2f78ff7053e165c008905701b62d6c58e88bf16e9036e86888b7116221147bf80db0dfe1c647d8857f131a252a06dcbaf21f62d1a05fd1af01b602fc14fc59706b9083e5d78c5b17be3f945a3413b81361dd404d8079067a46bc05f8b5d02763e3c2f7820f053e317c5c28bb31696312c3c390d0853f2d7414f8b91171e442c381855f0dce426214fcb5d05d61c0c2af86eb0e32228c3c1874f0b1a319a107c519202e3fac4c7856720160a8473a8cd903fe396c1659146827702fc5ae91af0276317c5c28be317662d2c82b8651068e0a54262819303324eac625413b817e46bc19e80db06c22d74392820f0b121a0c86886ef116e22c445d88451efe1e14175855f1f2217bc410850b0b72274c108834726b6064c104873d0415036e25681470b163b5205fc6830e8e0a7c7fb8f7508024d8c9608c548137036c04d84a300f202fc09d90e90b2e47ec1aec5df0b22081218fcbaf131a2d1a102cba916821b24623413b817e036c03c91fb235e165c102813a81b7026c2518079017e47ec04490e901b631745c28c4b17662d2c375819907da0d1c9ad82c5a01630ac40793c10705036e206912f06c244cc805856713a61cfc1f68347198a0bac38186cd0986205461a8b3f03324d6a05fc09b00f21de4058c40d09b1026e03c809b016202fc8d7859701b604ee60a8b7f0dfe0a3206dcf8d0bbe0fb406d86ff131a452a06dcc4717be2d1c32683d6817f1de433384070b0a110c87c40b1813601e43a284ad016202fc33390e90ace165c06d8b8116fe2d8c4a184030d4e2dd4289864d121e2df41628f3a81b712b487480b101b61bfc09d828d975a26345a2413b881a1bfc2b384ad21d2199c3a2813b07da2634596892b0afe2cec289864d1e6a243c1628b428277199c05884ad0e8a2e4c4ad8ba30a261934487828d1731036e25690e90cce02c43a28c15175e2f7c4d48b4707da144c4c68415081a1c1462782c51e5902fe058809b00f24eac0c981a3034a46bc2cb80bf17022e0c5ad84030dfe186205fc0bf0dfe036c5d68a0b1ebe2d1206dc0db17c22cb428e8b9281b719bc28980db07da0d745a48f211c622d0c2f7813a81b719bc4ad8bb107f63c8406d8e30817f30545d78c5b0a3a2d1a058c0b1034e4eaa04dc079017e022404d91af063e31745c28c4b18b22f8c5d98b4b0dd60fb41a38199093e193414a86730ae6431218fc31f06c316345c3431f939e0fb420682eb0abe159c2c28f3885d71634632409b8112199c3a080bf00f2159c805840d05d6026c62e89b518b22f8c5d98c2b0a2619341f6890f1e6a0b1462942eb895a25345c78b8d16ce2de4289864d121e2e24146c689058a2164282409b895a43a43338741051a1cfc1f68347198a0bac18e809b16aa23c459f431d8e7e2fac4788bd685d71cfc60a88f11875026e89786730a263cd446981511c1e51cc09f8999058a30dc2f8809b1116227a162c4ad0d12191c150829d23a62b62146d12f0e822efc5ca8b2b17862e9c33985130c9a1c0c48787531732211c42486f7196a22ac314862d0e3a130c38983a31f6a0d82107cbc518de14ec63340db8bde18145cc40bf853e416c044c77900f31ddc03c80bf18d61dcc06d8079011202fc10782d50b2219bc251828d09f65174379844c851b2c045bd8c4916822334377831b11723f843f682ea841f31ac3b991af040b16445bd8c491682192c47a91fb1751) (ReplayFast.packedGroup 6 0x393c76040dd81ba27244bc434f9b860714681431f8376350a175c8011bde0d9c70142d585e6365a162ce811c1a06fc6a040dd9c1a0b1406e42d385aa0b4c0de81c91a250b566a08e8103760372165ce0f038a350a0e3c2cb037a071c6ea42cb9cca07046f342c5838a350214fc5b30b623b02146cb5916e108c6243852c8433489c6cf4205837e38420d2c2850cc237b206ecedb0eba3b02054c1a710b5010e0eb80b3232d0046021877500210276601858f188d0046021876b002101ee2c78c44802300444cb80430ed6027403d80430ee6317404e80430ee601ec0089408813b01ec0218011013a2da42cd876b17090276021876b0e2a159c03d8043002203745f78c01013a2e5c80d83ed034a4cb428980a9179106965bb852502a2160c47940dd8e2a159c03d804301ba06942888583041e23cc61240dd8e2a159c03d804301ba160c10788f30b3630aa06ec7150022149406e859b2015037603d87150ace010c7a3875d1e6a0fb41fb80dd1f16166c5d940dd81ba2b9c0d38e8e83a306945e4851318010696288911081bb070c0e081bd0fde3b6203dc59500861dac06e801100f6265c0088043034a160c107877303a2159ca248204841f49440a7853f1edd08162cb8bfa834b00440d2804283a3156c6b841a5834a165c5e541a58eea14943b98567034a074460c8c39182a2fd45cd873b07da331447841d18a26165c5d0900907da3cd20d2c7750a4a1dcc2b3875d08463ff206ec0430b2e000204ec3dd008502260d3895e8087010c044809d01ba2e0a09bc5f11f923f7c7a940dda4122df43b7876d16fe2e047918b74813b0224008809d0b2a2dc204ec59500220224021809d0ede2db204ed20916d61db403c8b6e81130044021808901ba04dc04e858f189102763b68c5b25961dbc9048bb118ae31441f685bb0be21c049218b4918520d1c39f86eb0e32225c4518531101a027209bc0430022022406e81370b1e0694a1883fb0dde1ce4965876f24122eb460a90d1189a0d1c45b88b121ea3dfc298924322fe510c5a241a587f619c42888e31034a311c2f89209188506961fd86710a2238c42f7892911623dfc32592cb241206942f88baf068e408c9218b4726b6064c8bf86d30a62309c7f385ca834b4b2c49488b11efe22dc41383fb0dde313c5cc834724862d0c9ad819322fe14c49f58c22826f1db402140dd980a1db406e876f1801037660183fb24122ffc2f8866d28c216c471840898b2a010c008808901ba163460640dda59648243b68b9f1826306c39f83470b761c0410740898086004486888b7104e1d4c044876f17e90276a21917e81131db490490d1116e209c3a98bf70abe51845f940438022010c0448b690b362e12044c0110086165403dc59716e5010e008807b008630142cd8c5e80870044044807b034a037404e859b172e300c1a386ff0ef2196c60190d1116e21143fc882707f6406c5f788f9027e4e842f78043045a10fc2e7409d8b362e5c86888b11efe43ec5988c030b222ff437f88b7108a1bbc04e85ef20361c6204ec3471806434445b86ef0e7246245ff90f50a62300c2b38bef0b16027482540dd97660d1c06e87790cb6317486888b7108a1fe441383fb0dde402c615813f27421524021822d0d8610fc47c85ef0b9d03768688c071766163c6258745068e26d445c883b17c6143424d86512032130458580ab0ef219740e88b4b206e43041988f3301ba12c4116822112de00d4294853f0272059409b41d1868e434445d878511623dfc1fd935b0376026e80585b880f7165c0088c1f0b2e0044044859507f6307403d910a8113022404d801120f9026e0448205043200442cd90d111623dfc5cb90fb166213d404d8b97068e1bbc86888b117fe1c1439d85bb0f2214c41fd859117fa25dc4bd88bb0f8a192c11884b7094e16045f78193027e14e429b83b903a208541498299052e45da118c74512fa3a9c82742198b2e0222107c4c317f10226008820f18be301c1028bb316ba086462980890cee0d1c2888e310bde1bcc6158929116e1fe445c887910764e8411685cd0a1e19845f14219811200446038929116e1fe445c88790fda20ec1a38c2b274208b42878be304322c2c1de84f5169508661169466841f004460f85950022083c3bb8c18841f08140088ba100f6005a102c011034b25944cb413b8636158a04dc777180102263bb8c5880f722dc413875317f501e62af94608023481c0088079013602243ba807b15c22dfc2ef8b8112ca159c3538b7516b60fc409d8b6309b2160c21090dd1e7e2544201413b8c9e144c4ae890f163a13ec5be407b80f604ec0d283dd0431069609d807b07ba08c42c886ff188a08145ec84fb188617c48f2888b10e2176209dc07b12ca04ec0d283f7041d069603d89650276159c26c8f850cca160c21184210346069492890dd1ffa1abc8b7803522f64f7c67a8763063e0a34054831b1e05083e4b2820f1776404424387a3233e4dbc9a48951071a43743ae842c841f04ec10786ff0ace1d04146864f053e2cec596857f0166144c4878b430cbe1a24165934e853f26344ea8b92841f30546138baf17be193c378813f068e0a4c059851312ba0d3c5a3822d1776197c37b92ef0ba504ee2b38b07160a2bec57386ff015226345778adb0c9a144c27d890f160501ee5858c5d0002)) (q (ReplayFast.packedGroup 6 0xa4c1f988bd079d12662ec88711116038c24c91b9051e42a224cc5bb0cda17c42ec886f10e221fc44584991f890ff61fe813a878315841e0446d80aa12c423649518de2493a2a0c65d0e8a150473a494d8b8a1b8a4a5ca0d00222a1c2cc8b8092934acc0224943820e4b9210bc21726f519663a08659130524ae23f91b092530de491549178aa6056a47cc16d228523ce00883aa91b3004452f48ad9b822e2c65848ab87220ba2450c495138521a632e854090cf0a2c4a445479b26151a410c5b50b663caa061c0db01851816329908d210a0aea1dac66d1bf9075e98480550c09074651284a517c2074400883b523fa2e4c1fa81d717c6219c3b7876d24121d3c5ee8bdf17b622e4325866d28c217c443c85b10d311b6e7a492430e221a1e3438242876b2f642c8858f17c6481c5e441d1952a07442c98bd883a32a5451284a517c207445b183fb0db62bbc43488b9116221cc7bf88a117260ed42528be1144a2d8c1fd876d17be484c9048bdd17b617c438081370cda2084718905f179122861a38293284d1b6e2cf8be30db62e4c5b184a517c222549218b2c8db7100485e86db240616745e4489f881217ce2f9872483a31bec3a28a25152a084c252859f17c61dbc38883b312423ef4901920f03a214942c58eda90cf12945f086e70eda2f7a252c76b076b2f8c0ebca250b36167c2c88bc9152a2f6400891fd03ae2e4a1c0c1391dc9075e51289690022075c38683b510fa244ca46898683af2f34008834d240e2f8c2b381d717be1ba44338be1094a2cb433d84151e7e13d43ae83a307023ebc48992610c031c4c30044a5979a2f7c374920717c613ec8088bbb17b64bbc83585ef094a414484f4867979a481c5f189690e9222fc9d5858b27fa2cb409a90dd10cd104e209841914411ff638087fc87570eac4fa89fe912f1b7c392926110850eae90587110eda1dbc4fd89f92412480c4fb813713e508be0b7822f0755210e1d9862c8ba7174c42148878c060884316487d9e1a0884154487ba936247242cc79714a21c0c531483f85423fc200fce51003d030e42c80c28f0f1b9c906419b8336288441f8bb883db1e1c0f6486995de3d945b1413b8ce604ea3f7c4fb1a1d1f5e04f87a88deb0294156434f869e153a0cbc19703322a4235fc6e70d7d1b0645c88730dea1b0444d46c586fe004235fd2a910d11af611686bc8ba70fd41fe8ae88b9b17342e98a6c8b9b00442e644b1805a00cc25888a6869f07e41a746b98fde153a2f1c7d70bc50f461fa86c50d721afc1e8485b832e48f45db48599402278c1f789e09097169c392484397820fc458a483f832e275a410c66d271120568fc81e503c235ba400c3691c291ff62dd85f1112d1fd613a90968ae7153c6a384210ae507b60f68e2303c2389a3f7c1e703f6188a3cbc6ff280d188e3118d868e0f1bfc3838abc8f0f079c711473d8e7a07cc0f381fb1ae91cf639e8f711cbd1cf60ed81e51af51c961d98ee489c315d478543b987de0ee221bc4e1086d004e0b680128d871b6436141ed83b607b2385c6d90f2d0e0e0be83828dbf1024520401383be004a36ac3691ba100160b880048d9b122c46c46c38a7e22b235dcef31d65117623a845c8d5f194c425401980760062354c26f0ff906ce08b84930365075609181d502a91a9e2cb859b12f914be03a806f0a5d19fe09684048cef0de42164669804a01c40a5462d9dc2180c1cb87132681188e6aa81cb19b50f1e1d986570df6180c11f83970e260f1a30cc3f107fa2a42304c3b30c0517fe1a68ee10bfe0e5a300c19d072d04de37381368bff1c4c95f83848be7498449043518c7e190c31c8fee855b50a41a882ac8bdb09cc1948fb9074d173e0bc85ce82af055c7d045df88f24a322e9c3f7151116a636d85a88b9f05bc0be8e3a8b9b0fec1fe8a668aff0e5c91282608ae71b9434b8d4a8ac7134426382168a8300ac01180290542260a29dc4870a39143e5ae850f05a114a60c0812e8a3b134c920400986d6002228bc3fb07ea29fa287c41513fa0fec4c8431f8ace00fa032c06502b1083e2a188a08393160c10741bd863e348c0e481bd1a2905266588663116904160a48104825f059c017812f23e5052604281488a0b4b04a4a42d5996248aa10cc2d5043113d637f912b0e39126e17982ef0935139e2a081cb1a31135e7068d41038a3b02264c59b0b22302a262cd111ba60714731423b84763872261cb0d06362d3225ec7df0fe9127e632858f183909c62f39476829f05440a7807f04e1127624e81791dd9127675d81751bd5126e66e8d8088af3c9c73d81c31a79114635184c8889b40dc85a903485ab0bbc16a433186160cc477e433b82ea0cea14fc29f228d110e2da85b11c39085e3a3933a82f705ec10b44079d2a3a841328e96880707146e2433b82de370a158c16f05610a365ac833b051908166a282051d090f967938e09038239ea1ebcecf037635221e2cd5103763b7a1decddb09ce13ac6db4231821608c21dbc5b11d5d085e10b8e5902e236fa1aec2b5046508ee11d8cfd0376375a11dc1c5037234520e3c1c706b907be6708d59038a361206dc23b03de036a18fcec3063e3a0a1a7c34f1c6508c627b8230870705d40bc8de886c333ac1b08d8c85970b2c76143678bfe26e21b0c1c51abd0b1616285b11d06350c0df8e0e86bb) (ReplayFast.packedGroup 6 0x16ec3a5859b0a36105c51789e7017e229a2b2c245149619d49918a488a371b9c35783f3211a229c45c938b09470e9451744998ed62942122c24511861e0c46384990756128c2b24499893228641ee8a4f048a230c3c1851a89330914461878309321596527851b8c96258a24cc415048a231c43c87f10ee6293424c89e70c9e0c6c17d869b0ce246e412485ef145e460452444998ee6293412288c710f220ec3b080b103a219348f285ef0be22924835843f0aca4bbc9848a2e848b146c7ed8797048a1dcc527424594ba1d8467389651432126412283aa8a3712641d58a5d0ec2223224cc95f14ba1d8439d8ce70b361d8c51786911776404407184ad09f6121ca2e8a49087246bc7bd833313ce014c327851b093229343b993fc92bf29747fc859b149213ec51742458c96105465288f51fb63fe44f38a090f2e0914524488d99ce10544b28a18894725a4524895f10f221cc337876123ca22340e884530162279c327896d0d3228bc28584a324dd25a643c8969231227140e8496d8c9e4ee44afc5f112bd25a6332874114ba1a2c4b384a70b06191c15185ac92cf1d8467346af882e1aba4b1d1d51479257e3b98a4c817b175405e48558022164c56844db90aa3dfc94885352629092e12587e309b525669608ffc91ef429c1cb483591ee269a364c761134d13d659385950b2e13d22d0cb27075600442cc8a7089eb2cac9038b22881f07ec6f140b1896e103c058430386060e5a058c6c909ea02c42d044d5881e135427a84d5106a4f1c2a3483580221b269e3899689eb0044058854689ab103451d858f14ae160c2538834881f103c27a840d0e82465426c84d519ce004439286df24c218b226ac4d9076623da1e0c3c109a913d620684d9134d103e333840d12a647ec20783b30ee60e8c3a488ef09ea1b244ac8b2e89eb23745018a1313e2289c33786f1082a158427a440f91f6103a4adc5a317c9254e348832d22e91b263b98953095a43a42cf801115022a6454686c914e5254e00885910b3e2a5a207c95317ce12b48748b2f081e2566515801115362d9c477813f12ae00045ca4957852a0fb41a389c0881f103c4aac34d211d254e2b8934d145600442c98a9a929f21e441d864d09821a74055831721e124ee13c8db285c73eb40ce82e292130d3437d911525fa4b52410c8211d7216c475b490798d6508a481c5b11b1923be47d8bd711de1db43b58bd317aa481c9048bc7026e2f3a47ec3b3222a0e5a47dc59703a123de0088ce691df2f443b78bd70b2e2f32475c5850df12386490834d07664dd49308385127a1da244ec8e1186a1db461888e1186a48244848c2d0ed61dbc61986e7184230bc903889d17e123a61ff83b30e4a445491248e7a66222e2472c71126e923862cb8c2091bb28a43b58a2a91af080c0968f6b066a059c03f948091a3122c39388d4919f18fc31c810b11691cd60c287349197472445648bda27e4222453c8a713be165c4ee4847908e22a425548a78e22480c4ed859513b91cb614a83b88047008c39645418046150232cc0230cb102260118088907f008c41f4893804625b2258c02309610d4e01183528367008c0d944ef804613ba281c0230a050c7e011831e90e3008c56c46cb80461b2a3eac02320990e9601183a48c1f008c307403f804600fa395c0231c151c3e011949e8d87008c49d46a780464c9a334c02311d117a6011949c8923008c24845d98046262a2d6c023130d16ae01193a28a5f008c4ba452d804625c2286c023120d1376011896e876f008c4b3433580461b0a06cc02301b10c56011929a835b008c8aa414780461caa045c02309b901d6011901480e7008c19a40718046253a037c023114d01560118fb2806b008c01a40538046022a028c5b51e35013e2d987d4804f1c44901802715524824551804f0eda2a9a027c0271e462a72013c6db002100961db8eac8047008c3b580528047009401180510629008e0278055004e140401188fb0b2a23da029c04f00aa009c28086a7136a16544c4405180a60042013c023004e23ec038807300de01d40a385971205009e0288027062a004429793c500a20c54008875d0cd21c920a3c02700de01d42ec852c80a3009c03780750a5a481c012c027153e1de2011c023004e17642cc859f1369008e02881d300e201bc0128023009e08744e581ad10e2074c2d685ab1311009e0a38027083a271a103c2e91f5d009e038831500de051c3878051043a00440138842828f008c0128207028e45bc0d74147828e01540278683095a14220a3c6a70ede0c54038807300de01d48b789030426081c83985e912e6015402780511e2e15dc0a389890a4e14322f4d16f0ede405c2f4487f83c23622103c04f00a2081c3b7807100de013c028807300ea272c481859711f50e8647e923a80a7014c028871107411c3e029804f26e10c5618a88eb0ed61c3a286c50d1c810f761bf83dc862b0c54387c8ef0b2e237218ac3150ede239218ac76d11ce1c3c470866d0e92014c027887f119e32bc347830b062a232c18b82a5199a37f243fc07300ea21c446b864b00e201bc029804f00a224844e388d1084e107c1f78219205121c61aa8711208d1c6e329871b075519c6338939c90df488c4499338855b246c15643b78b6a0eda396c6fb0e5a1b8a2ecc04f00aa3e74a2f852e879f))) (q (q (ReplayFast.packedGroup 6 0x58e1ca8c7102c6330c08080f7193631e41008bbc82c703bc13f84950bae228464d816301f203cc6398c79060249b20b9c061198a11d40268131071a32ec02e85bf02ba32fc2e3860319463e2401d8c7f0f120dac70d415d80c2331423a804d00ba16f42dd803d24f201b440288311032116c223855d0a860eb4a458c7e826309fc1c68cbb072a0e4c0308cc518e2057413782730da604c46518cad04420e243668177114a3b8c0bf85c1028e05cc041860d0686248c17e85030a9a191c24884b482fb16c466141778586143421d4173828e014c0b8ccc3022601a62db8c9a80c30614030806902e232ac1c68cbb1dca057413b826f04e61b4c6658ca3195a125c4e1922b0442171c2b6832f0b820d9c7fa417180d209a41358cbb261e332a034c069193606142da811fa922330a034c5bf0b7605c4655824f0fba012c0308c7f007231c42de92d91922047c034877c82e3018463f838d07260e5465d8ee502e2326c32092d91922047c01c8c710b7e16f40b986d3177a004410086a918f2328c02380952456088413c92330ef60abc0d687950fc231ca0b9c05d18e216ec2b38b250e2a1c8c23783af199620b44024171997a0e3465d818502ee05f40b98cbf091e06140ec81710ad905ce0c2817d02ee0e3465d8cbd00c231fc01c81d90f9a05cc38a804d245e33020ecc1d303b2429c648417382fa01740b987cf08fa332a0bec10101fe330c656827b0d8505de030838d1dca31fc00881b9253e32420b9c497138615b407781718e2a1f320aecc7104d209dc1378cab1996328c1c983951299039e2138cac80cf099c1358cad0cd2332a030c06700c232ec638826901cd019e7c48c710b7e16ec03387db049e039e655839505d1019e030835f19760174a3f406198e222aa02ec5bf0b76019c02e8c9b02e605e40b6806080d302540488c79254a31ca02ec0670b7e16ec02e8cc502ee05c40be806198fe322c65d838d1956093c3ee87d31f120d7c1bc80e680bb017402c806718e216fc2de85bb00d2322c0b5816f18fe32ec030815d1956093c3ee87d3071e3244091877d012a024428dcc79239231ca1c7c5bf27a621b428d415d80d2322c0b78cbb02d631fc638815c80c301a4645816f197605ac63f8c7100c207fe655815d871e0ba2030c1d302de32ec02e805900ce05a42df85bd0b76093c3ee87df0fc61f4c3d087bb00c231e408381ff1922048c3be815d011a02442ab8c7319824c0400d82af05060dec65140618fa605bc65d816b18fe019c2df8061012a023c6488c7327a63e5428dc35f01cf08d4651406183a601849588cbc80d3018403385bf0b7601a40e981fd0402324465e8c79012a039c655824f29364ac2073cc71071a0e5465d817505d231fa034c05d00b2019c2df85bd0b7601a463c920f023604b40928c9118fe02540ba877d19761f741c680af849e32aa034c107241e01a403381690b7e16f42dd80310052321409280e705ce31fc272817519760e341c88cab049a1f9441884591982122443380ae89e337140fb8d5a8933392c0fb8da8887310e40f081e51a0a47246b644399c6a347c0fb91c91b110e6e86983ff11d250fc392819d11f9069e0d3859b06c7165452841a7887228e41cd84391472069c32684b706c6126451d851b142a15244f2866709e20eac20a923b118e20ec43c86f70d3a1a6418b85ef0be210342e58a33087e1c4c25f80ab1b822cca2a4c4990a36285451d8363034e19341d084f107550e8620a831b074113c624c8a3b034e193427892e31116211451688c1145d146e21c83dd1471126621c876b14710d8e21c8a390cde0d8a21cc499146e069c7908a330872482451d44f18bde17c48c48a3289331db451d84398b2e28ba1cdc773146d0d8e3b58a3a834f12dc4db4153996646241b284fb08724282090c70d28d900564538121002a054a090ca450a66157c381839b1b2900560c98a450a66229c373855f0e063f1c3c388b7104e213442285490a8a1c742c6817508fa09dc52b81a714420d8c7d59117074e005409085590ffe4c142ca927286c71b9c7e388b70e720d8c31583b88737291437387390e92186c32989ef1f160a1c508885706c64b4a0a9ca450a661c542b386e70e72157c3818fc70f0e22dc4588827108a152438e827702a63eac090811f192e1e420a9ca450a661d242af86e71f8e22dc4138545087e1c0c422871d0a9221343c385ef0e2a159c39c836306d616ec66a8ca914b6162c3bc81530cc213c48fd944111b5054e2af870302a617bc2fe8a5f0c961e1a0a9c71323120eac0a984532612507a0a9c6e70e92157c381858d14ae1d1424c8a1110ae054c1d1871d11461e0c1cd4499916608fc298941a82a728843a493c902a622c41cdd0f71489054e1a3858d14ae1b9c39c855f0e061c547bf935d0326159c52285330f22156466281530962108c1cd40bf8932292c05f876f14a1126624c851b149a02fc5288a4f0c96481c5178511241229244878a3c8a3702fc3b68a50893302fc24c44a38a7e00d205fc24514961dd41228a4b0eee128c1228a4b017e293c50c8a4d0aca0eac20a89151186188428d4565a67e259a251c9e71432293c1f9871b048a292c2cf859b0946229a05fca4f03a2194450c80bf0756329447a89e70a370a1c50440bf848a292c50c85650eee293437393231492) (ReplayFast.packedGroup 6 0x31e2036c68318e203fc0798cad18f21ab427980c680d7012c0208c8b00920174678836f1959003e00385bd08f2111425b800f198d00ce2da8c9a801f162c3b98566801b001c01e8c710b7a062c0068ccb08fa111425b800f193600cc65d806b198612ec639814b005202dc96080c480d70104645804900ba16ec0d98cad04ea03fc036885f00cf17e438a946c806700346658277001e326c2de800708fa111425b818b007a010464580490b7e4a140a58c910236524466184bb097231cc3be92cf012a31e2007c5bd000e0034665847d088a12dc0c58df118e612ec08f400d831631c442882e88017010464581e1001631e408584f718f5002e0c58147195a125c0208c8b001617a44e18cbb001e32aa005c5bf0b760444639800b19560bc443d824c8017179c005851f0e5e1092005c5e71bf1001e01e80411916209440e87e30f3a001c64d800b08de01ac23d847908fa11c46628cc3199633040068cad00ce31fc031810b022231e463981dd123a4b5c17382f109ca32ac254803304e1019e3d98041191601242df85bd023a03443bd81d303ba02342338c7880c716fc2dd818b138602ba006c00b08e2330423e8ccb08f2330c2378007103a1e7402086b3198e48fc8ce823109ca31cc63c89a325ad002e0038c9b103a1ecc41287d90082322c030800b01de018c06b400b81ee31fc01e8819001a33140208c8b00920174638806d001632b4139826703fe32ea005c0411916012402e8819007a01b4131800d198a03dc63f818b103a20a43618cc300ce31e4084801b0015035e47c8c9080cf003466280f718fe062c0038c9b10361e6440e8829007a019c66080d7021e31cc17b92851921019e2de85bb00cd03de0038c9b00c220743d980d1808249c4645406789d21162030c0411916077c65e400d800e326c40c87b10082322c0068c7f023a150c0a1804b0b6e330a006c5bb0082322c40e882901ce330401e8819000e326c0308c910f661e7441288330fb2012402e806700fe062465d815d1996018c036826f04d209cc6518cab195a088413882e7060232f463c81df1272003406840e78aaa10ba031c5bf00c603fc07c8cad18e604a444282af0466328a033c81d000e326c0308ec7192101863d98041191601740ea4007904a1f8c01e8075000e019c662854318fe061c76380611921019e41287e300ea206c3cc8819103a00f40208c8b009201742df85bd2942330c07380ef0226041c086806d195a31e4639806704e609b4789808f195632ec65182af0ef624a408e8c7e81cf5284661818f104a1f8c03a881d105200f40208c8b01ae002e0058cc081af206441280411916012402e85bb0912006c131806d020632b470c828119564a2465140758b7611ec23c847d08e233146618ccb1982063c08a88a1259201366558f4f1945001e40c87b1103a20a401e8041191601242df85bd0b76013463f811d000e3d143bd835f011a004403a8c9101ae31cc0478c7905b2041c27284591982119c66185b1292a331206bc04d10321ec40208c8b18fe001c2de803d103a01242df811d0ef63d141af801100ea324402e8c7123de051463c9493031a32ec1b58ca3059e32b413980f500d901d663f8c71037e025428d404d903a1ecc01e80411916012402e8c710b7e16f48dd811b024e1dec0268c9080c320743d980411916012402e8c710b7e16f4091877b009b02540488c7918e647240e98154809707140dc8c7319221eb4663404180c233140268cab02ee060c0988cbf0082098c1358267199632b403a814702e101060928c7f007204c465f817703060134655804b00c2331402e85bf0b7a16ec12787e50fb61f8c41880d70506039c6568041198611fc8d8878b18e603bc08080f7090a326c63c8cc10402457427284588083123408b804081cf05dc06b82830b7e16ec0268cab049e1f6c3e4812518fe00e40988cbf197a012c0308cc500ba057c661848d0bae010464d8111021631cc63c81e328dd035e2df85bb009a32ac12787dd0fa604c465f8177030601846628ca306f60abc073847f0906330c6658147051632b406b82b518e5039e2df85bb009a32ac12787dd0fa6328c1bd8177024a1f9442f87e318fe00e40988cbf0306012c02e878b01de1c3c66585f70646039a092c177009a32ac2df85bb024a3e24787835f194609948b941318262498463f413180c2331423d8177197a060c0268cab00ba16fc2de85bb0a8604c4412881d10321f8c41487b1049e094c135826705ce0be46658cad18f20a24084848b2902330464884591d9213947548c7282ef01346558061198a16fc2dd8cbb04d2093c3ee881f24c231fc0bb8cbf03b311ec09841779976013465582690b7e16ec12787dd00c233143f2885f02ba332c9308c7f0fa6058c0b9c5c71945058e2df83b082bb16ec38b8277090617e2026c38d19760184662805d0b760134665871704ee120c40441318b7a4c82026c38d19760e541c98c710b7e04c40b98395072631c4369817702c632b4098827f071a32ec0308cc500ba013423a81d91986040c0ae8cbf0b8e180c6518f89007631fc1b5923683b312542eb8c9b01fe057465f8435035b1334663416382620e3465d8395072631c42df816302e71b8c45985c51f12328c63f836b0bc608d20b1c395072631c4369816302e605de660848b11a9)) (q (ReplayFast.packedGroup 6 0xdc946404b843e38a41378e6901f205b4024804d1d22012c23984791d1a395c745404d9932124c07540419c5239c41378d171cd203e40b68049006e000c0268e9120660b9c0cf87db0f0211bc020404d843e09bc23f804b849624441738f4d1ced000e68b8e6901f238a40b68049006e13940018e8d09ee3a44733804d122d010664c80ea806700140199123001d00ce73485b31d25002e2438231086e12ba002c00f24c2002c2118033078a107c0028a0e806700cc0058423001e107c8d980550066002c211800f1cde01041eb84211f6e3ac42d482e90d9e184c0c581231cce46cc49c81410f761ee41af87f70022053402e82e706120c1c1948325055e40bc915875b0096191c1cf82b5210214546a7405d805250ac8f0400580161084019800b0846003c7378041009246cc0b781231cce24e43dc87b5208a015404881bb0f6624ac6e7805d009600dc3dd87f71d623edca358f7d000a0cac25b8ed70d2a52a202ec10b06fa238c91580111f6e0abc16382d7210249e405c81f5252e3b4c25b837280ab09bc139804b11c63ac2026c47f0f721ecc3c7892b02023492005c00f1b9a498492a835f009a00cc0058301110d01362148dcc806700cc214800f009a00cc02a83968017115c005803080ab080447e400b8016070c7758f308067003c0268dcd06ee46cc1be804b04de0d7c9308e6700660102026c00f009a37347c4841f072d013692a800e80973a7c0dd8d2a8083341c0dd8e3c807b1d142bd86d9239d00ee6a881c31e7100c60188d068067048c0b7940c8063070c72a402d832e2b1a007c9a1001e108c1028e9d038633fa007cdd91a2e072c10284231341003611382708017341c69b8d171a92050469e4007998e00cc0038cbf091a13349558033000e32fc246802d00c2326c26687a30d2a045429384e5007a003c662804b0082322c0058c7f023a00ec0248c710b7e16f42dd931118e600c4660845f105620bc3be87f7001a31e407285c905ce32b40e880fb015a0c9a01ec1d3005b0104645800b18fe04740078cc5009601dc3da8007197e00cc2dd802d09ca117466080310f5631ca016c5bd0b7e0104645800b18fe047401d80490efa001c65f8033091a320c639808f198e31e4266860a801f00cc016800f18f2001c65f81ad1d3500b601e8cc10082322c0058c7f0b7a16ec272855708be20c43de888f03f232f2007c041191600ec0058c7f023a00b4639803d198203c4276800e807b001c65f80330c2a331a007c049001d00c60208c8b001631fc08e803b0066012427284f718f203c4007c08f03ee003a016c007197e00cc3fd802d0066001c2408cbe8017001c65f8033091a16fc01e818b00aa002c63984cf022201a43fd8053194600c4956918d055e435411987d100c5002e01e818b006601340058cad028e332c23b90131981002e0268007197e00f4638800b199611dc66092b505d1002e02a803d0316001c65f8033091a16fc02e87a50016014c03182850fba328c3e9835c80bb01540038cbf007a062c01d8033091a010464580490b7e16f43f18063021631e4047800b0f421dfc08d814a801700f402a800b0065013602a803d0076001c65f8033091a0104645804900ba01ac3ce87db009a32b407d878b1066019c6658063001704540858c9b18f2018400592d709da3302033c055007a062c01985bb00cd013601e818b000e32fc019848d0b76045c3618e1905020132035c055007a00ec0038cbf0082322c024805d0b7621d43c080f901f6326c65686691f4a332c38a85f880ab001c65f803d031600cc13186c3195a09d41368173199500f60198007197e33146639277006246ec01e403b800e32fc019803918fe00ec651803718e601a466281110b760af4246804119161eac49b85c71982015466585551976387c38b89a480d30444246818b126e014a019ccc30066001c65f817d0c823312025c0410aa6322a007c5bf0b7a422a006c007197e0234047931118e5001e2de8007001a331423d81d9088a31fc25b800f198612ec6398df100d1003e003800d198a076463f800f030e00f62d98c9a801f003466285bd000e11ec6638445096e076463f8041191616ec7638c910246003c64d8061009600f4660404b9e32468c073403d8096001c0068cc503b231fc2de847b088a12dc663800f193601840208c8b1d8e3244091803d009201742df84af090e14ec63c852718e6338c04a811703761df43bd8cad0f3e1e243ca80b506322472025c007001a33140ec8c7f0b7a11ec22284b7198e003c64d80610082322c7638c91024616ec272845d198212bc63c855324e9003e8dd858b0b0a4074018802f02561dd43ea8524801b001c2de800f1986124c0258c9b031e003422284b70f4615bc3b88cc6801b003c66184930096326c0c7811500a6098c0068c7f08fa11c403a8ccb19821f7427792c90fa632ec0b18ca2809701840078cc30926012c65d81912631012e66385bd000e01b4639806b096e11142388cc108fa332c0078cc3098e03e40068c7f00960104645811d00ba31c4a378fbb01761f2c1af836b055e110465181a518f21a84118406b81f2003c66180411916003463f811d007a01ac2388cc1095e31e42208c9480db003463f800f1986012c249803d00ba1eb48ce84d30a3a3244272806d00d611c466084af01a6) (ReplayFast.packedGroup 6 0x4141438beb162e0fc40598e8102b23432082c1050ed61dcc92541058ee61dd460a876b17d6144c081894b08161c941d9860304521c4c634866d24c20e5c0ce81050ace402c76388d31e7504163b5877302022b540d180011786040c4a5840b0eea3054173841b102e200c08286672376003a082cbeb229a2c5c1f880b3052634e44378273075104063b9876b0201040e3b9835f00221dac080940b15a904062cf859918b903563b983dd1769034e1f880b31a0634e469780c582de055a03cc0d3018a23940088078818b07f406a810100220314211860881ab034c37086d908520e62062c2010856034c18580d503fa03141d5810500f2339c080896500c61b6405f83990b2e107451083cb043101e60fe842300f10406673896522a60402062c165040210ac069830b01aa07f4008923111ca4dd436c80c502063fec08283cb08460862082cd771cda0be46bc4103802212c42c084b3047a00d2062c0c522a6040c5a585951671040e2cb859b1661034e21180d281fb0bcc06240d3840207f42158165072a15ac1c680fd0206095406986cb020a1cac114810a821f18ec9d4410b80220402082c25f090e4ddc2368996820710ac0fe80fd0ad60e540b280d504020844081825704ba1b2c1148011017e20d42cb8595096228ec01a868908c2187a081c38d04920674301801101e23e241d58d2105ea004405f80f1106a165c2ca8a5b144228ec384873f068e454c52285310de225442ad908310c6114c99540fd871a490c904819d0c06004403c40d581aa00441d980fc81ff132424f40fd81aa00442118dba81ab108c21480ff072a08a40788f890206006c13c86cb01aa03f2081c0f11f1248ac00d40ff884607f403c8ce703fa108c03c842912ca03fc05f85970b2a4c5c51d4101817e165ca0f40ffa4c20d4c07880fd8782159c79488011e5d01e63b692070d0248243b580fd12ca02fc2ca8a35147228cc03c8a3681fb481c07e856b017d03f62ca858d146103e61fb9100818b03142cb914a81ef229c1d58f63082503ce39a86c081e3004405a40eb9f5e246c09986570121039e13982b081af0a9c18788530621034e1ab9368814f3bd4777836d1e4d020e84d90911bee020c2344095a38e07940f08d5280eb0f7c7c1402b88560cf401584210d761ad413e8ffd012a4a146e6402b8eea161c06b80d30856039c3a2802b002225940d18421084e029a015c74501ae1dd4069802b08560cdc19e833f01d615dc3d78421084e1a9435586b5014a48b432382ad193e01d426b85b50c4626f42758a8281d7035c069842b01cf108440540d786820cf485a91ab0d4a132a069c7750056034c2159123067a01d435a8421053d034e0699115066e10841e340d381a610ac92b40d38c6a034a053c337067a10ac3d386a5014d034e2159285024e00ac19e84210d4a1ac435587750d6a0a7c0528075076e162a053c0a50446029c323402b88560cdc0e9802b0f5e034c9309285102a0cf43df80d706be084c6b191c1006e109c35886b51ad235cc67485a481af00ac0699261024e3e7c0e9833f08421a94355803d0121034e01581d3067a0cdc3df87af0856108435c402b88561cf40e98337068203947a6802b0052028434186590b163e6c2c3404f809e515c766407b80f630242c68c0080f7165403d40d195a2031e2cb8aba818b2d3c2c68b4a807700ec74940b7943a0fcc53040b5816e02d450840bb8a5a1b8a05bca090b2a481c50240b58b2e2822057c53d0879002e204800a815b066426d4097844a1a4a04ac6ab0a4102464a3937a80ef0dd4166407580221732036c0a5129101ae008851680cb044403240698c86233a033c20327cd018e370889280c30d64457405d9716052202ac711020901360018eca80971ce43c940418e7e23c201ec3df1eb215fa019c41708321682016cb11124a243c589401b85d625fa009c49909e2072c67281f71a0900160fc81fb1ad5000e00980032392001400d841f0da1006e001801323923bf4002840908463e2477c401380063bf400284090021003e196867705b900160018efd000a084477b91c900160042002c0031dfa4b3c0028c991cd2472495280111fe6025c36f899701c6210a002c0031dfa4484967800f000a004436f823f1242210c36c80e31ede265a002d1c91e021b5c3a28cd1191a332411f800503d6145a007c003001e472466481c124c23222007cefd00220804005c6090766498a002c85b0059000e002800b001e000c7348c990b6616d41048e931d2205fc09082e88017000c008800f030e041c37d803d000a49840098e2900920d7c68b803702de00cc2ab85531d1a3a4c005801b0bd63a441318e8b01fa177a019ce2902de0e8c1af81d302b60e5c11f89210e261eec4cb880701c60e9c0ce826f1cd5000e00789430005004e2148e7a8007001400792611c52345c7348dcd00660d7c1be83771cd639ec02080030096004c758404b86023d32001c041000a003c6e6803306ee39ec1be8e6b04de0d7c7348c9924c238a468b80031d260ba40098e77021209ec18087132505004e15a80131d110106002800f1b9a00cc1bb8e7b06fa39ac1af8d171cd232649308e2902da012473880411d260ba4025804d1d2213dc7338e8d0aae056c81f87ba809b0134237847308f23a34745843325763e92026c26f01f2)))) (q (q (q (ReplayFast.packedGroup 6 0xb45df83f1055e011425b877301364b3c88c80cb229a056405892c1200502c63b5840b00221cf4568409b800e00043b5802d177e0fc402280b31a8a102c21180111a4a084c568402d808a001c05982af096e1dcc289802d013602c4469815928da11242118a0e8163353c77d911901964534040807f01c219f41be84488137003c0228513000e02cc157876b096e00043b987590eae1d7404d88d3291251b48058d4307e22e9c5d993c31072222c25f93b50c49026e3ae80450a26001c05982af0ed612dc000800f0ee602c46a083f1174e15842b38d4c805b0114289800701660abc3b584b70002003c016809b019e1d7405880ff1a8234cc1f8842b174e03741698561250a353207fc75d0eb2011405982af0ed612dc000800f0ee6149427188d328da03fc69a8d2f0ac20fc45d340ff8e8214ac8cf82ff0d22121c28440cf819e353c69b836f084210ac01f40cf82b246ac78e409b845a0114289800701660abc25b87730566456404d80cf223245340ac814f01c1033e3b98d451a9e108c469946d141d026e00882af0eba02c449f809b11a608442d9815128da0b2a058d119229a05642d381c6813724fc9f18d1c805b08b40228513000e02cc32a82af0ed612dc0008741005a026c159865f265210fc25f883d11221a64335931b016223ac00840b1833606c468b875d1a19026e28980b30caa1a7c44488370fd24b442608bb90c5e4e6a016c5ef1fad001e003828700590106389823e805b001c20586fb008a033c326876b096e003c3b9874115fe158401684490b0a1c9465987130b4e159c8e785750379001e02280cf0a261dac000800f01620044022876b0002003c206866701fe026c55a8a8b07da001c0208ac08137003c00080450ed6199c07f85130426026c5bc85610b721bdc496409b808a084c333840d0a261dac3b9809b07da0d1c0ca886510c220343e0935d284e0734313862f027e253c59f40ffa25a00442898ba716c22a4c2b0813f042616e437b894510c5033e3b580450002003c589840d0cce2efc25b8c3b0ac20a1c00890fd171a2b444ab83ed042606545a881cd12a61f1c696886b0b7102c60088aed15fe2b9453793cf0ac204fc1098195039a16e43e08860815b00445c68ad1032a204a048d22d288a512a022c76b001e1dcc3a480ff008a197c37b877517d20244056835f0e4a0ecc58f88dd0c9e0a4c301822d02720d7c47785610e7e0fc4930800703a2159c72993c326f23c940b787eb06960aec2cc893906424a2a056c045012203fc007874916ce23741f6800716ce23bc02081d08123011447780ff0e920fa4205840d11ba2d9c57a8011027e0d1c14989c11535011607f8091081a011422487750a5e02b40588854815b135452f4091808a199439f8091015a00440788a4513de0d1c1f580cf0cca1bdc00787730eba0402067c535068e1bdc39f800f0ee6001c42c93b0815b003c06793cf0159033e2c988a6815b164c8968ab5151614d42b08347027e02b481e4091908215c4673840b0ee615c433280010e8206641f887250766180c930823d0216041442140458cca1cfc0078773008a295c52293c70b06072405a86f70dd211243ba834707d21034210841f14be15844f7809114a221642b385330ffa296c3f783ab063637fc65b8f0506d61e443f34091948a003c37b85610b061dd452f8449083e10349e380b5094e00043b986650e7e1d0452885670a661ff452d87131f7a15f445380910d12418c3458a3b019e0eaa080ca450ac2294442c85670a6633549d840458dee0404007866500021dd40228c6301622c3c14983f10206102c39283b324c208fc9e083970dfa1c4c1248847265e3182081cb8700220d1c09f89c11591040644e93c700222ad42cc8c2a81ff00045ca8a2101fe2ee40228ba681ff00042c68bb2808b4f1c00881c9094e160c00787730ac213647c285790846159c09a84050639003e3b9876b001e011453140d58b3e502a022c00f0b3e229c022800f0b2e259405f40d38b2e02fa022c76b0ee6003c53185910ee6294c007c0ff008a04043b981031296102c3ba8c1501aa502c8fe83b30222003c0698597175d034e33780d3062e4ce444485970fd22c1c1f8929481a710b403c91190b2e034c583400f88161c943338897065a003c6f890f08223011407f88fa81ab03fc3b98775182a0114081894b081616148c386f90222144c2c880d5161a02cc4d8411192b6074207fc04502021dcc081894b278e03fc2c88ac481ff1dcc081894b081603fc08880790852180c300891282231dcc081894b08161c943b9810312964f1c1ee9257024e3b1c0da809f1ef503fe08887730206252c9e386650eea305420586fb0ed61c941d986030162498449d82090d96521c227909d092a4cd407f41118ee6040c4a593c707ba199420587410e4a041676887250766049c9308111085901163b981031296102c3a08001008a4f1c332810523361c941d9812724c23b44216884302230c0c9c3410b8ace402c74141058ee61dac0008bc30206252c02293c718ca06642058775182a02c42b3900b162e0fc474140458ee61dac0008bc30206252c2058775182a2fac2898105032606646328287162e0fc4059895d11be2d544258d410a4a138c9ef804500dd04163b98775182a1dac5f5851300022f0c081894b0816) (ReplayFast.packedGroup 6 0x2f9c3f690d7062e10b403c805f127602b45b286ca83170ecc4aa400797720ecc7728603045a076c1a689bb022e26fc5648a5707ea06540d88e7f1cf24984712816f000e423c587400787ea0654649835f0ca60a4c40887ed281e435c160831704e602ac946847b08fa381c743800703164c320edca5703b6318c21f8117113a0dfc3768bb90eaa22dc4138fd11895076e21f877718ca295c08b86e7113a0dfc2b08bb91b5e22dc41393c10a8900560a7801514c507668f391d9015907560fb887e83930a9485c40b7888633ea011c7450946008a000c001016d071e000850e804f000401341c380021ca20dfc0010ba5030e00080c2812f000404b41bd800251f20ddc0010c3106e600082d08367000414640db8002036a0d6c0010449069e00093aa834b00046ef419f800232720cdc00114d1066600093f6832f00049e44191800251c20c7c001285d063600093fc8313000455f4183800229ea0bfc00114c105f60008b1482ef000460d41738002316a0b8c00115a505b60008bc082d7000452a4169800227b20b1c001149d057e0008a1e82bb0004521415b800229620acc0011471055e0008c4082ab0004559415180022b5a0a7c00114c905360008a9082930004565414780022d4a0a1c001159d05060008b36826300045ab412f8002317a095c00118ad04960008c1682430004636411f80022c6208bc00118cd0426000841081ef00045c840e180022a22058c0010b15021e0008a6c810b000461e405180021622019c1ed24c20144392803280a301440f381f31cb9014675f81db1cf900ce647873d03a6472401980010e223d248b49203060a370406140338ad60004a3e80c3191e1cf40e991c903da49844058085016a014431c863f0c8a0a8414d829d116a170c037803300fe10b416d83bb071a39cc04393ff0b8a0fbc1a39181148629548b18a5880a300040618c8f0e7a074c8e481ed24c2202c042936301620424196833901ca03dc05180e10c661a2427c82e3084e50143bc870d00a2013a070c001194e030a058c0010186198c17040878c7218fc14d85c3085a0e4496a40858e7a074c8ae81ed24c2202c0e980e080ef00043af40619b920704714400b881208e405883b30c5a1c9472689330015015600887112412045c9018f490eda1dbc3a181250e7a018402a9115214e31d4043808502d240ac6bf846b0c2e047c49e8ee31b32342c464870b280a0abc202812100ee0bb468d80c5212e3e4c00f857280ab4824388873d00c2015409583551b3645a2095c0010e7a3d2431f86330022101409084110842107c16f893d072d015684a8054824b21dc84881ec82431cf420286b8823f48243b687110ede04bc043902b030a185c76e4117a19610a429483868227165c2cf8a76814f029c6f941119ec241ea052c6a50d560292085c0010b3e5092082c105021634c41598d2682170ae415b8ee6820b3bc478382b51a7d01468e591c2804b00942d980508207387c7fa41018d121b1c303892700a503fe8c28d8881c316747b44029866a19e42bc401d805e00a400e806e819b0fec453400f801e229c0668ad5004e165455e40cd8d2a003c06640dd87660d343899280819f078420140cb9c92078475a40c783f237d2022c5b5008903166d080bb83f6079c6c140b1a22a1c9201cc03902d6425a056c0010ef101162d98db8808300042c3402d814a25ac32340078e421ccc103400187ba00043b98741005a01040038045015a02c43ad875d0d2a00442b38ffd09c615f42bc8f830dc21b6429f870b042e4bfc4cd86910d120982058c423008102b6016800100db1d8441a40458002167c0168044808301040168001000e00442cb859f15590106000859f008200b400080458eea001c00880c6808300b402080010b2e01140008761134e13642524045801e158401680010ee61d0432685130b2e243c2cf80070dee00442b38a8515722a3c1f6813f0e263ed470740418022001a016c7750816001c000800f0ee60ecc3928139005a01049e38567008a15842cb84a500da000400785130cde102c37d86ff0cbe4bcc431888b0b7243ac99c406d8e4a0a1c2d38b0501660fc46a14045a78e102c3929261001e00043ba800711de01142cb8c24808b182411683b3069a19bc32685130b2e0114143839d15f60e8459d404598460a1c2f88afb23ca0a4c1f888890fd23d72020c001008200b4205872524c200043ba800718d6003c000840b0ee615842c887250272182411683b30df60d7c37f85970ace197c14392f316021fac407864f05260fc47b682bb1e4a0314729402d88161c949308001005a3e32020c591113900b6000802d0b2e2e8a016c77513a2003c9e3840b076618241a680010b2e074411e864d0a26243c5cc91070c59001e1ee80d30003010400387410ed601140d380010ee619340078a450a26243c52d865f0dee01b41d58673144200b405a83470e7e294442c8533108e4ec43148cb481371664528406d8d121c4c03684fb06ca097c231870b01750106003876b0eea297a016c0070ed61dd452f840b0e4a011400385130ed619340079261148a243c0208a5a800f1dd40228007005a026c3ae80ad00021dac5df83f10166003c3b98c3b0ac2159c6a140ad80021dac5df829307e2011405982af096e30ec2d387250159026e00380010ed6)) (q (ReplayFast.packedGroup 6 0x229c0018087248604642f280df1e7e36f478f946105e629e202dd02503d2164c0018599148d00c602d842300b210ac00181e90852018c38a806108ae036c07380311c51039e0b780e7045e4b741af836904e6495470040e78236048c08e91bb1bb1036e0f48d451caa3a147888dad02de0c4c2ca80e680c3000c0f490cb1f5210ac499810d0d4e0f941f1811500c23ce472a8f110aa6039a030c00300c206ec06d8d7d1bb239dc07a82f30da9036e1e58123029a0fec11740638846016400181e9085210ac28280ad00c624cc086844d07c6036c08acf311c2e070474440db9dca071c2f28f3880c7000c0f485e50075016e00a85d9134d016602085d9002a066436986dd0db2473c0ae80b1094e0074258842b00b604540868059058a08a406d405b8082066436986dd0db22ef405884a7272a018a02cc83f1b8d015e0cc86dd03a6472405884b7008214fc0f691152386273411d81f303ce372c05b859d0b3213347bc8e61041e1312004c05700b2016c15a8008817f080c05f41738406429c03f8f59290105c645c88791e82165c2f7918914ed018e2c08063059105b60588578815f1e6c057415da23e057400a856700f20b920aec567223e01e48ec801082ab505453e415188ca267a0a4c08702a1050e33c933c81c30fcc7e14087829221e4921818302ba050c0b6869b010e47ec0a6828701c20d1c90381012772187430d876d02e205548a2818882db05743b69209033d0526454815d028605543b6920902e211540a4415d8d2a063a0adc4b701610406080899b15550406453876f004e2a9206fcabb0b1a2b0a05fc09f1ead005600a80be807f00fc6be81f31b6100fe0fd81f11d11005e7558e6903e2363a00ac59702b6005c0a780df01a600fc00a81d3001602d46698101112a0eaa080c65d05364a1ca0f403f82b602b400bc15b0b2e053c06f80d30eee297c0ae8017114e00fc05a891f0756164c52b8745095a286a01fc28701bd005e06f815b002e102486a872f04821844365816d007d005e06f815d235e0eac0ad8597029e1ddc52f864b01a602d400b90290e5a22dc0808cd282bb165c0ad941e8017002c2a840df82b6057405680df02b605fa06fc17702e605742cc815b01a6165c52f83f3211a22c47bf88b90fe20a4c45385951476037c1e783d3068a064c837805f049201e417d91570755037e2cb8ce70e1a0fcc84688b70ca60a4c3a281011f860ee41a280b50f6e017c43e853d00f2008c26e80df041504060c983cd034e454c522944f260a040452d417782b605dc0bfc597029d05de376859702b629120b9c15b0b2e27ba0aec5970eee056c2cc801482b71dbc0ae92070b2a28d43b6864b146e1b9c381855f02b61d3445b88450e32057e2f8920914650576903859502b1034e069815d1441056e0ad80b507d217ca0adc15b07de0574069819682bb481ca52415b82be0d7c061817302b60d1c90491790756053c9c088c5082a1bfc39f8163108a1bac1af815d0a664644667889906d2448c640417382e6057c1a3815f0e7e17c42dd815d228a02fa0b9c3ef1e46285a0b6c52f0161051e058857c810b47ec042413b828e1a5409d8119010a47ec02a889f0e22252c901816d0b3a05da0b6c64b26aa16745ce4147827602148fd81470c961a5408c84f502da06745aa416d8d2a046438892030b3a2cd209dc055010a004418b8409013b0ecc4908079085902160008afd0d2a021408c859900e50216000817d13d62b740088085098647f457488bf032a2c5a042c58f15ee481c58b85a300e5000600080558d2a02b2000c0010e22480c59a859500e50006157869506360154042837f037e0002042c94b07d60fe409d4055a41205cc042831b0c9e1a544a5813b1c0a22e443c8671013a1c44901894b146e084c02a413b82da05fc008811920023ffc8b48423084242440624085827605cc4a580850636193c00b88b910f2481c3388bf682e71c44121413b85221c4434a813b02fe090c4a58011068e04fc4e0811882770a4418d87110dda181409d822d0a2205cc1d9823f24c237820b9c6951296247c04ec119240e004451b4073949a01cc0e48011013a31742c891fd188d027603981c9240e4b2c04e407382e62ebc1fa8073168e062c45881dd18ba481c0ed8c0283bb0a5420a867b0ec9076e03981c9002206542cd8c5c832b1c443438f4880e707245d7924318ba06542c8859b1172311c60188731776404427d80e308a6121c62785dd04924d247bd807283932af42cf8c5d0e22480c2ce8c02833b19bc1e84195949a062e0b98daf184d04660078c1482071bcc0814117839242441f340078df6045c1d9834d03b6001c1f483ff0812295c5dc8b0f0ca6062c0ca8c4b23ba22e43f6887310f2108c0ee877700be3c34631824902323184384866d1f9a176c60785ef0b9617444d7819c82331c3408b86530baa095c989831b02760afc34d86710a1602ac2f78c0f02321cdc2a5930883bb001c1ff8bb9022e1024587865314ae477445b88451896076c37d8c65015a1b9c7c885ef26d5065600383ff1772295c08b8409161e0a4c3298ac910221fb40d883e9084606541a683b324c20e1411682c1015601044d04195800e108c1ff81b103da2b220c5c421000f0dfc52b800717720ecc301822d069a1bec08b818b161e0a4c89380211172) (ReplayFast.packedGroup 6 0x229c45f815501ba2ae4791807301e64762005c00b00df165c556400b80da002c0a4806f07e6165c535406f829243dc45b8845104e22e400c835f001603c42f2870700561bec2cd81010b2e035453589611f6217bc13b814b03a2037c25585cb25e6049429c843f0d7a3eaa005c00b003101b6a0b839b003101ae0a490f702d6442c0788ab080331d844d3806d0292067400c941707c2505200cc19d00da006403580b3023a0524377874f117221e43a2864b0cde165c5478a6b068e0f840708a7703261c4c0b8868b04be096c8138317061a0c3c322806e816700640a4819d01660f842cb917914ed02ce036941680d70524066819c803301b400c81a528221c140ce859700d62a3c2d78a7680d750440a4819d0dde01b400c81a50b36040436484ad0e8a165c38285bb0d2201ac3238649151e29ac1a38ab701c214c49d6406b895a0524377874f11623dfc14782a3054e01bc0c98189151d00663b089a728221c142dd806d033a05242cb859b020212b400c81950b02192c5478531156d00660c98597282201b40a4819d0ec2229c86888b910e623fc5478149033a229c86888bb0f8a22c47bf8f55116e1fe445c887300da01ac2cd8101095a1d1415787050b761bbc39c834726c20f5444c828f05320a5c06480b3232a29d41b8813f274214e429b90af02f2085400c903b113502ce2cd8101095a14c40b6406d80da47ec0a4819d114e434445d87c5117221e43f683fb0b2e166c08081a101ea06a42ec819314ee29ac059807d274a0c6c34d822d03a20ed42f792e701a902ce535818f03a202cc07c8aac8353052486888b910f22ae407aca7714d617640d481ab03ae17bc34d80f48343166c08084ad126219840cfc0b1005106762cb8a8483370524791870101be12aa0c4c34703360f520a4c1490b2e0622052c05501a1025634a80a4810b1a54042404d812a01320ccc69503b1002e005804c832f1a540e141958a8201320c7c85d00990636806804c805700ac026418b90d201320c2c3310099060e228804c82ff4fbc0264177874a01320b7c60f009905ae34a8aae82d3263c026415f9fa601320aed0070099056681a804c829b07d402640c98192013203bc69500ed052e7c7804c82871a54550414190460132095c69512450496128804c82474dac02641218b56013208ed3230099046e7cd804c823318c40264117a182013208ac5fb00990436225804c81eb17f402640f18eee0132075c6a30099039e342804c81c7196c02640df8cae013206dc5230099034628c804c815f1dbc02640ad8d6e0132054c76f0109029e768842c814b044c0428a7d0b322d2a042d001230602147ff80a5009a1db4388916907d210041ec80a700022b72053d2090ed21d8405381490b3a0502053c64b014e1d4428388b7108a1afa053c1370b3a29e2052d183010a0dfc4794085810a10848b44085814e029417387110152480c3b492090c7e02141aa83e7022e38dc853902b008b013c17980451206362a054c0a907be0d6c3888d9a810b0b9c02680a50eda02149af831b002247ec0b489e5026e27a2054c71112160b9c904918b1e85007e00f81df03c60bbc6b340a5814a0b9c05381d306aa3ffc08b80c4814f108c8b440a5814a029c026864b0e221db400786e724063f1c4738100814f4d7c903804d0c9619cc00880f10dde1db44668fe1117221e4338815f146d02963b081492596481c9af801102b2163c0b540958152050a03dc1f903a900763a2801c8053259401440758aea01ba02ecdc100b9014e00881c6809b025402986db009a309402685971875014e0088a3f009b0254029807524121c449218243009901d603a8053240e01ec4e88595014a48241f7834718224d5c86740a580a6481c2ca86db16d9014e0528597014a31ac04a804d012a014c03a91fd175a0fd4525405380ea029404a90f71162029c5bf80ad23fa2eb40ee8b4501ba166c60084ad01c640445dd869128ba3dec19984870a7a014c493818c815b31ac05240a7812a0d7c02640a5812a236403a80a5216e2efc52f80a7116e36ba053cc59014a102403a80ad07861bb441383812235029662c8095014a2efc8fe8906814b156c03a8b130ca61bb41f98293125e22e445b88bb0fda209c3c2911b1fa204e421f8a5f0b1a318c1d98de1045a3d741608be901560714253866121cd0256a2d809528aa506204ad45501a1012e2998703110621240254091a3fa0e6a03ac075024204ac38892030b2a049203ac5970255018e0318ebf03f6361a030c68d0121016e20f8075231500ce2138033008247c400a4033802a0f7c019891b016a3fb450380a680670684015938d02963d2c85b8aa080571084019802b0ede1ddc2158015063e47c402040338d6a108401588a7066e0eac19e842b00661a04027841306fe0182019c02b0eee1084453833d066e0cfc1a0842b006609f494287af014a01d421386a501d602d4503805b014e04b40c2854b008202c401a8071015d021e09681350da20e5c11b91e080c7079c9b94061853e025c20c804e80b7268c6b48369012901665378b3d029101360088a4a807f3c24717403b8bfe24ec6f040319f52432c21180310302175c10e8315020e016413e9261007e229c0268ea3020216c4280803b0e6a48ba018c42308560164018876d204a1a04904850500b6))) (q (q (ReplayFast.packedGroup 6 0x67a029c015000e008477e9251018d00ce869800b80220052000c03303a647ec00082e50016108c0c090a70ad5002e05491fb0066000444081d305ca4984386801500ae49b4095800b0de6235a005c90d00a6002a02bc0a900ae074c05d800b0832025202bc4211eee48a400a802124c21ae2029c1d30832044a019c59f23f602a40e98015012206b407b80170326084c0c88157039a1f0c4138883025d005600a8059006602ba00ac05314ba0054029876112ca339a029c033015e339c01980f100a6298c019802b148a02c42b083631476052c2f78a63002a21648fd87870ca627ba029c01514a202242cc80068067015c00a805307fe48c401983b3014e3b9202bc05300ae0e6c069405787920052029c00523f6014c02e83ab0ce602d402b805b1c0a22e443c87ed000a02144f7831b0d3601f42f7822d00c24b9c99c8a2a80c3012c002405d80a60014042805d00c2026c00340619faa1084019405d800a0214029942080b70014042805980b2053a02bc005010a015c029809680b3165c0b14057a3f60012029c5970489012e04280548063005c0038015080a01ca017c1b1002d008e00e87a90142053200cd2c1016d005e00c8041005e012c011803124c2001c4d091c9002d00be017800500a6006400388e11325014e00c8711134d00be054802e80971d0c017c019134d008e00c800700620104733401980321764011401980621d1400392610bb2006400a4023804600c400389cb0afa015c00a40238062002401185d90009008e02581610e8a00bc25684b30c7a19142588007004624241ca902101da108c39e404ba4c2129c2ec8167002a483c03f863701622682023c63f0c8a42e403484fe8043012c03d8d6d03ca38d200ec0a309e61ea2009c40908020012007c0510aea1d14371400983da08240034005803a108c00e842b001e00844a380050186011c004891923de22b2004c00501860074215802127a60054214800f247206c40038009036643bc865805900a6004c043840480b348240304009801e16740034005803a0084007800700120b6402380050931011e01092d90039002600e802125b2481c007801d0852008486581b1095a251c1cb8009028a4c1c2029195010d00260078021128e3e0c00e84290856432c023800727a633dc0fc80051c8e370c09e8d031c8a2464184833b01f60b9c16a8e431b4e002491b4047a7a6001c24c91ef020e01741238039820a006c00fc59f15c9007600e800f004248e40d88015000e00e406180472412007c19687af00c216740d9401f802a003c0038021003a00e402382132412251c2168f9f18ea33cc02c81b900b6377400f81cb0871007e00382ef003e47242734059808e003c00a8021003a00e40618947119623b2023c01d001e008400a80070072167c0de4039928e001c03193e500ce4724093834e803b1084037806b00b204240078021247206c44a38015000e01cc2ba8577003a1b9402393e500ce04cc21c80fb019e107c71a80491bca3a9421086e5055e3ad4139803905ce37dc0408572808f016400a842100de0074372800f000e00840398109055e337c04182ed1b123a9468f8de5008e023c20f8eb502ea09cc3c687990125020e0f28d5b038a339200ec00f000e108400e80c500b2337c01081b1002a01bc03985770aea01ac08482af2472251c0fd81e70096336c82c808d01060e2c1c9849b12820c943f990450127056c05c4083800e012c096883f03ce07ec6ae8421018a107c02a81ef1c6e23b41b0813b0e2e36443318ca705be1d9c4a6401d801e001c0f3802100ce1084007800719e601bc02c82ed27ca04cc0d8801500e615dc2ba806b021248e44a381f91a0203ec0418e37032e0154390801c81070abc71d817b010238fc34b84831c7237dc42782e71a121fd2040c71f00aa4824041868f196101ce83d806d03f2019c6fa406fa4a20082035c41f001e008403593e500de003c01080af021206c44a38117095a0542037c09f01ca0204043406b80de00540078007042601aa037c0af0212003c010894720b2062c0a8406d881e41ea035c04b01fd01660078021128e472433f80ab000e10e4025c07b03ce07ec6b24021801e001c010804b191e472439e404b80960084007873d000d012e00a8021009626840078057000d012e00780211f1207b40034021801e00c200cc73d000e472402b89a0801f004400a4001800205f2005c11f063604c2003c00f00162ad4007800b003200844d5800680430524005800f00320a1c537865323aa22dc422882711721fb445886ed07362a4c149805900962b341d986fb1202241439c8571158214cc9828fd12236066c1a5834902722b546f080f1114e08b42ca84fd00420b0421880930941012e007800b0032037453e871307660e6c1a686fb02920a1c53780590ca602f456487450dc62b0455a806b0a62156c37688b9116e3c543f6882702723f446f0843f045a01f40a04019801e002c5608a8b0292012c54991fb14de229c7b288b7104e0062025c1490096003c0058a8b07de1bbc0369446809703c4007800b15160d1c56088a70016003c56a8a8b0292012c55a406d916e209c4538ac100331d4c55a400fa412481c080800f0b2a2ae2007c0af240e04043b6800f026e0522005c149001601bc2cb93f900da1b243a280190ec2) (ReplayFast.packedGroup 5 0xd3437d86e30a7a0482010c00500220004003401f85ce17b200dc821001a004c00a801106be0d342f680451dfa006c11f820900760e5c38981a31d8e0df449a8261031e01fc7ec401b802a498410180b6801b173c93083828003074c00b800d03a6000421490cb084600f2000c00d05ca02a402a81d30e8e003400a839b00424724000843923f600ac00d839724564944065803714461b9406780fb04e63a9471a899500924a3200dc1d30e8e003400a839b004247240008f9f083e153a006c00d084647ec0e9839b001a060421488f724564f4c0a2842b000202a401c400d83a600341ef812d1ec60aac01a800123f6007c7e58fe900ca0054930854e801b006c0e9801f001a0e6c8fd80010152498401481d31bee45ec00a80831bca41ec28580b10b3a167c2b1819116722be41fe80ea8053498400091fb22f6005483d80a9014a02c200fc1d300024a7c027401b801a074c000801524c2006c014811080370a9409680a90e8e02c400d86610059006e02a80e6801b003409681d30002108c3a39261003606bc39a91fb003e45ec027401f802a108c386800120f61bcc270401b802a06ac04c804120f500368fd81d30736220491583bb06aa000405490931f12006c023842b028a041400f4001801a0004003400d8d8a0052000c053001a00840e980010ad647ec0298033008f012c63a803f805610b2006c0010ad605cc0008f630c723f2c01981d30e8e170c02980a900ee15ac6fb80ad213603bc1ef91fb0736015c0e9926d008e079c0fc800d19e600fc7158e2d080e0cac25e84de8003014c01980a90e8e0ffc0058015000e01641ed8001009a00849369091213601fc7d180c700aa0454058404d8016498402c8015000e014c02680a9000201543a3800b24c2016400a83db000e47ec029803300b6429c03f948100da15dc0a6816902a1016e094807f214d000602c81930016001c00a83e900660b94078805b01563d84000864b0ea222ec3e28213039d016e440874700160b949308059025a1c341ed8007002a0d5402980330152017438f872704fe2344030806d00c6016c2ba85e12205018e003850100da15d42a340618e1a0b9446b80be80bb0eec3a3870d06aa002c172873523b61eda02dc0b109a200b202cc00b002d015e5d28a070859014e21183df0066014c03c801510860042029c4230ad610a4865803d0302429a005c3ff0015012e63a90a7028610b2019cf590846434c01991fb203e012c02b815f017e01040294057809602a402a901f1eb20054019800721a60b942118f89009b02fc7b0804100d9012e3a38033066a012c38683550f6d012e025804d01c6)) (q (ReplayFast.packedGroup 4 0x10436d8055001a3bf4269820d0416368c012809927ae006c1ca8184801b038c02084a706be108420f84230032003c173817702a6057406b807510e20434235843d099a346c4108025001a17b2007c0190236038c005841f0846004c00780db01a2008c677820b24c21bd2007c421083e108c00740198842107c21180eb01ce003e68d801b004900260018011069a108c009805f00123f741a6805f02ca0efc83786fb0016107c21182a9126a21f4060866100e215a45d581030b8e0364045857517d900263a2827d24c201046448ef9194245ec77440038016108421180090006003c3b680110162006443e85ac8033004405880191fba33440878c7d01fa32e200ccbed0415003e0058009000600441a686fb03a6108c02a820b23ce1c4490391a1004e003c39890650779000e008801900a2000c04f81b7036a04d40cc40198db6015443e80328013002c20f8011069a108421180f1005a4b3c00f8009072e080c0b28147034e12c432284b3006a0634115801d01d20df400c40098012080c0b28395028e12cc014400981e2108c11f80090db200dc0588f6719de1f5c4ac403784b200ce05885ac803f4b3c1af80511f6e000c04f81b7036a049c2fa8cf5093a007c01d402d88463dec10580130ace453476380b1063a010c50740298e8a) (q (ReplayFast.packedGroup 3 0x240038001000a0ecc39285f3001600140038017005e251c09393e524c23f742ba8f168017015401f4009800600441d9842d0056182400488bd00a900267a4893d11c9000e001800900161c4438680548017000c0048713000e004c1f480af01e2002c0c784648017001c00b81930b3e166408581d116162bc4a1e8f508013001c0008005084600bc00b8947069a1bec20f8d9b11663ef493085750061000e001800900161d0c3a2827d014a265a005c0090022002c36d8054801700242b3800b0006004400980af0232265c2118ffd0026060c2d6815d001d002e20f800b0012159c0018011069a1bec21084230026) (ReplayFast.packedGroup 2 0x150006008437d83b30e4a1824000842b000a01e410d809d23b20e5c49d8055044218b40c380df02de048c0bf930b2375001601080030e4a49848ec80210002000c3929261128617cc1cd80171f060d4421583b300aa056431640018006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30063 : (runProg 6 (evenMask 217) (s30063,get4 s30063 0) p30063).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2733 := (m.upC 52 0 [60, 36] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4519 := (m.poolC true [38, 42] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6013 := (m.poolC false [5, 45] [48] 0 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 43] [48] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  intro h46 h47 h48 h64 h78 h91 h95 h96 h106 h107 h112 h114 h128
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u111 := (R u47 Z2401 47)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s30063 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3582,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z736,(R Z4785 u78 78),Z736,Z736⟩,⟨(R u96 Z1528 96),(R Z5721 u107 107),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u114 Z2695 114),(R Z7114 u46 46),(R u114 Z2695 114),(R u114 Z2695 114)⟩⟩,⟨⟨(R u68 Z169 68),Z3806,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u68 Z1008 68),Z4940,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1837 4),(R Z6133 u95 95),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2834 117),Z7356,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z352 4),Z4117,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1161,(R Z5157 u107 107),Z1161,Z1161⟩,⟨(R Z2025 u111 111),Z6749,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u57 Z3001 57),(R (R Z7601 u46 46) u95 95),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4534,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1336,(R Z5387 u107 107),Z1336,Z1336⟩,⟨(R Z2347 u111 111),Z6933,(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3635,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z840 65),(R Z4825 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u128 (R u96 Z1647 96) 128),(R (R Z5753 u106 106) u107 107),(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨(R u53 Z2725 53),(R Z7163 u46 46),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3858,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u117 Z1059 117),Z5004,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1893,(R Z6336 u46 46),Z1893,Z1893⟩,⟨Z2891,Z7411,Z2891,Z2891⟩⟩,⟨⟨(R u1 Z395 1),Z4198,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1195,Z5206,Z1195,Z1195⟩,⟨Z2068,Z6787,Z2068,Z2068⟩,⟨(R u128 Z3084 128),(R Z7688 u95 95),(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩,⟨⟨Z637,(R Z4602 u107 107),Z637,Z637⟩,⟨(R (R u91 Z1393 91) u95 95),Z5541,(R (R u91 Z1393 91) u95 95),(R (R u91 Z1393 91) u95 95)⟩,⟨(R u47 Z2412 47),(R Z6973 u95 95),(R u47 Z2412 47),(R u47 Z2412 47)⟩,Z3385⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3684,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u114 Z903 114),(R (R Z4865 u78 78) u106 106),(R u114 Z903 114),(R u114 Z903 114)⟩,⟨Z1723,(R Z5788 u106 106),Z1723,Z1723⟩,⟨(R u117 Z2749 117),Z7204,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z270,Z3881,Z270,Z270⟩,⟨Z1101,(R Z5028 u107 107),Z1101,Z1101⟩,⟨(R Z1948 u46 46),Z6541,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u57 Z2920 57),Z7447,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z461,(R Z4278 u107 107),Z461,Z461⟩,⟨(R u96 Z1228 96),(R Z5277 u107 107),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R (R Z2131 u106 106) u107 107),Z6842,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7797,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z658,Z4648,Z658,Z658⟩,⟨(R u96 Z1431 96),Z5584,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u114 Z2599 114),Z7042,(R u114 Z2599 114),(R u114 Z2599 114)⟩,Z3452⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3759,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z966,(R Z4901 u78 78),Z966,Z966⟩,⟨Z1797,Z5831,Z1797,Z1797⟩,⟨(R u117 (R u114 Z2785 114) 117),Z7299,(R u117 (R u114 Z2785 114) 117),(R u117 (R u114 Z2785 114) 117)⟩⟩,⟨⟨Z323,(R Z4032 u78 78),Z323,Z323⟩,⟨Z1126,(R Z5079 u107 107),Z1126,Z1126⟩,⟨Z1974,Z6720,Z1974,Z1974⟩,⟨(R u121 Z2944 121),Z7481,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u91 Z522 91),Z4418,(R u91 Z522 91),(R u91 Z522 91)⟩,⟨Z1289,Z5339,Z1289,Z1289⟩,⟨(R u48 Z2254 48),(R Z6897 u46 46),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3211⟩,⟨⟨(R u47 Z712 47),(R Z4752 u78 78),(R u47 Z712 47),(R u47 Z712 47)⟩,⟨(R Z1496 u95 95),(R Z5678 u107 107),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2646,Z7071,Z2646,Z2646⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3587,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R Z754 u95 95) u111 111),(R (R Z4790 u78 78) u107 107),(R (R Z754 u95 95) u111 111),(R (R Z754 u95 95) u111 111)⟩,⟨(R u96 Z1537 96),Z5728,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2701,(R Z7124 u46 46),Z2701,Z2701⟩⟩,⟨⟨(R u68 Z173 68),Z3827,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u68 Z1015 68),Z4950,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1853 68),(R Z6156 u46 46),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2844 117),(R (R Z7366 u46 46) u95 95),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z366 68),Z4122,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1174,(R Z5163 u107 107),Z1174,Z1174⟩,⟨(R Z2029 u111 111),Z6764,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u57 Z3013 57),Z7644,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4552,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1340,Z5411,Z1340,Z1340⟩,⟨(R (R Z2398 u78 78) u112 112),(R Z6937 u95 95),(R (R Z2398 u78 78) u112 112),(R (R Z2398 u78 78) u112 112)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3642,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z854 65),(R Z4847 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u128 (R u96 Z1651 96) 128),(R (R Z5759 u106 106) u107 107),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R u53 Z2731 53),(R Z7184 u46 46),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z225,Z3862,Z225,Z225⟩,⟨(R u117 Z1067 117),Z5010,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1907 117),Z6381,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u128 Z2899 128),Z7424,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4218 u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1207 u32 32),Z5233,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2079,Z6800,Z2079,Z2079⟩,⟨(R u128 Z3090 128),(R Z7700 u95 95),(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩,⟨⟨Z644,(R Z4612 u107 107),Z644,Z644⟩,⟨(R (R Z1416 u27 27) u32 32),(R Z5551 u107 107),(R (R Z1416 u27 27) u32 32),(R (R Z1416 u27 27) u32 32)⟩,⟨(R u47 Z2418 47),(R Z6992 u95 95),(R u47 Z2418 47),(R u47 Z2418 47)⟩,Z3412⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3713,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z917,(R (R Z4871 u78 78) u107 107),Z917,Z917⟩,⟨(R Z1738 u50 50),(R Z5794 u107 107),(R Z1738 u50 50),(R Z1738 u50 50)⟩,⟨Z2753,(R Z7239 u95 95),Z2753,Z2753⟩⟩,⟨⟨(R Z279 u78 78),(R Z3974 u78 78),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1108,Z5035,Z1108,Z1108⟩,⟨Z1954,(R Z6556 u46 46),Z1954,Z1954⟩,⟨(R u57 Z2927 57),(R Z7454 u95 95),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z487 u78 78),Z4302,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u57 Z1253 57),(R Z5283 u107 107),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2159 u46 46),(R (R Z6852 u46 46) u95 95),(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3158⟩,⟨⟨Z666,Z4705,Z666,Z666⟩,⟨Z1447,(R Z5654 u107 107),Z1447,Z1447⟩,⟨(R u114 Z2606 114),(R Z7049 u46 46),(R u114 Z2606 114),(R u114 Z2606 114)⟩,Z3469⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3763,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u4 Z978 4),Z4907,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1815 u107 107),Z5867,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u117 Z2789 117),(R Z7303 u46 46),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z330,(R Z4042 u78 78),Z330,Z330⟩,⟨Z1130,Z5112,Z1130,Z1130⟩,⟨Z1984,Z6725,Z1984,Z1984⟩,⟨(R u57 Z2949 57),Z7506,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z546,(R Z4480 u107 107),Z546,Z546⟩,⟨Z1300,(R Z5364 u107 107),Z1300,Z1300⟩,⟨(R (R (R Z2290 u106 106) u107 107) u112 112),Z6906,(R (R (R Z2290 u106 106) u107 107) u112 112),(R (R (R Z2290 u106 106) u107 107) u112 112)⟩,(R (R Z3263 u95 95) u111 111)⟩,⟨⟨Z716,(R Z4763 u78 78),Z716,Z716⟩,⟨Z1500,Z5704,Z1500,Z1500⟩,⟨(R Z2660 u113 113),Z7077,(R Z2660 u113 113),(R Z2660 u113 113)⟩,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3594,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z758,(R Z4798 u78 78),Z758,Z758⟩,⟨(R Z1551 u78 78),Z5743,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u114 Z2706 114),(R Z7133 u46 46),(R u114 Z2706 114),(R u114 Z2706 114)⟩⟩,⟨⟨(R u1 Z180 1),Z3831,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u53 Z1027 53),Z4977,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1860 68),Z6253,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2848 117),(R Z7384 u46 46),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u68 Z373 68),Z4146,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1179 u95 95),Z5186,(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R u48 Z2038 48),Z6772,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7648 u46 46),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4574 u106 106),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u91 Z1377 91),Z5417,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u48 (R u47 Z2404 47) 48),Z6944,(R u48 (R u47 Z2404 47) 48),(R u48 (R u47 Z2404 47) 48)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3651,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z885,(R Z4851 u78 78),Z885,Z885⟩,⟨(R u1 Z1666 1),(R Z5765 u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u53 Z2736 53),Z7191,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z243,Z3873,Z243,Z243⟩,⟨Z1079,(R Z5018 u106 106),Z1079,Z1079⟩,⟨(R u117 Z1914 117),(R Z6457 u95 95),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u128 Z2903 128),(R Z7430 u46 46),(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R u65 Z428 65),Z4238,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1212,(R Z5259 u107 107),Z1212,Z1212⟩,⟨Z2083,(R Z6820 u95 95),Z2083,Z2083⟩,⟨(R u128 Z3096 128),(R (R Z7737 u46 46) u95 95),(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩,⟨⟨(R Z648 u78 78),(R Z4618 u107 107),(R Z648 u78 78),(R Z648 u78 78)⟩,⟨(R Z1420 u32 32),(R Z5557 u107 107),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u48 (R u47 Z2459 47) 48),(R (R Z7005 u46 46) u95 95),(R u48 (R u47 Z2459 47) 48),(R u48 (R u47 Z2459 47) 48)⟩,Z3420⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3729,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z942 u27 27),(R (R Z4875 u78 78) u107 107),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R Z1760 u106 106),(R Z5809 u107 107),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u53 Z2761 53),Z7251,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z302,(R Z3986 u78 78),Z302,Z302⟩,⟨Z1115,Z5053,Z1115,Z1115⟩,⟨Z1964,(R (R Z6588 u46 46) u95 95),Z1964,Z1964⟩,⟨(R u121 Z2931 121),(R Z7459 u95 95),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4378,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u121 Z1270 121),Z5309,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u47 Z2194 47),(R Z6874 u46 46),(R u47 Z2194 47),(R u47 Z2194 47)⟩,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨(R Z677 u46 46),Z4720,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1470,(R Z5668 u106 106),Z1470,Z1470⟩,⟨(R u114 (R Z2610 u113 113) 114),(R Z7059 u95 95),(R u114 (R Z2610 u113 113) 114),(R u114 (R Z2610 u113 113) 114)⟩,Z3488⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3787,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u4 Z986 4),Z4923,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1822 4),Z5914,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2809 53),(R Z7328 u46 46),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z335 4),Z4050,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1135,Z5135,Z1135,Z1135⟩,⟨Z2004,Z6733,Z2004,Z2004⟩,⟨(R u57 Z2956 57),(R Z7522 u95 95),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4510,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1311,Z5371,Z1311,Z1311⟩,⟨Z2295,(R Z6913 u46 46),Z2295,Z2295⟩,(R u128 Z3301 128)⟩,⟨⟨(R u47 Z720 47),(R Z4772 u78 78),(R u47 Z720 47),(R u47 Z720 47)⟩,⟨Z1508,(R Z5709 u106 106),Z1508,Z1508⟩,⟨Z2671,Z7089,Z2671,Z2671⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3613,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u96 Z790 96),(R (R Z4817 u78 78) u107 107),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1573,Z5749,Z1573,Z1573⟩,⟨(R u53 Z2721 53),(R Z7143 u95 95),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z206 65),Z3837,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u53 Z1043 53),Z4999,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1871,(R Z6280 u46 46),Z1871,Z1871⟩,⟨(R Z2880 u64 64),Z7400,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z384,Z4174,Z384,Z384⟩,⟨Z1183,Z5192,Z1183,Z1183⟩,⟨Z2059,Z6780,Z2059,Z2059⟩,⟨(R Z3073 u64 64),Z7662,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z609,(R Z4588 u106 106),Z609,Z609⟩,⟨(R (R u91 Z1389 91) u95 95),Z5537,(R (R u91 Z1389 91) u95 95),(R (R u91 Z1389 91) u95 95)⟩,⟨(R u48 (R u47 Z2408 47) 48),Z6964,(R u48 (R u47 Z2408 47) 48),(R u48 (R u47 Z2408 47) 48)⟩,Z3375⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3674,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z895,(R Z4857 u78 78),Z895,Z895⟩,⟨(R u65 Z1700 65),(R Z5783 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2741 117),Z7196,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z251,Z3877,Z251,Z251⟩,⟨Z1093,(R Z5024 u107 107),Z1093,Z1093⟩,⟨Z1931,(R Z6480 u46 46),Z1931,Z1931⟩,⟨(R u57 Z2914 57),Z7439,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z440,Z4258,Z440,Z440⟩,⟨(R u96 Z1219 96),Z5267,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u57 Z2093 57),Z6829,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7759 u46 46),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z653,Z4634,Z653,Z653⟩,⟨(R u96 (R u91 Z1426 91) 96),Z5565,(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨(R (R u48 (R Z2480 u46 46) 48) u64 64),Z7022,(R (R u48 (R Z2480 u46 46) 48) u64 64),(R (R u48 (R Z2480 u46 46) 48) u64 64)⟩,Z3427⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3737,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u91 Z954 91),(R Z4896 u78 78),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1788,(R Z5813 u107 107),Z1788,Z1788⟩,⟨(R u117 Z2781 117),(R (R Z7261 u46 46) u95 95),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z315,(R Z4002 u78 78),Z315,Z315⟩,⟨Z1121,(R Z5063 u106 106),Z1121,Z1121⟩,⟨Z1969,Z6713,Z1969,Z1969⟩,⟨(R u121 Z2937 121),Z7474,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z517 u27 27),(R Z4387 u107 107),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5329,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2213,Z6890,Z2213,Z2213⟩,(R u128 Z3198 128)⟩,⟨⟨Z708,Z4730,Z708,Z708⟩,⟨Z1479,(R Z5672 u107 107),Z1479,Z1479⟩,⟨Z2634,(R Z7064 u46 46),Z2634,Z2634⟩,Z3495⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3799,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u68 Z999 68),Z4932,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1831 4),Z6061,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2820 53),Z7343,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4086 u107 107),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1146,Z5147,Z1146,Z1146⟩,⟨Z2013,(R Z6739 u95 95),Z2013,Z2013⟩,⟨(R u121 Z2979 121),Z7552,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4518 u107 107),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1328,(R Z5381 u106 106),Z1328,Z1328⟩,⟨(R Z2342 u111 111),Z6920,(R Z2342 u111 111),(R Z2342 u111 111)⟩,(R u128 (R Z3311 u112 112) 128)⟩,⟨⟨(R u47 Z724 47),(R Z4780 u78 78),(R u47 Z724 47),(R u47 Z724 47)⟩,⟨Z1518,(R Z5715 u106 106),Z1518,Z1518⟩,⟨(R Z2690 u50 50),Z7108,(R Z2690 u50 50),(R Z2690 u50 50)⟩,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3583,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z742,(R Z4787 u78 78),Z742,Z742⟩,⟨(R u96 Z1530 96),(R Z5722 u107 107),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u114 Z2696 114),(R Z7119 u95 95),(R u114 Z2696 114),(R u114 Z2696 114)⟩⟩,⟨⟨(R u68 Z170 68),Z3809,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u68 Z1010 68),Z4941,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1838 4),Z6145,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2835 117),Z7357,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u4 Z353 4),Z4118,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1162,(R Z5160 u107 107),Z1162,Z1162⟩,⟨Z2026,Z6754,Z2026,Z2026⟩,⟨(R u57 Z3002 57),Z7633,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4538,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1337,(R Z5388 u107 107),Z1337,Z1337⟩,⟨Z2382,Z6934,Z2382,Z2382⟩,Z3331⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3637,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u65 Z843 65),(R Z4838 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u128 (R u96 Z1648 96) 128),(R (R Z5756 u106 106) u107 107),(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨(R u53 Z2726 53),Z7173,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3859,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u117 Z1062 117),Z5007,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1900 117),Z6361,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u128 Z2893 128),Z7412,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u1 Z398 1),Z4206,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1198,Z5224,Z1198,Z1198⟩,⟨Z2072,Z6788,Z2072,Z2072⟩,⟨Z3086,Z7691,Z3086,Z3086⟩⟩,⟨⟨Z638,(R Z4606 u107 107),Z638,Z638⟩,⟨Z1394,(R (R Z5542 u106 106) u107 107),Z1394,Z1394⟩,⟨(R u47 Z2413 47),Z6976,(R u47 Z2413 47),(R u47 Z2413 47)⟩,Z3386⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3707,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u114 Z905 114),(R (R Z4866 u78 78) u106 106),(R u114 Z905 114),(R u114 Z905 114)⟩,⟨Z1734,(R Z5791 u107 107),Z1734,Z1734⟩,⟨(R u117 Z2750 117),Z7205,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R Z275 u78 78),Z3882,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1103,Z5032,Z1103,Z1103⟩,⟨(R Z1949 u46 46),Z6545,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u57 Z2921 57),Z7448,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z462,(R Z4280 u107 107),Z462,Z462⟩,⟨Z1231,(R Z5280 u107 107),Z1231,Z1231⟩,⟨Z2151,Z6843,Z2151,Z2151⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7818,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z660,Z4693,Z660,Z660⟩,⟨(R u96 Z1433 96),Z5585,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u114 Z2600 114),Z7043,(R u114 Z2600 114),(R u114 Z2600 114)⟩,Z3454⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3760,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z970,(R Z4902 u78 78),Z970,Z970⟩,⟨Z1803,Z5834,Z1803,Z1803⟩,⟨(R u117 (R u114 Z2786 114) 117),Z7300,(R u117 (R u114 Z2786 114) 117),(R u117 (R u114 Z2786 114) 117)⟩⟩,⟨⟨Z327,(R Z4034 u78 78),Z327,Z327⟩,⟨Z1127,Z5086,Z1127,Z1127⟩,⟨Z1975,Z6721,Z1975,Z1975⟩,⟨(R u121 (R Z2945 u113 113) 121),Z7501,(R u121 (R Z2945 u113 113) 121),(R u121 (R Z2945 u113 113) 121)⟩⟩,⟨⟨(R u91 Z525 91),Z4470,(R u91 Z525 91),(R u91 Z525 91)⟩,⟨Z1291,(R Z5354 u107 107),Z1291,Z1291⟩,⟨(R u48 Z2259 48),Z6901,(R u48 Z2259 48),(R u48 Z2259 48)⟩,(R u47 Z3230 47)⟩,⟨⟨Z713,(R Z4754 u78 78),Z713,Z713⟩,⟨(R Z1497 u95 95),(R Z5679 u107 107),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2647,Z7072,Z2647,Z2647⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3589,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z755 u95 95) u111 111),(R Z4795 u78 78),(R (R Z755 u95 95) u111 111),(R (R Z755 u95 95) u111 111)⟩,⟨(R u96 Z1539 96),Z5729,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u114 Z2703 114),(R Z7128 u95 95),(R u114 Z2703 114),(R u114 Z2703 114)⟩⟩,⟨⟨(R u68 Z174 68),Z3828,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u68 Z1016 68),Z4951,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1854 68),Z6193,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2845 117),(R Z7373 u46 46),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z367 68),Z4126,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1176 u95 95),(R Z5164 u107 107),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z2030,Z6767,Z2030,Z2030⟩,⟨(R u121 Z3027 121),Z7645,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4554 u106 106) u107 107),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u91 Z1370 91),Z5413,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R (R (R Z2400 u78 78) u106 106) u112 112),Z6940,(R (R (R Z2400 u78 78) u106 106) u112 112),(R (R (R Z2400 u78 78) u106 106) u112 112)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3644,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z859 u113 113),(R Z4848 u78 78),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R (R Z5760 u106 106) u107 107),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R u53 Z2732 53),Z7188,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z228,Z3863,Z228,Z228⟩,⟨(R u117 Z1069 117),Z5011,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1909 117),Z6409,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u128 Z2900 128),(R Z7425 u95 95),(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4220 u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1208 u32 32),Z5234,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R Z2080 u112 112),(R Z6802 u46 46),(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨Z3092,Z7718,Z3092,Z3092⟩⟩,⟨⟨Z645,(R Z4614 u107 107),Z645,Z645⟩,⟨(R (R Z1417 u27 27) u32 32),(R Z5554 u107 107),(R (R Z1417 u27 27) u32 32),(R (R Z1417 u27 27) u32 32)⟩,⟨(R u47 Z2419 47),Z6995,(R u47 Z2419 47),(R u47 Z2419 47)⟩,Z3413⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3716,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z938 u27 27),(R (R Z4872 u78 78) u107 107),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1739,(R Z5795 u107 107),Z1739,Z1739⟩,⟨(R u53 Z2755 53),(R Z7248 u95 95),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R Z280 u78 78),(R Z3980 u78 78),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1110,Z5049,Z1110,Z1110⟩,⟨Z1959,Z6561,Z1959,Z1959⟩,⟨(R u57 Z2928 57),(R Z7455 u95 95),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4310,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u57 Z1254 57),(R Z5284 u107 107),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2161 u46 46),(R Z6854 u95 95),(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨Z669,Z4706,Z669,Z669⟩,⟨Z1450,Z5662,Z1450,Z1450⟩,⟨(R u114 (R Z2607 u113 113) 114),Z7053,(R u114 (R Z2607 u113 113) 114),(R u114 (R Z2607 u113 113) 114)⟩,Z3470⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3764,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u4 Z980 4),(R Z4912 u107 107),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1816 u107 107),Z5870,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2806,(R Z7316 u46 46),Z2806,Z2806⟩⟩,⟨⟨Z332,(R Z4044 u78 78),Z332,Z332⟩,⟨Z1131,Z5113,Z1131,Z1131⟩,⟨(R u47 Z1986 47),Z6726,(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u57 Z2950 57),(R Z7513 u95 95),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4493,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1302,Z5368,Z1302,Z1302⟩,⟨(R (R (R Z2291 u106 106) u107 107) u112 112),Z6907,(R (R (R Z2291 u106 106) u107 107) u112 112),(R (R (R Z2291 u106 106) u107 107) u112 112)⟩,(R u128 (R u96 Z3294 96) 128)⟩,⟨⟨Z717,(R Z4765 u78 78),Z717,Z717⟩,⟨Z1505,Z5706,Z1505,Z1505⟩,⟨(R Z2661 u113 113),(R Z7078 u46 46),(R Z2661 u113 113),(R Z2661 u113 113)⟩,Z3530⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3595,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u48 Z762 48),(R Z4814 u78 78),(R u48 Z762 48),(R u48 Z762 48)⟩,⟨Z1567,Z5745,Z1567,Z1567⟩,⟨(R u114 Z2707 114),(R Z7139 u95 95),(R u114 Z2707 114),(R u114 Z2707 114)⟩⟩,⟨⟨(R u1 Z182 1),Z3832,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R u53 Z1032 53),Z4978,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1862 68),Z6256,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2857,(R Z7388 u46 46),Z2857,Z2857⟩⟩,⟨⟨(R u68 Z377 68),(R Z4150 u106 106),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1180 u95 95),Z5189,(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R u48 Z2044 48),Z6773,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7650,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z599,(R Z4578 u106 106),Z599,Z599⟩,⟨(R u91 Z1381 91),(R Z5523 u107 107),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u48 (R u47 Z2405 47) 48),Z6953,(R u48 (R u47 Z2405 47) 48),(R u48 (R u47 Z2405 47) 48)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3665,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z887 u50 50),(R Z4854 u78 78),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R u65 Z1689 65),(R Z5766 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2737 117),Z7192,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z248,Z3874,Z248,Z248⟩,⟨Z1087,(R Z5019 u106 106),Z1087,Z1087⟩,⟨(R u117 Z1917 117),Z6469,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2904,Z7434,Z2904,Z2904⟩⟩,⟨⟨(R u65 Z430 65),Z4242,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u96 Z1213 96),Z5263,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u57 Z2086 57),Z6823,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u128 Z3097 128),Z7749,(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩,⟨⟨(R Z649 u78 78),(R Z4619 u107 107),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R u96 (R u91 Z1421 91) 96),(R Z5558 u107 107),(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨(R u48 (R u47 Z2461 47) 48),Z7009,(R u48 (R u47 Z2461 47) 48),(R u48 (R u47 Z2461 47) 48)⟩,Z3422⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3730,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z943 u27 27),(R Z4880 u78 78),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1765,(R Z5810 u107 107),Z1765,Z1765⟩,⟨(R u53 Z2762 53),Z7252,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z303,(R Z3988 u78 78),Z303,Z303⟩,⟨Z1118,Z5054,Z1118,Z1118⟩,⟨Z1965,(R Z6660 u46 46),Z1965,Z1965⟩,⟨(R u121 Z2933 121),(R Z7464 u46 46),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z493,(R Z4382 u106 106),Z493,Z493⟩,⟨(R u121 Z1271 121),Z5310,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u47 Z2196 47),Z6884,(R u47 Z2196 47),(R u47 Z2196 47)⟩,(R Z3183 u46 46)⟩,⟨⟨Z705,Z4722,Z705,Z705⟩,⟨Z1471,(R Z5669 u106 106),Z1471,Z1471⟩,⟨(R u114 (R Z2611 u113 113) 114),Z7061,(R u114 (R Z2611 u113 113) 114),(R u114 (R Z2611 u113 113) 114)⟩,Z3489⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3789,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u4 Z987 4),Z4925,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1825 4),Z5989,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2810 53),Z7333,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z339 4),Z4058,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1137,Z5136,Z1137,Z1137⟩,⟨Z2007,Z6735,Z2007,Z2007⟩,⟨(R u121 (R u114 Z2974 114) 121),Z7525,(R u121 (R u114 Z2974 114) 121),(R u121 (R u114 Z2974 114) 121)⟩⟩,⟨⟨(R u4 Z557 4),Z4512,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1313,Z5372,Z1313,Z1313⟩,⟨(R Z2320 u46 46),Z6915,(R Z2320 u46 46),(R Z2320 u46 46)⟩,(R u128 (R u96 Z3303 96) 128)⟩,⟨⟨(R u47 Z721 47),(R Z4773 u78 78),(R u47 Z721 47),(R u47 Z721 47)⟩,⟨Z1509,(R Z5712 u106 106),Z1509,Z1509⟩,⟨Z2672,(R Z7091 u46 46),Z2672,Z2672⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3620,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u96 Z792 96),(R Z4822 u78 78),(R u96 Z792 96),(R u96 Z792 96)⟩,⟨(R (R Z1578 u27 27) u32 32),Z5750,(R (R Z1578 u27 27) u32 32),(R (R Z1578 u27 27) u32 32)⟩,⟨(R u53 Z2722 53),(R Z7148 u46 46),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z207 65),Z3840,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u117 Z1053 117),Z5001,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u53 Z1874 53),Z6309,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R Z2881 u64 64),Z7401,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z387,Z4182,Z387,Z387⟩,⟨Z1186,Z5194,Z1186,Z1186⟩,⟨Z2060,Z6781,Z2060,Z2060⟩,⟨(R Z3074 u64 64),Z7673,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z615,(R Z4590 u107 107),Z615,Z615⟩,⟨(R (R u91 Z1390 91) u95 95),Z5538,(R (R u91 Z1390 91) u95 95),(R (R u91 Z1390 91) u95 95)⟩,⟨(R u48 (R u47 Z2409 47) 48),Z6965,(R u48 (R u47 Z2409 47) 48),(R u48 (R u47 Z2409 47) 48)⟩,Z3376⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3675,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u114 Z897 114),(R Z4858 u78 78),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u65 Z1703 65),(R Z5785 u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u117 Z2743 117),Z7197,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z254,Z3878,Z254,Z254⟩,⟨Z1098,(R Z5025 u107 107),Z1098,Z1098⟩,⟨Z1937,Z6493,Z1937,Z1937⟩,⟨(R u57 Z2916 57),(R Z7440 u46 46),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z452,Z4266,Z452,Z452⟩,⟨(R u96 Z1222 96),(R (R Z5268 u106 106) u107 107),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u57 Z2095 57),Z6833,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7782 u95 95),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z654,Z4645,Z654,Z654⟩,⟨(R u96 (R u91 Z1427 91) 96),Z5580,(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7023 u46 46),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3428⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3738,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z956,(R Z4897 u78 78),Z956,Z956⟩,⟨Z1789,(R Z5814 u107 107),Z1789,Z1789⟩,⟨(R u117 Z2782 117),Z7295,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z316,(R (R Z4011 u78 78) u106 106),Z316,Z316⟩,⟨Z1123,(R Z5064 u107 107),Z1123,Z1123⟩,⟨Z1970,Z6716,Z1970,Z1970⟩,⟨(R u121 Z2938 121),(R Z7475 u46 46),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z518 u27 27),(R Z4388 u107 107),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R u121 Z1279 121),(R Z5331 u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u48 Z2243 48),(R Z6892 u95 95),(R u48 Z2243 48),(R u48 Z2243 48)⟩,(R u128 Z3199 128)⟩,⟨⟨(R u47 Z709 47),(R Z4740 u78 78),(R u47 Z709 47),(R u47 Z709 47)⟩,⟨Z1481,(R Z5675 u107 107),Z1481,Z1481⟩,⟨Z2635,Z7068,Z2635,Z2635⟩,Z3498⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3800,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u68 Z1002 68),Z4935,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1833 4),Z6077,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2821 53),(R Z7349 u46 46),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4088 u107 107),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1151,(R (R Z5148 u106 106) u107 107),Z1151,Z1151⟩,⟨Z2016,Z6742,Z2016,Z2016⟩,⟨(R u121 (R u114 Z2981 114) 121),(R Z7553 u46 46),(R u121 (R u114 Z2981 114) 121),(R u121 (R u114 Z2981 114) 121)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4519 u107 107),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1330,(R Z5382 u107 107),Z1330,Z1330⟩,⟨(R Z2344 u111 111),(R Z6923 u95 95),(R Z2344 u111 111),(R Z2344 u111 111)⟩,Z3317⟩,⟨⟨(R u47 Z725 47),(R Z4781 u78 78),(R u47 Z725 47),(R u47 Z725 47)⟩,⟨Z1519,(R Z5716 u106 106),Z1519,Z1519⟩,⟨(R Z2692 u50 50),(R Z7109 u95 95),(R Z2692 u50 50),(R Z2692 u50 50)⟩,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3585,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z752 u95 95),(R Z4788 u78 78),(R Z752 u95 95),(R Z752 u95 95)⟩,⟨Z1531,(R Z5723 u107 107),Z1531,Z1531⟩,⟨Z2699,Z7122,Z2699,Z2699⟩⟩,⟨⟨(R u68 Z171 68),Z3823,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u68 Z1012 68),(R Z4943 u107 107),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1848 68),Z6149,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2836 117),(R Z7358 u46 46),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u68 Z361 68),Z4119,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1165,(R Z5161 u107 107),Z1165,Z1165⟩,⟨(R Z2027 u111 111),(R Z6755 u95 95),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u57 Z3010 57),Z7638,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4546,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1338,(R Z5389 u107 107),Z1338,Z1338⟩,⟨(R (R (R Z2396 u78 78) u106 106) u112 112),Z6935,(R (R (R Z2396 u78 78) u106 106) u112 112),(R (R (R Z2396 u78 78) u106 106) u112 112)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3639,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z845 65),(R (R Z4840 u78 78) u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u96 Z1649 96),(R (R Z5757 u106 106) u107 107),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u53 Z2728 53),Z7178,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3860,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u117 Z1064 117),Z5008,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1903 117),Z6377,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u128 Z2894 128),(R Z7414 u95 95),(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R u65 Z415 65),Z4210,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1203 u32 32),(R Z5225 u106 106),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2077 u112 112),(R Z6789 u46 46),(R Z2077 u112 112),(R Z2077 u112 112)⟩,⟨Z3088,Z7692,Z3088,Z3088⟩⟩,⟨⟨Z640,(R Z4609 u107 107),Z640,Z640⟩,⟨Z1409,(R Z5548 u106 106),Z1409,Z1409⟩,⟨(R u47 Z2415 47),(R Z6978 u46 46),(R u47 Z2415 47),(R u47 Z2415 47)⟩,Z3388⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3710,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u114 Z908 114),(R (R Z4867 u78 78) u106 106),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R Z1735 u50 50),(R Z5792 u107 107),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u117 Z2751 117),Z7228,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z276 u78 78),Z3883,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1105,Z5033,Z1105,Z1105⟩,⟨(R Z1950 u46 46),Z6549,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u57 Z2922 57),(R Z7449 u46 46),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z464,Z4293,Z464,Z464⟩,⟨Z1235,(R Z5281 u107 107),Z1235,Z1235⟩,⟨(R Z2157 u46 46),(R Z6844 u46 46),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7819 u46 46),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z663,Z4697,Z663,Z663⟩,⟨(R u96 Z1438 96),Z5586,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u114 Z2601 114),(R Z7044 u95 95),(R u114 Z2601 114),(R u114 Z2601 114)⟩,Z3456⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3761,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u4 Z973 4),(R Z4903 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1813 u107 107),Z5836,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u117 Z2787 117),Z7301,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z328,(R Z4036 u78 78),Z328,Z328⟩,⟨Z1128,Z5087,Z1128,Z1128⟩,⟨Z1977,(R Z6722 u95 95),Z1977,Z1977⟩,⟨Z2946,Z7502,Z2946,Z2946⟩⟩,⟨⟨(R u91 Z531 91),(R Z4474 u106 106),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1294,Z5360,Z1294,Z1294⟩,⟨Z2266,Z6902,Z2266,Z2266⟩,(R Z3233 u64 64)⟩,⟨⟨(R u47 Z714 47),(R Z4757 u78 78),(R u47 Z714 47),(R u47 Z714 47)⟩,⟨Z1498,Z5684,Z1498,Z1498⟩,⟨Z2648,(R Z7073 u95 95),Z2648,Z2648⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3591,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z756 u95 95) u111 111),(R Z4796 u78 78),(R (R Z756 u95 95) u111 111),(R (R Z756 u95 95) u111 111)⟩,⟨(R u96 Z1541 96),Z5730,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R u114 Z2704 114),Z7131,(R u114 Z2704 114),(R u114 Z2704 114)⟩⟩,⟨⟨Z175,Z3829,Z175,Z175⟩,⟨Z1018,Z4967,Z1018,Z1018⟩,⟨(R u68 Z1857 68),(R Z6220 u46 46),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2846 117),(R Z7379 u46 46),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u68 Z371 68),Z4134,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1177 u95 95),Z5169,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u48 Z2032 48),Z6769,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7646,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4569 u106 106),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u91 Z1375 91),Z5414,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u48 (R u47 Z2402 47) 48),Z6941,(R u48 (R u47 Z2402 47) 48),(R u48 (R u47 Z2402 47) 48)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3647,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z864,(R (R Z4849 u78 78) u106 106),Z864,Z864⟩,⟨(R u96 (R Z1653 u95 95) 96),(R Z5763 u106 106),(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨(R u53 Z2733 53),Z7189,(R u53 Z2733 53),(R u53 Z2733 53)⟩⟩,⟨⟨Z238,Z3866,Z238,Z238⟩,⟨Z1070,(R (R Z5012 u106 106) u107 107),Z1070,Z1070⟩,⟨(R u117 Z1911 117),Z6453,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2901,Z7428,Z2901,Z2901⟩⟩,⟨⟨(R u65 Z424 65),Z4233,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 Z1210 96),(R Z5249 u107 107),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R Z2081 u112 112),(R Z6809 u95 95),(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨Z3094,(R Z7735 u95 95),Z3094,Z3094⟩⟩,⟨⟨(R Z646 u78 78),(R Z4616 u107 107),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R Z1418 u27 27),(R Z5555 u107 107),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R u47 Z2420 47),(R Z6997 u46 46),(R u47 Z2420 47),(R u47 Z2420 47)⟩,Z3417⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3719,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z940,(R (R Z4873 u78 78) u107 107),Z940,Z940⟩,⟨(R u114 Z1744 114),(R Z5807 u107 107),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R u53 Z2756 53),Z7249,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z290,(R Z3982 u78 78),Z290,Z290⟩,⟨Z1113,Z5050,Z1113,Z1113⟩,⟨Z1961,(R Z6577 u95 95),Z1961,Z1961⟩,⟨(R u57 Z2929 57),(R Z7456 u95 95),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z490 u106 106),Z4312,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5289,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R Z2162 u46 46),Z6869,(R Z2162 u46 46),(R Z2162 u46 46)⟩,(R Z3180 u64 64)⟩,⟨⟨(R Z675 u46 46),Z4714,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1459,(R (R Z5663 u106 106) u107 107),Z1459,Z1459⟩,⟨(R u114 (R Z2608 u113 113) 114),Z7056,(R u114 (R Z2608 u113 113) 114),(R u114 (R Z2608 u113 113) 114)⟩,Z3471⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3784,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u4 Z982 4),Z4919,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1817 u107 107),Z5871,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u53 Z2807 53),Z7320,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z333,(R Z4046 u78 78),Z333,Z333⟩,⟨Z1132,Z5114,Z1132,Z1132⟩,⟨(R u47 Z1995 47),(R Z6727 u46 46),(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u57 Z2952 57),Z7516,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4498,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1305,Z5369,Z1305,Z1305⟩,⟨(R (R Z2292 u106 106) u107 107),(R Z6908 u95 95),(R (R Z2292 u106 106) u107 107),(R (R Z2292 u106 106) u107 107)⟩,(R u128 (R u96 Z3297 96) 128)⟩,⟨⟨(R u47 Z718 47),(R Z4766 u78 78),(R u47 Z718 47),(R u47 Z718 47)⟩,⟨Z1506,Z5707,Z1506,Z1506⟩,⟨(R Z2665 u113 113),Z7083,(R Z2665 u113 113),(R Z2665 u113 113)⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3596,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u48 Z773 48),(R Z4815 u78 78),(R u48 Z773 48),(R u48 Z773 48)⟩,⟨Z1568,Z5747,Z1568,Z1568⟩,⟨Z2710,(R Z7140 u95 95),Z2710,Z2710⟩⟩,⟨⟨(R u1 Z186 1),Z3833,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u53 Z1038 53),(R Z4993 u107 107),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1863 68),(R Z6260 u95 95),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2859,Z7398,Z2859,Z2859⟩⟩,⟨⟨(R u68 Z378 68),(R Z4154 u107 107),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1181 u95 95),Z5190,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u48 Z2047 48),Z6774,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3052,(R (R Z7656 u46 46) u95 95),Z3052,Z3052⟩⟩,⟨⟨Z602,(R Z4582 u106 106),Z602,Z602⟩,⟨(R u91 Z1387 91),Z5531,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u48 (R u47 Z2406 47) 48),Z6960,(R u48 (R u47 Z2406 47) 48),(R u48 (R u47 Z2406 47) 48)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3671,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z888 u50 50),(R Z4855 u78 78),(R Z888 u50 50),(R Z888 u50 50)⟩,⟨(R u65 Z1694 65),(R Z5767 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u117 Z2739 117),(R Z7193 u95 95),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z249,Z3875,Z249,Z249⟩,⟨Z1088,(R Z5020 u106 106),Z1088,Z1088⟩,⟨Z1919,Z6471,Z1919,Z1919⟩,⟨(R u128 Z2905 128),(R Z7435 u95 95),(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R u65 Z431 65),Z4246,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 Z1216 96),Z5265,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u57 Z2089 57),Z6824,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3098,Z7754,Z3098,Z3098⟩⟩,⟨⟨(R Z650 u78 78),(R Z4620 u107 107),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u91 Z1424 91),Z5563,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u48 (R u47 Z2463 47) 48),Z7010,(R u48 (R u47 Z2463 47) 48),(R u48 (R u47 Z2463 47) 48)⟩,Z3424⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3733,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u91 Z948 91),(R Z4881 u78 78),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1782,(R Z5811 u107 107),Z1782,Z1782⟩,⟨(R u53 Z2763 53),(R Z7253 u46 46),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z306,(R Z3994 u78 78),Z306,Z306⟩,⟨Z1119,Z5055,Z1119,Z1119⟩,⟨Z1966,(R Z6673 u46 46),Z1966,Z1966⟩,⟨(R u121 Z2934 121),Z7468,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z514 u27 27),(R Z4385 u107 107),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5311,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2198,Z6886,Z2198,Z2198⟩,(R (R Z3184 u46 46) u64 64)⟩,⟨⟨Z706,Z4726,Z706,Z706⟩,⟨Z1472,(R Z5670 u106 106),Z1472,Z1472⟩,⟨Z2613,Z7062,Z2613,Z2613⟩,Z3491⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3793,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u4 Z989 4),(R Z4927 u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1827 4),(R Z6013 u46 46),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2817 53),Z7338,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z340 4),Z4066,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1138,Z5137,Z1138,Z1138⟩,⟨Z2009,Z6736,Z2009,Z2009⟩,⟨(R u121 Z2976 121),(R Z7527 u46 46),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4514 u106 106),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1319,(R (R Z5373 u106 106) u107 107),Z1319,Z1319⟩,⟨Z2328,Z6917,Z2328,Z2328⟩,(R u128 (R u96 Z3305 96) 128)⟩,⟨⟨Z722,(R (R Z4775 u78 78) u107 107),Z722,Z722⟩,⟨Z1510,(R Z5713 u106 106),Z1510,Z1510⟩,⟨Z2673,(R Z7098 u95 95),Z2673,Z2673⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3632,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z806 u78 78) u112 112),(R Z4823 u78 78),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨(R u96 Z1644 96),Z5751,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u53 Z2723 53),Z7152,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3841,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u117 Z1056 117),(R Z5002 u106 106),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u53 Z1877 53),(R Z6316 u95 95),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R Z2883 u64 64),(R Z7402 u95 95),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u1 Z389 1),Z4186,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1189,(R Z5199 u107 107),Z1189,Z1189⟩,⟨Z2062,Z6783,Z2062,Z2062⟩,⟨(R Z3075 u64 64),(R Z7674 u46 46),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z618,(R Z4592 u107 107),Z618,Z618⟩,⟨(R u91 Z1391 91),Z5539,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u48 (R u47 Z2410 47) 48),(R Z6967 u46 46),(R u48 (R u47 Z2410 47) 48),(R u48 (R u47 Z2410 47) 48)⟩,Z3382⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3677,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u114 Z899 114),(R (R (R Z4859 u78 78) u106 106) u107 107),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R Z1706 u113 113),(R Z5786 u106 106),(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨(R u117 Z2744 117),(R Z7198 u46 46),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z257,Z3879,Z257,Z257⟩,⟨Z1099,(R Z5026 u107 107),Z1099,Z1099⟩,⟨(R Z1945 u46 46),(R Z6533 u95 95),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u57 Z2917 57),Z7442,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z453,Z4270,Z453,Z453⟩,⟨(R u96 Z1223 96),(R Z5274 u106 106),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u121 Z2126 121),(R Z6835 u46 46),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7783 u46 46) u95 95),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z655,Z4646,Z655,Z655⟩,⟨(R u91 Z1429 91),Z5582,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7027 u46 46),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3430⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3741,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u91 Z958 91),(R Z4899 u78 78),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1790,(R Z5815 u107 107),Z1790,Z1790⟩,⟨(R u117 Z2783 117),Z7297,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z321,(R (R Z4016 u78 78) u107 107),Z321,Z321⟩,⟨Z1124,Z5070,Z1124,Z1124⟩,⟨Z1971,Z6718,Z1971,Z1971⟩,⟨(R u121 Z2940 121),Z7477,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z519 u27 27),Z4406,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u121 Z1280 121),Z5336,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2245,Z6895,Z2245,Z2245⟩,(R u128 Z3200 128)⟩,⟨⟨Z710,(R (R Z4742 u78 78) u107 107),Z710,Z710⟩,⟨Z1490,(R Z5676 u107 107),Z1490,Z1490⟩,⟨Z2639,Z7069,Z2639,Z2639⟩,Z3500⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3801,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u68 Z1004 68),Z4936,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1834 4),(R Z6088 u46 46),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2822 53),(R Z7353 u95 95),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z347 4),Z4101,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1156,(R Z5154 u106 106),Z1156,Z1156⟩,⟨Z2022,Z6743,Z2022,Z2022⟩,⟨Z2999,Z7568,Z2999,Z2999⟩⟩,⟨⟨(R u4 Z566 4),(R Z4520 u107 107),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1331,(R Z5385 u107 107),Z1331,Z1331⟩,⟨(R Z2345 u111 111),(R Z6928 u46 46),(R Z2345 u111 111),(R Z2345 u111 111)⟩,Z3319⟩,⟨⟨Z732,(R Z4782 u78 78),Z732,Z732⟩,⟨Z1520,(R Z5717 u107 107),Z1520,Z1520⟩,⟨(R u114 Z2693 114),Z7112,(R u114 Z2693 114),(R u114 Z2693 114)⟩,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3586,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z753 u111 111),(R (R Z4789 u78 78) u106 106),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨Z1535,(R Z5724 u107 107),Z1535,Z1535⟩,⟨Z2700,Z7123,Z2700,Z2700⟩⟩,⟨⟨(R u68 Z172 68),Z3826,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u68 Z1013 68),Z4949,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1851 68),(R Z6153 u46 46),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2843 117),Z7360,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z365 68),Z4120,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1167,(R Z5162 u107 107),Z1167,Z1167⟩,⟨(R Z2028 u111 111),(R Z6760 u46 46),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u57 Z3011 57),(R Z7643 u95 95),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z583 68),Z4550,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1339,Z5396,Z1339,Z1339⟩,⟨(R (R (R Z2397 u78 78) u106 106) u112 112),Z6936,(R (R (R Z2397 u78 78) u106 106) u112 112),(R (R (R Z2397 u78 78) u106 106) u112 112)⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3641,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z849 65),(R Z4846 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R (R Z5758 u106 106) u107 107),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R u53 Z2729 53),(R Z7179 u95 95),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3861,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u117 Z1065 117),Z5009,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 Z1905 117),Z6379,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2895,Z7421,Z2895,Z2895⟩⟩,⟨⟨(R u65 Z418 65),(R Z4214 u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1206 u32 32),(R Z5226 u107 107),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R Z2078 u112 112),(R Z6797 u95 95),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u128 Z3089 128),(R Z7693 u46 46),(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨Z641,(R Z4610 u107 107),Z641,Z641⟩,⟨(R (R Z1415 u27 27) u32 32),(R Z5550 u106 106),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R u47 Z2417 47),Z6986,(R u47 Z2417 47),(R u47 Z2417 47)⟩,Z3390⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3712,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z911,(R (R Z4868 u78 78) u107 107),Z911,Z911⟩,⟨(R Z1736 u50 50),(R Z5793 u107 107),(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R u117 (R Z2752 u113 113) 117),Z7238,(R u117 (R Z2752 u113 113) 117),(R u117 (R Z2752 u113 113) 117)⟩⟩,⟨⟨Z277,Z3884,Z277,Z277⟩,⟨Z1107,Z5034,Z1107,Z1107⟩,⟨Z1952,(R Z6553 u46 46),Z1952,Z1952⟩,⟨(R u57 Z2926 57),(R Z7453 u95 95),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z469,Z4298,Z469,Z469⟩,⟨(R u57 Z1242 57),(R Z5282 u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2158 u46 46),(R Z6850 u95 95),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7833 u46 46),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z664,Z4701,Z664,Z664⟩,⟨(R u96 Z1439 96),(R Z5653 u106 106),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u114 Z2602 114),Z7048,(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z3458⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3762,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u4 Z976 4),Z4905,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1814,Z5837,Z1814,Z1814⟩,⟨(R u117 Z2788 117),Z7302,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z329,(R Z4040 u78 78),Z329,Z329⟩,⟨Z1129,(R Z5106 u107 107),Z1129,Z1129⟩,⟨(R u47 Z1982 47),Z6724,(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u57 Z2947 57),(R Z7503 u95 95),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z541 u107 107),(R Z4478 u107 107),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1299,Z5362,Z1299,Z1299⟩,⟨(R (R (R Z2289 u106 106) u107 107) u112 112),Z6904,(R (R (R Z2289 u106 106) u107 107) u112 112),(R (R (R Z2289 u106 106) u107 107) u112 112)⟩,(R u128 Z3242 128)⟩,⟨⟨(R u47 Z715 47),(R (R Z4759 u78 78) u107 107),(R u47 Z715 47),(R u47 Z715 47)⟩,⟨(R Z1499 u95 95),Z5686,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2649,Z7076,Z2649,Z2649⟩,Z3527⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3593,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z757 u95 95) u111 111),(R Z4797 u78 78),(R (R Z757 u95 95) u111 111),(R (R Z757 u95 95) u111 111)⟩,⟨Z1544,Z5731,Z1544,Z1544⟩,⟨(R u114 Z2705 114),Z7132,(R u114 Z2705 114),(R u114 Z2705 114)⟩⟩,⟨⟨(R u1 Z176 1),Z3830,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1023,(R Z4970 u107 107),Z1023,Z1023⟩,⟨(R u68 Z1859 68),Z6236,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2847 117),Z7383,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z372 68),Z4142,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1178,Z5171,Z1178,Z1178⟩,⟨Z2033,(R Z6770 u95 95),Z2033,Z2033⟩,⟨(R u121 Z3036 121),Z7647,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4570 u106 106),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u91 Z1376 91),Z5416,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u48 (R u47 Z2403 47) 48),(R Z6942 u46 46),(R u48 (R u47 Z2403 47) 48),(R u48 (R u47 Z2403 47) 48)⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3649,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z869,(R (R Z4850 u78 78) u107 107),Z869,Z869⟩,⟨(R u1 Z1663 1),(R Z5764 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2735 53),Z7190,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z242,Z3868,Z242,Z242⟩,⟨Z1076,(R Z5017 u106 106),Z1076,Z1076⟩,⟨(R u117 Z1913 117),Z6456,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u128 Z2902 128),Z7429,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R u65 Z427 65),Z4234,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1211,Z5257,Z1211,Z1211⟩,⟨(R Z2082 u112 112),Z6819,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u128 Z3095 128),(R Z7736 u95 95),(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩,⟨⟨(R Z647 u78 78),(R Z4617 u107 107),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R (R Z1419 u27 27) u32 32),(R Z5556 u107 107),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R u47 Z2421 47),(R Z7004 u95 95),(R u47 Z2421 47),(R u47 Z2421 47)⟩,Z3418⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3726,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z941 u27 27),(R (R Z4874 u78 78) u107 107),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u114 Z1750 114),(R Z5808 u107 107),(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨(R u53 Z2757 53),Z7250,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z301,(R Z3984 u78 78),Z301,Z301⟩,⟨Z1114,Z5052,Z1114,Z1114⟩,⟨Z1963,(R Z6581 u95 95),Z1963,Z1963⟩,⟨(R u121 Z2930 121),(R (R Z7457 u46 46) u95 95),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4374,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u121 Z1268 121),Z5291,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2191,(R Z6870 u46 46),Z2191,Z2191⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨(R Z676 u46 46),Z4718,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1469,(R Z5667 u106 106),Z1469,Z1469⟩,⟨(R u114 (R Z2609 u113 113) 114),Z7058,(R u114 (R Z2609 u113 113) 114),(R u114 (R Z2609 u113 113) 114)⟩,Z3472⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3786,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u4 Z984 4),Z4920,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1818,Z5872,Z1818,Z1818⟩,⟨(R u53 Z2808 53),(R Z7323 u95 95),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z334,(R Z4048 u78 78),Z334,Z334⟩,⟨Z1134,(R Z5129 u107 107),Z1134,Z1134⟩,⟨Z2000,Z6732,Z2000,Z2000⟩,⟨(R u57 Z2953 57),(R Z7518 u46 46),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4502,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1308,Z5370,Z1308,Z1308⟩,⟨(R (R Z2294 u106 106) u112 112),Z6912,(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩,(R u128 (R u96 Z3299 96) 128)⟩,⟨⟨Z719,(R Z4767 u78 78),Z719,Z719⟩,⟨Z1507,(R (R Z5708 u106 106) u107 107),Z1507,Z1507⟩,⟨Z2666,(R Z7086 u95 95),Z2666,Z2666⟩,Z3534⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3609,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z779 u32 32),(R (R Z4816 u78 78) u106 106),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1569,Z5748,Z1569,Z1569⟩,⟨Z2717,(R (R Z7141 u46 46) u95 95),Z2717,Z2717⟩⟩,⟨⟨(R u65 Z202 65),Z3835,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u53 Z1041 53),Z4994,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u68 Z1864 68),Z6273,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2878,Z7399,Z2878,Z2878⟩⟩,⟨⟨(R u68 Z379 68),Z4169,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1182,Z5191,Z1182,Z1182⟩,⟨Z2057,(R Z6775 u46 46),Z2057,Z2057⟩,⟨Z3072,Z7661,Z3072,Z3072⟩⟩,⟨⟨Z603,(R Z4586 u106 106),Z603,Z603⟩,⟨(R (R u91 Z1388 91) u95 95),(R Z5533 u107 107),(R (R u91 Z1388 91) u95 95),(R (R u91 Z1388 91) u95 95)⟩,⟨(R u48 (R u47 Z2407 47) 48),Z6961,(R u48 (R u47 Z2407 47) 48),(R u48 (R u47 Z2407 47) 48)⟩,Z3373⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3672,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z890 u50 50),(R Z4856 u78 78),(R Z890 u50 50),(R Z890 u50 50)⟩,⟨(R u65 Z1698 65),(R Z5782 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2740 117),Z7195,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z250,Z3876,Z250,Z250⟩,⟨Z1090,(R Z5021 u107 107),Z1090,Z1090⟩,⟨Z1924,Z6473,Z1924,Z1924⟩,⟨Z2908,Z7438,Z2908,Z2908⟩⟩,⟨⟨Z436,Z4250,Z436,Z436⟩,⟨(R u96 Z1217 96),Z5266,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u57 Z2091 57),(R Z6825 u46 46),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3102,(R Z7755 u46 46),Z3102,Z3102⟩⟩,⟨⟨Z651,Z4629,Z651,Z651⟩,⟨(R u96 (R u91 Z1425 91) 96),Z5564,(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨(R u48 Z2472 48),(R Z7018 u46 46),(R u48 Z2472 48),(R u48 Z2472 48)⟩,Z3425⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3735,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u91 Z952 91),(R Z4882 u78 78),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1787,(R Z5812 u107 107),Z1787,Z1787⟩,⟨(R u117 (R u114 Z2780 114) 117),Z7255,(R u117 (R u114 Z2780 114) 117),(R u117 (R u114 Z2780 114) 117)⟩⟩,⟨⟨Z307,(R Z3996 u78 78),Z307,Z307⟩,⟨Z1120,Z5056,Z1120,Z1120⟩,⟨Z1968,(R Z6675 u46 46),Z1968,Z1968⟩,⟨(R u121 Z2935 121),(R Z7470 u46 46),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z515,(R Z4386 u107 107),Z515,Z515⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5312,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u47 Z2207 47),Z6888,(R u47 Z2207 47),(R u47 Z2207 47)⟩,(R u128 Z3196 128)⟩,⟨⟨Z707,Z4728,Z707,Z707⟩,⟨Z1473,(R Z5671 u106 106),Z1473,Z1473⟩,⟨Z2623,Z7063,Z2623,Z2623⟩,Z3493⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3797,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u4 Z990 4),(R Z4928 u107 107),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1828 4),(R Z6016 u46 46),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2818 53),(R Z7339 u46 46),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z341 4),Z4080,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1143,Z5145,Z1143,Z1143⟩,⟨Z2010,Z6738,Z2010,Z2010⟩,⟨(R u121 (R u114 Z2977 114) 121),(R Z7533 u95 95),(R u121 (R u114 Z2977 114) 121),(R u121 (R u114 Z2977 114) 121)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4517 u107 107),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1326,(R Z5379 u106 106),Z1326,Z1326⟩,⟨Z2330,Z6919,Z2330,Z2330⟩,(R u128 (R u96 Z3308 96) 128)⟩,⟨⟨(R u47 Z723 47),(R Z4779 u78 78),(R u47 Z723 47),(R u47 Z723 47)⟩,⟨Z1517,(R Z5714 u106 106),Z1517,Z1517⟩,⟨(R Z2689 u50 50),Z7107,(R Z2689 u50 50),(R Z2689 u50 50)⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3633,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z814 1),(R Z4824 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u128 (R u96 Z1645 96) 128),Z5752,(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨(R u53 Z2724 53),(R Z7159 u46 46),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3854,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u117 Z1058 117),(R Z5003 u107 107),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u53 Z1879 53),(R Z6333 u46 46),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R Z2885 u64 64),(R Z7407 u46 46),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u1 Z392 1),Z4190,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1192,Z5204,Z1192,Z1192⟩,⟨Z2066,(R Z6784 u95 95),Z2066,Z2066⟩,⟨(R u128 Z3083 128),(R Z7678 u46 46),(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩,⟨⟨Z621,(R Z4601 u107 107),Z621,Z621⟩,⟨(R (R u91 Z1392 91) u95 95),Z5540,(R (R u91 Z1392 91) u95 95),(R (R u91 Z1392 91) u95 95)⟩,⟨(R u48 (R u47 Z2411 47) 48),Z6972,(R u48 (R u47 Z2411 47) 48),(R u48 (R u47 Z2411 47) 48)⟩,Z3384⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3679,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z901,(R (R Z4864 u78 78) u106 106),Z901,Z901⟩,⟨Z1712,(R Z5787 u106 106),Z1712,Z1712⟩,⟨(R u117 Z2745 117),Z7200,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z264,Z3880,Z264,Z264⟩,⟨Z1100,(R Z5027 u107 107),Z1100,Z1100⟩,⟨(R Z1946 u46 46),Z6537,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u57 Z2918 57),(R Z7444 u95 95),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z459,(R Z4274 u106 106),Z459,Z459⟩,⟨(R u96 Z1226 96),(R Z5276 u106 106),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u121 Z2128 121),(R Z6839 u95 95),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7787 u46 46) u95 95),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z657,Z4647,Z657,Z657⟩,⟨(R u91 Z1430 91),Z5583,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7038,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3445⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3756,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R u91 Z961 91),(R Z4900 u78 78),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1791,(R Z5816 u107 107),Z1791,Z1791⟩,⟨(R u117 (R u114 Z2784 114) 117),(R Z7298 u95 95),(R u117 (R u114 Z2784 114) 117),(R u117 (R u114 Z2784 114) 117)⟩⟩,⟨⟨Z322,(R Z4029 u78 78),Z322,Z322⟩,⟨Z1125,Z5074,Z1125,Z1125⟩,⟨Z1973,Z6719,Z1973,Z1973⟩,⟨(R u121 Z2941 121),(R Z7479 u46 46),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z520,Z4410,Z520,Z520⟩,⟨Z1288,Z5338,Z1288,Z1288⟩,⟨(R u48 Z2248 48),Z6896,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3209⟩,⟨⟨Z711,(R Z4750 u78 78),Z711,Z711⟩,⟨(R Z1495 u95 95),(R Z5677 u107 107),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2645,Z7070,Z2645,Z2645⟩,Z3501⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3803,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u68 Z1006 68),Z4938,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1836 4),Z6129,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2833 117),Z7354,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z351 4),Z4103,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1158,(R Z5156 u106 106),Z1158,Z1158⟩,⟨(R Z2024 u111 111),(R Z6744 u46 46),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u57 Z3000 57),(R Z7574 u46 46),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4533,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1335,(R Z5386 u107 107),Z1335,Z1335⟩,⟨Z2346,Z6932,Z2346,Z2346⟩,Z3321⟩,⟨⟨Z733,(R Z4783 u78 78),Z733,Z733⟩,⟨(R u96 Z1527 96),(R Z5720 u107 107),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u114 Z2694 114),Z7113,(R u114 Z2694 114),(R u114 Z2694 114)⟩,Z3581⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30063 ok30063)
