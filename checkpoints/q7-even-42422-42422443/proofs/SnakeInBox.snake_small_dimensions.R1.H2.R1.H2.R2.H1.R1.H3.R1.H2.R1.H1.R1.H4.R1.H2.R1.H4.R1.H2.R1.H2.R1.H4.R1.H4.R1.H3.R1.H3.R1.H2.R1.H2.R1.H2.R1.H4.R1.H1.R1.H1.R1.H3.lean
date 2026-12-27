import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s15822 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 101164599672846) (lf 90119) (lf 90119)) (lf 11879620749) (lf 68725987057741) (lf 3187075)) (node (node (lf 10403045515) (lf 120956614574106) (lf 10403045515) (lf 10403045515)) (lf 11511025036863824265240) (lf 892971) (lf 1008918475777507404)) (node (node (lf 1677910037) (lf 107764890763326) (lf 1677910037) (lf 1677910037)) (lf 13624713411) (lf 8389566517) (lf 112162266251316)) (node (lf 1318945) (lf 112713566560397) (lf 3424567) (lf 1135030259721961550))) (node (node (node (lf 1597579) (lf 7969669061156398088212) (lf 1597579) (lf 1597579)) (lf 105015240155303) (lf 53332555800657) (lf 9060139013)) (node (node (lf 81605370723237347941498886) (lf 8117504229121800667168) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 8389107771) (lf 8389533805) (lf 15301640197)) (node (node (lf 14563877013) (lf 999920076709396548) (lf 14563877013) (lf 14563877013)) (lf 47834057990211) (lf 16980476124) (lf 13690830902)) (node (lf 10773348927599102173188) (lf 53331750412305) (lf 3227973) (lf 15033417824))) (node (node (node (lf 319495) (lf 87970996813846) (lf 319495) (lf 319495)) (lf 1450033) (lf 1013431976714764496) (lf 12080685108)) (node (node (lf 9731956877) (lf 101166210285606) (lf 9731956877) (lf 9731956877)) (lf 8523341883) (lf 8523751535) (lf 119855827959898)) (node (node (lf 14832378011) (lf 127558113624156) (lf 14832378011) (lf 14832378011)) (lf 7047094345) (lf 3227913) (lf 918836587021303866)) (node (lf 3288670247) (lf 1080978823225868432) (lf 3424599) (lf 999881590043754508))) (node (node (node (lf 1646727) (lf 999913476552523798) (lf 1646727) (lf 1646727)) (lf 31339638464533) (lf 57731273252903) (lf 138547391594550)) (node (node (lf 10403111059) (lf 120958090969136) (lf 10403111059) (lf 10403111059)) (lf 12819316910) (lf 13577312604388730732592) (lf 102266258800686)) (node (lf 990895282853200020) (lf 6107521035) (lf 3326229) (lf 13690912844)) (node (lf 12416589993) (lf 12765696388745191374922) (lf 3457381) (lf 81373390077966)))) (node (node (node (node (lf 548875) (lf 104463134605326) (lf 548875) (lf 548875)) (lf 12684927117) (lf 16980353243) (lf 3416479)) (node (node (lf 1206973497100812292) (lf 96767761055776) (lf 1206973497100812292) (lf 1206973497100812292)) (lf 1531963) (lf 811051) (lf 1089614)) (node (node (lf 2214797333) (lf 8117504245614475083838) (lf 2214797333) (lf 2214797333)) (lf 11953832472922519257092) (lf 15638143161) (lf 119858847760436)) (node (lf 15100813465) (lf 8707800064226900869260) (lf 3309881) (lf 16107044950))) (node (node (node (lf 7158066364012550996100) (lf 103364025614356) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 131404458762415) (lf 1585320401323032608) (lf 95666437537838)) (node (node (lf 95667109314694) (lf 8560280130087163756576) (lf 95667109314694) (lf 95667109314694)) (lf 12685107381) (lf 16175177957) (lf 16107044869)) (node (node (lf 1269787) (lf 118760544075846) (lf 1269787) (lf 1269787)) (lf 109964519030918) (lf 210015244730478) (lf 14630469686)) (node (lf 15369412773) (lf 101553901283135817486237712) (lf 3260743) (lf 1032294))) (node (node (node (lf 1368199) (lf 96767089967126) (lf 1368199) (lf 1368199)) (lf 16174686383) (lf 1013431976446263456) (lf 1080962875541815348)) (node (node (lf 10805715085) (lf 104464745218086) (lf 10805715085) (lf 10805715085)) (lf 516143) (lf 7449927759) (lf 125353251881060)) (node (lf 12684845197) (lf 14564270279) (lf 3195149) (lf 123157785346106)) (node (lf 3825541157) (lf 6107619411) (lf 3342681) (lf 87970325725196))) (node (node (node (lf 1253521) (lf 120956346138646) (lf 1253521) (lf 1253521)) (lf 93091568025196665124454420) (lf 1908841) (lf 102263641718842)) (node (node (lf 12147925139) (lf 103366441533496) (lf 12147925139) (lf 12147925139)) (lf 4228325425) (lf 132506789224625) (lf 1135002771931119662)) (node (lf 2214813719) (lf 14698504387) (lf 3490079) (lf 13691043916)) (node (lf 3959808043) (lf 12765696388194831515674) (lf 3359083) (lf 82472901722126)))) (node (node (node (node (lf 1204357) (lf 999913476015652878) (lf 1204357) (lf 1204357)) (lf 1062952877965000844) (lf 16980353229) (lf 3539325)) (node (node (lf 13758472331) (lf 103364830920736) (lf 13758472331) (lf 13758472331)) (lf 94905178124557991190806554) (lf 1941707) (lf 138547525812302)) (node (node (lf 5972959257) (lf 8560262132181328658494) (lf 5972959257) (lf 5972959257)) (lf 125907840311491) (lf 1007707) (lf 138550545711156)) (node (lf 11208532131) (lf 44535523106831) (lf 3506491) (lf 125358956118106))) (node (node (node (lf 565253) (lf 108861583835156) (lf 565253) (lf 565253)) (lf 105015105872015) (lf 123710025212065) (lf 981880385338818606)) (node (node (lf 3288473615) (lf 8117360116132747804708) (lf 3288473615) (lf 3288473615)) (lf 1548469) (lf 16980484325) (lf 16912523388)) (node (node (lf 14698111123) (lf 999920077514702928) (lf 14698111123) (lf 14698111123)) (lf 4899528773) (lf 1720444884832075838) (lf 16107044918)) (node (lf 88858040197222780681601030) (lf 132505178579145) (lf 3490125) (lf 1135026961187029078))) (node (node (node (lf 335889) (lf 999903580947726358) (lf 335889) (lf 335889)) (lf 16174686353) (lf 1876069) (lf 102263507337270)) (node (node (lf 14027071633) (lf 8117396151526836600880) (lf 14027071633) (lf 14027071633)) (lf 4228341815) (lf 7449731119) (lf 8926511206)) (node (lf 14832378005) (lf 15638012101) (lf 3326221) (lf 138550948364346)) (node (lf 7046897705) (lf 12691792317210438467608) (lf 3539291) (lf 8117423153333391573004))) (node (node (node (lf 1646745) (lf 999887088541499418) (lf 1646745) (lf 1646745)) (lf 103366241058964) (lf 13282160193960214593576) (lf 102263507697722)) (node (node (lf 3691192343) (lf 104466221613116) (lf 3691192343) (lf 3691192343)) (lf 4094107681) (lf 1085498367650955440) (lf 9298140893534214635566)) (node (lf 4228128791) (lf 44535388872717) (lf 3227941) (lf 9298167931624653324364)) (node (lf 1532075) (lf 122060556427418) (lf 3408241) (lf 7674566188674247294990)))) (node (node (node (node (lf 1335431) (lf 120955809267726) (lf 1335431) (lf 1335431)) (lf 91277957943850287122169894) (lf 15034212570) (lf 3441023)) (node (node (lf 1171471) (lf 107762877497376) (lf 1171471) (lf 1171471)) (lf 103366643761306) (lf 1663147) (lf 14630469637)) (node (node (lf 12416393367) (lf 14899724350) (lf 12416393367) (lf 12416393367)) (lf 1026930679425286276) (lf 14020088513050675347516) (lf 9298167918430513791028)) (node (lf 10773132748219717271556) (lf 53331750412365) (lf 3408193) (lf 14630764634))) (node (node (node (lf 1613957) (lf 84672461881366) (lf 1613957) (lf 1613957)) (lf 8781442908838841073806) (lf 123709890961617) (lf 95666438127662)) (node (node (lf 5435957261) (lf 999920074561912868) (lf 5435957261) (lf 5435957261)) (lf 1564735) (lf 2072813) (lf 1106046)) (node (node (lf 981886983751221386) (lf 120960775323736) (lf 981886983751221386) (lf 981886983751221386)) (lf 5436416069) (lf 3547567) (lf 1135026961187029046)) (node (lf 92370185240710) (lf 132506252353737) (lf 3211601) (lf 7674485122781442850828))) (node (node (node (lf 1106053) (lf 8117459187627968741398) (lf 1106053) (lf 1106053)) (lf 3959873587) (lf 128108474179749) (lf 123154362794038)) (node (node (lf 1812111379) (lf 107763951239216) (lf 1812111379) (lf 1812111379)) (lf 69823216672815) (lf 13577312605488510992464) (lf 138547525828732)) (node (lf 12684796045) (lf 1663051) (lf 3195157) (lf 1080966173606936634)) (node (lf 15637749927) (lf 15101272265) (lf 3408225) (lf 114358605185036))) (node (node (node (lf 1006739467) (lf 103364428267546) (lf 1006739467) (lf 1006739467)) (lf 11437260579116744491030) (lf 16175145129) (lf 112159246368844)) (node (node (lf 84023517546404981246148614) (lf 118759872987196) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 1441185969646010400) (lf 811059) (lf 1135006070465806388)) (node (lf 4228079631) (lf 100344827939107644646129676) (lf 3457327) (lf 16107044942)) (node (lf 12550758563) (lf 1810525) (lf 3424627) (lf 90169483231246))))) (node (node (node (node (node (lf 548871) (lf 103363622961166) (lf 548871) (lf 548871)) (lf 15906250917) (lf 1567320846489067596) (lf 3219847)) (node (node (lf 11476787339) (lf 14899429402) (lf 11476787339) (lf 11476787339)) (lf 12416622761) (lf 909411) (lf 1080976068271767559)) (node (node (lf 2214797335) (lf 999907981678657598) (lf 2214797335) (lf 2214797335)) (lf 13624729795) (lf 1908953) (lf 12080234548)) (node (lf 270361) (lf 130306960662733) (lf 3473719) (lf 1135032458745249870))) (node (node (node (lf 1335443) (lf 7969714097152671875092) (lf 1335443) (lf 1335443)) (lf 97318524477583) (lf 53332555800609) (lf 1105925)) (node (node (lf 783705509597364358) (lf 999913477223612448) (lf 783705509597364358) (lf 783705509597364358)) (lf 68723570860085) (lf 7584194637) (lf 15301910628)) (node (node (lf 12416458905) (lf 120959433146436) (lf 12416458905) (lf 12416458905)) (lf 56630687948871) (lf 16980476092) (lf 639030)) (node (lf 12148056227) (lf 62128917192781) (lf 3260741) (lf 138553766936676))) (node (node (node (lf 581639) (lf 999890386807996438) (lf 581639) (lf 581639)) (lf 7583703087) (lf 8302034753247350751392) (lf 12080701492)) (node (node (lf 10805715087) (lf 103365233573926) (lf 10805715087) (lf 10805715087)) (lf 4228309039) (lf 7584211023) (lf 1080983766396960858)) (node (node (lf 10403094669) (lf 15571075176) (lf 10403094669) (lf 10403094669)) (lf 7047159881) (lf 3260681) (lf 12482887738)) (node (lf 3825541159) (lf 1080987069898653840) (lf 3211609) (lf 82472767504396))) (node (node (node (lf 1187973) (lf 114359276273686) (lf 1187973) (lf 1187973)) (lf 33538661720085) (lf 13208364209916567371846) (lf 138546787041287)) (node (node (lf 1220629) (lf 14899609648) (lf 1220629) (lf 1220629)) (lf 1564846) (lf 132507192074417) (lf 837765196658720814)) (node (lf 990895282853200012) (lf 13758980291) (lf 3162391) (lf 119860458373196)) (node (lf 15637815465) (lf 12765696388745191374874) (lf 3424615) (lf 5903633721598635327502)))) (node (node (node (node (lf 548899) (lf 107761669537806) (lf 548899) (lf 548899)) (lf 846773498378748044) (lf 139103322218701) (lf 3441021)) (node (node (lf 9887797105876965343236) (lf 8117396142730743578656) (lf 9887797105876965343236) (lf 9887797105876965343236)) (lf 94905178124558541550665770) (lf 614443) (lf 1105998)) (node (node (lf 3825410069) (lf 114361960628286) (lf 3825410069) (lf 3825410069)) (lf 97926681079912863791333380) (lf 15571026104) (lf 123157382692916)) (node (lf 15100813457) (lf 8707854109071898132620) (lf 3359035) (lf 16912449622))) (node (node (node (lf 106501) (lf 8117423157731438084116) (lf 106501) (lf 106501)) (lf 131403519221903) (lf 1585320401054597152) (lf 837765197128482862)) (node (node (lf 1187857) (lf 120957017227296) (lf 1187857) (lf 1187857)) (lf 1548475) (lf 16980517101) (lf 16107217008)) (node (node (lf 3959644179) (lf 999920076843614278) (lf 3959644179) (lf 3959644179)) (lf 109964519030918) (lf 1720444884832075838) (lf 15033172022)) (node (lf 8412526037914533249156) (lf 101553901350691461298454544) (lf 3375437) (lf 138554572243056))) (node (node (node (lf 1630343) (lf 999900282412793878) (lf 1630343) (lf 1630343)) (lf 132503030849705) (lf 1013430876934635680) (lf 1135006071070359604)) (node (node (lf 11879456909) (lf 114360350015526) (lf 11879456909) (lf 11879456909)) (lf 8523341871) (lf 7449927727) (lf 1135032459349426276)) (node (lf 14832607387) (lf 15638012103) (lf 3244301) (lf 125356808634426)) (node (lf 7046766629) (lf 48934106488855) (lf 3359067) (lf 8117360102938608271372))) (node (node (node (lf 1384593) (lf 1044957169407819798) (lf 1384593) (lf 1384593)) (lf 101716973625493) (lf 62129454243941) (lf 12482723845)) (node (node (lf 12147957909) (lf 104465953177656) (lf 12147957909) (lf 12147957909)) (lf 4228325409) (lf 1085498367919587536) (lf 119858445107246)) (node (lf 2214813711) (lf 14698504331) (lf 3522847) (lf 131955086458956)) (node (lf 3959775267) (lf 122610379350171) (lf 3457387) (lf 8117261024846317568014)))) (node (node (node (node (lf 1335429) (lf 114358739402766) (lf 1335429) (lf 1335429)) (lf 1062952877562298508) (lf 1135030266232520908) (lf 3359103)) (node (node (lf 1187981) (lf 999903581618815008) (lf 1187981) (lf 1187981)) (lf 105016045559963) (lf 1941675) (lf 9060728910)) (node (node (lf 5973155865) (lf 118760007204926) (lf 5973155865) (lf 5973155865)) (lf 125907840344261) (lf 1007675) (lf 12080627764)) (node (lf 11476983971) (lf 12322920481182758551622) (lf 3522875) (lf 14630568026))) (node (node (node (lf 1155205) (lf 120956211920916) (lf 1155205) (lf 1155205)) (lf 131403384938639) (lf 123710025179345) (lf 1026916381478387758)) (node (node (lf 5435957263) (lf 96768029491236) (lf 5435957263) (lf 5435957263)) (lf 16980091061) (lf 15906676941) (lf 16912539772)) (node (node (lf 12550627467) (lf 120960238452816) (lf 12550627467) (lf 12550627467)) (lf 5436416071) (lf 3162371) (lf 16912449590)) (node (lf 88859811084653856798556166) (lf 132506252353741) (lf 3457359) (lf 9298185953719744233562))) (node (node (node (lf 598033) (lf 8560145016600784257046) (lf 598033) (lf 598033)) (lf 1080961229026295952) (lf 57731139018789) (lf 9060335670)) (node (node (lf 14027202705) (lf 101166881374256) (lf 14027202705) (lf 14027202705)) (lf 69823216705591) (lf 16175194287) (lf 1135039056419192944)) (node (lf 12684894349) (lf 14564335817) (lf 3211535) (lf 12483280954)) (node (lf 11342766245) (lf 1549287205854838808) (lf 3342685) (lf 104463000387596))) (node (node (node (lf 1646761) (lf 87971265249306) (lf 1646761) (lf 1646761)) (lf 31339772698647) (lf 16175145189) (lf 1135009369605242938)) (node (node (lf 5838675991) (lf 107764756545596) (lf 5838675991) (lf 5838675991)) (lf 4094042145) (lf 1085497268139327664) (lf 9298185929530488422446)) (node (lf 4228128783) (lf 51132727140365) (lf 3260709) (lf 14630469710)) (node (lf 1400971) (lf 999920078253801626) (lf 3457393) (lf 8117288046444081840142)))) (node (node (node (node (lf 1597575) (lf 14899331086) (lf 1597575) (lf 1597575)) (lf 91277957943850287122169870) (lf 1835231) (lf 3473791)) (node (node (lf 5301739535) (lf 8117459193125526880288) (lf 5301739535) (lf 5301739535)) (lf 104466155389082) (lf 130857723052202) (lf 14630838362)) (node (node (lf 14563877015) (lf 127556100358206) (lf 14563877015) (lf 14563877015)) (lf 1026932878448541828) (lf 14020088513050675216444) (lf 1135006070600597556)) (node (lf 10773348921001831055364) (lf 62127843434573) (lf 3473729) (lf 125359358771296))) (node (node (node (lf 1105927) (lf 7969714098252183502870) (lf 1105927) (lf 1105927)) (lf 8781505959783715651726) (lf 123709890961569) (lf 95666572345390)) (node (node (lf 3288604689) (lf 8117360117232259432486) (lf 3288604689) (lf 3288604689)) (lf 4228341815) (lf 1941709) (lf 138546787303429)) (node (node (lf 10805797013) (lf 14899937368) (lf 10805797013) (lf 10805797013)) (lf 5973286981) (lf 3383707) (lf 1135030259721961526)) (node (lf 95668787273862) (lf 132506252353681) (lf 3244369) (lf 78074720927756))) (node (node (node (lf 1187975) (lf 999907978994302998) (lf 1187975) (lf 1187975)) (lf 1482805) (lf 129757943210180) (lf 125353251864630)) (node (node (lf 1812127763) (lf 108863462883376) (lf 1812127763) (lf 1812127763)) (lf 8523341879) (lf 13577312605488510992432) (lf 810743594062610478)) (node (lf 14832279693) (lf 5302231115) (lf 3227925) (lf 1135009369135480890)) (node (lf 11879653541) (lf 15101272217) (lf 3490145) (lf 118756651761676))) (node (node (node (lf 1812045835) (lf 999903581216161818) (lf 1812045835) (lf 1812045835)) (lf 1515577) (lf 1080992018976014504) (lf 13690830853)) (node (node (lf 83573018345606) (lf 120958896275516) (lf 83573018345606) (lf 83573018345606)) (lf 1597507) (lf 679987) (lf 102266661453876)) (node (lf 4228046863) (lf 114912724082885) (lf 3244337) (lf 16912449614)) (node (lf 11879669925) (lf 53332555817037) (lf 3539315) (lf 91268994875406))))) (node (node (node (node (node (lf 155659) (lf 8117423154432903200782) (lf 155659) (lf 155659)) (lf 12685025421) (lf 15101305051) (lf 3375485)) (node (node (lf 13624270987) (lf 91270202834976) (lf 13624270987) (lf 13624270987)) (lf 12416622745) (lf 909387) (lf 1135019265344110668)) (node (node (lf 3825410071) (lf 8560181067388035842110) (lf 3825410071) (lf 3825410071)) (lf 111063963566275) (lf 1908921) (lf 1135006070466002996)) (node (lf 270353) (lf 121510062301325) (lf 3522871) (lf 14630469718))) (node (node (node (lf 1597587) (lf 87970862596116) (lf 1597587) (lf 1597587)) (lf 131403519221927) (lf 53332555735073) (lf 131950455947269)) (node (node (lf 79174434898054) (lf 114359947362336) (lf 79174434898054) (lf 79174434898054)) (lf 8389107765) (lf 8389501029) (lf 835589)) (node (node (lf 14563942553) (lf 114362497499206) (lf 14563942553) (lf 14563942553)) (lf 98531217821732469624815622) (lf 139104060407996) (lf 138546787237942)) (node (lf 15369281699) (lf 53331750395921) (lf 3342661) (lf 15301853284))) (node (node (node (lf 1171591) (lf 8117360108436166410262) (lf 1171591) (lf 1171591)) (lf 7583703081) (lf 1013431976714764448) (lf 981883683873701940)) (node (node (lf 11879456911) (lf 7231979452087373643814) (lf 11879456911) (lf 11879456911)) (lf 516151) (lf 7584210991) (lf 1135026961925505114)) (node (lf 12684845205) (lf 13490512069) (lf 3293449) (lf 102263037739066)) (node (lf 7046766631) (lf 1080987069898621072) (lf 3227993) (lf 7674566187574735667212))) (node (node (node (lf 1253509) (lf 999920073622388758) (lf 1253509) (lf 1253509)) (lf 93091568025198314593337380) (lf 13208364209916567371814) (lf 138547525812278)) (node (node (lf 10182836929063844724740) (lf 127555160834096) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 12819316910) (lf 132507191877809) (lf 112161863598126)) (node (lf 990895282450497676) (lf 14698520779) (lf 3211543) (lf 123158993305676)) (node (lf 15637881001) (lf 12765696388745191309338) (lf 3457383) (lf 8117243010447808053262)))) (node (node (node (node (lf 77978150488493595035746308) (lf 108861181181966) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 1062952877965000868) (lf 15101305037) (lf 3473789)) (node (node (lf 1207006482449645572) (lf 101165807632416) (lf 1207006482449645572) (lf 1207006482449645572)) (lf 94905178124558541550665754) (lf 109412288176133264657432618) (lf 123154362794062)) (node (node (lf 5972893717) (lf 8117540274411494113342) (lf 5972893717) (lf 5972893717)) (lf 11953940559313576148996) (lf 1024123) (lf 12080431156)) (node (lf 123156108083344) (lf 8707854107422429315212) (lf 3391803) (lf 1032278))) (node (node (node (lf 172037) (lf 8560145015501272629268) (lf 172037) (lf 172037)) (lf 96218744414351) (lf 123710025212121) (lf 95666571952174)) (node (node (lf 1140973581) (lf 14899478560) (lf 1140973581) (lf 1140973581)) (lf 16980091067) (lf 16175177933) (lf 16107233392)) (node (node (lf 6107389979) (lf 120959567364166) (lf 6107389979) (lf 6107389979)) (lf 13423403142) (lf 210015244730430) (lf 15301640246)) (node (lf 1368103) (lf 101553901350691461164236816) (lf 3440973) (lf 16107159664))) (node (node (node (lf 139271) (lf 999902481436082198) (lf 139271) (lf 139271)) (lf 132503030849681) (lf 827491) (lf 1135006071204577332)) (node (node (lf 14026940557) (lf 120957419880486) (lf 14026940557) (lf 14026940557)) (lf 1040447) (lf 8523735119) (lf 125353252077668)) (node (lf 10805747853) (lf 14027399365) (lf 3260685) (lf 12483084346)) (node (lf 3825606697) (lf 1540279456911474710) (lf 3391835) (lf 96766418878476))) (node (node (node (lf 1646737) (lf 14899396630) (lf 1646737) (lf 1646737)) (lf 103366442524836) (lf 57731273498665) (lf 12483338298)) (node (node (lf 810731505810817156) (lf 120958627840056) (lf 810731505810817156) (lf 810731505810817156)) (lf 4228259873) (lf 1085498367919587504) (lf 123156980039726)) (node (lf 4228128795) (lf 1679437) (lf 3178789) (lf 138552156323916)) (node (lf 1433771) (lf 122610245001371) (lf 3285391) (lf 84671925010446)))) (node (node (node (node (lf 1138823) (lf 118756785979406) (lf 1138823) (lf 1138823)) (lf 1062952877964951692) (lf 15034212570) (lf 3383707)) (node (node (lf 13758505101) (lf 104464342564896) (lf 13758505101) (lf 13758505101)) (lf 104466222637226) (lf 1958091) (lf 704517)) (node (node (lf 10268893333) (lf 8560280146579838173246) (lf 10268893333) (lf 10268893333)) (lf 918844288368394372) (lf 2072701) (lf 1135006070466068532)) (node (lf 93469629776035) (lf 12322920481182758551566) (lf 3350935) (lf 131956025983066))) (node (node (node (lf 1220741) (lf 14899380244) (lf 1220741) (lf 1220741)) (lf 7010555477762724118670) (lf 123710025179297) (lf 95666437931054)) (node (node (lf 2214731789) (lf 103365099356196) (lf 2214731789) (lf 2214731789)) (lf 16980091061) (lf 1941733) (lf 1032197)) (node (node (lf 14698111115) (lf 14899871824) (lf 14698111115) (lf 14698111115)) (lf 5973286983) (lf 3416479) (lf 1032246)) (node (lf 783718705347707014) (lf 123709085556881) (lf 3490127) (lf 9298240000213807661152))) (node (node (node (lf 598057) (lf 104463671476246) (lf 598057) (lf 598057)) (lf 3691421747) (lf 107598678076773038304280612) (lf 442373)) (node (node (lf 1204243) (lf 103365904662576) (lf 1204243) (lf 1204243)) (lf 69823216705583) (lf 1974385) (lf 131950321844336)) (node (lf 14832377997) (lf 15638077641) (lf 3244303) (lf 1135009369000951866)) (node (lf 11879653543) (lf 12691792317210438467608) (lf 3318163) (lf 107761535320076))) (node (node (node (lf 7379454317793767374980) (lf 8117360110635189665818) (lf 7379454317793767374980) (lf 7379454317793767374980)) (lf 11437260579666835947558) (lf 132506789388489) (lf 1135009369739460666)) (node (node (lf 3691175955) (lf 108864268189756) (lf 3691175955) (lf 3691175955)) (lf 3825606689) (lf 958547) (lf 98961281433652)) (node (lf 1812127759) (lf 51132458639373) (lf 3309861) (lf 15033172046)) (node (lf 12550791339) (lf 120960977551514) (lf 3482023) (lf 999887087736193038)))) (node (node (node (node (lf 1204363) (lf 127552879132686) (lf 1204363) (lf 1204363)) (lf 105015240155307) (lf 1827034) (lf 3506559)) (node (node (lf 5301723147) (lf 999907979665391648) (lf 5301723147) (lf 5301723147)) (lf 1548349) (lf 1941613) (lf 15033475168)) (node (node (lf 10805780629) (lf 8117459212916736180292) (lf 10805780629) (lf 10805780629)) (lf 1026932878649892996) (lf 14020088513050138345532) (lf 12482723894)) (node (lf 88255274414891845003001860) (lf 44535523155985) (lf 3522881) (lf 131956428636256))) (node (node (node (lf 122887) (lf 8117288050842128351254) (lf 122887) (lf 122887)) (lf 8781505959783715618958) (lf 123709890896033) (lf 98964972617780)) (node (node (lf 5436088337) (lf 96768163708966) (lf 5436088337) (lf 5436088337)) (lf 4228341807) (lf 1957999) (lf 1026940570734198874)) (node (node (lf 10805797005) (lf 1044957174105440348) (lf 10805797005) (lf 10805797005)) (lf 7047028805) (lf 3178761) (lf 138546921832502)) (node (lf 1384489) (lf 1080987069898653896) (lf 3260753) (lf 5903624713299868942348))) (node (node (node (lf 1253511) (lf 108861718052886) (lf 1253511) (lf 1253511)) (lf 33538930286629) (lf 129757943210148) (lf 8926314550)) (node (node (lf 10134659219) (lf 114361021104176) (lf 10134659219) (lf 10134659219)) (lf 12819316910) (lf 13577312605488510795824) (lf 98967723868206)) (node (lf 846764701211852940) (lf 6107537483) (lf 3277077) (lf 13690847308)) (node (lf 12416524453) (lf 123159866572952) (lf 3514795) (lf 120955675049996))) (node (node (node (lf 1812062219) (lf 104463939911706) (lf 1812062219) (lf 1812062219)) (lf 3825655861) (lf 909421) (lf 13691314252)) (node (node (lf 10201784454) (lf 14899707964) (lf 10201784454) (lf 10201784454)) (lf 4765294659) (lf 13651140117477859147826) (lf 9297996781644673400884)) (node (lf 1288063580436119574) (lf 121510062301387) (lf 3424565) (lf 1032270)) (node (lf 11879669901) (lf 68725987057755) (lf 3252619) (lf 8117360104038119899150))))) (node (node (node (node (node (lf 286731) (lf 999903580410855438) (lf 286731) (lf 286731)) (lf 15906250893) (lf 14832853197) (lf 3391869)) (node (node (lf 1155085) (lf 8117360113933724549152) (lf 1155085) (lf 1155085)) (lf 101716906541208) (lf 909355) (lf 638981)) (node (node (lf 5972893719) (lf 108864402407486) (lf 5972893719) (lf 5972893719)) (lf 1613893) (lf 1777849) (lf 12080300084)) (node (lf 794657) (lf 8117504253868195217548) (lf 3277113) (lf 835670))) (node (node (node (lf 1597603) (lf 96766955749396) (lf 1597603) (lf 1597603)) (lf 105015240155279) (lf 53332287299617) (lf 810743599364210734)) (node (node (lf 95667176464518) (lf 8117540257918819696672) (lf 95667176464518) (lf 95667176464518)) (lf 12685107381) (lf 8389501005) (lf 1106022)) (node (node (lf 14564139161) (lf 8117540278809540624454) (lf 14564139161) (lf 14564139161)) (lf 109964519030918) (lf 139104060407996) (lf 704566)) (node (lf 12148088997) (lf 101553310987325458780586000) (lf 3162439) (lf 16912449638))) (node (node (node (lf 1237127) (lf 999895884366217238) (lf 1237127) (lf 1237127)) (lf 11216124826914795094032) (lf 1013431976714698912) (lf 98965107032116)) (node (node (lf 14026940559) (lf 8117423167627042734118) (lf 14026940559) (lf 14026940559)) (lf 8523341879) (lf 8523735143) (lf 1135030260460388448)) (node (lf 14832328853) (lf 14027399367) (lf 3326217) (lf 119859250413626)) (node (lf 3288670245) (lf 8855446076609772716176) (lf 3277145) (lf 8117288045344570212364))) (node (node (node (lf 1384581) (lf 8560280124589605617686) (lf 1384581) (lf 1384581)) (lf 93091568025198314593337364) (lf 13208364209366475784230) (lf 8926511158)) (node (node (lf 1243006692703223812) (lf 8560136028093227171896) (lf 1243006692703223812) (lf 1243006692703223812)) (lf 4228358193) (lf 132507057660081) (lf 11677581358)) (node (lf 990895282853150860) (lf 13758980235) (lf 3277079) (lf 125358016593996)) (node (lf 1400875) (lf 104576584816600607743361050) (lf 3309929) (lf 999881590177972238)))) (node (node (node (node (lf 1138821) (lf 8117504219226196017166) (lf 1138821) (lf 1138821)) (lf 1062946280492531852) (lf 16980386013) (lf 3506557)) (node (node (lf 1207006482650996740) (lf 8117414157129253093408) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 94905178124558541550600218) (lf 1958125) (lf 9060532302)) (node (node (lf 3825475609) (lf 999917877283455038) (lf 3825475609) (lf 3825475609)) (lf 11953940561512800755716) (lf 1040507) (lf 131953475846196)) (node (lf 2617548835) (lf 8707854109071898083468) (lf 3473723) (lf 123159932829786))) (node (node (node (lf 303109) (lf 104463537258516) (lf 303109) (lf 303109)) (lf 105015105904783) (lf 123710025212113) (lf 11678031918)) (node (node (lf 2214731791) (lf 7010510435711887654948) (lf 2214731791) (lf 2214731791)) (lf 16980091067) (lf 1974509) (lf 16912449541)) (node (node (lf 12550627475) (lf 14899789894) (lf 12550627475) (lf 12550627475)) (lf 1646665) (lf 1720444884832075838) (lf 835638)) (node (lf 56628540203047) (lf 123709085556937) (lf 3457357) (lf 16912466044))) (node (node (node (lf 335879) (lf 103364159832086) (lf 335879) (lf 335879)) (lf 16174686377) (lf 843875) (lf 98964973010996)) (node (node (lf 11879587985) (lf 14899527718) (lf 11879587985) (lf 11879587985)) (lf 34638576148527) (lf 8523735087) (lf 138547525812326)) (node (lf 12684894357) (lf 14564270277) (lf 3293453) (lf 131953878499386)) (node (lf 7046832169) (lf 1540278906820018198) (lf 3490139) (lf 103363488743436))) (node (node (node (lf 1384601) (lf 8117288053041151606810) (lf 1384601) (lf 1384601)) (lf 103366442524820) (lf 62129454227497) (lf 12483354682)) (node (node (lf 1237015) (lf 14899675192) (lf 1237015) (lf 1237015)) (lf 4094107697) (lf 1085498367919390896) (lf 138550143057966)) (node (lf 2214780943) (lf 51132727140421) (lf 3195173) (lf 13691240524)) (node (lf 1400995) (lf 122060556427466) (lf 3375473) (lf 6125039686479826386958)))) (node (node (node (node (lf 1204359) (lf 999920073085517838) (lf 1204359) (lf 1204359)) (lf 1433647) (lf 15034212570) (lf 3408255)) (node (node (lf 1679501) (lf 8117450185926272122912) (lf 1679501) (lf 1679501)) (lf 104466222637210) (lf 1958059) (lf 1106006)) (node (node (lf 10805780631) (lf 120959030493246) (lf 10805780631) (lf 10805780631)) (lf 8412634141899923931268) (lf 14020088513050675347548) (lf 9298140896832749518900)) (node (lf 1351717) (lf 1712209) (lf 3375425) (lf 138553095848026))) (node (node (node (lf 1351813) (lf 8117261029244364079126) (lf 1351813) (lf 1351813)) (lf 8781505959783715651750) (lf 123710025113761) (lf 1135002772669693998)) (node (node (lf 3288473613) (lf 104464611000356) (lf 3288473613) (lf 3288473613)) (lf 2072765) (lf 16980484301) (lf 1089662)) (node (node (lf 14698373275) (lf 999920078051573848) (lf 14698373275) (lf 14698373275)) (lf 7047028807) (lf 3514795) (lf 138546787303478)) (node (lf 783718705347707014) (lf 132505178579089) (lf 3539279) (lf 5903597691702104670220))) (node (node (node (lf 79791760605869320014184452) (lf 999906879482658838) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (lf 3959857203) (lf 107598678076771388835266596) (lf 1089590)) (node (node (lf 1543675923) (lf 104465416306736) (lf 1543675923) (lf 1543675923)) (lf 8523341883) (lf 62129454063665) (lf 138547391611004)) (node (lf 14832607393) (lf 15638143177) (lf 3178773) (lf 9298185936127558189114)) (node (lf 12416524455) (lf 1549291054346862616) (lf 3375457) (lf 108861046964236))) (node (node (node (lf 1138699) (lf 96767358402586) (lf 1138699) (lf 1138699)) (lf 11437260579666835947542) (lf 16175145161) (lf 102263507894330)) (node (node (lf 5838921751) (lf 114361826410556) (lf 5838921751) (lf 5838921751)) (lf 1441185969646010416) (lf 958515) (lf 12080037940)) (node (lf 4228079639) (lf 100344827885064449117683724) (lf 3162407) (lf 835662)) (node (lf 11745452171) (lf 122060489179290) (lf 3506545) (lf 87970459942926)))) (node (node (node (node (lf 1335435) (lf 5903633724897170210836) (lf 1335435) (lf 1335435)) (lf 97318524510351) (lf 1843297) (lf 3539327)) (node (node (lf 5301985295) (lf 108862389141536) (lf 5301985295) (lf 5301985295)) (lf 4094124085) (lf 7584194661) (lf 15033491552)) (node (node (lf 12416393365) (lf 114362363281476) (lf 12416393365) (lf 12416393365)) (lf 47834058006599) (lf 114852565098911132447113276) (lf 1135009369000722486)) (node (lf 10773348927598900822020) (lf 62128917192783) (lf 3547567) (lf 138553498501216))) (node (node (node (lf 188423) (lf 999887088273063958) (lf 188423) (lf 188423)) (lf 8781505959233624260750) (lf 123709622460577) (lf 12080021509)) (node (node (lf 5436219409) (lf 7010591501604692099110) (lf 5436219409) (lf 5436219409)) (lf 516155) (lf 7584211047) (lf 1026940570868416602)) (node (node (lf 12684894363) (lf 14899970140) (lf 12684894363) (lf 12684894363)) (lf 5973352521) (lf 3211529) (lf 112162668904506)) (node (lf 2751782949) (lf 1008921229187940496) (lf 3342673) (lf 81373255860236))) (node (node (node (lf 1384583) (lf 8117504223624242528278) (lf 1384583) (lf 1384583)) (lf 33538930286613) (lf 129757741613220) (lf 138546787041285)) (node (node (lf 10403094675) (lf 118759067680816) (lf 10403094675) (lf 10403094675)) (lf 1564858) (lf 13577312605488242360368) (lf 9297969756748374245422)) (node (lf 990879889287708812) (lf 6107553867) (lf 3293461) (lf 1135019264605536332)) (node (lf 15637749925) (lf 1794139) (lf 3424613) (lf 14899314700))) (node (node (node (lf 9597722763) (lf 114359544709146) (lf 9597722763) (lf 9597722763)) (lf 3825639449) (lf 893003) (lf 981896878013235276)) (node (node (lf 10134634630) (lf 127555966140476) (lf 10134634630) (lf 10134634630)) (lf 13356277955) (lf 8389566565) (lf 837768495193604148)) (node (lf 1288063580033433614) (lf 121509793849541) (lf 3359031) (lf 138546787303502)) (node (lf 12685025445) (lf 68725718605901) (lf 3449251) (lf 96766553096206))))))
set_option maxRecDepth 524288 in
private def p15822 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x65c22b451f8b26167c30f8988851f0b5c096828d09f6143c147848b090e262430b86090b9a0fa228ec50f0a5d0a2e289828a8523144c148428d8a260a3228bc50d0a2d1446286851e88ab143428e43e58a220f921f4c51107d10f8628883e087c714441f1444d889a115222bc44d08ad18ae022862a90df01144db46d18976269a366c1ed138d08960ea82248d9300d44bd432980960ca2338c04713410cae0ec832a836f01240db41b9809206e2193c04b064d0cb6025832c837701240dd40a9808a02a207fc04701fd03f602380fc814f011405340a3808a028a052c045014903b601a80ec81f7011c07d41ab806e06aa18bc039062d0c5601c8314863700e418d431980720c6218ec039063918ce02286328a5700dc29546678952279a299c4af13e10036299800c8cbb10d41ee465b8146020c042c0850935194644888f7084e23e2327c10d0062276a31ac89111d20bd446a4633818e18ae04280a48c53011402482388c2723bc17a88ac8c0f24f445c845312411766225853b87b22772295c05f003206aa28cc86f107a05d43f944658bb2181a161c50d12f906d627f84a500cb143428c401393e2004a02cc033006e084a009c6b10072279c03282c313ca0164009806713ea06d416e88c908ca18cc3158635094a13fc150899c88cb11941508671035e1942232c4cf0a1a11940d7852b0d92184c252853a8b1f0a9c01a803704e1119632d84ff0cb90b0e314803913ce01640338013036a00dc01c86670c721b3436882dd0cee0b0c22684cb035e231445782a103d2114c4dc858f08c918a601a803713e6193a032c6b10072279c45f862900c9251e4a382f880cb019412d8067050e0b7428082a513ea197413e88ea8c53019412d8067050e140415289bd0c6618a431a84a5058e26724dec2a50a020b2c32e827d055623a232ec65b0cba12944ce48bf80b2019c00981b500ca096c14389e50cce0b7431c86d1058622fa28dc50d0a3525360f4894c92fb14644be89bc8b6717d42d949f585960b04315499d8a1a267428c48bf835e09f445f49f3855209c24f8c033006e09240f6820e93df095413e827493db125c27749d793ae015a4f5c05713ae023a339c2ab0ce52796019803703e227924f4c4d3049213b24f3c47308b52796155821293c7061c45645e18bea17822a0c5fd0a82015a4e5c9cb00ad15be02b856f033127862ef85ff0c15277e08c80748ac718042b149dd87b601d24e7c123139d150e2a1805693b7276407386038b861566301855893b30cec1eb49d78a9214fa4eac3fd07fe1d921fdc7970f3e0fec3b649d3877601d24e8c2770c3216062ff85808bf3104c0b345e58bfe17e427e45c58bfa17122c7c5e50b1d15263018548939f033c03a49cd853e06a432646bf83c211e427640938126084235ec6bf0d7a01d22b7c56f0a7d150e2a180e70bda15724bcc3d700ae25e42e349cb8a8217f42dd45718bfa15c24e4c94705ed049e0938074938f0924269823a938b07bc01449c3819e06322e0c5ff0b8116d62ee85b49383034c03a49bf8b3e164a2f2c5f50bc9260628982d3130126f630989889377258c30249b98a260aec4c043e78a260afc09689b9051a122c1f349b9857e25222ecc6090bb1119e2278466898f131c29449b7818a029213cc0f704f1118e1918462936b26c414c49b392f2015a4d8c49907e916262ea8588879b0f241e649af898226a22f5c4c10a5112362f5848c8a6b14d430349ad873613724c6c51106ba129c4c6453b89fe14ec3028518935707d424d49a98bb614a24d2c4bb1349269e0f882ab134b025c10845cb8c2a172a297c4cd0a5d268e30386090b31176e28686130c2e14ec29a86050b9a268a29bc5370bb5268e1f283e308fe13d428b49a181c203fa4cfc50f0a2e26764c2899b8a1e131c29545e98a7617a424645cf8a6e173a4ccc4a707fe143c4ca8517132f181429d86130b3926561af84cd0a1e13d429483c307c1264e30485cc93230d9c1b1802887870f0c2e645e38bc618622d7c5f50b5d17c630386090be1263e4a285ee931b185c29a85cd0c2614ec30283ff0a2e13d41f0498b89822626287852a930f12d44ba498592fa184a2f1c5ff0bc5119e19184669307025c109498184b20a2a294c50f0a5125fe2e5897d8c2a18122bcc5f50af125ee06e80ec92f317b42a1432985fe0ca2112c049044a06da110c04903aa08840da4977806a047c03a432b86960caa181c04b06060c9a4bac1f109350cae024832a92e701240eb807492e30fb424d432b8372009c195496f80960d2c03a496d827604fc138456f8c0615ba4b4c1d312d125ae091818c92d301240c881b88b4f18042d343af875e01d22c5c50d0b16164429d85370c0a173c1f183e509ea11fc28f43e789f60f9a258c4b10a4514c628782db0a61259e1aa807492cb01a41ee49638c2a162a4b0c50f04b20a444a9852a878714d430b43bd877a01b41e1495f84fa0be24aec4b9056e148a4adc36507e9167628784cd0a5114e629c859c92b304b414845d7928a175a0bec0f702f9255e25c852692ab1474240828a929f07c414c452d8a1e14b22c6c50f129e14ec302894b0b1a14d430b852c92970a3427b894a92a7185c4a8c6090b19253e28786130a59253612b828a92970a3c240851892931444096828e928f165c4a2c6150c25) (q (ReplayFast.packedGroup 6 0xdd40454aa186a62a82561c301062d2b060848a4282370d4c08d83dc948b0d445224543805a150a55fc37101152aa62578aa893ab046c30445d5853e0af42ea49c9858e09f44e4898887f70acc4ab422b84560fec3c784010ec508ae4ea83fa843f087c115849a8a9f0364536408d811a153c0cc4abd804e008c18c807101d92aee01381aa95730364301c10d01ce180c1e8496580da25920cec1bf031e06724b3c0d312cd2ade11181b7003e028a55ac031067626ca559c3710172023a558c25f02160392557c263033128ce0608a32955b01ec044456f831e15ba2bac5410a7e152c2ac8574955703643274aa984a213ba553c34d06312a961aa84e91547034c1e245c7826a04c40144119807e04643f4423b891e124c11d45a187a616842e34aa181a20efa54fc2ff0631168e2d185c68233010c4068119153b046c1a480fb004a0c9a195c7ff05ea200208cc0410ff6010c406832b153a04642854a9d81f60cac011850b0373075c0dc46c9822a1b220fcc1f9052912ce259831108bd0e2625d82128197032c0698388936b04dc20389b49537030c4de4a9987920fa254bc023035513ce1f485cf0c3a1672278c4f3091e13c254ac4ad076613aa231c44f08c52a4e08c80fc952314d40324a8f896a0842546c989090e0a2a545c35106392a261a88316950f0c8c2ce861b0b660e4a542c4690482136a541c191036d05f616d817c950306a425a820c94ff049453ec0d1031929ee074826e94f3140415180648a5f0c1c2974a7788c225023acc4b50eb129d64c784d894e7046c07d4a7185d224621c7c48f092a0e221c3c38f09220e1a537c1f9053129b619882fd01ce296c18441b388c206ca535c02b017214f2534c0b5005600fc06b854294cf124c24c838a94cb09ac076485b808600fc42d4427884e24ea531c3090b4b16942a84a2980de28a2530c1250319297620f8a5c93f3101c4fc4a5f891e12541c549558976255252ec0710319296e2d2856094b301cc03583c494af0cdc2a04a5580e6094a4d1c95f1346294e250850114a30a940324a4f892212641064a4d839200bc01f81051365292e25d838c9493035c073457b8ab615ea2bac0e5000b0014044454f8aea153a523ca2d01cd291622c8318948703640734a418ab2039a2afc5750abd154e2a48552947f01e4050451380fe0304052448d8a2613e4246861b131113e627c8a3d931228ee4a9828a9473076c0d5426584aa09f413244d187fa134251bc0cf12d528d622c831c93bb10344ee457787921e5a238c5450aee11c2519c07f01450ca61a283288333063c0cc45d78bae10a2518c11701f928be06180a68acb03942ac8564944f0b1451344b1856e12c2516c54d0ab928ae12b829f051928a60348252944b26cc5124a2781ee2882512c5c707a5268615789a0941704b450549f1859a27c2511c4a708a9288613e825504ed0a6e0fa829b12f92846162812d1421287e0f882ab0529287609682bf0bd9282e15082bf141517b615085ec94230a845084a1b85b614b250cc48b0521285e16b852c942b07b410849f5835209c214bc2a913ea0aa414b495f854a257a14dc14b0535174612c82d10ba1284e28b89850a59284612c8a0a8bbf133429845d18ba2173c4df861d0bbe121c2984759835211722edc2d10eb113462ed852c8437027c268821a84f3096413c4a0f893208421e6c0f70799283612c828c9417162c1464a0983ae06ea503c13705bd281624583e8940725fc1f2494f8556253a500c11701f527fe0d489fd896a117a4fdc137136927e61b289dc93ef0d9420383f493eb0a640fa82e29397272c1d449f38b9e27c630e852c93d7185c29a851693cf129427f85168a4f104429349e583e20a524eec4bb012e0e2a4ddc2cd0a59252e03289bb0519102e205894a93b7062c22549cf82d221524e6c8a5113e0e443fb43e193260f824e3c3090b4a015a189c4b30626116a4dec081014526de08c80fa934f12e429049a18972148a4cfc2a9053126760f08286930707142a0497d83ea0a52288c51107c902a604080a88c27184c471497b90aa0f2c489451192fe14424b0c40d0895256607c85630a7925560f6849a929b103c4ab494b896e148249ec0810149231606380a6917f12dc45cc4110a4122be1ae83e08cb71fdc0b887e88c2b0d7c1f0460981c203ea300c4a70802267a2ffc16f115917f606280a6801b003429e45fb805627aa2fac50d12a917ce022865a8bdb14344a545e7854227322efc51312b1177616989608bab144c4a645d383c2273a2dec4bb1305039601680e4833f00bc0cf419b805e066a0cec02f033906660178198861700c4185430980620c22186c03106190236015808c811300ac044408b8056022a047c02b011d03e601f80f8814300f405041b3808206ca0d8c04103610c3e018830e834300bc0d040e7805a039a192c043064915fe30a857e8b4717b42d145738bda15ca2a6c5ed0a9916a62f685bc8b4317b42d4459f8bfa16822adc5fd0ab516162cf85848ad7167c2b545b18bba16c22b4c5dd0ad112362fa848c8b9b17d42f9457d8bfe15f22e4c5ff0bbd16562ca85d28b4b16542d245bf8b2a17222c9c5950b7d15de2ea85e68aeb17542ba400d8c0200322a3c6010aed13f62fd84fc80af151c02b45458a8a015a29fc53f00ad14f629e80568a5f) (ReplayFast.packedGroup 6 0x2d7e26683e096bb0ff44f3456f837e15ba5acc2ed11d526c65ac84091361113622689e113cd2d6e06b8542851f0b5c14746bf849e1afa5acc2af026e0a6214ac1090a8502762698249052900361ad839b09860e541c9809b013a00325abc3b307160e1c52f836315aa2a525aac2d105212d4603483be89b3130c1cf84d88c5312bc57f81ed0a66092431484ed09de2d445274a8583d20a2a45cc4a311710c5e17f831692a725444c9895293d312bc4f44a81873e137222dc4c109b10dde26c845b06ed28663ac8a851501254e50c83e88f6312541c64489891214722e8c0f70f610c7e2e883e4851f0a3c4a9852c801b0c7c0064485937e187c2c885cf0792262424283e889fb096416984fc96a707b411c42038922125427641fb83f6080c24d4b5183be274a5a7c0df161d2d361d984f0969702441b3838a951f07c45474b4995fa0b0a4bbc01712ed2bb625784ec950f130454349f78ce227da28bc4a10a2d25de02e80ec8a4f07844bb44b7896e149a35fc1dd15da1afa24ec4c109392a7e0f68a80951b0f0c2944a3d85aa133c0f48a3c9497125c10847b5895e08423b8c407149518560ea8a9e8bcb030c052458d8ee21e041cd87b486d70b042c6436989320da41b580590051148620483fa8a1f12ac290448d899a0d6c24644838a1e120a27ecafd160912261e186148907120c27e85e5137e186454644838912120a4d5c4d313552bfe2698afe94ab01b452a4b47896e10462088525855e14924d8c137136125d60f689a483470ac40f889750b7a068c1c04b45869a0c722bfc57f0b2d2d0e0f685bc898b090c26284dc88bf00e401b845e968304dc0fa899e967f134c1714b3d85c6287a22dc469060e116a59dc2e313592ce624c820e966f01cc0db4b35826e253a599c2ab156d2cc61548ab6965f04b415f8a2a965b0dac1b48029034609b2595c2b1012e299c4d24b2982d20be2592c4c316492c9e18c8386947f12dc51f4b2587361362591c2df046d069e20680970712069a590c4690eb12c4e06f80ec87130ac40c480eb1629069e25d849714be0e2402c81a7075d0ed60f783b4852b07b458984bb03da27fc0d48294962712d44ff8b1316392c7e01b803304152c764ff875906a20c52468c2f311a12c6e0a182129633068c1094b1781c226da58ac40d012e059a4d6c2a713c922e626189ac8aa7154c45c4b138602126a1d3c3010629015e02b8593074d2c460b48886961f04840764237846e21bc11f4b0d804202922c1c387071600e44c84579858e262a1f0c52907920f8430b4275895e13ba10cc1e904b206bc13a82190af2160a38ec71d05820aec39a471d8ea60b1c38e4b0b912221e40b58802937325144b18989090e26e2584c30307e92c1e2438988889b129427f844c8b8f10141f8cb070b8e0fc2583c36907dd292e1b280971495280e1ae83ff1406279a1dac1a303290ebe1da83ae841b12bc0f8820c960b0a84032860512c60b044dc8487058511d6302848708e92bfe0f684af09352b1e0328985930a286a55bc40513f528e625d838914720842288c35d07fe1442557c50b087e13c24e9c3b913a51276250849c950f12841614a41821a2902046c1bf011912ce15884b28b470cd42d14a69820629a227cc4cd150d120e24184f88b4b041c2d2430986860c22550c1bf155d2a7e0628ab68d7f12bc35f4a838212039a0d9c1c5036506ae0ef81aa94cb0d2c1934a3f856a149a08ac115158d27ae219811a930310fc5504199837e06624aac11f14c9118e2648462917302b451f41d383a62a0a08cc03d02311a761a28a9e8a3f0b4c28f8980893b27ac4c44381932204bc14c421b893a086c3ce84a309421d9445c879e852b25541c0820e84371a743a482ab03e212044d0879f094e1d9436887a1048209243ba82950dda147430d85790435271604b836507ea0e3424d8131026a0c444e24a158492285234ec69d0e162bfc3d0469d85621a743cf849d0a451a76158869f0d3a1294253879b09661d9257fc257053e2bfa23ac96305150c4e23a8312896706a42de84b303e607bc01480e904e12c0e1b2840707e52c06159852295ff0b0457e429585720a5257ec47d090228f257dc4730eb1049e0f081268b47041c17e83cb061a168c1e945f1884217c257cc347065916961e580db01f10c2e01f81070a8107de02a8051011e1694185408583ee08cc0424af7818e24f251ac351146906ae22c81aa95eb036408680e695e7044c2a0430982260f5a001c0310b3e1504001830895e30db41df4aef80360c52576c48f092e08324b3c1e312cd2b6606883c68be712b424d45f186720dbc56c83088bd3087c06285f2847b17c426e4235847a125c11a444f889e12fc2f4456b8c2e2544506417d82fa15ac30f853095d7030c49e4ae9943605f42b4861c949304045244ae786e62b8e03c8ae295cb01bc035818c95c702b40454ae1886e063256fc4d507792b7606380a48cbb0d24092865c95b7152c04589d786da0c5210ac07b0172275c55f420b8416124c10a4a4187a629042e14ad98b460f4256bc347064d2b561a8831895a70bfc1a2831495a30d3c1ee4abf81722afa567c0b906e62b3603d808a83cb079403a4acb824a030c0c641d783ae0a1a564c473095213b2563c0dd01f5295e0218a568023004400b8074802b003c00a8074958b))) (q (ReplayFast.packedGroup 6 0x171a0d1c00f034517fe0078b2c875f003c1d743f1801e0fc22f9c00f13a50e0600783808967003c2594127801e049a2ecc00f1389175e00789668bab003c2ec453b801e14ea2e9c00f0ba516d600789908b37003c4b9458f801e25ba014c00f005101d6007807488cf04fc09e8a1505c506be0d784670bc614720ecc1bb14120764285456f801e0d4c4e045338cb605ec0b988408a23010c288452380862bca28bc02f0add028e1cd80a28a2b129451d40038202000a1b4c0d91561089e062822680d700fc03541a789220da2072c2b1034d004e16389b88007035c072400186e2000c2a5808b000200240094511817a2e5a26dc89105d623a224ec53512a2095c53c8481051511ee09b83f4873b05ac3f243998d360ff4359436786ce0e6433e436793f20d9a1ccc69f0d160e641ce8401134e1aca1cec045008e217c407805d00b6012c0c6889a81370d6c1ce809b07290d9e20c83670d3d117e0b981710fcd117602e805b03190d9e02e805b031a1a2c022804706ce1174212881102de218222ec04b008a228c3fa839111390d9e0258045102d0c5e0228047061b206c2ff886c8607030c4b542e98b6a17da041c633014e02941e283bf0106134c2f941e5801e079216ac2fd06620c32159c1dd04d62a5c4aa41e9830e175c4c540c1805a00ac3de40a386b6130c1c9406780ce2254174888c80cf0bd45ac4063895211cc22e4039801e011c4ef403380420d9c5a58aa70719004e01883710672271a007c0130066018c0338253001e0ac458f40378c1a115201ac5010a2d003e01a80130daa00cc007806300ce094c01a80330c7200dc36b8a530c0a258c2ea82b30ced003e00986490066189c121806300ce094c00780a30c7a027c3ff4013802600de019806300ce0adc58f834b04a500d6019806300ce07a41298303006a07a40198063006e019c01c8253116500e616a81e90da6090c18b403585aa07a4369831704860b540f486d3062e00cc0318035006e00e403382530596209c22f864b04c6098417b80c10b361b2c2e6849f16de064a22fc03300c6019c0f48253062e0b543698b490b1e0b721f1c257147907a60f48013069712ac29141e9862e133c16a829d056e0d2c0f4851f0cc10d2e16a867286070adc58f42d5862e0b2c16a858f06060d2c30b853514a619021a5c98b06050b5616a8317806618ba16ac303094219b415082c385aa0b0a181c3030d550b0e0f482c286071454009c4af00250ace1558b1e8327130426d4059807e2d6a019c033006e00e44fe86a28067195c1818059006619b202cc1930b1e1ac432082a5036900ce35b8033006e07b429986ab0982127c51d86b100b212e4159829d041e190412089c8860718144a286b70cae14c435b84cd0d110bb6163849c85cf00fc4ac423f89421152119c4a70a2108b60ba883e84470f8c4bf8b0683af10244d34193855a0162060c4b508bd01660f684b900b1021602480450932125411f406b810a1f0403580411086216c25d84af096a064c43581d7068e03044308b050d05075e03584b5095e12ec01e87e710b60c5c42b81d710c2031c1e041d790b60104421806b095e12d40c9886b097602143e08b0506e21a0a0c9c1d9069611ea042c03d0fce021451940c1868e0d14430837110ad021601e87e70082210c11888510446211c04282e71099021601e87e70082210c11888510446211c15882ed05d220fc425812303ad01ae01e87e70082210c42d808500da01ac11682330606126a035c03d0fce021406080c500d6010442181b703a6064c1074085807a1f9c020884310b6021459b4b05960a135c4234b378146008400f8b37064d021601e87e70082210c04280a4960b13540208843007a1f9c11181d516091b8e16682bf0dc52e6e0928b9a973b0f2c5204b9b81560632148c2590521089e11380a2973328b45664b97866626ca5cac337136526f606289bc972703642a14b91852e0b7a03fc07f010205925adc10116b52e3e08b818c95e70cd45794b8d822e18225c5c0dd14e52e2621983ee94af073c52b49bd844e26f25c3c0b715592e161b9808e836701e4044400b836611840058324970710cc1ee4b81815602922fec2270bf9132e02081c50a7d001e00380888363070c13981b0859f0114024823e8433132c167821896ff01c403982868eb70a7c3ad46ff854a0a8437f4b7d8a12112a53fc43f14fd2d26165824311ad2c1e1508454926311dc23c8074902f24c440b8391125527be40c886902de22aa450c935125e0e4440d489b82de226c1c888a092a70b1c4f74485879621b2168c18716910b0e26782c284f30b4413c4291879212144a982910c2e2c1a582c0c504a528ee27f8b0485870b0c4c484f714752dee169898a96f312840324b7789562c025bac84f02de200a233c4c908cd2dce1af83e496930b144af49f393e60f9223ac2c115fa2d2423a80648adf01042b743e3825a0f8a5b8c605036928562578a1496df236422988b2942f251450b4a0b87ee10c41fa43e387c613ec5054961876625822b2c0d7020215925b6c2a1051d2dae25d8b6a943b183c50e4b6b834e068a5b4c40d012e2d5e25d8b56895b12b44d54b5f86be2d7a5b3c40f134d2d9623984ea96c7090c45c4a49931a14b2049c4af012516de5168a488b0b16142db4b618722218a0f2c35503c9) (q (ReplayFast.packedGroup 6 0x249a426c93910d20f2c49644f387920d7c279484b81ae0a522edc84b0bb61cc2425c2db0e611bbe2808712835f1dec377878b0e6606bc3d343e989822a341f44841908224fa408c28510210ede1db83b100e9211e0388b50908b07bc014484390de0c32420c8ad084624ea41fc5cf07d11c4614f8710907711d43844417882e24fa41cc2df12311fd63fa817b107d020e06380828f9724bc4a18461119d0cf619b833d12391f1e3e58887016e1f1a3e5c0bb016a1f2a3dcc34f0f7120de4968a771199092e125824d00e9093e127825100e913be248849509dd2086280870a902f1d0c2fb8722857b0af45424811850601d228dc995132e146a27dc27d09f5203e1fe8794871708a417040c5818a18ac10f436387160d8c59347fd927e24d421288ac843b0874114849a8fe31fc43fe817702f21fa23fec7ed02f620e23f8c80910aa05d443e432585fa0cc419247ef89aa2962148c91710d205ec40c41e9859a07a2048c0b9052100ce04880328c4f0ac431347eb81722e123e0ca090f810b4e05b808e80a30b4c028467b820219ea336c1090cd91f9e08b89c286ef128c1bb462989a618a22ecc4b50bb1068e25d81a2870312641c046e385921b8a369c0430da50e661cc869e85d703441e2406780ce0baa3f2c0b917311f8e4778a7111c51f76436888302ea206a3eac0af01761ff23e2c98b131e064a3e0c1d304d902fe05980bf0ffd1ef605b80b911b908f6250823d16f108b611688828f730d4c1c347b796ea22423d8c84902e2235a36bc23101511b5605780b50f7510561f584148d2b1a54452421189760842247c48f0f611a8e409887f02ea218a31ac6350d451a6634c8873108205dc44a46998d3221f40b888388d3305b44e7462582d62022299c6990a661fb40b788388a6705ac0b487e88a332114588887488cb14cc43b439d88ca18941ce85188da700fc42c46cb85421bea35bc887111e0bbc44544658c4a20da0dbc027036d081e4b28a6083c7078c23241fd83fa081c24d46b58922283a358c48f149504e61a4832c802b12ec1c540118022005409c420589222ce20b0c15f040a0582357c10917251aae09980288d5300fc35441d58092075403a403d807a1f9233cc0c3171d182630488768b3f22243ff816f109114ce4448169109111be1d1839f0cf10c3e2998809112a05bc42a400186e22afc000854b08de167c18746a9807a1f8a352c0b9015a204a25fc339097d06ce3ec81b310250226559808900f2202a344c7f70f9201e43444465808a1192351c88911aa0bc4469428184e60a02350c6a10d4602e405987b68d471f1405687f08d4302d405e80af0f71002e19b800a8d3321cc3fb817510811a56409816f10c513860c4818b00e9137e270847d09bd0bae469888905d6235a344c7c9104a16dc4204635848218d417982ef111919ce0848672868b012c1a280748d0f25a41384683838e17ea33dc0d701f119de03c85b68ce70434080883a8cdb040c08888208cd7010c5ca46618462074a32dc12515a1153e1b7854e842b0ce410a465786720bf425f4655808200f43f7464b9182070446942d594b60b52116c64b045a05a43f3464b90e208b43fa45b78b6e022231fc10b0a85172e2e5863f0fba0dbc3ea463f86e20dcc49146018ffe21dc0ba88488b97247c3ec83751265169e3dd83910fad0a4619c8000834304b42e58963140a25220cfc5010c0101460968290800f000c2ae854d0ae606840cf8051000d15d60168574864f030c58683268017151c2d3800a8b6b034c2748355078108960c8822500920d4422c81fb0b6a2b0a31ec3cb0c73035c520447584ae0a7c280847489af13e426b82d8845b05ac116462581de14640b4816f0fd511960628074884f109c49a42cf8926123c167422f845e18cc24d42af855e2532151c501054613f222aca3110a910a6214846508a9188e0a088888ad715ac5bd45f7858e0a8412c801315fa181458345e383c2077410545c981ae2ac22d8c0ad155916b601580b7136516ae083833507960f52286c0b9159913ee163894714351276151849c897f2afc1b88a6289130484568444f83b609b21e3c4fb05190de61fc83fa812b0d541e34037854e253c0f889f5096a06a458d402f8912178c352802f012a0de401b8b690cf50de601786a886270ecc54a849513b9025601b867b012a0de4354831308e625845a685d30a150de602f805d0c4a11cc2858759050d0256354806308e6188c1ec83db081a0ecc5a68a9503b6297c04a8074805f1a9401b802f06f214041528a530c1615f4132865486f318fc158863f0cf6188c1bc82a1096618f435043798c4619ec31f86270cd500de28684a707fe0d741bc85ad0b5616bc2d885c90c1a17dc31c8037097e113c529845503ce0a743508a190c7d00de25383790b5a172431c8037054a1aa43508afb0c7d19260ee82868c830eec4ed45f585420b044c4861712a214d428d84f70be9178e24485e30d321a94599866b0d6a0b044cd8617093a18f431f86950d421a1c59082d88bc70a741508699156e19aa01bc4a707fe00dc1bc448996ce1aba231c2c709110b6623185e30b3906be16c81ae86f300ac018835d07fe0de231ec4a5036a278431c40378b5e00da31cc02f006213fc22b462f9542098c2b9855d0005003e00789308c4f003c5b545c7801e) (ReplayFast.packedGroup 6 0x28dc53f850a854f059c1b1807113850a7e155818103f226d420c86d10052007c421421d855629bc36881f10b7a069404b80cb028e03b408f8abd161e0e1c552850a83f30aac06589b503f22c54587841d035107e615581f10b7a00a420686d1004e076c04b818909c20ebc1c38a45012e10343dc84da82671a942fd412f855600a436881f904522cf2065c12f129d00a64a78097055607c451c8381130e16f436881db097600a410e897c805304bc09980cb005213941c740cb870228a412980ed019e032c0ae83110d55099e1dd8aa884cb018457742598e1203d4394423985c62cfc11c4247808e14ca119c097062611cc2068b5684371fec13987e88353083422240658f4208cc3cf81a90dda133c03287490436253c09481370f1e14a44d4861b0c2e0fe411585e10a6a091c3cd80370e162084528424780ca1d240f882ab0b7a065c04b821b0d3e13fc0da8457054a0c1c385848f034508ce032874913621e3c23e8617132612e4119876506ba253c09483e507f21492119c4b900ca10443a441a980ca1d240d489a10f3d06a639587a1035203d438541a980ca1d2415387a1129e04a44f282b90d3e2cd43c789bb03521d941ae898d13e60de43cf41a9854e27944ba82290345019639587a104b201943ce82470e1615e430d85cd03521bb451e82a10f3e28fc24c41a9835208cc3cf41a98e561e84032879d0af207b430d85cd0982091c385821b0a2a06a43cd42338eea091c385872b0f4201943ce85790c2e14843c783fb07f2264c11940658f420994150821b058601943764265848e1c2c5bb879e848f1e84123895d0f3d091e123879d14a6120c3024247848e0adc1a542478f3e096c41084d5053e095c10d8a790c161814308857d12c614e415e872b057609f44af8a0d04ca099c17b81c70176091c2bd8ac08517106c581406585ae120c2f7860500ca26fc30f847c80cb0a8410d8065104213dc0da879b051607b404e8487078d120e4a2847d8b3a1dd21e3c2b114321e720d0c963025a0afc1e381a085b7128c59241d784ae0a7c16084c104fa004c2b586b50b2e2ca20cdc4b905b6066c3b0852507f2075a16dc19b13621d8a0cdc7610e7e066c1fd852107f21d8c0ebcb5f0eb9066e38082cd0ec20a7c12b819b09060f240eb87628337075c4d3876307f226543ae40f585b6140412a82a504fa16644c281b500ca11f44c486b50c32187c07a857d0b0214e4132826712a6257c0e3818f0336157c541459984fa0a9428089c905ee11f45488598888700d422146cb87f2269a0f9c1f3108917de01a820d07b60f64127820d087213c4284842d0c2515de171806688c70a94365422f822a2a4c137420d881e08343d7820d081e10141fc87330ef61e5c23185770f15083620283f9041a08bc27587988beb09d4176caff0c661b32117c20d045d0a6e3718918845f10341fc822f05da266440b422f8ea6284439a420d806a14742248b3d09a60a6c25782ab049208bc44e820c8a3b101420e44eb8e5217dc3a342ed8e4217dc39f4233825a2dca111c2a904dd06a61588a18806b103c20281a90f2e06a42028795044606a420283f905da0fe416684eb0c2e14d44f38233006913ae28e877285db130417643e18c0a251418fc59d0ee50bb62fa8746846700dc3c84223880a1e640d4c40d081e0fe40d4822305da1db41ae823285db0bb418f876a84671d441198732863f1cfc09689ae85db0d7443d87310e9e08ce096831e844710343b7840f0f5e06a41fc84a704461d4a0d4c1a9081a103c1fc82330eda0bb43b58297025226ba119c1a9081e0fe41ae82330f5613041f088a2846721ec4c68a1b0e6106a63d6840f081a1dbc3d78735058a0fe40d4871309d60a944d1860b046605a42c08a2083530aa414b8129028e280c13881a90f49228e3c5887b0f110bb63b687010ed60bb4390489d92d22d4a449c099072900d601a870889d700d438944938926125c27540fd81fe01a607e801d00d20292338c671061d1a6629985fd0d3105ce15c817290eb021c43a487184b22d521b5c2a106d50a06082828086f70dec438487b931a17aa000c3390001085601682148bb3101c2ec428183860a0231ec3350c7919ce08b8a7c824f034c1a981268c970e4444943b7876e19ca0bcc87b0c9505ce0bc817302da1fb244dc8fb11f2108447b4823838a19aa40fc6d510ea1f2211dc23b103d19ce24989ec8cdb19b4339481f83da226c10746738ce6208c083881e913725a411a438f86220e3a35ac2c713a214c2358c1f109721ac435a849a85d70d3417548938666272a447c4a916c90fa61e483e89117263c2ce487f89fe1d2a26dcb7f0a1508ce280823289331bb43b28b630ee906b60d68099046909d6269824904e9125626d88f0832b12640ca44918922125427548238cda19cc411487b8386073445e48758daa02b43fb463f839a02c431f4873839a073c47343c580e201a41e2480f901e1eaa213c4271159201e371880690e30d341d3407d80f601f43dd436986d2220a2f4c63309ce13942f4436991c61f7c41a88fd11de0da45168b8690d703444b54807900e21ec0ba885090c31acc42fc4010cf9216e10e82e089d32b740108ad6812b034c274809482f321cc3fb817911292166403885102de224a176c50105d90c7618e831b00e62aea42bc343066e)))) (q (q (ReplayFast.packedGroup 6 0x2602487fb008e1fa402087e100121b5405d8001040218bc3fc400984b6011c3f480410fc2000c2ae854d0ab200b408181810096203402487fb00360464411881d00d21fe4037853f148a01243fd81c100020064400804b101a08043dd8089000a0022037c04b101a006c19880be80d3096c02387e900821f84001855d0ae601240cc87fa8083096c02387e902060064400804b101a01243fd801b00c209ac3fc806900821eec0cc85170ae20cc42a5880b13ae023a020c04703020102034c181008e1b54020c1430a65006602480470fd2086c0408019008201a43f0404181a61eec01580810096203400d806101ba1fdc43a8041066e0cc440e880b062a291456a836d0ff21144031806e8083020402480470ff61fa4082804101b60bc43f68145100503763dd80810092011c10d87fb03861fa4082805d0232053c09d88030fda036c40d80f90ac60bbc00089c3086e10d44098815067e29aa069c14d02b203743fb401981a61fe400c82090402200c17780008033096c00c80d30ff20204024804704361fec0e187e9020a012c40681190f7600ac07087e10cf6097c2b3880303fe000405b85ad0cd60cc440e81ab1015038612d897681bb0bc440140d3808e098412e87e11006053c0a285328103020412d80470fd2012c406881b0796205413d805d00c20f744bb84350fc21fdc130825f06561fe40ff8802817f29144054081808e1fa402487fb010202fc2c38280817f012c406881306660124023821b0c421fa440d83cb102a1fec0e18105023214444d987f7086a19641d086528103012c40680470fd20f2c40a806100ba2e0c40d406f80921fec0c780470fd2016c02f821b00de1f844bb825b033a15b42b885470a9606c4169821700e3094c000406f84c201a62b2867a800b0d540de8335000a0704400800101a600e43f483cb06aa034c01c87e901ae180c20f8aa4800b0cd40e1811910ea1fdc084802b0a7e152400285428083070c13982e68013142440a40078082260a000c06f0002001c444800900d21804061811d03190026003888900d201bc3008009104e001c444806900de21dc30080c3000202040ab8a6111c2063446f8af500e21574041854d159e2372040c8270002001c444806900de1804424830311a623542e485570aba158c0408007111201a4424806f10ee180406180011596063446f80710b4a0c9c46d40818002001c444806900de1804424887702ee235c18188d304e622f411888c503a623743de88b3043a2932037c0bf11c201bc04088db000e22240348849000204ec41380dd11ba0ccc07087ff1596237c1e584210c05038605f88e1000e222403488490276209c09e87cd01ba2374080806f0295037600388890276209c037808111b601a44248a7f11be0cd45ce406f800e01bc4444081800e222405f806f010102fe00386228103001c444808111c2001c4448aeb0ffe04ec4138007111201a442481010002039c0a5855d11ba1534068834715e22b8a045c0c914c101be034884901b6035c131887680d3045c30480010cf22e3c3ff80c90f9a01a42a585b080d301a44138a9311a6042c2ad8a4280d3037450040098a261f32000c069000228c4424400180d206dc0a4806f104e00043de80be8003107c0a4817911c206cc46f806f104e237443b800111b600240a687cd00f6022c2a585c50b5500261b980be8003107c0a4817911c206cc46f806f104e000407088dd067e041c07785f107a2002430085c30a2615243e687bd1589000646e833f020e21dc1e588db029a1f343de807b06e6022c2a8859306520eb446c84bf00020bec53288e4817f05343e6406f82f221dc470810101b6052446e841f01ce15742a681b311be0cfc30183cb11b60ca446c836f0a1a1f340648513017e01bc099417982f2098e09d882682f306dc470814911ba2bac3ff810101ae05e20dbc43111c506ce21a88e282f302040a5ca4715cd052621b88e2810304f43e640699112001e0bc87cd0292060403484650b3e212457b88dd043a02045c0803f0f6206cc003814711c20dcc2fd80df12aa22cc0df86d71179001e4138069109206042cf846501022e0457b88dd043a00fc42580691092209c06b81790f9a06042cf846515ee23740408b810f620a7c470814b054e2394541855d057a0db41b888d905760a9c47288d5037a1f344598263037e001c45e8451046206dc54442bd8a9a023a15dc36d06e228d446c42a783960714459866111790a7e0348849104e035c0bc87cd0302167c2328af711ba2a0c2ae854d0fd505e603481810a26167a0a4c18100d2119431a817902921f320bcc069109206042cf84650c6a1ec40a588e115ee237410e8081170200fc0d983730bf61b5c0bc421d86660ce446d80e186522362034c0ff01c221dc0b580690ffd06ce081810910920454413406f80ba01bc03884e08267040406b805901ce06f42b083450b7e276446c40898d4a06cc3528088825f108449d40298052007c0f882ab097604bc24d809703f20874368829f0fce059c1bf837d10de16f40c88133030e0192099c6d10fce025c06589b706da195441287c911322214452888d0672070c0858132853f0aac368802914de12ec00f886f025e07e404b81f10b7a069424d821d05760a9c0a086a1053e1a2215dc6d1012e0aac1be8aa502ce) (q (ReplayFast.packedGroup 6 0x1174430839901a60c3a003c03b07f20024003800480131a5c004813702521ae4008868b0d72167430d86170b9a14d402486b9099a00141cb847f06be0d6c33f83b30d86294c26284dd0c8a18c412082a903ea2692024c6b90b3a185c4c98005072e2a6427c86c080231b14279869080131ae40048005008a011c008805903660b7c42c8a7f009101660ac86b88093012c023890310a20f2c487401180ba016c02f80610021002620e8137000a10dc0228047001100ee01d800500ba016c5708049008a011c01d83eb13dd012601d8049008a011c4f74049800a10bc20c403b862e050449f401b886e14ca00bc485125d001e02d80610a1e102c1e0400580ba016c002800700761a4a003c68b000a001c022804b08322282003c00502f2001c3568017000a1a04237818f134e24cc0cc8684802f001400386ad00e2005c25184c100960124346862d0746232c492801b048213742f789450af2194a00dc4c10092011411a868f0572266c2308a74802f005c002c0590cfa001c02c86ad000a020400d8061062a172c02280470d160e6c0b7813d0d45020635c84050d3621ec33e4005800a103c35940058d5a01c402280050096012404289a70c6e1a142518081048208d436786910572266c1cd861b124a17340d08b248103130434888b90bde2514298866480b3103402c808506da107c0228005134e27e404b89dd0d8a1a44040835903562b8c2a8859d02ea165430b899308060f92042c9a70db1016635c8059081a018425d809706c5020602580450b4e1f6202cc0070d5a27e4345869b06be167404086170cde14d452980370c8500ee0c6816e802f11740b74007813e06c40038693059618b404282cf13560b04334400783621a4c0d8809f09aa012c00d8045008e018400288551216241c1998007105e06dc1b6815b062a2402003c00704b6027c485804b120e0ccc022800501660124464804710aa005c0d884d500ba016c01d805f00c200b40808003123215742d48823136605d41d583a9123607040df887d080229240008917089a138c1f5888f0d79001e04f890b0096241c1998045000a02cc02488c9008e215400b81b109aa00ec4bb882f005a040400383a90c9616e40e081bf0a92000445b8ae304021f4a003c04b120e011c42a8333008a0014059891909aa016400385bb02ea0eac43e84011492245c1f586c1033e1912003c04710aa040401680491192001c239891a836f02cc1d485b90a9205d4571887d02861f4a02cc52b116e012446481bf0096241c0228005008e215402c8977105d056e1b78371122e056c3e94059866602cc02c40178362027c02e804b009200ec00b8045008e001434884ab160212c4076852b036e215448588c9120e20bc45b80b30666035c08081bf0a8506de34884ab036e02144d5866905821a4a0dbc2cd059218ea0d9c2c10ce906ae02280050096011c0d541b1813e012c0228047000a06740bd81ab96c221720cec90b0722241a04fc19d008a0014349809f04ea18ea0b7c0450096273400280470d2a05bc1c8885c83430e4423088ca833b012c022819d11421a2a0cec19d0466106a0cec41b083a101400d8061062a067423484f1092206842e5867c834307f423d838a833b1a9c34582d90d2d066642f8064831f0fe40f441818412057a0bcc40706cd0566094813706d619ba0a4c0d7029504ce022824680e3135402d805f042e090c038410989862a02082c163169e059a070c4630e22038207cc123050d0386231875081bb027c5b182e901b7130c1ad839b0729034e17083650976216c4ba40bf8dfe1d6a047c6ff0e35023608a816481130ff4096858b07ce173c50e4081854204b40d082bf0c0a17b45bc859109ea20fa03ec2cd057e1d02037c3a303d1010644a862510f90066289815c800b006402080051006011c299830f052619ba034c3350c05006600c880100b625ac025880d000a200c09f87ed008e1fa40a787e100d2206a020c0051006012c40680470fd201040a7813f0fc21fb440d845d00d3107c21b84351026205419983cb15710106023828900130b7c187400580820a8400287f7001204f44a7866e808300143fb8009008205541fd86b2808300143fb8009027a05343f0815500921fec02387e90c5e1fe429589a70082253c2f3867480830a943214009801225dc3dd80050fee00240a888190082202c1ba813b0fda01f400c880100921fec12d826b011a1fe2020c0050fee002409d87ed00fa1eec00c880100921fec00d80610082096c13587f9062a0db4046404192ee002600c880100921fec02387e900ba1f8431787f90012192400d806106320a744fa4009800a1fdc004825b0081002602387e900921fec31787f9001214aa020c04b101a202c19880470fd204043dd80030aba15842a685bf0112010440a83cb07a50106025880d008e1fa408080d714da0db44c040099016011c3f4810101ae012c406845105aa039a002c29d0096203402487fb008e1fa40c08103001201043fc852b08a201a43dd86d512ee1f840b3806f10160bf404081c5038207dc40e800106da0dc44098005012a10e440a4081809620344058331008e29a43f4406f8096203402487fb0232116440e81c5066e17ec1b6826480d301043fc820105e60002020c0410fc200244bb404180921fec023862f0fd1) (ReplayFast.packedGroup 6 0x7044614025828223ea00cc019152623a40488879004a10d45c588290216197447a804313d623dc026804501161f3a026c8e90386072446189691169011610a865b11e5009600c8045004a1f3c05c8052804b0114012804d11e9009600c81170a2603ec4018025016606fa026c04d11e6006454988e9012205540a68879105223e447d81130a9e014e02988f6809b006454988e9012201140aa814d10f220a406c88f9009a235457a85610b7e045c02988f7113602cc184880311fe0d440f14053886e19ca026c829009a014c31f880300fe1792022c8f9003201143e7814d012221e441480d9152623a4089809511ea010c19a8543039a072446a820111690256048887901b200640648a9311d2044c08b8513034204642a181bd03a2163c47f4045952623a447c8113012221e400c8117008a23d40d080fb022a009406a882915ae23dc0cf837111e606c40c88542808b024443c802b152623a447c80450a46152c5564045812221e403d8a9311d2006408b81cd03a2064446a88ff009e011447b4091971a0062027c65711e50066549809110f223a4448804f083e006432888f9084623ec0db80af022a20a40ae8513070a046417a88d5012a23fc0e886ae81232244027801911f2108c47d841f082900664ea809117160062048c9d51615013e549816b11ea224405788e9021e05b447c81a103320ca42748513022a23cc47b87cf0222013c048419982d623d40b688f9034222440578119022a04420b6c16b153a23d20b5c8910332275443c8a9311d205ac0b68a73100623c400e822705ea00020ccc11511f20cd44488043015e2a4c088c829022223e20c8c8e903920662088c891005a23a417a88d5022225e447481c30392230c45a8191044212520ccc199116902be05a80af0f9e144c40141a1867e06840dfcad711ed06de19a81a115ae23d20dac8f30b4600fc47f88f30796041c19b85a1036a235419b802b064a118423688c3144a18540568802836b0cdc01580b7039e28920d9c0350889066647481c3039a074446188d5033223fa0d8c043065223d20d5c0831005069e269821f09d9068e0a0887883430cd419d88f505fe23ca02bc0bd0666015c28983911005067e3f28a428337034c56c4199948a0094112418585fe2992062c5e9077a23141c180c4817f154c571408f817e023a0bfc95d0f5d05f60f78b188143211c53e409d813a020601b876f098202043808a530c0a2514298872081031c843b780810e7e00dc0cc876101ee085c2bc861d0ad218642e082c709820a5c5a08129002605f426883e902fe0f241e68183030a0d7c1b080a1079e155419a85c507ad06663b7808116761cfa01bc0370ede06643b68081167a1cfa0ccc76b006e1b943b7834b03320ad4380419986960a741f182ad0e7d00de01b809d83361db201bc0370e021c8407a876e806f027439f80370eda02043b74037806e06643b5419b83361dba0ccc4090a1d02765a080378ede00dc0fa876100261da42638617133e264c0948a9906be1d7201bc73f0ede00dc0cd876c81030b04040861713361da2040c2a10582254429a849d0bda06d438081290ece2c7457d89ff06021dac11f83f907ea00de5b680138f3202043cb8013006e1d1c158883a81030adc009c0810026255c3cb4013802600dc3a387290f321454151879115f61c22009c7290f2a128401b874705421e6416186eb03da130428a82a300261e4438485ef143102063cc8081013a25343cb409d87f200dc275408187f21e64040879500ca00dc3a3819900de22fc3b140818f3200dc3a3834b033100de59e82ab033e1e5401b894d00ca1e6425b876300de0fe44ab40378e5202743cb82a50e121e640cf8795058a262c30d85cd006e1e44040876309421dcc3c9846b1649067e04e82ab13421e5c1528709129e28540a187990446067c1428628813b1e6439481f5034201941578797013a1e4425284ff158d06860c384fb0e12267c0948ae90f0902060028799168e067c01440058102001204ec2cd04b206843a382a10139068601b8258813b0ac43ac804908d21d8c25382c30dd6027454f879504821f120cfc797006e1e4425284ff03e2067c14e831f0c36185c2f0853513ce0fe4115809700c216f4297848e833f0f843cb819f036a1e440248709005214043a384fd0e51067e0d0879683331e5c23a8709033e285c0cc86050f2201240d0c22b14461d8a0cfc2a10f2d066650b8b70800b00140fc4029800a00a20c7c00503e5063600285f6824f00140934179800a0eda0b7c0050a4d056e002881082b300141254133800a093a072c0050b05034e00284e0813f00142b74085800a0792007c005001d0206002862680eb00140d34071800a171a030c0050345017e00285fe80bb00141d7405b800a039202cc00507e1012e00285f2809300142594047800a1762022c0050bad00ee00285d48037001429d4017800a174a004c00500e9001e1cf8428800b1a5c0048007000a0114023801b000e0114023822d0012001421f804b008e004600b893a8013001402e8a7d0266001e008803b000e002409b8398801319bc09486b9058200240088059145626fc30f899b0091016609486b906d61932024c6b90d9e11d432340118d9600ea004c0090d7204a41b540098512001c01d83f907f61b1c1588045008e))) (q (q (ReplayFast.packedGroup 6 0x12bc109402187f2143c01087a70f1601543bd83230992013c3d7405587f2143c01087af00420fe42878275035d013e119809d06b60fe42878397072616cc399861b0bbd00860278a93046602741ff801307f2008403083b90776056c02b832d00ee1414101805507ea04dc16f871d12222414429863d105901de1dc83bb07f208cc04e83ff0026015c27384e5002e05bc03b81a9168a058409883ed12e20c140c7404f80c20ee4119807b0b6a139428583db009d01ee03083b900f615dc119809d07fe004c03f806080f7034c23c8aae80c3018423b847901a6140c022406180420fe4119809d07fe004c24884f100f6142c1fa83db07b204dc0ac806080f70fe40108233013a0ffc009803b1666018616e86e31235008604283f908d2022c2488233013a0ffc009803b00c20cb4194802107ea04f42e5403b89e20784249849109a6093401d80d316fe0fd42338135027e04ec343823680c311a404584f1010a09ec12083f9092208cc04e83ff00260fd41ff8013026e02a403d82e500c21ddc391874304321b9a042c469011613c4042850a811711a4119809d07fe004c1fc83bb077202441ed8433003601c404583ef03aa076c0ca4057877610cc093805681230fe4119809d07fe004c1dc832d07760e5c234850b02b6015454980910f1a1df43d487350e260d6c2648323144e16141c94091812a02bc048872f01ea1c32057c72301ea1c0a048c35b0646024204ac72701ea1c1a048c4f91062217449480d706862902045c4f104062e22042c3db07b204ca02ac11f02de2c4c02a407f85da2ccc16f407b826e1b8a03bc0630cce2b24447837b03f501860ce880880af0f6c0078203009a0fba02ac20307e9014e26989e904ce003a027c13315d9013621d818c808b112c28e844880870b344f885cf013a22bc25384f5142500c65458b4509e100ae0668084804b0184014402180da01cc202803a8033008400c80af112100660108019109e009440180ad02ea015c3e7402595d623f4289802100561f3c0b280b9016e10c447b80c511a9008601280310086226c32880211006006442781750345010e01080190f6e011447a83470062107c06883bf06da00844018019109e00ac41480d70202039c0ba855d10f215345718042808b009447c8019109e0f2c19a802b0c7220a2010c031083e009447c8021065e0cfc04188f6804300c4012804511ea013447b86510186009447c8019109e00ac41485e50a26008403b87cf009e014c02a81bd0322048c0044055805a0c2c56d405381862974018404d804a23e400c884f083e144c04187cf069a0d540da40458062009400c884f009a22443288af700890136018841f0a262bac3e78879009a0d1c041404d91ee0ca400c884f005620a408088f306e2067a018c031004a23e400c884f005620a406b860306760d0c19a88f311fe061447a4031804a23e400c884f005620a406b8101007e0f2c47a80e70aba00c455a804c80630064427802b1052035c08080e70ac216fc01288f900aa0f5a012c025112202bc00c884f005620a401f87b702d205c443c88f1137a0004029884b004a224400c884f02d221e4018807b11ed014e0e081c71186198445a402581160092021c13d0f9d009647e805311ee0064427802b1052035c080804300fe024454d813d10061f3c0a58024812301fc021801901521eda03fc019109e21e403f8169112101fe43c80430032213c0ba8a2f1005010e03f80950122224400c884f02e2010c4784095812a02460488acb100600ac4148019109e298406486770f9d025600c87b68123014c47b80bd1736224203fc07f1736014c47b8019109e00ac41480d7020200fc2a183330cba23d203fc05311ee224405e8019109e00ac41480d7007e0a5403dc3330672013447a405386a6014c43c8019109e05d40d5405394fe00c600c8af70f6d00ae018802b11ee034408e8ae111f900ae0188019109e01fc43c802b018605d4401402b8056200c03f8879003205d4427402b80a601fc43c83970062054447e8435029a12243e788f3070e172c03d80b906722afc3b08549006210d40a687cf0056047400c884f007e03cc29f81bd13860c0c004800106ae21ca029c03102a2014c47c833f0f9e02e447d837300fe21e45668019109e00fc01581070a96150443c80310032213c0ba88030032213c43c8a2f008605dc47840438bfa08c40218000811710d447e407f827600c202bc13d10f1014e0a68030809b0ca447940318032213c4488045006223e400c884f1122040c01f80df028e23ec0a187cf016a05c43db88f115ee26f447b8001067e0dcc17a88e912aa1a0c45a4031912200644278045009a23cc47e8031086623dc44880af085a00644278103007e050c3e781050056096c28388e90322140c13688ff12d20d0446185450b120a02026c8910032213c03f88fd006210cc47b842d11f60dbc19c8891015e00644278103007e1f3c0b181710f6e23c44de800105ea23a45be88ff039e17ea018c019109e224402680310a0e23a2018c891011623dc47d8053024200644278103007e0f74281806d069e0d2447f88f311ea0744018836f00ae1edc49e81628117048404540538242224402988fb084a23dc045c35307b901fe0a1804480a7224400c884f009b051c022c16910f1006600c88fc8087) (ReplayFast.packedGroup 6 0x15623b800480970924002404387760012014c3b10009001e25083fd000d00960128028806f000c11e40058f5a012c1ef809500060a3c3a78043006e015408c800500c9015604a804b0006146c3bc404386da0ffc021404b8096004c3988789012a01540328b310e1e03d43d64055812a000c00c82a90e1e289c2bf82d080971e2439882df0bb603dc091885501fa0482020c00300c100fe001811e802b12ec00a82eb071900d64bd8906805f0e8c1cf80b6805b220c0bb886c8037246440d817b10d90046103818b003600b41038011086a0a6c1038125005a00bc1ec818b01a6166c01a85e2805b0b7c008c02f040e10d40168010805f0aac10384350e3a20e2016c0cf0037078400d4001804223b400082f5115606240c5800f155d00ae0018018804f26244c68080800700b40018027005602e40888416804f009c012c9ad004a2cf2016c00300561064013802b000600a408880b9127d0026128809280070a74013802f008200b420f82a5129e00fc0c58141027604f4025801b001220cc0188939065e21a4083800301ae158432785bf12460f54194884c807f00bc14e802b008200b40c688ab007e0bcc000841d011500fe14e8283007e1adc17888d0805f00b41528713004e00a40158043002500b6013802b000a00ba015cb35004f118c15080270e3a00ac3a980650026292404e852d0092185c3a5853516b900ae016802708c60a8414e8283050a00ac02f83f9005e012425d809700b6015402e836316562d2c53380e904e229544b48b2280bf1c7403a805e8057008400b802b0e9a04e4284804d037620da016c71d005a01d628e8838805b00b438e8027053a000417788eb11da0b844ba802e805b118c38e8027005a00bc02fc2df122d00b614e8a7b007e0152013c71d08c6009c549805e804f0b7c23182a100be0a9414e88550a0e244c083802d04d6141445b875912361d341a1807503721f040138b43063604c448040758a0a246c13588b701d20ed446480750a2e118403f80ab120e22540ad80bd068e242a016c913020e20bc016800301ae1564099850512361d344b4834311921184265890701560ca40ad877112020d1c04e864f074a242a099c29d04e104c6229874a80bf0a7453d805f05be23ac178889500fe09ba097c3fd0025049e09b80b8824703dc22a402f805e004a090c6710079009601282290da1047e1558018823b0b7c25682e2811f257404740e192ba038208cc95d101d04564ae858c822725742e8411192ba08aa087c95d0cc5042e4ae865e8213257438f410592ba1ce2081c95d0e6d04064ae86f081f7257436f40f392ba1aea076c95d0efd03ae4ae870481cf25743aa40e592ba1bf206fc95d0e7503664ae871881ab257439240d192ba1cf2066c95d0f0103264ae86e8818b257437c40c392ba1c5205dc95d0e2d02e64ae8412816f25743af40b592ba1eca059c95d0de502c64ae8782815f25743ab40a992ba1cca04fc95d0f4502564ae87aa812325743d3408d86de0272015ca1513d200ac13a408b888a027c223408592ba1dea03fc15102760fd203dc93f025e24d203bc25705ae0a32031c18304fe0be2030c2b10031015e1e18988806300c40464055871212ec04b805d02fa0392029c10914ae1362027c633018e26ac053404b827625b40ee826e80830a14075826e807f0784227403d82e6010201dc0170a1500e626a83c4806b144c11a401183e2004414c402f87fe0272008c13d0022141c00c8039000100460f88011005e0a6458b8035028204ec01d8303127e21b449a87df127620d440d8107029100ee01a81f1053205040088440806b07c4547820b005e0a6400887b504221ac42218137056617e2017c635002207c41088a8f04160a6409d814104460c7400e40118076142c105803b005e03442f1812300122a4c1a389690f9600443c3402f83e21ed4108802f088a0ef2017c1f105321ed410886b1006a00ba01dc1f10f6a08441de820b03e21ed410881b306aa077c0cd403985de23ba018cb8d022a059a017c137082500762e5809c802f005c01781230316003c010823316fe26743248a3109e2018c21e8437065a2d14490892b10ca24dc30385a2802f00bc091818b001e0a0c518804b09e2124400e840500760fd451781d905c604f400b401d805e048c0c5800f0506012c2498a31083a11040a0899f05be09d45178806802f008401e802f024607840258017065e00740298b7f04b626b4371882b100a242448a88c7121a1f4408680b3038a15d2017c505008a0eec1dc801d005e078401c820d006200844f74031808a083457b8160805f0114106801d007e2bdc5498021040600bc119841f0cda20cc02788a7110e22a441e81cf01ae193c44b803100aa12a43e381a71465013e0108939004208cc20f88811556013c0b48866809f14640e780bb00aa248a01fc01d005e2a4c106802112820834010803f039e072c0e288b112d222ea01fc021041a19b40228233083e013c3ea805515f2015a01ec03f0079015e10687d50cda107c369833d12f224e202ac4d515a600c4369845110ae11c2027c66d114e1aa444387f3068602c44bc401d8042047c027804507760ee40ad820d022a03b4589801d073a1904052404f823e0544320800f029e053402a84f109262674135804e80ab047c35f804a809f)) (q (ReplayFast.packedGroup 6 0x1d400640098006002c01d80090086003a004c00b00060024022401180160f6c001800b0312017c0228017007600442da851d0c250046005800300be011400b803b0b6a0002005c41b0015003637182e1122d002e006800b028200443ee800b001a055c0a8814102aa004401685fd06060da2008c00d00ca00444f1800315ca055c3f38155022e02ac04a401180220034001801302821f9c04583f70171004e00680b90022019421380030a0627540344011801a000c008801302820284016837d01a5004e0088003002600a4041830c8027003405c8011002608b406b812705bd004e57b863307ed004633980111526142c5528612802329fc005400d80ca00343fe884106a6020c08d830c801b0034008886b000e004a008c06500f6001c008801385be1f8a006c00d00b2007c011886f01fe006c50387dc801b019449f812f000e02dc41c400b93c60192004c18b00b5001e00180091679001602a83d90075000e002803f001a004c00e800b000a000c00382cd150e140437b4013800e130416689890c3617342d985af000a000c543850109fe004c04e800b05be1bd4396835b01ba005436d401380820012006c0050006001c1668013001a2a1a009c007000a000c1668a87000e001400185010025002e0028003000e0b3407a8a87001600340094015896a0e6c45c80db06ee090404c80870475004e009828f0df500362608013004e0a3c024887e801700140208007000a15e430d85cd0b66000c16f80f509421304005809713f20e5c38186fb098a137428f86dd0482122c449823a801700140038579013a186c2e680f50e060d6c45c870d09ae1c1a002c007002a002c00c82df01c2003404e89f90ee20d340158365080e025c01287ef00720184002828700cd00962f586190b020b3403889f7004a0ca42198035018500ae1b284070bd6185c4a882cd018a042403b812907e62c2414589f70096040a006c0150032038400382df0bd6187c29c861712a218642c0861b0b9a16cc16684a300560314085810f0206035408480631172028c2468077048a0c840f5812b001900ae01280c301d6039406e88b901b609e407d82410359009651381d701cd006600580070bd618642c0861b0b66005416682ab004a2ccc09b89fb013a0fe403780d901be2884077802f15be0334351809901b5002e00385eb0c2e254430c8581002a0064005802b0062031402880e48063289c59781088057030c59780e68017001c20e80150bd618642c080190c3617342d982cd0982032c01280ff013a01ac01580c3020603cc076895304fa095406e809b11720b6c0518277048a0cdc00580f10a7900ae1ae84c1009d006616681050226288405d4015802a00642358090803b001c01282df059a00c200cc01508d21d6404f4015800e17ac30d85cd056200541208243003200740248a9f013a0b6c064401d856202cc4ba809d05b602c200cc0070bd6186c2e680150152090c120861712a20ac424f845b072e006404e89f9004a26944ba81e70dc204040968870803300740034015800e13040c984df0902128c24f8397013a01244fc8025015e1cb405a812d0bb9001e0bf804100ae1d4c38982bf02fe128402b808f0a02095c4a58129025a004c02b808f000e05fc00c8405002a00ac019851305be00f2019c007002a10140af86c90d3208141fa402b94a6182c2be8501032e09a4071818100550066202895a800f05fc02e806500ae023c3778b790c1e14dc30685cd013a025c25d84a10032061c00389f90ee2101c1cb803700661a744ad8add028a04fc262881f0fee209406087c9113e10ac08680bf15c6014c2a54007830e015c04780130112001c3a24037812e12ec4fc8407008e0e5c24b84bd006e090410781a50836016202ec057011e029c2508065030e0e8c2144057807e05fa018c0970fa6101c4fc84bb06ca0ac402480310066215456e830f101201fc03c80ad0b6e20ba027c94f143e04a415c80571531012e21980348013012c155805d149e07c400480bd009e25a4067402f805e0202034c09307ed0076042888b05b50056034813700e210dc21a843100d204f409d801d06522e3457582df052201b403e801510c605ec409401586e61efc3ed87d7002a1f0a036c82f10aa244c4838015121501a60388431086e01a4052808d00322adc070822f00e210dc2188069014a023455b801d0a260b7c3f8406980e210c421b806d00e6023455b8068811b054c00e407380da01c4218843716622e4438e89011216023448b406d80e601b4038843506a2142c5498a0b01f218ac5c887f0814b0e9c5054071814a01c40118a01018e2adc0528071003e179416f801a818f0294038801f0bca008c09f8a010fb90296038801f080a034405280c7088d0346186840500e2008c5398444816f0b3416280d0814f1004032402d805a246202dc189001e00ea027c05b014e013c05b40d78836035c22f87f481af106c42c406981c2006200ac0d707961084034400589aa0052000c0010009034e08e800480130024002402180420012067c2390009005e00b8004807700ec002404f809e001205ec5f5000902de13a8004815705e400240958f6a0012049c4910009022e27780048103135408a407582b20012030c4d51545003e007800480bf08cc002405d95fe001202dc4af0009) (ReplayFast.packedGroup 0 0xb0006004401080050012001c283804d0002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15822 : (runProg 6 (evenMask 217) (s15822,get4 s15822 0) p15822).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h42 h47 h64 h78 h86 h96 h103 h106 h123 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u22 := (R u86 Z1076 86)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u127 := (R u124 (R u123 (R u121 Z3026 121) 123) 124)
  have u115 := (R u124 (R u123 (R u121 Z3027 121) 123) 124)
  have u107 := (R u124 (R u123 (R u121 Z3028 121) 123) 124)
  have u91 := (R u124 (R u123 (R u121 Z3029 121) 123) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s15822 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z6991 u64 64) u128 128),(R u1 Z8 1),(R u1 Z8 1)⟩,(R u86 Z1114 86),Z2362,Z3866⟩,⟨⟨(R u65 Z212 65),(R (R Z7394 u64 64) u128 128),(R u65 Z212 65),(R u65 Z212 65)⟩,(R Z1418 u60 60),(R u53 Z2725 53),Z4488⟩,⟨⟨(R u4 Z548 4),(R (R Z7775 u64 64) u128 128),(R u4 Z548 4),(R u4 Z548 4)⟩,(R u65 Z1692 65),(R u57 Z2953 57),(R (R Z5353 u42 42) u106 106)⟩,⟨Z758,Z1957,Z3575,(R Z5736 u103 103)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z7048,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1160,Z2465,(R Z3914 u91 91)⟩,⟨⟨Z304,Z7475,Z304,Z304⟩,(R u32 Z1504 32),(R u53 Z2755 53),(R (R Z4565 u42 42) u106 106)⟩,⟨⟨(R u68 Z587 68),(R Z7812 u47 47),(R u68 Z587 68),(R u68 Z587 68)⟩,Z1776,(R (R (R Z3205 u122 122) u125 125) u128 128),(R (R (R Z5444 u42 42) u91 91) u106 106)⟩,⟨(R Z890 u22 22),Z2039,Z3635,(R (R (R Z5773 u42 42) u106 106) u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z7201 u64 64) u128 128),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,Z1182,(R Z2501 u128 128),(R (R Z4274 u42 42) u106 106)⟩,⟨⟨(R u68 Z361 68),(R (R Z7587 u64 64) u128 128),(R u68 Z361 68),(R u68 Z361 68)⟩,(R u32 Z1557 32),(R u53 Z2808 53),(R Z4632 u115 115)⟩,⟨⟨(R u78 Z682 78),(R (R Z7851 u64 64) u128 128),(R u78 Z682 78),(R u78 Z682 78)⟩,(R u4 Z1837 4),Z3353,(R Z5531 u127 127)⟩,⟨(R u4 Z976 4),(R Z2079 u103 103),Z3719,(R Z6761 u47 47)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z7280 u47 47),(R u68 Z163 68),(R u68 Z163 68)⟩,Z1302,Z2623,(R Z4362 u91 91)⟩,⟨⟨(R u65 Z424 65),(R (R Z7684 u64 64) u128 128),(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R (R Z1603 u79 79) u96 96) u127 127),(R Z2885 u64 64),(R (R Z5225 u42 42) u106 106)⟩,⟨(R u78 Z701 78),(R u53 Z1891 53),Z3420,(R (R (R Z5663 u42 42) u106 106) u107 107)⟩,⟨(R u68 Z1013 68),(R Z2316 u47 47),Z3780,(R (R Z6900 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z7008 u64 64) u128 128),(R u1 Z14 1),(R u1 Z14 1)⟩,(R u86 Z1119 86),(R u78 Z2384 78),Z3875⟩,⟨⟨(R (R Z249 u14 14) u22 22),(R (R Z7433 u64 64) u128 128),(R (R Z249 u14 14) u22 22),(R (R Z249 u14 14) u22 22)⟩,Z1447,(R u53 Z2732 53),(R (R (R Z4514 u42 42) u103 103) u106 106)⟩,⟨⟨(R u4 Z557 4),Z7783,(R u4 Z557 4),(R u4 Z557 4)⟩,(R Z1734 u42 42),(R u124 Z3098 124),(R (R Z5374 u42 42) u106 106)⟩,⟨(R u78 Z797 78),Z1973,Z3586,(R (R (R Z5757 u42 42) u106 106) u107 107)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z7136 u64 64) u128 128),(R u65 Z34 65),(R u65 Z34 65)⟩,Z1164,(R (R Z2478 u47 47) u64 64),(R Z4194 u91 91)⟩,⟨⟨(R (R Z333 u79 79) u103 103),Z7484,(R (R Z333 u79 79) u103 103),(R (R Z333 u79 79) u103 103)⟩,(R u78 Z1532 78),(R u117 Z2780 117),(R (R Z4573 u42 42) u106 106)⟩,⟨⟨Z599,(R (R Z7826 u64 64) u128 128),Z599,Z599⟩,(R (R Z1814 u103 103) u115 115),(R (R (R Z3232 u47 47) u59 59) u64 64),(R (R (R Z5465 u42 42) u91 91) u106 106)⟩,⟨(R u86 Z908 86),Z2053,Z3647,(R (R (R (R Z5782 u42 42) u106 106) u115 115) u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z7237 u64 64) u128 128),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,(R u86 Z1212 86),(R Z2505 u128 128),Z4298⟩,⟨⟨(R u68 Z371 68),(R (R Z7604 u64 64) u128 128),(R u68 Z371 68),(R u68 Z371 68)⟩,(R u32 (R u15 Z1561 15) 32),(R u53 Z2818 53),(R Z4674 u115 115)⟩,⟨(R u78 Z686 78),(R u68 Z1853 68),Z3373,(R (R Z5544 u42 42) u106 106)⟩,⟨(R u4 Z984 4),(R u57 Z2095 57),Z3732,(R (R Z6792 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z7289 u64 64) u128 128),(R u68 Z168 68),(R u68 Z168 68)⟩,Z1313,Z2666,(R Z4380 u103 103)⟩,⟨⟨(R u78 Z472 78),(R (R Z7696 u64 64) u128 128),(R u78 Z472 78),(R u78 Z472 78)⟩,(R u32 Z1611 32),Z2904,(R Z5266 u103 103)⟩,⟨(R u15 Z706 15),(R u117 Z1914 117),Z3465,(R (R (R Z5667 u42 42) u106 106) u115 115)⟩,⟨(R u53 Z1038 53),(R Z2321 u47 47),Z3801,(R (R Z6916 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z7024 u47 47),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u86 Z1126 86),(R u78 Z2394 78),Z3879⟩,⟨⟨(R u78 Z263 78),(R (R Z7452 u64 64) u128 128),(R u78 Z263 78),(R u78 Z263 78)⟩,Z1473,(R u117 Z2740 117),(R Z4548 u103 103)⟩,⟨⟨(R u4 Z564 4),Z7789,(R u4 Z564 4),(R u4 Z564 4)⟩,Z1744,(R u57 (R u53 Z3122 53) 57),(R (R Z5380 u42 42) u106 106)⟩,⟨(R u65 Z840 65),Z1984,Z3595,(R (R Z5762 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z7157 u64 64) u128 128),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,Z1172,Z2484,Z4224⟩,⟨⟨(R u4 Z340 4),Z7508,(R u4 Z340 4),(R u4 Z340 4)⟩,(R u86 (R u78 Z1543 78) 86),(R u117 Z2784 117),(R (R Z4582 u42 42) u106 106)⟩,⟨⟨(R u78 Z632 78),(R Z7837 u47 47),(R u78 Z632 78),(R u78 Z632 78)⟩,(R u4 Z1822 4),(R (R Z3237 u47 47) u59 59),(R (R (R Z5469 u42 42) u91 91) u106 106)⟩,⟨Z938,Z2068,Z3677,(R Z5794 u107 107)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z7262 u47 47),(R u4 Z153 4),(R u4 Z153 4)⟩,(R u86 Z1224 86),Z2560,(R Z4314 u91 91)⟩,⟨⟨(R u68 Z378 68),Z7639,(R u68 Z378 68),(R u68 Z378 68)⟩,(R u15 Z1565 15),(R u53 Z2822 53),(R (R Z4706 u115 115) u127 127)⟩,⟨(R u78 Z691 78),(R u68 Z1860 68),Z3380,(R (R Z5549 u42 42) u106 106)⟩,⟨(R u4 Z990 4),(R Z2264 u42 42),Z3741,Z6852⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z7304 u47 47),(R u68 Z172 68),(R u68 Z172 68)⟩,(R (R Z1339 u89 89) u122 122),(R Z2692 u60 60),(R Z4402 u115 115)⟩,⟨⟨(R u15 Z499 15),(R (R Z7740 u64 64) u128 128),(R u15 Z499 15),(R u15 Z499 15)⟩,(R u32 Z1618 32),(R Z2910 u128 128),Z5290⟩,⟨(R u15 Z711 15),Z1937,Z3491,Z5691⟩,⟨(R u117 (R u86 Z1058 86) 117),(R (R Z2344 u105 105) u125 125),Z3827,Z6940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z7033 u64 64) u128 128),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1151,(R (R (R Z2451 u79 79) u103 103) u127 127),Z3883⟩,⟨⟨Z281,(R (R Z7467 u64 64) u128 128),Z281,Z281⟩,(R (R Z1498 u89 89) u125 125),(R u117 Z2751 117),(R (R Z4557 u42 42) u106 106)⟩,⟨⟨(R u68 Z580 68),(R (R (R Z7795 u47 47) u64 64) u128 128),(R u68 Z580 68),(R u68 Z580 68)⟩,(R Z1762 u106 106),(R Z3180 u64 64),Z5401⟩,⟨(R Z885 u22 22),Z2032,Z3615,(R (R (R Z5767 u42 42) u106 106) u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z7187 u64 64) u128 128),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,Z1178,Z2491,(R Z4250 u127 127)⟩,⟨⟨(R u4 Z347 4),(R Z7561 u47 47),(R u4 Z347 4),(R u4 Z347 4)⟩,Z1553,(R u117 (R u86 Z2788 86) 117),(R (R (R Z4588 u42 42) u106 106) u127 127)⟩,⟨⟨(R Z651 u79 79),(R (R Z7845 u64 64) u128 128),(R Z651 u79 79),(R Z651 u79 79)⟩,(R u4 Z1831 4),Z3339,(R Z5486 u91 91)⟩,⟨(R (R Z967 u91 91) u115 115),Z2073,Z3690,Z6725⟩⟩,⟨⟨⟨(R u68 Z159 68),Z7274,(R u68 Z159 68),(R u68 Z159 68)⟩,(R u57 Z1248 57),Z2602,(R Z4344 u91 91)⟩,⟨⟨(R u1 Z392 1),(R (R Z7666 u64 64) u128 128),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1571,(R Z2880 u64 64),(R Z4732 u127 127)⟩,⟨(R u78 Z695 78),Z1871,Z3413,(R Z5583 u127 127)⟩,⟨(R u68 Z1006 68),(R u124 Z2285 124),Z3759,(R (R Z6873 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z7361 u64 64) u128 128),(R u1 Z176 1),(R u1 Z176 1)⟩,(R Z1367 u59 59),(R u124 Z2710 124),(R Z4472 u103 103)⟩,⟨⟨Z517,(R (R Z7762 u64 64) u128 128),Z517,Z517⟩,(R (R u32 Z1629 32) u64 64),(R u57 Z2927 57),(R Z5325 u91 91)⟩,⟨(R u15 Z719 15),Z1949,Z3540,(R (R (R Z5713 u42 42) u103 103) u106 106)⟩,⟨(R u117 Z1067 117),Z2348,Z3837,(R (R Z6958 u64 64) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z7000 u64 64) u128 128),(R u1 Z11 1),(R u1 Z11 1)⟩,(R u86 Z1115 86),(R (R Z2374 u14 14) u42 42),Z3868⟩,⟨⟨(R u65 Z213 65),(R (R (R Z7396 u47 47) u64 64) u128 128),(R u65 Z213 65),(R u65 Z213 65)⟩,(R u124 Z1435 124),(R u53 Z2726 53),Z4499⟩,⟨⟨(R u4 Z551 4),(R Z7779 u47 47),(R u4 Z551 4),(R u4 Z551 4)⟩,(R u65 Z1698 65),(R u124 (R u123 Z3086 123) 124),(R (R (R Z5363 u42 42) u103 103) u106 106)⟩,⟨(R u32 (R u15 Z764 15) 32),Z1964,Z3577,(R Z5741 u103 103)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z7077,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1161,Z2467,(R (R Z3934 u42 42) u106 106)⟩,⟨⟨(R Z328 u79 79),(R Z7476 u47 47),(R Z328 u79 79),(R Z328 u79 79)⟩,Z1507,(R u53 Z2756 53),(R (R Z4566 u42 42) u106 106)⟩,⟨⟨(R u68 Z589 68),(R (R Z7814 u64 64) u128 128),(R u68 Z589 68),(R u68 Z589 68)⟩,Z1782,(R (R (R Z3206 u122 122) u125 125) u128 128),(R (R (R (R Z5454 u42 42) u91 91) u103 103) u106 106)⟩,⟨(R u86 Z895 86),Z2044,Z3637,(R (R Z5777 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z7224 u47 47),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,(R u32 Z1191 32),Z2502,(R (R Z4276 u42 42) u106 106)⟩,⟨⟨(R u68 Z365 68),(R (R Z7596 u64 64) u128 128),(R u68 Z365 68),(R u68 Z365 68)⟩,(R u32 Z1558 32),(R u53 Z2809 53),Z4636⟩,⟨⟨(R u78 Z683 78),(R (R (R Z7852 u47 47) u64 64) u128 128),(R u78 Z683 78),(R u78 Z683 78)⟩,(R u4 Z1838 4),Z3355,(R (R (R Z5532 u42 42) u103 103) u106 106)⟩,⟨(R u4 Z978 4),(R Z2080 u103 103),Z3726,(R (R Z6763 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z7282 u64 64) u128 128),(R u68 Z164 68),(R u68 Z164 68)⟩,Z1305,(R Z2634 u59 59),(R Z4363 u91 91)⟩,⟨⟨Z440,(R (R (R Z7686 u47 47) u64 64) u128 128),Z440,Z440⟩,(R (R (R (R Z1604 u79 79) u91 91) u96 96) u127 127),Z2892,(R Z5234 u127 127)⟩,⟨(R u78 Z702 78),(R u117 Z1903 117),Z3422,(R (R Z5664 u42 42) u106 106)⟩,⟨(R u68 Z1015 68),(R Z2318 u47 47),Z3787,Z6902⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z7015 u64 64) u128 128),(R u1 Z17 1),(R u1 Z17 1)⟩,(R u86 Z1123 86),Z2388,Z3876⟩,⟨⟨(R Z250 u14 14),Z7440,(R Z250 u14 14),(R Z250 u14 14)⟩,Z1469,(R u53 Z2735 53),(R (R (R Z4516 u42 42) u103 103) u106 106)⟩,⟨⟨(R u4 Z560 4),(R (R Z7786 u64 64) u128 128),(R u4 Z560 4),(R u4 Z560 4)⟩,Z1735,(R (R u124 (R Z3104 u122 122) 124) u128 128),(R (R Z5375 u42 42) u106 106)⟩,⟨(R u78 Z799 78),Z1974,Z3589,(R (R (R Z5759 u42 42) u106 106) u107 107)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z7141,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,Z1165,(R (R Z2479 u47 47) u64 64),Z4198⟩,⟨⟨Z334,(R (R Z7485 u64 64) u128 128),Z334,Z334⟩,(R u86 (R u78 Z1534 78) 86),(R u117 Z2781 117),(R (R Z4574 u42 42) u106 106)⟩,⟨⟨(R u15 Z611 15),(R Z7827 u47 47),(R u15 Z611 15),(R u15 Z611 15)⟩,(R (R Z1815 u107 107) u115 115),(R (R Z3233 u59 59) u64 64),(R (R (R Z5466 u42 42) u91 91) u106 106)⟩,⟨Z914,Z2055,Z3671,(R (R Z5784 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z7245 u47 47),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,Z1215,(R Z2506 u128 128),Z4306⟩,⟨⟨(R u68 Z372 68),(R (R Z7622 u64 64) u128 128),(R u68 Z372 68),(R u68 Z372 68)⟩,(R u32 Z1562 32),(R u53 Z2819 53),Z4686⟩,⟨(R u78 Z688 78),(R u68 Z1854 68),Z3375,(R (R Z5545 u42 42) u106 106)⟩,⟨(R u4 Z986 4),Z2198,Z3733,Z6825⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z7290 u47 47),(R u68 Z169 68),(R u68 Z169 68)⟩,Z1328,Z2667,(R (R Z4381 u42 42) u106 106)⟩,⟨⟨(R u78 Z478 78),(R (R Z7704 u64 64) u128 128),(R u78 Z478 78),(R u78 Z478 78)⟩,(R u32 Z1612 32),(R Z2906 u128 128),(R (R Z5269 u42 42) u106 106)⟩,⟨(R u15 Z707 15),(R u117 Z1917 117),Z3467,(R (R Z5668 u42 42) u106 106)⟩,⟨(R u53 Z1041 53),Z2325,Z3806,Z6928⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z7026 u64 64) u128 128),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u86 Z1127 86),(R Z2395 u106 106),Z3880⟩,⟨⟨(R u86 (R u78 Z268 78) 86),(R Z7458 u47 47),(R u86 (R u78 Z268 78) 86),(R u86 (R u78 Z268 78) 86)⟩,Z1476,(R u117 Z2741 117),(R (R Z4552 u103 103) u127 127)⟩,⟨⟨(R u4 Z566 4),(R (R Z7790 u64 64) u128 128),(R u4 Z566 4),(R u4 Z566 4)⟩,Z1750,(R u57 (R u53 Z3123 53) 57),(R (R (R Z5381 u42 42) u106 106) u127 127)⟩,⟨(R u65 Z849 65),(R Z1998 u47 47),Z3596,(R (R (R Z5763 u42 42) u106 106) u115 115)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z7169 u64 64) u128 128),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,Z1174,Z2485,Z4230⟩,⟨⟨(R u4 Z341 4),(R (R Z7511 u64 64) u128 128),(R u4 Z341 4),(R u4 Z341 4)⟩,(R u86 Z1544 86),(R u117 Z2785 117),(R (R Z4584 u42 42) u106 106)⟩,⟨⟨(R u78 Z633 78),(R (R Z7839 u64 64) u128 128),(R u78 Z633 78),(R u78 Z633 78)⟩,(R u4 Z1825 4),Z3317,(R (R (R Z5471 u42 42) u91 91) u106 106)⟩,⟨Z940,Z2070,Z3684,Z5826⟩⟩,⟨⟨⟨(R u4 Z154 4),Z7263,(R u4 Z154 4),(R u4 Z154 4)⟩,(R Z1233 u96 96),Z2576,(R (R Z4328 u91 91) u103 103)⟩,⟨⟨(R u68 Z379 68),(R (R Z7642 u64 64) u128 128),(R u68 Z379 68),(R u68 Z379 68)⟩,Z1566,(R u117 Z2836 117),Z4714⟩,⟨(R u78 Z692 78),(R u68 Z1862 68),Z3384,(R (R (R Z5550 u42 42) u106 106) u127 127)⟩,⟨(R u68 Z999 68),(R (R Z2266 u42 42) u60 60),Z3749,(R (R Z6855 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z7306 u64 64) u128 128),(R u68 Z173 68),(R u68 Z173 68)⟩,Z1349,(R u124 Z2703 124),Z4414⟩,⟨⟨(R u15 Z500 15),(R (R Z7747 u64 64) u128 128),(R u15 Z500 15),(R u15 Z500 15)⟩,(R u32 Z1620 32),(R Z2911 u128 128),Z5301⟩,⟨(R u15 Z713 15),Z1939,Z3493,(R (R (R Z5709 u42 42) u103 103) u106 106)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R Z2345 u125 125),Z3829,Z6942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z7035 u47 47) u64 64) u128 128),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1153,(R (R (R (R Z2452 u79 79) u103 103) u107 107) u127 127),Z3884⟩,⟨⟨(R u15 Z290 15),Z7470,(R u15 Z290 15),(R u15 Z290 15)⟩,(R (R Z1499 u89 89) u125 125),(R (R u117 (R Z2752 u113 113) 117) u125 125),(R (R Z4560 u42 42) u106 106)⟩,⟨⟨(R u68 Z581 68),(R (R Z7796 u64 64) u128 128),(R u68 Z581 68),(R u68 Z581 68)⟩,(R Z1763 u106 106),(R Z3181 u64 64),(R Z5417 u127 127)⟩,⟨(R Z887 u22 22),Z2033,Z3617,(R (R Z5768 u42 42) u106 106)⟩⟩,⟨⟨⟨Z88,Z7197,Z88,Z88⟩,Z1179,Z2493,(R Z4252 u127 127)⟩,⟨⟨(R u4 Z351 4),Z7574,(R u4 Z351 4),(R u4 Z351 4)⟩,(R u32 Z1554 32),(R u117 (R u86 Z2789 86) 117),(R Z4613 u107 107)⟩,⟨⟨(R u78 Z679 78),(R (R (R Z7847 u47 47) u64 64) u128 128),(R u78 Z679 78),(R u78 Z679 78)⟩,(R u4 Z1833 4),Z3341,(R Z5492 u91 91)⟩,⟨(R (R Z968 u91 91) u115 115),Z2076,Z3691,(R (R Z6730 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z7275 u47 47),(R u68 Z160 68),(R u68 Z160 68)⟩,Z1288,(R (R Z2607 u113 113) u122 122),(R Z4346 u91 91)⟩,⟨⟨(R u1 Z398 1),(R (R Z7672 u64 64) u128 128),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u15 Z1572 15),(R Z2881 u64 64),(R Z5193 u91 91)⟩,⟨(R u78 Z696 78),(R u53 Z1874 53),Z3415,(R Z5586 u127 127)⟩,⟨(R u68 Z1008 68),(R u124 Z2287 124),Z3762,(R (R Z6877 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z7367 u47 47),(R u1 Z180 1),(R u1 Z180 1)⟩,Z1394,(R Z2715 u115 115),(R (R Z4473 u42 42) u106 106)⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R (R Z7765 u64 64) u128 128),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,Z1659,(R u57 Z2928 57),(R (R Z5330 u42 42) u106 106)⟩,⟨(R u15 Z722 15),Z1951,Z3547,(R (R (R Z5715 u42 42) u103 103) u106 106)⟩,⟨(R u86 Z1103 86),Z2350,Z3841,(R (R Z6970 u64 64) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z7005,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u86 Z1116 86),(R u78 Z2378 78),Z3873⟩,⟨⟨(R u65 Z214 65),(R (R Z7422 u64 64) u128 128),(R u65 Z214 65),(R u65 Z214 65)⟩,(R u124 Z1436 124),(R u53 Z2728 53),Z4508⟩,⟨⟨(R u4 Z554 4),Z7780,(R u4 Z554 4),(R u4 Z554 4)⟩,(R (R Z1706 u105 105) u113 113),(R u124 (R u123 Z3087 123) 124),(R Z5371 u103 103)⟩,⟨(R u32 (R u15 Z766 15) 32),Z1965,Z3579,(R (R (R Z5753 u42 42) u106 106) u107 107)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z7081 u64 64) u128 128),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1162,Z2469,Z3958⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R (R Z7478 u64 64) u128 128),(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,(R u32 Z1513 32),(R u53 Z2758 53),(R (R (R Z4569 u42 42) u106 106) u115 115)⟩,⟨⟨(R u68 Z590 68),(R (R Z7822 u64 64) u128 128),(R u68 Z590 68),(R u68 Z590 68)⟩,Z1789,(R (R Z3208 u125 125) u128 128),(R (R Z5462 u91 91) u103 103)⟩,⟨(R u86 Z897 86),Z2045,Z3641,(R (R (R Z5778 u42 42) u106 106) u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z7234,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,(R u32 Z1200 32),(R Z2503 u128 128),Z4284⟩,⟨⟨(R u68 Z366 68),Z7597,(R u68 Z366 68),(R u68 Z366 68)⟩,(R u32 (R u15 Z1559 15) 32),(R u53 Z2810 53),Z4644⟩,⟨(R u78 Z684 78),(R u68 Z1848 68),Z3357,(R (R Z5541 u103 103) u127 127)⟩,⟨(R u4 Z980 4),(R Z2081 u103 103),Z3727,Z6787⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z7287 u47 47),(R u68 Z165 68),(R u68 Z165 68)⟩,Z1310,(R Z2635 u59 59),(R Z4364 u91 91)⟩,⟨⟨(R Z461 u14 14),(R (R Z7687 u64 64) u128 128),(R Z461 u14 14),(R Z461 u14 14)⟩,(R (R (R Z1605 u79 79) u91 91) u127 127),Z2895,(R (R Z5248 u42 42) u106 106)⟩,⟨(R u78 Z703 78),(R u117 Z1905 117),Z3424,(R (R Z5665 u42 42) u106 106)⟩,⟨(R u68 Z1016 68),(R Z2319 u47 47),Z3789,Z6913⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z7021 u64 64) u128 128),(R u1 Z18 1),(R u1 Z18 1)⟩,(R u86 Z1124 86),(R u78 Z2389 78),Z3877⟩,⟨⟨(R (R Z253 u14 14) u22 22),(R (R Z7443 u64 64) u128 128),(R (R Z253 u14 14) u22 22),(R (R Z253 u14 14) u22 22)⟩,Z1470,(R u53 Z2736 53),(R Z4528 u103 103)⟩,⟨⟨(R u4 Z561 4),Z7787,(R u4 Z561 4),(R u4 Z561 4)⟩,(R Z1736 u42 42),(R u57 (R u53 Z3110 53) 57),(R (R (R Z5377 u42 42) u106 106) u115 115)⟩,⟨(R (R Z809 u79 79) u96 96),Z1975,Z3591,(R (R (R (R Z5760 u42 42) u106 106) u107 107) u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z7143,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,Z1167,Z2481,(R Z4212 u103 103)⟩,⟨⟨(R u4 Z335 4),(R (R (R Z7487 u47 47) u64 64) u128 128),(R u4 Z335 4),(R u4 Z335 4)⟩,(R u86 Z1535 86),(R u117 Z2782 117),(R (R Z4576 u42 42) u106 106)⟩,⟨⟨(R u15 Z615 15),(R (R Z7829 u64 64) u128 128),(R u15 Z615 15),(R u15 Z615 15)⟩,(R (R (R Z1816 u103 103) u107 107) u115 115),(R (R (R Z3234 u47 47) u59 59) u64 64),(R (R (R Z5467 u42 42) u91 91) u106 106)⟩,⟨Z917,Z2056,Z3674,(R (R (R Z5785 u42 42) u106 106) u127 127)⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z7254 u47 47),(R u4 Z144 4),(R u4 Z144 4)⟩,Z1218,(R u57 (R u53 Z2512 53) 57),Z4308⟩,⟨⟨(R u68 Z373 68),(R (R Z7629 u64 64) u128 128),(R u68 Z373 68),(R u68 Z373 68)⟩,(R u32 (R u15 Z1563 15) 32),(R u53 Z2820 53),(R Z4690 u127 127)⟩,⟨(R u78 Z689 78),(R u68 Z1857 68),Z3376,(R (R (R Z5546 u42 42) u106 106) u115 115)⟩,⟨(R u4 Z987 4),(R (R Z2212 u47 47) u59 59),Z3735,(R (R Z6828 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R (R Z7291 u47 47) u64 64) u128 128),(R u68 Z170 68),(R u68 Z170 68)⟩,(R (R Z1336 u89 89) u122 122),Z2670,(R (R Z4382 u42 42) u106 106)⟩,⟨⟨(R Z490 u106 106),(R (R Z7729 u64 64) u128 128),(R Z490 u106 106),(R Z490 u106 106)⟩,(R u32 Z1614 32),(R Z2907 u128 128),(R (R Z5270 u42 42) u106 106)⟩,⟨(R u15 Z708 15),Z1924,Z3488,(R (R Z5670 u42 42) u106 106)⟩,⟨(R u117 (R u86 Z1053 86) 117),Z2336,Z3823,(R (R Z6931 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z7030 u64 64) u128 128),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u86 Z1128 86),(R (R (R Z2449 u79 79) u103 103) u107 107),Z3881⟩,⟨⟨(R u78 Z269 78),(R (R Z7460 u64 64) u128 128),(R u78 Z269 78),(R u78 Z269 78)⟩,(R (R Z1495 u89 89) u125 125),(R u117 Z2744 117),(R (R (R Z4553 u42 42) u106 106) u107 107)⟩,⟨⟨(R u68 Z574 68),Z7792,(R u68 Z574 68),(R u68 Z574 68)⟩,(R Z1760 u106 106),Z3158,(R Z5388 u107 107)⟩,⟨(R (R Z859 u89 89) u113 113),(R Z2001 u47 47),Z3613,(R (R Z5764 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R (R Z7171 u47 47) u64 64) u128 128),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,Z1176,Z2487,(R Z4234 u115 115)⟩,⟨⟨(R u4 Z345 4),(R (R Z7530 u64 64) u128 128),(R u4 Z345 4),(R u4 Z345 4)⟩,(R u78 Z1545 78),(R u117 (R u86 Z2786 86) 117),(R (R (R Z4585 u42 42) u106 106) u127 127)⟩,⟨⟨(R u78 Z634 78),(R (R (R Z7841 u47 47) u64 64) u128 128),(R u78 Z634 78),(R u78 Z634 78)⟩,(R u4 Z1827 4),Z3331,(R (R (R (R Z5472 u42 42) u91 91) u106 106) u127 127)⟩,⟨(R Z964 u91 91),Z2071,Z3686,Z5848⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z7264 u64 64) u128 128),(R u4 Z157 4),(R u4 Z157 4)⟩,(R u57 Z1239 57),Z2582,(R (R (R Z4329 u42 42) u91 91) u106 106)⟩,⟨⟨Z387,(R (R Z7651 u64 64) u128 128),Z387,Z387⟩,Z1568,Z2859,(R Z4718 u127 127)⟩,⟨(R u78 Z693 78),(R u68 Z1863 68),Z3385,(R Z5557 u107 107)⟩,⟨(R u68 Z1002 68),(R Z2267 u60 60),Z3756,(R (R Z6862 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 Z174 68),Z7339,(R u68 Z174 68),(R u68 Z174 68)⟩,(R Z1363 u59 59),Z2704,Z4416⟩,⟨⟨(R u15 Z505 15),(R (R Z7753 u64 64) u128 128),(R u15 Z505 15),(R u15 Z505 15)⟩,(R u32 Z1623 32),(R u57 Z2917 57),(R (R Z5316 u91 91) u103 103)⟩,⟨(R u15 Z716 15),Z1942,Z3495,(R (R (R Z5710 u42 42) u103 103) u106 106)⟩,⟨(R u117 Z1064 117),(R (R Z2346 u105 105) u125 125),Z3830,(R Z6943 u47 47)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z7036 u64 64) u128 128),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1157,(R (R (R (R Z2453 u79 79) u103 103) u107 107) u127 127),Z3885⟩,⟨⟨(R u15 Z296 15),(R Z7471 u47 47),(R u15 Z296 15),(R u15 Z296 15)⟩,Z1500,Z2753,(R (R Z4562 u42 42) u106 106)⟩,⟨⟨(R u68 Z583 68),Z7799,(R u68 Z583 68),(R u68 Z583 68)⟩,(R Z1764 u106 106),(R Z3182 u64 64),(R (R (R Z5421 u42 42) u91 91) u106 106)⟩,⟨Z888,Z2034,Z3619,(R (R Z5770 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z7198,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,Z1180,Z2495,(R Z4270 u103 103)⟩,⟨⟨(R u4 Z352 4),(R (R Z7577 u64 64) u128 128),(R u4 Z352 4),(R u4 Z352 4)⟩,(R u32 Z1555 32),Z2806,Z4626⟩,⟨⟨(R u78 Z680 78),(R Z7849 u47 47),(R u78 Z680 78),(R u78 Z680 78)⟩,(R u4 Z1834 4),Z3351,(R (R Z5508 u91 91) u127 127)⟩,⟨Z970,(R Z2077 u103 103),Z3692,Z6733⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z7277 u64 64) u128 128),(R u68 Z161 68),(R u68 Z161 68)⟩,Z1299,(R (R Z2608 u113 113) u122 122),(R (R Z4350 u91 91) u115 115)⟩,⟨⟨(R u65 Z415 65),(R (R Z7677 u64 64) u128 128),(R u65 Z415 65),(R u65 Z415 65)⟩,(R (R (R Z1601 u91 91) u96 96) u127 127),(R Z2883 u64 64),(R (R Z5198 u42 42) u106 106)⟩,⟨(R u78 Z699 78),(R u53 Z1879 53),Z3417,(R (R (R Z5653 u42 42) u103 103) u106 106)⟩,⟨(R u68 Z1010 68),(R (R Z2290 u106 106) u107 107),Z3763,(R (R Z6880 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z7369 u64 64) u128 128),(R u1 Z186 1),(R u1 Z186 1)⟩,(R u32 Z1395 32),(R u53 Z2721 53),(R (R Z4476 u42 42) u106 106)⟩,⟨⟨(R (R (R Z544 u79 79) u91 91) u107 107),(R (R (R Z7767 u47 47) u64 64) u128 128),(R (R (R Z544 u79 79) u91 91) u107 107),(R (R (R Z544 u79 79) u91 91) u107 107)⟩,(R u1 Z1663 1),(R (R u57 Z2929 57) u59 59),Z5338⟩,⟨(R (R u15 Z728 15) u47 47),Z1952,Z3566,(R (R (R (R Z5716 u42 42) u103 103) u106 106) u127 127)⟩,⟨(R u86 Z1105 86),Z2351,Z3854,Z6978⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z7006 u47 47),(R u1 Z13 1),(R u1 Z13 1)⟩,(R u86 Z1118 86),(R u78 Z2383 78),Z3874⟩,⟨⟨Z228,Z7430,Z228,Z228⟩,(R (R Z1441 u91 91) u96 96),(R u53 Z2729 53),(R (R (R Z4513 u42 42) u103 103) u106 106)⟩,⟨⟨(R u4 Z555 4),(R (R Z7781 u64 64) u128 128),(R u4 Z555 4),(R u4 Z555 4)⟩,Z1712,(R u124 (R u123 Z3088 123) 124),(R (R (R Z5373 u42 42) u106 106) u107 107)⟩,⟨(R u32 (R u15 Z768 15) 32),Z1972,Z3585,(R (R (R (R Z5756 u42 42) u106 106) u107 107) u115 115)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z7117 u64 64) u128 128),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1163,Z2472,Z4190⟩,⟨⟨(R (R Z332 u79 79) u103 103),Z7479,(R (R Z332 u79 79) u103 103),(R (R Z332 u79 79) u103 103)⟩,(R u86 Z1531 86),(R u53 Z2761 53),(R (R (R Z4572 u42 42) u106 106) u115 115)⟩,⟨⟨(R u68 Z592 68),Z7823,(R u68 Z592 68),(R u68 Z592 68)⟩,(R (R Z1813 u103 103) u107 107),(R (R Z3209 u122 122) u125 125),(R (R (R (R Z5464 u42 42) u91 91) u106 106) u107 107)⟩,⟨(R u86 Z901 86),Z2052,Z3642,(R (R (R Z5781 u42 42) u106 106) u115 115)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z7235 u47 47),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,(R Z1205 u22 22),(R Z2504 u128 128),(R Z4296 u115 115)⟩,⟨⟨(R u68 Z367 68),Z7601,(R u68 Z367 68),(R u68 Z367 68)⟩,(R u32 Z1560 32),(R u53 Z2817 53),Z4668⟩,⟨(R u78 Z685 78),(R u68 Z1851 68),Z3359,(R (R Z5543 u42 42) u106 106)⟩,⟨(R u4 Z982 4),Z2082,Z3729,Z6789⟩⟩,⟨⟨⟨(R u68 Z166 68),Z7288,(R u68 Z166 68),(R u68 Z166 68)⟩,Z1311,(R Z2639 u59 59),(R (R Z4366 u91 91) u127 127)⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z7695,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,(R u32 Z1608 32),Z2901,(R (R (R Z5258 u42 42) u103 103) u106 106)⟩,⟨(R u78 Z704 78),(R u117 Z1907 117),Z3427,(R (R Z5666 u42 42) u106 106)⟩,⟨Z1023,Z2320,Z3799,(R Z6914 u47 47)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z7023,(R u65 Z20 65),(R u65 Z20 65)⟩,(R u86 Z1125 86),(R u78 Z2390 78),Z3878⟩,⟨⟨(R (R Z254 u14 14) u22 22),Z7449,(R (R Z254 u14 14) u22 22),(R (R Z254 u14 14) u22 22)⟩,Z1471,(R u117 Z2737 117),(R (R Z4536 u103 103) u115 115)⟩,⟨⟨(R u4 Z563 4),(R Z7788 u47 47),(R u4 Z563 4),(R u4 Z563 4)⟩,(R Z1738 u42 42),(R u57 (R u53 Z3116 53) 57),(R (R Z5378 u42 42) u106 106)⟩,⟨(R u1 Z814 1),Z1976,Z3594,(R (R Z5761 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z7144 u64 64) u128 128),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,Z1169,Z2482,(R (R Z4214 u42 42) u106 106)⟩,⟨⟨(R u4 Z339 4),Z7492,(R u4 Z339 4),(R u4 Z339 4)⟩,(R u78 Z1536 78),(R u117 (R u86 Z2783 86) 117),(R (R Z4581 u42 42) u106 106)⟩,⟨⟨(R u78 Z631 78),(R (R (R Z7831 u47 47) u64 64) u128 128),(R u78 Z631 78),(R u78 Z631 78)⟩,Z1818,(R (R Z3235 u47 47) u64 64),(R (R (R (R Z5468 u42 42) u91 91) u106 106) u115 115)⟩,⟨Z935,Z2067,Z3675,(R (R (R Z5788 u42 42) u106 106) u127 127)⟩⟩,⟨⟨⟨(R u4 Z146 4),(R (R Z7256 u64 64) u128 128),(R u4 Z146 4),(R u4 Z146 4)⟩,(R u86 Z1221 86),(R u57 (R u53 Z2518 53) 57),(R Z4310 u127 127)⟩,⟨⟨(R u68 Z377 68),(R (R (R Z7631 u47 47) u64 64) u128 128),(R u68 Z377 68),(R u68 Z377 68)⟩,Z1564,(R u53 Z2821 53),(R Z4704 u115 115)⟩,⟨(R u78 Z690 78),(R u68 Z1859 68),Z3378,(R (R Z5547 u42 42) u106 106)⟩,⟨(R u4 Z989 4),(R (R Z2215 u47 47) u59 59),Z3739,(R (R Z6847 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z7303,(R u68 Z171 68),(R u68 Z171 68)⟩,(R (R Z1337 u89 89) u122 122),Z2679,(R (R Z4384 u42 42) u106 106)⟩,⟨⟨Z493,(R (R (R Z7731 u47 47) u64 64) u128 128),Z493,Z493⟩,(R u32 Z1617 32),(R Z2909 u128 128),(R (R Z5275 u42 42) u106 106)⟩,⟨(R u15 Z710 15),Z1935,Z3489,(R (R (R Z5671 u42 42) u106 106) u127 127)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R (R Z2342 u105 105) u125 125),Z3826,Z6933⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z7031 u47 47),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1129,(R (R (R Z2450 u79 79) u107 107) u127 127),Z3882⟩,⟨⟨(R u86 (R u78 Z274 78) 86),Z7464,(R u86 (R u78 Z274 78) 86),(R u86 (R u78 Z274 78) 86)⟩,(R (R Z1496 u89 89) u125 125),(R u117 Z2745 117),(R (R (R Z4556 u42 42) u106 106) u107 107)⟩,⟨⟨(R u68 Z577 68),(R (R Z7793 u64 64) u128 128),(R u68 Z577 68),(R u68 Z577 68)⟩,Z1761,(R Z3179 u64 64),Z5395⟩,⟨Z864,Z2030,Z3614,(R (R Z5766 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z7184,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,Z1177,Z2489,Z4248⟩,⟨⟨(R u4 Z346 4),(R (R Z7538 u64 64) u128 128),(R u4 Z346 4),(R u4 Z346 4)⟩,(R u86 (R u78 Z1546 78) 86),(R u117 Z2787 117),(R (R (R Z4586 u42 42) u106 106) u127 127)⟩,⟨⟨(R u78 Z635 78),(R Z7843 u47 47),(R u78 Z635 78),(R u78 Z635 78)⟩,(R u4 Z1828 4),Z3337,(R (R Z5479 u91 91) u107 107)⟩,⟨(R Z966 u115 115),Z2072,Z3688,Z6716⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z7269 u47 47),(R u4 Z158 4),(R u4 Z158 4)⟩,(R u57 Z1242 57),Z2585,(R (R (R Z4330 u42 42) u91 91) u106 106)⟩,⟨⟨(R u1 Z389 1),(R (R Z7659 u64 64) u128 128),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u15 Z1569 15),Z2878,(R Z4730 u127 127)⟩,⟨(R u78 Z694 78),(R u68 Z1864 68),Z3412,Z5575⟩,⟨(R u68 Z1004 68),(R (R Z2268 u42 42) u60 60),Z3758,(R (R Z6868 u64 64) u128 128)⟩⟩,⟨⟨⟨Z175,(R (R Z7342 u64 64) u128 128),Z175,Z175⟩,(R Z1364 u59 59),(R u124 Z2709 124),(R Z4418 u127 127)⟩,⟨⟨(R u15 Z512 15),(R (R Z7758 u64 64) u128 128),(R u15 Z512 15),(R u15 Z512 15)⟩,(R (R u32 Z1628 32) u64 64),(R u57 Z2918 57),(R (R (R Z5317 u42 42) u91 91) u106 106)⟩,⟨(R u15 Z717 15),Z1947,Z3498,(R (R (R (R Z5712 u42 42) u103 103) u106 106) u115 115)⟩,⟨(R u117 Z1065 117),(R (R Z2347 u105 105) u125 125),Z3831,(R (R Z6945 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z7038,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1158,Z2454,Z3886⟩,⟨⟨(R u15 Z301 15),(R (R Z7473 u64 64) u128 128),(R u15 Z301 15),(R u15 Z301 15)⟩,(R u32 Z1501 32),(R u53 Z2754 53),(R (R Z4564 u42 42) u106 106)⟩,⟨⟨(R u68 Z586 68),(R (R Z7807 u64 64) u128 128),(R u68 Z586 68),(R u68 Z586 68)⟩,Z1770,Z3183,(R Z5429 u91 91)⟩,⟨(R Z889 u22 22),Z2038,Z3620,(R (R Z5772 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z7199 u47 47),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,Z1181,Z2498,(R (R Z4273 u42 42) u106 106)⟩,⟨⟨(R u4 Z353 4),Z7579,(R u4 Z353 4),(R u4 Z353 4)⟩,(R u32 (R u15 Z1556 15) 32),(R u53 Z2807 53),Z4628⟩,⟨⟨(R u78 Z681 78),(R (R (R Z7850 u47 47) u64 64) u128 128),(R u78 Z681 78),(R u78 Z681 78)⟩,(R u4 Z1836 4),Z3352,(R (R Z5522 u42 42) u106 106)⟩,⟨(R u4 Z973 4),(R Z2078 u103 103),Z3696,(R (R Z6747 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 Z162 68),Z7279,(R u68 Z162 68),(R u68 Z162 68)⟩,Z1300,(R (R Z2611 u113 113) u122 122),(R Z4361 u91 91)⟩,⟨⟨(R u65 Z418 65),(R (R Z7681 u64 64) u128 128),(R u65 Z418 65),(R u65 Z418 65)⟩,(R (R (R (R Z1602 u79 79) u91 91) u96 96) u127 127),(R Z2884 u64 64),Z5206⟩,⟨(R u78 Z700 78),(R u53 Z1885 53),Z3418,(R Z5661 u103 103)⟩,⟨(R u68 Z1012 68),Z2295,Z3778,(R (R (R Z6882 u47 47) u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z7387 u64 64) u128 128),(R u65 Z202 65),(R u65 Z202 65)⟩,(R u32 Z1406 32),(R u53 Z2724 53),Z4484⟩,⟨⟨(R (R (R Z545 u79 79) u91 91) u107 107),(R (R Z7768 u64 64) u128 128),(R (R (R Z545 u79 79) u91 91) u107 107),(R (R (R Z545 u79 79) u91 91) u107 107)⟩,(R u65 Z1689 65),(R u57 Z2951 57),(R Z5339 u127 127)⟩,⟨(R (R u15 Z731 15) u47 47),Z1955,Z3572,(R (R Z5723 u103 103) u107 107)⟩,⟨(R u86 Z1113 86),Z2356,Z3861,(R (R Z6981 u64 64) u128 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15822 ok15822)
