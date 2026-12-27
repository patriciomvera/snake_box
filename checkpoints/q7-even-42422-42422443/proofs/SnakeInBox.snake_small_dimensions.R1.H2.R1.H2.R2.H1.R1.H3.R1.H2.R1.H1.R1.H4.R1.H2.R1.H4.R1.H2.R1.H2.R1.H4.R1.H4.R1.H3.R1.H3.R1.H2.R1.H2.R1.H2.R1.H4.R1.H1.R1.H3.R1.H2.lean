import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1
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
private def s28538 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506559) (lf 90117) (lf 90117)) (node (lf 3825541159) (lf 1035923580129165358) (lf 3825541159) (lf 3825541159)) (node (lf 62128917192781) (lf 1144031961553010774) (lf 62128917192781) (lf 62128917192781)) (node (lf 958515) (lf 7674566188674247294990) (lf 958515) (lf 958515))) (node (node (lf 1138699) (lf 100063880069127) (lf 1138699) (lf 1138699)) (node (lf 8781505959233624260750) (lf 1026920777309962294) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12691792317210438467608) (lf 1044959917650018318) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2089211) (lf 7305631311597431685142) (lf 2089211) (lf 2089211))) (node (node (lf 10403111059) (lf 139646433083399) (lf 10403111059) (lf 10403111059)) (node (lf 1414197357163462698) (lf 123151745450042) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 15101272225) (lf 1022435873675477028) (lf 15101272225) (lf 15101272225)) (node (lf 3260709) (lf 7674638256163890004000) (lf 3260709) (lf 3260709))) (node (node (lf 1319053) (lf 1144039658134208519) (lf 1319053) (lf 1319053)) (node (lf 7047094345) (lf 1080976069077368908) (lf 7047094345) (lf 7047094345)) (node (lf 1958125) (lf 5903597691702104670220) (lf 1958125) (lf 1958125)) (node (lf 3490135) (lf 972881984928546864) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1335431) (lf 1026916381612605486) (lf 1335431) (lf 1335431)) (node (lf 15637815465) (lf 125351036928052) (lf 15637815465) (lf 15637815465)) (node (lf 8855446076609772716176) (lf 8855473106447699329120) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 2023603) (lf 990899679691046926) (lf 2023603) (lf 2023603))) (node (node (lf 9887797105876965343236) (lf 119852807700485) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 3557187619) (lf 1080963973643878454) (lf 3557187619) (lf 3557187619)) (node (lf 121510733439131) (lf 1022401787874983958) (lf 121510733439131) (lf 121510733439131)) (node (lf 17114718399) (lf 120959030968342) (lf 17114718399) (lf 17114718399))) (node (node (lf 118209782161559) (lf 9060712532) (lf 118209782161559) (lf 118209782161559)) (node (lf 4765294659) (lf 1026943867054456890) (lf 4765294659) (lf 4765294659)) (node (lf 9003074085041039229124) (lf 1022424879364341808) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3522869) (lf 1044939577892864032) (lf 3522869) (lf 3522869))) (node (node (lf 270361) (lf 139646433460231) (lf 270361) (lf 270361)) (node (lf 6107537483) (lf 1144034160575987790) (lf 6107537483) (lf 6107537483)) (node (lf 8389533805) (lf 6789095450437302304780) (lf 8389533805) (lf 8389533805)) (node (lf 3473761) (lf 990906279579484216) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1351813) (lf 117656804573236) (lf 1351813) (lf 1351813)) (node (lf 11879620749) (lf 126450682937396) (lf 11879620749) (lf 11879620749)) (node (lf 102762974708232082422267924) (lf 124809066274904) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8523800663) (lf 6789122476433113088020) (lf 8523800663) (lf 8523800663))) (node (node (lf 95667109314694) (lf 112159112151116) (lf 95667109314694) (lf 95667109314694)) (node (lf 11437233557518980268054) (lf 981884782647132214) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 123710025195735) (lf 1022418280818081818) (lf 123710025195735) (lf 123710025195735)) (node (lf 3547567) (lf 855771900465643546) (lf 3547567) (lf 3547567))) (node (node (lf 5972959257) (lf 1008926172358901850) (lf 5972959257) (lf 5972959257)) (node (lf 125907840311491) (lf 1008918473160114252) (lf 125907840311491) (lf 125907840311491)) (node (lf 9076843046387410583718) (lf 1044959920468590648) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3408193) (lf 1044956070567280672) (lf 3408193) (lf 3408193))) (node (node (lf 55528894275619) (lf 1026916379263451182) (lf 55528894275619) (lf 55528894275619)) (node (lf 12249124496039062568972) (lf 1008926169741606996) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7449927759) (lf 7231952416195958210572) (lf 7449927759) (lf 7449927759)) (node (lf 3391851) (lf 127558248546408) (lf 3391851) (lf 3391851)))) (node (node (node (lf 79791760605869320014184452) (lf 139646432870407) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11142328842320922066958) (lf 1144034160575987764) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 122609976631447) (lf 124809469067276) (lf 122609976631447) (lf 122609976631447)) (node (lf 2023641) (lf 990899680093700116) (lf 2023641) (lf 2023641))) (node (node (lf 10805715085) (lf 1144026464598868044) (lf 10805715085) (lf 10805715085)) (node (lf 7010591510958326464662) (lf 963882476215304250) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123710025212121) (lf 1022424878290599968) (lf 123710025212121) (lf 123710025212121)) (node (lf 3178773) (lf 990906277566218266) (lf 3178773) (lf 3178773))) (node (node (lf 6107127819) (lf 1035951068658057312) (lf 6107127819) (lf 6107127819)) (node (lf 98531217821732469624815622) (lf 963882478765523020) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 132506789404841) (lf 124809335324742) (lf 132506789404841) (lf 132506789404841)) (node (lf 3359055) (lf 6789194543922755797030) (lf 3359055) (lf 3359055))) (node (node (lf 88859811120685952419553286) (lf 1080959575597416494) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8707854109071898083468) (lf 139646433460308) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13577312605488242360368) (lf 7674521152677973508110) (lf 13577312605488242360368) (lf 13577312605488242360368)) (node (lf 3252619) (lf 8560262136579375169606) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 155659) (lf 139646903238663) (lf 155659) (lf 155659)) (node (lf 7046766629) (lf 100060793061428) (lf 7046766629) (lf 7046766629)) (node (lf 101553901350691461298454544) (lf 9371954915616207143002) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 811091) (lf 7674584203072756809742) (lf 811091) (lf 811091))) (node (node (lf 5033271307) (lf 1144014369366392839) (lf 5033271307) (lf 5033271307)) (node (lf 7583703057) (lf 918834385179476022) (lf 7583703057) (lf 7583703057)) (node (lf 14564384921) (lf 1022408384810631188) (lf 14564384921) (lf 14564384921)) (node (lf 208915598884980) (lf 999887088273063958) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 14161240211) (lf 119855827861588) (lf 14161240211) (lf 14161240211)) (node (lf 11585104749883086422042) (lf 139646433132602) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 843875) (lf 1022418281623388198) (lf 843875) (lf 843875)) (node (lf 3309863) (lf 855785095008026656) (lf 3309863) (lf 3309863))) (node (node (lf 14832279693) (lf 126452159528965) (lf 14832279693) (lf 14832279693)) (node (lf 14564270279) (lf 131948912214094) (lf 14564270279) (lf 14564270279)) (node (lf 1941675) (lf 6051198665889813790732) (lf 1941675) (lf 1941675)) (node (lf 3277145) (lf 999913478297354288) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1597579) (lf 95666572329006) (lf 1597579) (lf 1597579)) (node (lf 3959808043) (lf 112155823800372) (lf 3959808043) (lf 3959808043)) (node (lf 5704933443) (lf 9372026976508780085344) (lf 5704933443) (lf 5704933443)) (node (lf 1859763) (lf 7969930266636251168782) (lf 1859763) (lf 1859763))) (node (node (lf 13758472331) (lf 123154228576314) (lf 13758472331) (lf 13758472331)) (node (lf 12282388643) (lf 1026920777310175286) (lf 12282388643) (lf 12282388643)) (node (lf 122610245001371) (lf 1022424877619511318) (lf 122610245001371) (lf 122610245001371)) (node (lf 2089201) (lf 999906879482658838) (lf 2089201) (lf 2089201))) (node (node (lf 7896026202252887867526) (lf 139647037456468) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 14161584323) (lf 1144037459110920250) (lf 14161584323) (lf 14161584323)) (node (lf 9003074083391570215076) (lf 124809335144496) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3178809) (lf 999906880153747488) (lf 3178809) (lf 3178809))) (node (node (lf 6509830161) (lf 95662746533934) (lf 6509830161) (lf 6509830161)) (node (lf 14698520779) (lf 123153624596558) (lf 14698520779) (lf 14698520779)) (node (lf 8389501005) (lf 6051252709085342334988) (lf 8389501005) (lf 8389501005)) (node (lf 3391845) (lf 1044956072177893432) (lf 3391845) (lf 3391845)))) (node (node (node (lf 188423) (lf 125353251864628) (lf 188423) (lf 188423)) (node (lf 1941669) (lf 119852807913524) (lf 1941669) (lf 1941669)) (node (lf 48934106587207) (lf 1022401787203895308) (lf 48934106587207) (lf 48934106587207)) (node (lf 7986667575) (lf 990879888884105236) (lf 7986667575) (lf 7986667575))) (node (node (lf 3288473615) (lf 963882479503720524) (lf 3288473615) (lf 3288473615)) (node (lf 105015777091763) (lf 1008906380411404342) (lf 105015777091763) (lf 105015777091763)) (node (lf 1144037465621479638) (lf 1022431474957811738) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3227913) (lf 999887088541499418) (lf 3227913) (lf 3227913))) (node (node (lf 12416393367) (lf 1080983764853276679) (lf 12416393367) (lf 12416393367)) (node (lf 1026930679425286276) (lf 1144026463994495052) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 57731273498697) (lf 124809066823768) (lf 57731273498697) (lf 57731273498697)) (node (lf 3522881) (lf 6789194542823244169252) (lf 3522881) (lf 3522881))) (node (node (lf 88255274414891845003001860) (lf 918829986730311726) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 114912724082829) (lf 1035951066443415636) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449731119) (lf 7969885229540465754124) (lf 7449731119) (lf 7449731119)) (node (lf 3408241) (lf 8560181070686570725444) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1646727) (lf 100064618463286) (lf 1646727) (lf 1646727)) (node (lf 131403519221927) (lf 123153624596532) (lf 131403519221927) (lf 131403519221927)) (node (lf 9076798002144061571270) (lf 1022401787338113038) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2007257) (lf 122060555845652) (lf 2007257) (lf 2007257))) (node (node (lf 14027071633) (lf 117656804573262) (lf 14027071633) (lf 14027071633)) (node (lf 9076653869361651826838) (lf 1080976068271767610) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101321433) (lf 124809335013408) (lf 15101321433) (lf 15101321433)) (node (lf 3293461) (lf 1044957169676255258) (lf 3293461) (lf 3293461))) (node (node (lf 119857170497674) (lf 123154228805728) (lf 119857170497674) (lf 119857170497674)) (node (lf 8486466154191170060422) (lf 981896877275037772) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175145129) (lf 124809335406672) (lf 16175145129) (lf 16175145129)) (node (lf 3490127) (lf 8560118003799113007142) (lf 3490127) (lf 3490127))) (node (node (lf 127005875314855) (lf 963865986091106350) (lf 127005875314855) (lf 127005875314855)) (node (lf 12322920481182758551566) (lf 9371927891819419615318) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16175194289) (lf 6051225688587089690638) (lf 16175194289) (lf 16175194289)) (node (lf 3375485) (lf 999917878491414608) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 548883) (lf 95666437570606) (lf 548883) (lf 548883)) (node (lf 11342766245) (lf 1035927976698888244) (lf 11342766245) (lf 11342766245)) (node (lf 132506252353741) (lf 9371981937213971415130) (lf 132506252353741) (lf 132506252353741)) (node (lf 2023669) (lf 990888684574605326) (lf 2023669) (lf 2023669))) (node (node (lf 10403045515) (lf 8926117946) (lf 10403045515) (lf 10403045515)) (node (lf 16174686383) (lf 8855355989767643299894) (lf 16174686383) (lf 16174686383)) (node (lf 1558312547387064346) (lf 1022424877485293588) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 2089087) (lf 855780696290361366) (lf 2089087) (lf 2089087))) (node (node (lf 10182836929063844724740) (lf 125351037140999) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 17047216310) (lf 117656066375738) (lf 17047216310) (lf 17047216310)) (node (lf 1859747) (lf 936839988602601510) (lf 1859747) (lf 1859747)) (node (lf 3506479) (lf 999900283083882528) (lf 3506479) (lf 3506479))) (node (node (lf 2214813719) (lf 1144040758250029158) (lf 2214813719) (lf 2214813719)) (node (lf 15638012101) (lf 1080981565829988430) (lf 15638012101) (lf 15638012101)) (node (lf 1958059) (lf 5903633720499123699724) (lf 1958059) (lf 1958059)) (node (lf 3440987) (lf 936853188446388280) (lf 3440987) (lf 3440987)))) (node (node (node (lf 7158066364012550996100) (lf 112159246352436) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1400995) (lf 1035940071326974004) (lf 1400995) (lf 1400995)) (node (lf 14430134419) (lf 9371981942711529554020) (lf 14430134419) (lf 14430134419)) (node (lf 8389566565) (lf 122060555796494) (lf 8389566565) (lf 8389566565))) (node (node (lf 5301739535) (lf 131950321729594) (lf 5301739535) (lf 5301739535)) (node (lf 31339638464533) (lf 8043744286519220420662) (lf 31339638464533) (lf 31339638464533)) (node (lf 9224371956933029609626) (lf 124809334931478) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17047617760) (lf 7969930271034297679894) (lf 17047617760) (lf 17047617760))) (node (node (lf 1677910037) (lf 1026938371845161046) (lf 1677910037) (lf 1677910037)) (node (lf 8338874188302428700867) (lf 126452159529018) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108203214782563847118798886) (lf 1022425979412856888) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3359035) (lf 8560181050895361425440) (lf 3359035) (lf 3359035))) (node (node (lf 2617548835) (lf 8412535048407959912494) (lf 2617548835) (lf 2617548835)) (node (lf 1679437) (lf 1144039658134208590) (lf 1679437) (lf 1679437)) (node (lf 15906676941) (lf 855771899526119436) (lf 15906676941) (lf 15906676941)) (node (lf 3359079) (lf 122059079794758) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1237127) (lf 131948911951877) (lf 1237127) (lf 1237127)) (node (lf 26941189349415) (lf 139646433132596) (lf 26941189349415) (lf 26941189349415)) (node (lf 12618104419007622332438) (lf 1022413881831981068) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2023607) (lf 855780696156143636) (lf 2023607) (lf 2023607))) (node (node (lf 5435957261) (lf 1080976068271767559) (lf 5435957261) (lf 5435957261)) (node (lf 105015777091735) (lf 9371972910223507357750) (lf 105015777091735) (lf 105015777091735)) (node (lf 1843297) (lf 138003608715290) (lf 1843297) (lf 1843297)) (node (lf 3178765) (lf 999895884634652698) (lf 3178765) (lf 3178765))) (node (node (lf 14563877013) (lf 119855089664007) (lf 14563877013) (lf 14563877013)) (node (lf 47834058006599) (lf 1035940071327039564) (lf 47834058006599) (lf 47834058006599)) (node (lf 62129454227529) (lf 1022425980218163268) (lf 62129454227529) (lf 62129454227529)) (node (lf 3342661) (lf 990893084097576996) (lf 3342661) (lf 3342661))) (node (node (lf 1368103) (lf 918829989817319470) (lf 1368103) (lf 1368103)) (node (lf 114912724033677) (lf 1035953265466703956) (lf 114912724033677) (lf 114912724033677)) (node (lf 17114718439) (lf 1044956069225103372) (lf 17114718439) (lf 17114718439)) (node (lf 3506545) (lf 8560226106682844512324) (lf 3506545) (lf 3506545)))) (node (node (node (lf 1646725) (lf 981884783385329718) (lf 1646725) (lf 1646725)) (node (lf 105015105872015) (lf 1080990361923141684) (lf 105015105872015) (lf 105015105872015)) (node (lf 9076798002144061472918) (lf 1022413881966198798) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1908921) (lf 7305604289999667413014) (lf 1908921) (lf 1908921))) (node (node (lf 1543675923) (lf 123154362794062) (lf 1543675923) (lf 1543675923)) (node (lf 3825655849) (lf 119852807864378) (lf 3825655849) (lf 3825655849)) (node (lf 15101321377) (lf 1022408385884373028) (lf 15101321377) (lf 15101321377)) (node (lf 3277079) (lf 990882088712699936) (lf 3277079) (lf 3277079))) (node (node (lf 1269909) (lf 1144037459580928096) (lf 1269909) (lf 1269909)) (node (lf 4899528773) (lf 8855446073854818779212) (lf 4899528773) (lf 4899528773)) (node (lf 893003) (lf 124809335472216) (lf 893003) (lf 893003)) (node (lf 3424597) (lf 999907980068044838) (lf 3424597) (lf 3424597))) (node (node (lf 127005875364007) (lf 9371927869829187059758) (lf 127005875364007) (lf 127005875364007)) (node (lf 53331750412365) (lf 9371954913417183887446) (lf 53331750412365) (lf 53331750412365)) (node (lf 16175145169) (lf 7305604285601620901902) (lf 16175145169) (lf 16175145169)) (node (lf 3473789) (lf 122060556402776) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 1335429) (lf 95666571952174) (lf 1335429) (lf 1335429)) (node (lf 11879653541) (lf 5234966580) (lf 11879653541) (lf 11879653541)) (node (lf 1008921229187940496) (lf 8486529217773582450784) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2007219) (lf 936853185627815950) (lf 2007219) (lf 2007219))) (node (node (lf 13624369291) (lf 9060384826) (lf 13624369291) (lf 13624369291)) (node (lf 1080961229026295952) (lf 981884780365332534) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 122610379350227) (lf 1022435872601735188) (lf 122610379350227) (lf 122610379350227)) (node (lf 210015244730478) (lf 999900282412793878) (lf 210015244730478) (lf 210015244730478))) (node (node (lf 5838675991) (lf 131950321729620) (lf 5838675991) (lf 5838675991)) (node (lf 21475295280) (lf 1035947767908483130) (lf 21475295280) (lf 21475295280)) (node (lf 107598678076773038304280612) (lf 138003608813606) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3375413) (lf 936853186835775520) (lf 3375413) (lf 3375413))) (node (node (lf 157232310468630) (lf 1144046255673950320) (lf 157232310468630) (lf 157232310468630)) (node (lf 8560262142083443769540) (lf 1026940568519524430) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1663147) (lf 999881590043754508) (lf 1663147) (lf 1663147)) (node (lf 3318163) (lf 1044939579503476792) (lf 3318163) (lf 3318163)))) (node (node (node (lf 303109) (lf 8926167092) (lf 303109) (lf 303109)) (node (lf 1450155) (lf 5637783604) (lf 1450155) (lf 1450155)) (node (lf 46734814781461) (lf 9372026979807314968678) (lf 46734814781461) (lf 46734814781461)) (node (lf 7852564533) (lf 6789077440436839301140) (lf 7852564533) (lf 7852564533))) (node (node (lf 81605370723237347941498886) (lf 8321974279) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 11363716797751741415444) (lf 9371909859828724056118) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 15101305051) (lf 1022405086678351898) (lf 15101305051) (lf 15101305051)) (node (lf 3260675) (lf 122060555862038) (lf 3260675) (lf 3260675))) (node (node (lf 2214797333) (lf 117656670666838) (lf 2214797333) (lf 2214797333)) (node (lf 46734412161093) (lf 139646433460282) (lf 46734412161093) (lf 46734412161093)) (node (lf 131407143297191) (lf 120958627897400) (lf 131407143297191) (lf 131407143297191)) (node (lf 3506491) (lf 8560226086891635212320) (lf 3506491) (lf 3506491))) (node (node (lf 11476983971) (lf 95663149236270) (lf 11476983971) (lf 11476983971)) (node (lf 12249124497688531386436) (lf 139646433460302) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 8523751535) (lf 855780695619272716) (lf 8523751535) (lf 8523751535)) (node (lf 3211625) (lf 1044949475510779984) (lf 3211625) (lf 3211625)))) (node (node (node (lf 335889) (lf 8926494772) (lf 335889) (lf 335889)) (node (lf 11142049619144025096206) (lf 1008926169741606964) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 122610110881991) (lf 1022425976460066828) (lf 122610110881991) (lf 122610110881991)) (node (lf 16577781975) (lf 990893083023835156) (lf 16577781975) (lf 16577781975))) (node (node (lf 9731956877) (lf 112159246745676) (lf 9731956877) (lf 9731956877)) (node (lf 105015642841255) (lf 9372026953419035902006) (lf 105015642841255) (lf 105015642841255)) (node (lf 193520556769312) (lf 1022413883174158368) (lf 193520556769312) (lf 193520556769312)) (node (lf 3293453) (lf 122058542628890) (lf 3293453) (lf 3293453))) (node (node (lf 1269787) (lf 1144034160575987719) (lf 1269787) (lf 1269787)) (node (lf 56630151012419) (lf 8265105227498765598796) (lf 56630151012419) (lf 56630151012419)) (node (lf 13282160193960214593576) (lf 124809469526084) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3375437) (lf 1044939578161299492) (lf 3375437) (lf 3375437))) (node (node (lf 56628540203047) (lf 1035923578652573742) (lf 56628540203047) (lf 56628540203047)) (node (lf 8117504253868195217548) (lf 126452159529044) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129454063665) (lf 6124994650483552600078) (lf 62129454063665) (lf 62129454063665)) (node (lf 3424627) (lf 7969930297422576746566) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1384601) (lf 1035927978913873974) (lf 1384601) (lf 1384601)) (node (lf 8781505959783715651750) (lf 1144046255204073524) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 53332287332425) (lf 936826794463068174) (lf 53332287332425) (lf 53332287332425)) (node (lf 1024123) (lf 6125039690877872898070) (lf 1024123) (lf 1024123))) (node (node (lf 10134659219) (lf 131950455947342) (lf 10134659219) (lf 10134659219)) (node (lf 11511025036863824265240) (lf 8322138170) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 123709890896033) (lf 1022424878559035428) (lf 123709890896033) (lf 123709890896033)) (node (lf 3490079) (lf 999890387479085088) (lf 3490079) (lf 3490079))) (node (node (lf 1810587) (lf 125352647884805) (lf 1810587) (lf 1810587)) (node (lf 5436416069) (lf 1026932873548824652) (lf 5436416069) (lf 5436416069)) (node (lf 909355) (lf 16846143708) (lf 909355) (lf 909355)) (node (lf 3359063) (lf 855785096081768496) (lf 3359063) (lf 3359063))) (node (node (lf 8486322024707295297670) (lf 1008901982364893230) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 62128917192783) (lf 1035945570361720918) (lf 62128917192783) (lf 62128917192783)) (node (lf 8892402629997261095088) (lf 8559982882616152113166) (lf 8892402629997261095088) (lf 8892402629997261095088)) (lf 3383707))))) (node (node (node (node (node (lf 90119) (lf 3539327) (lf 90119) (lf 90119)) (node (lf 7046766631) (lf 1080959576402952238) (lf 7046766631) (lf 7046766631)) (node (lf 62127843418129) (lf 8486511200076538052698) (lf 62127843418129) (lf 62127843418129)) (node (lf 974947) (lf 990879888481452046) (lf 974947) (lf 974947))) (node (node (lf 1006739467) (lf 100064618840118) (lf 1006739467) (lf 1006739467)) (node (lf 1450033) (lf 100063880101942) (lf 1450033) (lf 1450033)) (node (lf 12691792317210304249880) (lf 1022401787740766228) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 2056411) (lf 7674566193072293806102) (lf 2056411) (lf 2056411))) (node (node (lf 12013723795) (lf 139647037456462) (lf 12013723795) (lf 12013723795)) (node (lf 1414197357163462682) (lf 126450682986554) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 15101206689) (lf 124809335046180) (lf 15101206689) (lf 15101206689)) (node (lf 3309861) (lf 990888685782564896) (lf 3309861) (lf 3309861))) (node (node (lf 14832377997) (lf 1144039658738401380) (lf 14832377997) (lf 14832377997)) (node (lf 7047159881) (lf 1144026463994871884) (lf 7047159881) (lf 7047159881)) (node (lf 1941731) (lf 7674485122781442850828) (lf 1941731) (lf 1941731)) (node (lf 3178841) (lf 120959031181360) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1597575) (lf 1035923580733145134) (lf 1597575) (lf 1597575)) (node (lf 15637881001) (lf 8321974324) (lf 15637881001) (lf 15637881001)) (node (lf 1728595) (lf 1035951067919859808) (lf 1728595) (lf 1728595)) (node (lf 2056419) (lf 999906878945787918) (lf 2056419) (lf 2056419))) (node (node (lf 1207006482650996740) (lf 119855693643834) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 3959873587) (lf 100063880265782) (lf 3959873587) (lf 3959873587)) (node (lf 121510733373595) (lf 1022405086409916438) (lf 121510733373595) (lf 121510733373595)) (node (lf 17114587327) (lf 122058542596118) (lf 17114587327) (lf 17114587327))) (node (node (lf 118209782145171) (lf 139646433132549) (lf 118209782145171) (lf 118209782145171)) (node (lf 5570617411) (lf 1035951066443415610) (lf 5570617411) (lf 5570617411)) (node (lf 9003074085041039229092) (lf 1022425978875985968) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3359031) (lf 7674728328156437577760) (lf 3359031) (lf 3359031))) (node (node (lf 270353) (lf 139647037456508) (lf 270353) (lf 270353)) (node (lf 6107553867) (lf 1026943867054456910) (lf 6107553867) (lf 6107553867)) (node (lf 7584194637) (lf 855768600991186956) (lf 7584194637) (lf 7584194637)) (node (lf 3490145) (lf 999913478834225208) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1613957) (lf 119855827861556) (lf 1613957) (lf 1613957)) (node (lf 1450125) (lf 131948912164916) (lf 1450125) (lf 1450125)) (node (lf 12544308434414017740820) (lf 1022395190134030348) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8523800631) (lf 855771900062990356) (lf 8523800631) (lf 8523800631))) (node (node (lf 1187857) (lf 112159246417996) (lf 1187857) (lf 1187857)) (node (lf 11437512781245968695334) (lf 9371927874227233570870) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 140202833862875) (lf 124807321698330) (lf 140202833862875) (lf 140202833862875)) (node (lf 3383707) (lf 7305631313796454940698) (lf 3383707) (lf 3383707))) (node (node (lf 5973155865) (lf 1035947770123173978) (lf 5973155865) (lf 5973155865)) (node (lf 125907840344261) (lf 1026932871938031692) (lf 125907840344261) (lf 125907840344261)) (node (lf 9076870067985174806694) (lf 124807724646468) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3440961) (lf 1044957170078908448) (lf 3440961) (lf 3440961))) (node (node (lf 55528894308389) (lf 1080959575597203502) (lf 55528894308389) (lf 55528894308389)) (node (lf 12249124497688531337228) (lf 1080983764853276756) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 7449927727) (lf 936853185493598220) (lf 7449927727) (lf 7449927727)) (node (lf 3457387) (lf 7674737355146901635140) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1187975) (lf 139647037456436) (lf 1187975) (lf 1187975)) (node (lf 97318524510351) (lf 1026943867054456884) (lf 97318524510351) (lf 97318524510351)) (node (lf 135804653068487) (lf 1044959917515800588) (lf 135804653068487) (lf 135804653068487)) (node (lf 2023609) (lf 999907978860085268) (lf 2023609) (lf 2023609))) (node (node (lf 11879456909) (lf 8926167118) (lf 11879456909) (lf 11879456909)) (node (lf 9076653869361651925158) (lf 981896874993221690) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101321437) (lf 1022425977802244128) (lf 15101321437) (lf 15101321437)) (node (lf 3195157) (lf 999913476820959258) (lf 3195157) (lf 3195157))) (node (node (lf 6107389979) (lf 1080987064797626464) (lf 6107389979) (lf 6107389979)) (node (lf 127008023044291) (lf 9371909871923351961676) (lf 127008023044291) (lf 127008023044291)) (node (lf 16175145189) (lf 124809469542470) (lf 16175145189) (lf 16175145189)) (node (lf 3408207) (lf 999895885439959078) (lf 3408207) (lf 3408207))) (node (node (lf 96218610196643) (lf 95665833803822) (lf 96218610196643) (lf 96218610196643)) (node (lf 44535523106831) (lf 8486484176279750525014) (lf 44535523106831) (lf 44535523106831)) (node (lf 13577312604388730732592) (lf 990874390923231246) (lf 13577312604388730732592) (lf 13577312604388730732592)) (node (lf 3449251) (lf 122060556255302) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 286731) (lf 95666437521454) (lf 286731) (lf 286731)) (node (lf 3825606697) (lf 100061195714612) (lf 3825606697) (lf 3825606697)) (node (lf 101553901350691461164236816) (lf 1026940570130219098) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 811059) (lf 7674593210272011567118) (lf 811059) (lf 811059))) (node (node (lf 2885902347) (lf 1144014369970962486) (lf 2885902347) (lf 2885902347)) (node (lf 11216124826914795094032) (lf 7896125297933001785398) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1008925627905540248) (lf 1022413882368851988) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 208915598884972) (lf 8560009908611962896406) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 7748434236364146507923) (lf 123154228576340) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 140200551833775) (lf 981902372551442490) (lf 140200551833775) (lf 140200551833775)) (node (lf 1876195) (lf 124807321796646) (lf 1876195) (lf 1876195)) (node (lf 3359023) (lf 7674674284960909033504) (lf 3359023) (lf 3359023))) (node (node (lf 1810581) (lf 126452763689062) (lf 1810581) (lf 1810581)) (node (lf 15638012103) (lf 8322187342) (lf 15638012103) (lf 15638012103)) (node (lf 1958115) (lf 7231790286609372577804) (lf 1958115) (lf 1958115)) (node (lf 3342681) (lf 8560226095687728234544) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1335443) (lf 1144009971790233646) (lf 1335443) (lf 1335443)) (node (lf 3959775267) (lf 963882476215304244) (lf 3959775267) (lf 3959775267)) (node (lf 6107619411) (lf 1144037459111149664) (lf 6107619411) (lf 6107619411)) (node (lf 1728691) (lf 990906276760911886) (lf 1728691) (lf 1728691))) (node (node (lf 1187981) (lf 123154362794042) (lf 1187981) (lf 1187981)) (node (lf 12282388627) (lf 1080963973643927606) (lf 12282388627) (lf 12282388627)) (node (lf 120410684874907) (lf 1022425977131155478) (lf 120410684874907) (lf 120410684874907)) (node (lf 2089185) (lf 7674737329858134196246) (lf 2089185) (lf 2089185))) (node (node (lf 963870386017198214) (lf 981902375571374166) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 13624729795) (lf 125352647884858) (lf 13624729795) (lf 13624729795)) (node (lf 1892455) (lf 1044959919931719728) (lf 1892455) (lf 1892455)) (node (lf 3277113) (lf 8560172043696106668064) (lf 3277113) (lf 3277113))) (node (node (lf 15100813465) (lf 1008901980485484590) (lf 15100813465) (lf 15100813465)) (node (lf 13758980235) (lf 1144037459110920270) (lf 13758980235) (lf 13758980235)) (node (lf 16175177957) (lf 6125039685380314759180) (lf 16175177957) (lf 16175177957)) (node (lf 3424613) (lf 936856487383924804) (lf 3424613) (lf 3424613)))) (node (node (node (lf 319495) (lf 125351036878855) (lf 319495) (lf 319495)) (node (lf 1941645) (lf 123151745450036) (lf 1941645) (lf 1941645)) (node (lf 48934106488855) (lf 1022405085738827788) (lf 48934106488855) (lf 48934106488855)) (node (lf 2089207) (lf 999887088138846228) (lf 2089207) (lf 2089207))) (node (node (lf 5435957263) (lf 1008918475643289676) (lf 5435957263) (lf 5435957263)) (node (lf 101717107957927) (lf 9371954895824997842998) (lf 101717107957927) (lf 101717107957927)) (node (lf 139653010940122) (lf 1022435873004388378) (lf 139653010940122) (lf 139653010940122)) (node (lf 3260681) (lf 8560009910810986151962) (lf 3260681) (lf 3260681))) (node (node (lf 14563877015) (lf 1080983766396960858) (lf 14563877015) (lf 14563877015)) (node (lf 1026932878448541828) (lf 963882476215369804) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 57731273498665) (lf 15235530942) (lf 57731273498665) (lf 57731273498665)) (node (lf 3547567) (lf 855780697229885476) (lf 3547567) (lf 3547567))) (node (node (lf 15369281699) (lf 918829987132964910) (lf 15369281699) (lf 15369281699)) (node (lf 121509793849541) (lf 1080987063388209236) (lf 121509793849541) (lf 121509793849541)) (node (lf 16175194343) (lf 990900779068473356) (lf 16175194343) (lf 16175194343)) (node (lf 3441009) (lf 7969930296323065118788) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1187973) (lf 100064484294710) (lf 1187973) (lf 1187973)) (node (lf 105015240155279) (lf 1144037459110920244) (lf 105015240155279) (lf 105015240155279)) (node (lf 8191327264458147414166) (lf 1022405085873045518) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2007225) (lf 6493947550754970746902) (lf 2007225) (lf 2007225))) (node (node (lf 14027202705) (lf 119855693643854) (lf 14027202705) (lf 14027202705)) (node (lf 9076653868811560468630) (lf 112158508154938) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123710025179297) (lf 124809469231136) (lf 123710025179297) (lf 123710025179297)) (node (lf 3326229) (lf 6493992592248802672672) (lf 3326229) (lf 3326229))) (node (node (lf 10805797005) (lf 123153624596487) (lf 10805797005) (lf 10805797005)) (node (lf 1035945575462789254) (lf 9371927886321861476428) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 8855486620552901755048) (lf 124809469624400) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3244369) (lf 122058542727206) (lf 3244369) (lf 3244369))) (node (node (lf 100617059360931) (lf 9371909855430677545006) (lf 100617059360931) (lf 100617059360931)) (node (lf 12322920481182758518798) (lf 8486511197877514797142) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 16175177961) (lf 6493947546356924235790) (lf 16175177961) (lf 16175177961)) (node (lf 3391869) (lf 8560262142076933308496) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 77978150488493595035746308) (lf 95666571788334) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879653543) (lf 100063880069172) (lf 11879653543) (lf 11879653543)) (node (lf 123709085556881) (lf 1080983765658763354) (lf 123709085556881) (lf 123709085556881)) (node (lf 2056437) (lf 999895883829346318) (lf 2056437) (lf 2056437))) (node (node (lf 11476787339) (lf 9060335674) (lf 11476787339) (lf 11476787339)) (node (lf 132503030849705) (lf 918834387863830582) (lf 132503030849705) (lf 132503030849705)) (node (lf 1558312547386998810) (lf 1022425976996937748) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 1720444884832141422) (lf 990888685111476246) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 10182981044251920580612) (lf 126450682986501) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 17047216302) (lf 1144031961552699450) (lf 17047216302) (lf 17047216302)) (node (lf 1876069) (lf 1022431475763118118) (lf 1876069) (lf 1876069)) (node (lf 3211569) (lf 8560118000500578123808) (lf 3211569) (lf 3211569))) (node (node (lf 2214813711) (lf 131949717749765) (lf 2214813711) (lf 2214813711)) (node (lf 14564335817) (lf 117656066375758) (lf 14564335817) (lf 14564335817)) (node (lf 1859787) (lf 855766401967898636) (lf 1859787) (lf 1859787)) (node (lf 3473755) (lf 972881985465417784) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1089541) (lf 8926117940) (lf 1089541) (lf 1089541)) (node (lf 1400971) (lf 1080976068271767604) (lf 1400971) (lf 1400971)) (node (lf 14698569923) (lf 1080989263216902244) (lf 14698569923) (lf 14698569923)) (node (lf 8389566549) (lf 1044957168870948878) (lf 8389566549) (lf 8389566549))) (node (node (lf 3154239499) (lf 131950455947322) (lf 3154239499) (lf 3154239499)) (node (lf 11363716797751741530148) (lf 8412679167994082541622) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 9224362949183415074970) (lf 124809469149206) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3162371) (lf 990906277297782806) (lf 3162371) (lf 3162371))) (node (node (lf 2214797335) (lf 1035945571099918422) (lf 2214797335) (lf 2214797335)) (node (lf 1613893) (lf 1144040757645852730) (lf 1613893) (lf 1613893)) (node (lf 108203214782563297027211302) (lf 936849884207251512) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3391803) (lf 7969930276531855818784) (lf 3391803) (lf 3391803))) (node (node (lf 2886000675) (lf 819750798014988334) (lf 2886000675) (lf 2886000675)) (node (lf 44535388921925) (lf 126452159529038) (lf 44535388921925) (lf 44535388921925)) (node (lf 1941733) (lf 7674566187574735667212) (lf 1941733) (lf 1941733)) (node (lf 3408231) (lf 972891881472720976) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1368199) (lf 131950321729588) (lf 1368199) (lf 1368199)) (node (lf 26941189349391) (lf 1008923970718318644) (lf 26941189349391) (lf 26941189349391)) (node (lf 122610110882003) (lf 1022418279878557708) (lf 122610110882003) (lf 122610110882003)) (node (lf 17114783975) (lf 7674638249566820237332) (lf 17114783975) (lf 17114783975))) (node (node (lf 3288604689) (lf 112158508154885) (lf 3288604689) (lf 3288604689)) (node (lf 135802505339063) (lf 1035927978175676470) (lf 135802505339063) (lf 135802505339063)) (node (lf 53332287299617) (lf 1044959918455324698) (lf 53332287299617) (lf 53332287299617)) (node (lf 3195149) (lf 936853186433122330) (lf 3195149) (lf 3195149))) (node (node (lf 12416458905) (lf 119855828140122) (lf 12416458905) (lf 12416458905)) (node (lf 56630151028807) (lf 1080976068271833164) (lf 56630151028807) (lf 56630151028807)) (node (lf 62129454227497) (lf 1022431477776384068) (lf 62129454227497) (lf 62129454227497)) (node (lf 3162439) (lf 8560118002699601379364) (lf 3162439) (lf 3162439))) (node (node (lf 56628003282983) (lf 9371864819434403758126) (lf 56628003282983) (lf 56628003282983)) (node (lf 121510062301325) (lf 1080989262411497556) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040911023) (lf 5682263785514463297550) (lf 16040911023) (lf 16040911023)) (node (lf 3539313) (lf 8560262135479863541828) (lf 3539313) (lf 3539313)))) (node (node (node (lf 1253521) (lf 1008906381015384118) (lf 1253521) (lf 1253521)) (node (lf 131403384938639) (lf 126452159529012) (lf 131403384938639) (lf 131403384938639)) (node (lf 9076798001593970114710) (lf 124807321600014) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1777849) (lf 7674539171474529533974) (lf 1777849) (lf 1777849))) (node (node (lf 1812111379) (lf 125353386082382) (lf 1812111379) (lf 1812111379)) (node (lf 3825655833) (lf 123151745400890) (lf 3825655833) (lf 3825655833)) (node (lf 123709890961617) (lf 1022413883442593828) (lf 123709890961617) (lf 123709890961617)) (node (lf 3326231) (lf 999889287967440928) (lf 3326231) (lf 3326231))) (node (node (lf 14832328853) (lf 1144037459715145824) (lf 14832328853) (lf 14832328853)) (node (lf 5436416071) (lf 1008918475039309900) (lf 5436416071) (lf 5436416071)) (node (lf 892971) (lf 124809469689944) (lf 892971) (lf 892971)) (node (lf 3473749) (lf 7969930279830390702118) (lf 3473749) (lf 3473749))) (node (node (lf 6715398561535624495238) (lf 8412724199592309817390) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 62127843434573) (lf 8486529212276024311894) (lf 62127843434573) (lf 62127843434573)) (node (lf 16175145137) (lf 7674539167076483022862) (lf 16175145137) (lf 16175145137)) (node (lf 3506557) (lf 127558248792168) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1597573) (lf 95666437783598) (lf 1597573) (lf 1597573)) (node (lf 12416524453) (lf 5637619764) (lf 12416524453) (lf 12416524453)) (node (lf 1080978823225868432) (lf 8855464099248444571744) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 2056439) (lf 972881982646845454) (lf 2056439) (lf 2056439))) (node (node (lf 7453250302387237781643) (lf 117653516009477) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1466419) (lf 1008906378532208694) (lf 1466419) (lf 1466419)) (node (lf 122610379350219) (lf 124809334915092) (lf 122610379350219) (lf 122610379350219)) (node (lf 1720444884832141422) (lf 882809990636142614) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 5838659603) (lf 131950455947348) (lf 5838659603) (lf 5838659603)) (node (lf 21475295264) (lf 1080983764853276730) (lf 21475295264) (lf 21475295264)) (node (lf 107598382910851810972958756) (lf 1044959919260631078) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3391797) (lf 972881983854805024) (lf 3391797) (lf 3391797))) (node (node (lf 157232310468622) (lf 1144046255808168048) (lf 157232310468622) (lf 157232310468622)) (node (lf 1663051) (lf 1035947767908483150) (lf 1663051) (lf 1663051)) (node (lf 9224444023323630321834) (lf 8559964867118130970636) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3375457) (lf 7674728341350577111096) (lf 3375457) (lf 3375457)))) (node (node (node (lf 565253) (lf 5637570567) (lf 565253) (lf 565253)) (node (lf 1400997) (lf 119852807864372) (lf 1400997) (lf 1400997)) (node (lf 48933972254741) (lf 1144040757646032998) (lf 48933972254741) (lf 48933972254741)) (node (lf 7852433461) (lf 7969669061156398088212) (lf 7852433461) (lf 7852433461))) (node (node (lf 783705509597364358) (lf 9060712506) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1499191) (lf 8265123229802647207990) (lf 1499191) (lf 1499191)) (node (lf 14832853197) (lf 1022407285701640218) (lf 14832853197) (lf 14832853197)) (node (lf 3293443) (lf 1044957169407819798) (lf 3293443) (lf 3293443))) (node (node (lf 3825410069) (lf 117656804884566) (lf 3825410069) (lf 3825410069)) (node (lf 55531042086981) (lf 112155823816780) (lf 55531042086981) (lf 55531042086981)) (node (lf 9076870068535266394310) (lf 124809335210040) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3522875) (lf 990910676015448096) (lf 3522875) (lf 3522875))) (node (node (lf 12013854883) (lf 963865983540740142) (lf 12013854883) (lf 12013854883)) (node (lf 12248998395249496195084) (lf 1080981565829988436) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 7584211023) (lf 7674638245168773726220) (lf 7584211023) (lf 7584211023)) (node (lf 3309929) (lf 122060287754328) (lf 3309929) (lf 3309929)))) (node (node (node (lf 598033) (lf 9060712500) (lf 598033) (lf 598033)) (node (lf 11142328842871013457958) (lf 1026940568519524404) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 122610110881943) (lf 1022431474018287628) (lf 122610110881943) (lf 122610110881943)) (node (lf 16577781943) (lf 122058542579732) (lf 16577781943) (lf 16577781943))) (node (node (lf 10805715087) (lf 1144026463994478597) (lf 10805715087) (lf 10805715087)) (node (lf 105015642841239) (lf 1144014369366966326) (lf 105015642841239) (lf 105015642841239)) (node (lf 193520556703776) (lf 1022418281220735008) (lf 193520556703776) (lf 193520556703776)) (node (lf 3326221) (lf 1044939577490210842) (lf 3326221) (lf 3326221))) (node (node (lf 3959644179) (lf 1144034161180262490) (lf 3959644179) (lf 3959644179)) (node (lf 56630687883331) (lf 8412679180088710447180) (lf 56630687883331) (lf 56630687883331)) (node (lf 132506789404901) (lf 1044959921273897028) (lf 132506789404901) (lf 132506789404901)) (node (lf 3391821) (lf 7674728330355460833316) (lf 3391821) (lf 3391821))) (node (node (lf 88858040197222780681601030) (lf 95665833754670) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8707800064226900869260) (lf 1144040757645852756) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13577312605488510992464) (lf 6493929531958414721038) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3473779) (lf 999913479773749318) (lf 3473779) (lf 3473779)))) (node (node (node (lf 1646745) (lf 1080963975053443126) (lf 1646745) (lf 1646745)) (node (lf 8781442908838841073806) (lf 139646433460276) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 53332287332377) (lf 1022431474152505358) (lf 53332287332377) (lf 53332287332377)) (node (lf 1040507) (lf 6493974572352735019030) (lf 1040507) (lf 1040507))) (node (node (lf 10403094675) (lf 8322138117) (lf 10403094675) (lf 10403094675)) (node (lf 12416639145) (lf 139646433083450) (lf 12416639145) (lf 12416639145)) (node (lf 15101304993) (lf 1022425978070679588) (lf 15101304993) (lf 15101304993)) (node (lf 3522847) (lf 8560036935707285307424) (lf 3522847) (lf 3522847))) (node (node (lf 10805747853) (lf 125353252061284) (lf 10805747853) (lf 10805747853)) (node (lf 5973286981) (lf 9371972922318135263308) (lf 5973286981) (lf 5973286981)) (node (lf 811051) (lf 127558113624163) (lf 811051) (lf 811051)) (node (lf 3408215) (lf 7674674293757002055728) (lf 3408215) (lf 3408215))) (node (node (lf 1384489) (lf 9371954891426951331886) (lf 1384489) (lf 1384489)) (node (lf 53331750412305) (lf 9371981935014948159574) (lf 53331750412305) (lf 53331750412305)) (node (lf 974965) (lf 6125039686479826386958) (lf 974965) (lf 974965)) (lf 3408255))))) (node (node (node (node (node (lf 155655) (lf 9060335621) (lf 155655) (lf 155655)) (node (lf 3288670245) (lf 9372026949020989390894) (lf 3288670245) (lf 3288670245)) (node (lf 101553310987325458780586000) (lf 8855446081551400173658) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 974931) (lf 999887087736193038) (lf 974931) (lf 974931))) (node (node (lf 1812045835) (lf 1144014369366392837) (lf 1812045835) (lf 1812045835)) (node (lf 7583703087) (lf 1144014369366425654) (lf 7583703087) (lf 7583703087)) (node (lf 15101272279) (lf 1022405086275698708) (lf 15101272279) (lf 15101272279)) (node (lf 1711436586065756268) (lf 7969714098252183502870) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 14161207443) (lf 117656804573268) (lf 14161207443) (lf 14161207443)) (node (lf 1414197357163397146) (lf 131948912214074) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 8302034753247350751392) (lf 1044959919126413348) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3162407) (lf 999895885037305888) (lf 3162407) (lf 3162407))) (node (node (lf 1810593) (lf 1080990363332509798) (lf 1810593) (lf 1810593)) (node (lf 13490512069) (lf 119852807913550) (lf 13490512069) (lf 13490512069)) (node (lf 2056429) (lf 990869992742436876) (lf 2056429) (lf 2056429)) (node (lf 3211609) (lf 122058542809136) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1204363) (lf 1080959577006932014) (lf 1204363) (lf 1204363)) (node (lf 1400875) (lf 139646432919604) (lf 1400875) (lf 1400875)) (node (lf 5839167571) (lf 9371981940512506298464) (lf 5839167571) (lf 5839167571)) (node (lf 2056403) (lf 7674737325460087685134) (lf 2056403) (lf 2056403))) (node (node (lf 1155211) (lf 119855827861562) (lf 1155211) (lf 1155211)) (node (lf 3959840803) (lf 1144014369366589494) (lf 3959840803) (lf 3959840803)) (node (lf 122610245066955) (lf 1022408384944848918) (lf 122610245066955) (lf 122610245066955)) (node (lf 140204310257855) (lf 1044939577221775382) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 819738705199775878) (lf 139646903238740) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 13356277955) (lf 1080987063388209210) (lf 13356277955) (lf 13356277955)) (node (lf 8707908163813707907236) (lf 1022431476434206768) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3408183) (lf 7969876233336327274528) (lf 3408183) (lf 3408183))) (node (node (lf 794657) (lf 819750793317351470) (lf 794657) (lf 794657)) (node (lf 6107521091) (lf 1035951066443415630) (lf 6107521091) (lf 6107521091)) (node (lf 8389501029) (lf 7674539165976971395084) (lf 8389501029) (lf 8389501029)) (node (lf 3514795) (lf 990910677626060856) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1105927) (lf 123154228576308) (lf 1105927) (lf 1105927)) (node (lf 1941681) (lf 8322138164) (lf 1941681) (lf 1941681)) (node (lf 12544308436063486509076) (lf 1022398488668962828) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 7986798679) (lf 7674566191972782178324) (lf 7986798679) (lf 7986798679))) (node (node (lf 1140973581) (lf 963882476215304197) (lf 1140973581) (lf 1140973581)) (node (lf 11437512781245968695318) (lf 8412724203990356328502) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 140202699612375) (lf 1022424877887946778) (lf 140202699612375) (lf 140202699612375)) (node (lf 3178761) (lf 7674566195271317061658) (lf 3178761) (lf 3178761))) (node (node (lf 10268893333) (lf 1080983764853276677) (lf 10268893333) (lf 10268893333)) (node (lf 918844288368394372) (lf 1080976068271784012) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1908841) (lf 114361960783952) (lf 1908841) (lf 1908841)) (node (lf 3473729) (lf 7674593222366639472676) (lf 3473729) (lf 3473729))) (node (node (lf 10773132748219717271556) (lf 95665833590830) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 114912724082885) (lf 119855089664084) (lf 114912724082885) (lf 114912724082885)) (node (lf 8523735119) (lf 120959030886412) (lf 8523735119) (lf 8523735119)) (node (lf 3285391) (lf 990900782826569796) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1253511) (lf 918834388467810358) (lf 1253511) (lf 1253511)) (node (lf 105015240155303) (lf 1035951066443415604) (lf 105015240155303) (lf 105015240155303)) (node (lf 122609976533143) (lf 1022398488803180558) (lf 122609976533143) (lf 122609976533143)) (node (lf 16577798361) (lf 990906277163565076) (lf 16577798361) (lf 16577798361))) (node (node (lf 14026940557) (lf 9060384846) (lf 14026940557) (lf 14026940557)) (node (lf 9076653869361651925142) (lf 1008918473160097850) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123710025212065) (lf 1022431475360464928) (lf 123710025212065) (lf 123710025212065)) (node (lf 3227925) (lf 122060555894810) (lf 3227925) (lf 3227925))) (node (node (lf 14698111123) (lf 1080987064931844192) (lf 14698111123) (lf 14698111123)) (node (lf 963880284776317062) (lf 8265123241897275113548) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15638241481) (lf 1044959921408114758) (lf 15638241481) (lf 15638241481)) (node (lf 3440975) (lf 8560081975002093977638) (lf 3440975) (lf 3440975))) (node (node (lf 100617059377319) (lf 1144009971320127534) (lf 100617059377319) (lf 100617059377319)) (node (lf 12322920481182758551622) (lf 8855419057754612645974) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 16175194345) (lf 999881590177972238) (lf 16175194345) (lf 16175194345)) (node (lf 3187075) (lf 1044957172629045318) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 548875) (lf 95666571739182) (lf 548875) (lf 548875)) (node (lf 7046832169) (lf 963870381587218484) (lf 7046832169) (lf 7046832169)) (node (lf 123709085556937) (lf 9371972930014716657754) (lf 123709085556937) (lf 123709085556937)) (node (lf 679987) (lf 999890386271125518) (lf 679987) (lf 679987))) (node (node (lf 9597722763) (lf 112159112134714) (lf 9597722763) (lf 9597722763)) (node (lf 11879702697) (lf 8265060179407863906358) (lf 11879702697) (lf 11879702697)) (node (lf 1794139) (lf 1022418280415428628) (lf 1794139) (lf 1794139)) (node (lf 1711436586065756268) (lf 7305658333195195957270) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1220629) (lf 123154362794068) (lf 1220629) (lf 1220629)) (node (lf 12819284142) (lf 1035945568885194810) (lf 12819284142) (lf 12819284142)) (node (lf 1892579) (lf 1022424878693253158) (lf 1892579) (lf 1892579)) (node (lf 3408175) (lf 7969822190140798730272) (lf 3408175) (lf 3408175))) (node (node (lf 1810573) (lf 126452897906790) (lf 1810573) (lf 1810573)) (node (lf 14027399365) (lf 139646433132622) (lf 14027399365) (lf 14027399365)) (node (lf 2056431) (lf 7674512144379207122956) (lf 2056431) (lf 2056431)) (node (lf 3359067) (lf 999917876343930928) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1597587) (lf 1144009971319816199) (lf 1597587) (lf 1597587)) (node (lf 3959775243) (lf 1008918473160097844) (lf 3959775243) (lf 3959775243)) (node (lf 14698602707) (lf 8855473108646722584676) (lf 14698602707) (lf 14698602707)) (node (lf 9224480056518695862450) (lf 999913476015652878) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1679501) (lf 125353386082362) (lf 1679501) (lf 1679501)) (node (lf 100067571941522) (lf 100063880314934) (lf 100067571941522) (lf 100067571941522)) (node (lf 9224371956933029675210) (lf 1022431474689376278) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17114734817) (lf 990900779739562006) (lf 17114734817) (lf 17114734817))) (node (node (lf 963870385950048390) (lf 1008923973201428566) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 14161600707) (lf 1144039658134208570) (lf 14161600707) (lf 14161600707)) (node (lf 57731273252903) (lf 124807321944120) (lf 57731273252903) (lf 57731273252903)) (node (lf 3309881) (lf 990900780410650656) (lf 3309881) (lf 3309881))) (node (node (lf 15100813457) (lf 95665833541678) (lf 15100813457) (lf 15100813457)) (node (lf 14698504387) (lf 1035953265466703950) (lf 14698504387) (lf 14698504387)) (node (lf 16175177933) (lf 6493974566855176880140) (lf 16175177933) (lf 16175177933)) (node (lf 3457381) (lf 120959433949252) (lf 3457381) (lf 3457381)))) (node (node (node (lf 581639) (lf 126450682724357) (lf 581639) (lf 581639)) (node (lf 1062946280492531852) (lf 131948912214068) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 12618104419557713788998) (lf 1022407284762116108) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2023655) (lf 8560009907512451268628) (lf 2023655) (lf 2023655))) (node (node (lf 2214731789) (lf 1008918475777507404) (lf 2214731789) (lf 2214731789)) (node (lf 101717107957911) (lf 8855464076158700388406) (lf 101717107957911) (lf 101717107957911)) (node (lf 139653010940118) (lf 124809334964250) (lf 139653010940118) (lf 139653010940118)) (node (lf 3293449) (lf 855780696558796826) (lf 3293449) (lf 3293449))) (node (node (lf 10805780629) (lf 119855089664005) (lf 10805780629) (lf 10805780629)) (node (lf 1026932878649892996) (lf 1008918473160163404) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 62129454243913) (lf 16846143678) (lf 62129454243913) (lf 62129454243913)) (node (lf 3227973) (lf 8560081973902582349860) (lf 3227973) (lf 3227973))) (node (node (lf 15369314469) (lf 7896125293534955274286) (lf 15369314469) (lf 15369314469)) (node (lf 121510062301381) (lf 123153624596564) (lf 121510062301381) (lf 121510062301381)) (node (lf 17114734831) (lf 7969930265536739541004) (lf 17114734831) (lf 17114734831)) (node (lf 3457393) (lf 990906280384790596) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1253509) (lf 963870384741597238) (lf 1253509) (lf 1253509)) (node (lf 131403519221903) (lf 125352647884852) (lf 131403519221903) (lf 131403519221903)) (node (lf 9076798002144061571222) (lf 1022407284896333838) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16443580633) (lf 855768601662275606) (lf 16443580633) (lf 16443580633))) (node (node (lf 7674638256168252850316) (lf 119855827861582) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1515577) (lf 1144026463994478650) (lf 1515577) (lf 1515577)) (node (lf 15101321425) (lf 138003608764448) (lf 15101321425) (lf 15101321425)) (node (lf 3162391) (lf 855774099891585056) (lf 3162391) (lf 3162391))) (node (node (lf 1319067) (lf 123154363023456) (lf 1319067) (lf 1319067)) (node (lf 1035945575395639430) (lf 8412724216084984234060) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 909421) (lf 1044959922079203408) (lf 909421) (lf 909421)) (node (lf 3342673) (lf 1044939578295517222) (lf 3342673) (lf 3342673))) (node (node (lf 127005338427555) (lf 8265123225404600696878) (lf 127005338427555) (lf 127005338427555)) (node (lf 12322920480632667160590) (lf 8855446079352376918102) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 16175177937) (lf 855768601125404686) (lf 16175177937) (lf 16175177937)) (node (lf 3416479) (lf 122060556337232) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1138821) (lf 918829990421299246) (lf 1138821) (lf 1138821)) (node (lf 12416524455) (lf 1144014369366392884) (lf 12416524455) (lf 12416524455)) (node (lf 132505178579089) (lf 9372026973210245202010) (lf 132505178579089) (lf 132505178579089)) (node (lf 2007267) (lf 855785093800067086) (lf 2007267) (lf 2007267))) (node (node (lf 13624270987) (lf 5637619717) (lf 13624270987) (lf 13624270987)) (node (lf 16174686377) (lf 9371864823832450269238) (lf 16174686377) (lf 16174686377)) (node (lf 12765696388194831515674) (lf 936830092997951508) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1720444884832141422) (lf 999895884366217238) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 83572884127876) (lf 126452897726548) (lf 83572884127876) (lf 83572884127876)) (node (lf 139650796011694) (lf 1008926169741606970) (lf 139650796011694) (lf 139650796011694)) (node (lf 57731139018789) (lf 1022435873809694758) (lf 57731139018789) (lf 57731139018789)) (node (lf 3244337) (lf 882809991307231264) (lf 3244337) (lf 3244337))) (node (node (lf 2214780943) (lf 131950321827952) (lf 2214780943) (lf 2214780943)) (node (lf 15638077641) (lf 1144031961552699470) (lf 15638077641) (lf 15638077641)) (node (lf 1859755) (lf 7674521151578461880332) (lf 1859755) (lf 1859755)) (node (lf 3490139) (lf 120959031246904) (lf 3490139) (lf 3490139)))) (node (node (node (lf 106501) (lf 9060335668) (lf 106501) (lf 106501)) (node (lf 11745452195) (lf 112158508154932) (lf 11745452195) (lf 11745452195)) (node (lf 14698569875) (lf 1144039658134405220) (lf 14698569875) (lf 14698569875)) (node (lf 8389566517) (lf 5682272796012252938260) (lf 8389566517) (lf 8389566517))) (node (node (lf 5301723147) (lf 8321974277) (lf 5301723147) (lf 5301723147)) (node (lf 11363716797751741530132) (lf 8855401025763917086774) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 9224371956382669815962) (lf 138003608682518) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3195139) (lf 999913476552523798) (lf 3195139) (lf 3195139))) (node (node (lf 3825410071) (lf 1080981567373705302) (lf 3825410071) (lf 3825410071)) (node (lf 46734412128323) (lf 131949717749818) (lf 46734412128323) (lf 46734412128323)) (node (lf 131407277777095) (lf 1022431476971077688) (lf 131407277777095) (lf 131407277777095)) (node (lf 3440955) (lf 990906277968871456) (lf 3440955) (lf 3440955))) (node (node (lf 11208532131) (lf 918829986595946542) (lf 11208532131) (lf 11208532131)) (node (lf 44535388921869) (lf 1144040757645852750) (lf 44535388921869) (lf 44535388921869)) (node (lf 1941709) (lf 999887087601975308) (lf 1941709) (lf 1941709)) (node (lf 3424615) (lf 120960239255632) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1630343) (lf 131950455947316) (lf 1630343) (lf 1630343)) (node (lf 26941189316623) (lf 117656066375732) (lf 26941189316623) (lf 26941189316623)) (node (lf 119311441748167) (lf 124807321583628) (lf 119311441748167) (lf 119311441748167)) (node (lf 17114783959) (lf 855785094202720276) (lf 17114783959) (lf 17114783959))) (node (node (lf 5436088337) (lf 112159112527948) (lf 5436088337) (lf 5436088337)) (node (lf 101717107859607) (lf 9371981917422762115126) (lf 101717107859607) (lf 101717107859607)) (node (lf 193520556769360) (lf 1022407286104293408) (lf 193520556769360) (lf 193520556769360)) (node (lf 3244301) (lf 972881983452151834) (lf 3244301) (lf 3244301))) (node (node (lf 14563942553) (lf 1144034160575987717) (lf 14563942553) (lf 14563942553)) (node (lf 56630687899719) (lf 112158508220492) (lf 56630687899719) (lf 56630687899719)) (node (lf 13282128667113555558440) (lf 1022435875822960708) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3293511) (lf 120959031083044) (lf 3293511) (lf 3293511))) (node (node (lf 56628540153895) (lf 981880382318821422) (lf 56628540153895) (lf 56628540153895)) (node (lf 121509793800333) (lf 125352647884884) (lf 121509793800333) (lf 121509793800333)) (node (lf 17114718383) (lf 855765302590472206) (lf 17114718383) (lf 17114718383)) (node (lf 3359091) (lf 122060556238916) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1384593) (lf 1008906381149601846) (lf 1384593) (lf 1384593)) (node (lf 131404458745999) (lf 1144040757645852724) (lf 131404458745999) (lf 131404458745999)) (node (lf 1777753) (lf 1022424877082640398) (lf 1777753) (lf 1777753)) (node (lf 15638143161) (lf 990876590483390486) (lf 15638143161) (lf 15638143161))) (node (node (lf 1812127763) (lf 126452897726542) (lf 1812127763) (lf 1812127763)) (node (lf 3825639465) (lf 126450682937402) (lf 3825639465) (lf 3825639465)) (node (lf 15101305049) (lf 1022418281489170468) (lf 15101305049) (lf 15101305049)) (node (lf 3359007) (lf 6789149504627947126816) (lf 3359007) (lf 3359007))) (node (node (lf 1269901) (lf 1080989263820882020) (lf 1269901) (lf 1269901)) (node (lf 5973286983) (lf 9371954907919625748556) (lf 5973286983) (lf 5973286983)) (node (lf 909411) (lf 1044959922616074328) (lf 909411) (lf 909411)) (node (lf 3490133) (lf 999913477626265638) (lf 3490133) (lf 3490133))) (node (node (lf 8486285992611741450374) (lf 8486511175887282241582) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 44535523155985) (lf 1026938371106963542) (lf 44535523155985) (lf 44535523155985)) (node (lf 132506789224625) (lf 990876589946519566) (lf 132506789224625) (lf 132506789224625)) (lf 3539325)))) (node (node (node (node (lf 1138823) (lf 1008901983103090734) (lf 1138823) (lf 1138823)) (node (lf 15637749925) (lf 119852807700532) (lf 15637749925) (lf 15637749925)) (node (lf 1080987069898653840) (lf 1026943868665102432) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 2023651) (lf 120959030902798) (lf 2023651) (lf 2023651))) (node (node (lf 1155085) (lf 117656670355514) (lf 1155085) (lf 1155085)) (node (lf 3691421747) (lf 1026920777310126134) (lf 3691421747) (lf 3691421747)) (node (lf 122610379350171) (lf 124809469132820) (lf 122610379350171) (lf 122610379350171)) (node (lf 17114783935) (lf 936853186164686870) (lf 17114783935) (lf 17114783935))) (node (node (lf 5838921751) (lf 8322187269) (lf 5838921751) (lf 5838921751)) (node (lf 21475229728) (lf 119855089664058) (lf 21475229728) (lf 21475229728)) (node (lf 107598678076771388835266596) (lf 1022418282294476848) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3424565) (lf 120959031050272) (lf 3424565) (lf 3424565))) (node (node (lf 157232310435854) (lf 139646433460229) (lf 157232310435854) (lf 157232310435854)) (node (lf 5302231115) (lf 1080983764853276750) (lf 5302231115) (lf 5302231115)) (node (lf 1941613) (lf 6051225687487578062860) (lf 1941613) (lf 1941613)) (node (lf 3408225) (lf 990899682509619256) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1155205) (lf 9060384820) (lf 1155205) (lf 1155205)) (node (lf 1400973) (lf 123151745400884) (lf 1400973) (lf 1400973)) (node (lf 64327135043605) (lf 1144046255204171888) (lf 64327135043605) (lf 64327135043605)) (node (lf 2007269) (lf 5903651739295679725588) (lf 2007269) (lf 2007269))) (node (node (lf 79174434898054) (lf 139646903238714) (lf 79174434898054) (lf 79174434898054)) (node (lf 31339772796967) (lf 8412697182392592056374) (lf 31339772796967) (lf 31339772796967)) (node (lf 15101305037) (lf 1022408385213284378) (lf 15101305037) (lf 15101305037)) (node (lf 3416479) (lf 6125039693076896153626) (lf 3416479) (lf 3416479))) (node (node (lf 5972893717) (lf 1144031962157006934) (lf 5972893717) (lf 5972893717)) (node (lf 97926090784102505085681668) (lf 963882476215320652) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9076870068535266394278) (lf 120958628094008) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3350935) (lf 999917875270189088) (lf 3350935) (lf 3350935))) (node (node (lf 8338730055520019054755) (lf 981880382318657582) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 100344827885064449117683724) (lf 117656066375764) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7584210991) (lf 999895883695128588) (lf 7584210991) (lf 7584210991)) (node (lf 3342697) (lf 14899970238) (lf 3342697) (lf 3342697)))) (node (node (node (lf 598041) (lf 139646432870405) (lf 598041) (lf 598041)) (node (lf 11142328842871013457934) (lf 1035947767908483124) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 119311441649815) (lf 1022435872064864268) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577650871) (lf 1044939577087557652) (lf 16577650871) (lf 16577650871))) (node (node (lf 11879456911) (lf 1144026464464650316) (lf 11879456911) (lf 11879456911)) (node (lf 100617327796375) (lf 112155421147194) (lf 100617327796375) (lf 100617327796375)) (node (lf 1585320401054597152) (lf 124807321747488) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3162383) (lf 7674737332057157451802) (lf 3162383) (lf 3162383))) (node (node (lf 6107127827) (lf 1026943869403299936) (lf 6107127827) (lf 6107127827)) (node (lf 56630687948871) (lf 8486466156383682871372) (lf 56630687948871) (lf 56630687948871)) (node (lf 15638257893) (lf 1022431477910601798) (lf 15638257893) (lf 15638257893)) (node (lf 3457357) (lf 999913477492047908) (lf 3457357) (lf 3457357))) (node (node (lf 88859811084653856798556166) (lf 1144009971320078382) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8707854109071898132620) (lf 131949717749844) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13577312605488510992432) (lf 855766402102116366) (lf 13577312605488510992432) (lf 13577312605488510992432)) (node (lf 3506547) (lf 8560226107782356140102) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1646761) (lf 100063880069125) (lf 1646761) (lf 1646761)) (node (lf 8781505959783715651726) (lf 100060793094198) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 103971162662587912732344344) (lf 124809334865934) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1007707) (lf 6789122477532624715798) (lf 1007707) (lf 1007707))) (node (node (lf 12013707411) (lf 8926494798) (lf 12013707411) (lf 12013707411)) (node (lf 12416639129) (lf 117653516222522) (lf 12416639129) (lf 12416639129)) (node (lf 15101272273) (lf 936838889090973732) (lf 15101272273) (lf 15101272273)) (node (lf 3178789) (lf 6789194540624220913696) (lf 3178789) (lf 3178789))) (node (node (lf 1319061) (lf 125353386279012) (lf 1319061) (lf 1319061)) (node (lf 7047028805) (lf 1035940072803582028) (lf 7047028805) (lf 7047028805)) (node (lf 614443) (lf 127558584336488) (lf 614443) (lf 614443)) (node (lf 3424599) (lf 8560118009296671146032) (lf 3424599) (lf 3424599))) (node (node (lf 2751782949) (lf 1026916380874407982) (lf 2751782949) (lf 2751782949)) (node (lf 62127843434513) (lf 1080981566635507798) (lf 62127843434513) (lf 62127843434513)) (node (lf 958563) (lf 855771899660337166) (lf 958563) (lf 958563)) (lf 3441023))))) (node (node (node (node (node (lf 548871) (lf 139647037456389) (lf 548871) (lf 548871)) (node (lf 3825541157) (lf 1144009971320455214) (lf 3825541157) (lf 3825541157)) (node (lf 101553901283135817486237712) (lf 1008926171620704346) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 974899) (lf 8560009904213916385294) (lf 974899) (lf 974899))) (node (node (lf 2885787659) (lf 1144014369836744758) (lf 2885787659) (lf 2885787659)) (node (lf 7583703081) (lf 918834384776822838) (lf 7583703081) (lf 7583703081)) (node (lf 14564384969) (lf 1022407285298987028) (lf 14564384969) (lf 14564384969)) (node (lf 1711436586065756268) (lf 990879889018322966) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 12013756563) (lf 119855693643860) (lf 12013756563) (lf 12013756563)) (node (lf 11585104749883086422042) (lf 8322187322) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 827491) (lf 1022413883576811558) (lf 827491) (lf 827491)) (node (lf 3211559) (lf 8560081971703559094304) (lf 3211559) (lf 3211559))) (node (node (lf 1220749) (lf 1080990363466727526) (lf 1220749) (lf 1220749)) (node (lf 14027399367) (lf 123151745450062) (lf 14027399367) (lf 14027399367)) (node (lf 1941707) (lf 5903624713299868942348) (lf 1941707) (lf 1941707)) (node (lf 3227993) (lf 7674728336952530599984) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1335435) (lf 95666438111278) (lf 1335435) (lf 1335435)) (node (lf 3154468899) (lf 112155421147188) (lf 3154468899) (lf 3154468899)) (node (lf 6107603027) (lf 1080987064193646688) (lf 6107603027) (lf 6107603027)) (node (lf 1859795) (lf 999907978457432078) (lf 1859795) (lf 1859795))) (node (node (lf 13758472331) (lf 123151745236997) (lf 13758472331) (lf 13758472331)) (node (lf 3959840787) (lf 1008906378532257846) (lf 3959840787) (lf 3959840787)) (node (lf 122610245066907) (lf 124807321665558) (lf 122610245066907) (lf 122610245066907)) (node (lf 9408965512754617893054) (lf 7969876227838769135638) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 963853893275631750) (lf 139646433132551) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 13624713411) (lf 123153624596538) (lf 13624713411) (lf 13624713411)) (node (lf 9003056068993060733092) (lf 1022435874480783408) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3424567) (lf 990899680899006496) (lf 3424567) (lf 3424567))) (node (node (lf 6509830169) (lf 95661404356654) (lf 6509830169) (lf 6509830169)) (node (lf 13758980291) (lf 1080987063388209230) (lf 13758980291) (lf 13758980291)) (node (lf 7315693645) (lf 999883789067042828) (lf 7315693645) (lf 7315693645)) (node (lf 3375461) (lf 999917876880801848) (lf 3375461) (lf 3375461)))) (node (node (node (lf 122887) (lf 123154362794036) (lf 122887) (lf 122887)) (node (lf 1351821) (lf 139646433083444) (lf 1351821) (lf 1351821)) (node (lf 1761367) (lf 1022399588180606988) (lf 1761367) (lf 1761367)) (node (lf 7986798647) (lf 7969714097152671875092) (lf 7986798647) (lf 7986798647))) (node (node (lf 2214731791) (lf 963882476215304199) (lf 2214731791) (lf 2214731791)) (node (lf 11437512780695877238806) (lf 8855446061760190873654) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 123160269373654) (lf 1022425977399590938) (lf 123160269373654) (lf 123160269373654)) (node (lf 3211529) (lf 990879889286758426) (lf 3211529) (lf 3211529))) (node (node (lf 10805780631) (lf 1080983766262743130) (lf 10805780631) (lf 10805780631)) (node (lf 8412634141899923931268) (lf 112158508171340) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 62129454243941) (lf 124808529952848) (lf 62129454243941) (lf 62129454243941)) (node (lf 3506497) (lf 8560036937906308562980) (lf 3506497) (lf 3506497))) (node (node (lf 10773348921001831055364) (lf 1144009971319914542) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 121510062301387) (lf 1144034160575987796) (lf 121510062301387) (lf 121510062301387)) (node (lf 8523735087) (lf 990899679556829196) (lf 8523735087) (lf 8523735087)) (node (lf 3375473) (lf 999907982081310788) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1384583) (lf 100064484245558) (lf 1384583) (lf 1384583)) (node (lf 97318524477583) (lf 1080987063388209204) (lf 97318524477583) (lf 97318524477583)) (node (lf 135804653068439) (lf 1022399588314824718) (lf 135804653068439) (lf 135804653068439)) (node (lf 2007273) (lf 999913476418306068) (lf 2007273) (lf 2007273))) (node (node (lf 11879587985) (lf 117656670355534) (lf 11879587985) (lf 11879587985)) (node (lf 9076626847213796245654) (lf 1035940071326974010) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123710025179345) (lf 1022435873407041568) (lf 123710025179345) (lf 123710025179345)) (node (lf 3277077) (lf 1044956070164627482) (lf 3277077) (lf 3277077))) (node (node (lf 14698111115) (lf 123153624596485) (lf 14698111115) (lf 14698111115)) (node (lf 1035937878814244998) (lf 8855419052257054507084) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15638241449) (lf 1022435876628267088) (lf 15638241449) (lf 15638241449)) (node (lf 3457359) (lf 999900283486535718) (lf 3457359) (lf 3457359))) (node (node (lf 127005338443943) (lf 8043744282121173909550) (lf 127005338443943) (lf 127005338443943)) (node (lf 100949364581849158054887438) (lf 981902374833176662) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 16175194321) (lf 5903651735997144842254) (lf 16175194321) (lf 16175194321)) (node (lf 3219847) (lf 990910679236673616) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 286739) (lf 819750798753185838) (lf 286739) (lf 286739)) (node (lf 7046897705) (lf 1008906378532012084) (lf 7046897705) (lf 7046897705)) (node (lf 132505178579145) (lf 1035947769384976474) (lf 132505178579145) (lf 132505178579145)) (node (lf 111830139851395718072385586) (lf 855780695753490446) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10403029131) (lf 112159246352442) (lf 10403029131) (lf 10403029131)) (node (lf 11879702673) (lf 8412634131997808754742) (lf 11879702673) (lf 11879702673)) (node (lf 1558312547387064394) (lf 124807321649172) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 208915598835820) (lf 999890386807996438) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 46732801155093) (lf 125353251864660) (lf 46732801155093) (lf 46732801155093)) (node (lf 139650796011694) (lf 1080981565829988410) (lf 139650796011694) (lf 139650796011694)) (node (lf 1859779) (lf 1022425978204897318) (lf 1859779) (lf 1859779)) (node (lf 3457327) (lf 990893083829141536) (lf 3457327) (lf 3457327))) (node (node (lf 990879889287708812) (lf 1144040758115811430) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 14564270277) (lf 1008923970718318670) (lf 14564270277) (lf 14564270277)) (node (lf 1958091) (lf 5682272791614206427148) (lf 1958091) (lf 1958091)) (node (lf 3391835) (lf 122060556075056) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1597603) (lf 1144009971924451374) (lf 1597603) (lf 1597603)) (node (lf 1433771) (lf 1026932871938015284) (lf 1433771) (lf 1433771)) (node (lf 14430134467) (lf 1035953266943115364) (lf 14430134467) (lf 14430134467)) (node (lf 2007157) (lf 999917874062229518) (lf 2007157) (lf 2007157))) (node (node (lf 1171471) (lf 131948912001029) (lf 1171471) (lf 1171471)) (node (lf 31339638579237) (lf 1144014369366638646) (lf 31339638579237) (lf 31339638579237)) (node (lf 9224371956933029675162) (lf 972859989528608790) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1974497) (lf 999907978994302998) (lf 1974497) (lf 1974497))) (node (node (lf 1253401) (lf 1008923973335646294) (lf 1253401) (lf 1253401)) (node (lf 14161633475) (lf 1080990361923141690) (lf 14161633475) (lf 14161633475)) (node (lf 108203214782563847118798918) (lf 1022424879901212728) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3326265) (lf 999907979665391648) (lf 3326265) (lf 3326265))) (node (node (lf 123156108083344) (lf 1144009971319865390) (lf 123156108083344) (lf 123156108083344)) (node (lf 14698504331) (lf 125352647884878) (lf 14698504331) (lf 14698504331)) (node (lf 1974509) (lf 6789122472035066576908) (lf 1974509) (lf 1974509)) (node (lf 3506533) (lf 122058945577028) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1171591) (lf 126452897726516) (lf 1171591) (lf 1171591)) (node (lf 1433647) (lf 8322187316) (lf 1433647) (lf 1433647)) (node (lf 12618104419557713788950) (lf 1022408384273760268) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2023639) (lf 7231862348601457147924) (lf 2023639) (lf 2023639))) (node (node (lf 3288473613) (lf 1080976069681348684) (lf 3288473613) (lf 3288473613)) (node (lf 105015777091751) (lf 1026920778920919094) (lf 105015777091751) (lf 105015777091751)) (node (lf 139652943790294) (lf 124809469181978) (lf 139652943790294) (lf 139652943790294)) (node (lf 3326217) (lf 990888685379911706) (lf 3326217) (lf 3326217))) (node (node (lf 12416393365) (lf 119855693922394) (lf 12416393365) (lf 12416393365)) (node (lf 1630279) (lf 1026932871938080844) (lf 1630279) (lf 1630279)) (node (lf 62129454243881) (lf 127558584090728) (lf 62129454243881) (lf 62129454243881)) (node (lf 3260741) (lf 7231952429390097743908) (lf 3260741) (lf 3260741))) (node (node (lf 1026913085091496068) (lf 8265060175009817395246) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 130306155323589) (lf 1144037459110920276) (lf 130306155323589) (lf 130306155323589)) (node (lf 16175194287) (lf 122060555780108) (lf 16175194287) (lf 16175194287)) (node (lf 3482023) (lf 999913479639531588) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1384581) (lf 981884783251111990) (lf 1384581) (lf 1384581)) (node (lf 105015105904783) (lf 1144039658134208564) (lf 105015105904783) (lf 105015105904783)) (node (lf 9076770979996205891734) (lf 1022408384407977998) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1908953) (lf 7231817313704694988822) (lf 1908953) (lf 1908953))) (node (node (lf 1204243) (lf 123154228576334) (lf 1204243) (lf 1204243)) (node (lf 3825655861) (lf 5637783610) (lf 3825655861) (lf 3825655861)) (node (lf 123710025113761) (lf 1044959918857977888) (lf 123710025113761) (lf 123710025113761)) (node (lf 3211543) (lf 7231862355198526914592) (lf 3211543) (lf 3211543))) (node (node (lf 14832378011) (lf 1144037459110920197) (lf 14832378011) (lf 14832378011)) (node (lf 1646665) (lf 8486511192379956658252) (lf 1646665) (lf 1646665)) (node (lf 893027) (lf 120960775381080) (lf 893027) (lf 893027)) (node (lf 3375445) (lf 7674728331454972461094) (lf 3375445) (lf 3375445))) (node (node (lf 127005875298467) (lf 981880384600621102) (lf 127005875298467) (lf 127005875298467)) (node (lf 1712209) (lf 1008923972597448790) (lf 1712209) (lf 1712209)) (node (lf 16175177905) (lf 7231817309306648477710) (lf 16175177905) (lf 16175177905)) (node (lf 3441021) (lf 1044957173300133968) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 1204357) (lf 95666437734446) (lf 1204357) (lf 1204357)) (node (lf 15637749927) (lf 112155286782004) (lf 15637749927) (lf 15637749927)) (node (lf 1080987069898653896) (lf 1144034160576266330) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 2007251) (lf 999900281875922958) (lf 2007251) (lf 2007251))) (node (node (lf 11476885643) (lf 8926167098) (lf 11476885643) (lf 11476885643)) (node (lf 16174686353) (lf 100061195911222) (lf 16174686353) (lf 16174686353)) (node (lf 12765696388194831515674) (lf 1022431474555158548) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 210015244730486) (lf 855785094336938006) (lf 210015244730486) (lf 210015244730486))) (node (node (lf 1237015) (lf 131948912214021) (lf 1237015) (lf 1237015)) (node (lf 3825606689) (lf 1026940568519524410) (lf 3825606689) (lf 3825606689)) (node (lf 107598678076773038304280644) (lf 124809335062566) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3309873) (lf 891817190561988640) (lf 3309873) (lf 3309873))) (node (node (lf 1812127759) (lf 131950456045680) (lf 1812127759) (lf 1812127759)) (node (lf 15638143177) (lf 1008926169741606990) (lf 15638143177) (lf 15638143177)) (node (lf 2056395) (lf 990874390789013516) (lf 2056395) (lf 2056395)) (node (lf 3539291) (lf 122058542874680) (lf 3539291) (lf 3539291)))) (node (node (node (lf 172037) (lf 5637570565) (lf 172037) (lf 172037)) (node (lf 11745452171) (lf 1144026463994478644) (lf 11745452171) (lf 11745452171)) (node (lf 981902380672499858) (lf 1080990362728530022) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7852564565) (lf 5903633724897170210836) (lf 7852564565) (lf 7852564565))) (node (node (lf 5301985295) (lf 8926494778) (lf 5301985295) (lf 5301985295)) (node (lf 11363716796102272647188) (lf 963870384137617462) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 123709890977997) (lf 1044959918186889238) (lf 123709890977997) (lf 123709890977997)) (node (lf 3227907) (lf 999917874599100438) (lf 3227907) (lf 3227907))) (node (node (lf 5972893719) (lf 117656066375685) (lf 5972893719) (lf 5972893719)) (node (lf 55530505150531) (lf 1144046255204073530) (lf 55530505150531) (lf 55530505150531)) (node (lf 128108608413863) (lf 1022435875017654328) (lf 128108608413863) (lf 128108608413863)) (node (lf 3473723) (lf 999913477223612448) (lf 3473723) (lf 3473723))) (node (node (lf 12013838499) (lf 95662746583086) (lf 12013838499) (lf 12013838499)) (node (lf 44535388872717) (lf 131949717749838) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584211047) (lf 990883186882166796) (lf 7584211047) (lf 7584211047)) (node (lf 3457383) (lf 122059750883408) (lf 3457383) (lf 3457383)))) (node (node (node (lf 204817) (lf 8321925125) (lf 204817) (lf 204817)) (node (lf 61026184060967) (lf 1144031961552699444) (lf 61026184060967) (lf 61026184060967)) (node (lf 119311441748119) (lf 1022424876948422668) (lf 119311441748119) (lf 119311441748119)) (node (lf 17114783927) (lf 7969822183543728963604) (lf 17114783927) (lf 17114783927))) (node (node (lf 5436219409) (lf 112158508154887) (lf 5436219409) (lf 5436219409)) (node (lf 135802102669463) (lf 1080963974449463350) (lf 135802102669463) (lf 135802102669463)) (node (lf 1585320401054597152) (lf 1022408385615937568) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3260685) (lf 120959031001114) (lf 3260685) (lf 3260685))) (node (node (lf 14564139161) (lf 1144034161046044762) (lf 14564139161) (lf 14564139161)) (node (lf 47834057990211) (lf 1144026463994544204) (lf 47834057990211) (lf 47834057990211)) (node (lf 13282160193960348811304) (lf 124809335308356) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3342663) (lf 122058542710820) (lf 3342663) (lf 3342663))) (node (node (lf 56628003266595) (lf 1008901980485697582) (lf 56628003266595) (lf 56628003266595)) (node (lf 8707854109071898132676) (lf 1144039658134208596) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1974385) (lf 999880490666328078) (lf 1974385) (lf 1974385)) (node (lf 3391859) (lf 1044956072983199812) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1646737) (lf 1035927978779656246) (lf 1646737) (lf 1646737)) (node (lf 7010555477762724118670) (lf 131949717749812) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 53332287348821) (lf 1022425976594284558) (lf 53332287348821) (lf 53332287348821)) (node (lf 1108019664322756792) (lf 999883789738131478) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 5570256915) (lf 131950321729614) (lf 5570256915) (lf 5570256915)) (node (lf 3825639449) (lf 131948912164922) (lf 3825639449) (lf 3825639449)) (node (lf 15101305041) (lf 124807321780260) (lf 15101305041) (lf 15101305041)) (node (lf 3408159) (lf 855775199403229216) (lf 3408159) (lf 3408159))) (node (node (lf 14832328845) (lf 1080989263955099748) (lf 14832328845) (lf 14832328845)) (node (lf 7047028807) (lf 8855464088253328293964) (lf 7047028807) (lf 7047028807)) (node (lf 909387) (lf 15235530972) (lf 909387) (lf 909387)) (node (lf 3539285) (lf 122060555993126) (lf 3539285) (lf 3539285))) (node (node (lf 8486322021408760414342) (lf 8855446057362144362542) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 62127843434569) (lf 9371972927815693402198) (lf 62127843434569) (lf 62127843434569)) (node (lf 16174948529) (lf 999883789201260558) (lf 16174948529) (lf 16174948529)) (lf 3359103)))) (node (node (node (node (lf 1204359) (lf 1026916381478387758) (lf 1204359) (lf 1204359)) (node (lf 12416589993) (lf 123151745237044) (lf 12416589993) (lf 12416589993)) (node (lf 1080987069898621072) (lf 9371972933313251541088) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 2023635) (lf 122058542530574) (lf 2023635) (lf 2023635))) (node (node (lf 1206973497100812292) (lf 117656804573242) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 3959857203) (lf 1035927976699084854) (lf 3959857203) (lf 3959857203)) (node (lf 121510733439179) (lf 1044959918052671508) (lf 121510733439179) (lf 121510733439179)) (node (lf 17114718431) (lf 972881983183716374) (lf 17114718431) (lf 17114718431))) (node (node (lf 84023517546404981246148614) (lf 8926494804) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 175925618933792) (lf 1144034160575987770) (lf 175925618933792) (lf 175925618933792)) (node (lf 128108474179749) (lf 124807321878576) (lf 128108474179749) (lf 128108474179749)) (node (lf 3506485) (lf 122058542678048) (lf 3506485) (lf 3506485))) (node (node (lf 1318945) (lf 139646903238780) (lf 1318945) (lf 1318945)) (node (lf 5167996995) (lf 119855089664078) (lf 5167996995) (lf 5167996995)) (node (lf 7584194661) (lf 6125012663782550487052) (lf 7584194661) (lf 7584194661)) (node (lf 3440993) (lf 999907981276004408) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1220741) (lf 117656670355508) (lf 1220741) (lf 1220741)) (node (lf 1450149) (lf 125351037091892) (lf 1450149) (lf 1450149)) (node (lf 12544308436063486623812) (lf 124807724097604) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 8523800679) (lf 6493974571253223391252) (lf 8523800679) (lf 8523800679))) (node (node (lf 95667176464518) (lf 139647037456442) (lf 95667176464518) (lf 95667176464518)) (node (lf 31339772698647) (lf 8855419040162426601526) (lf 31339772698647) (lf 31339772698647)) (node (lf 123160135155916) (lf 1022413882771505178) (lf 123160135155916) (lf 123160135155916)) (node (lf 3514795) (lf 6493974574551758274586) (lf 3514795) (lf 3514795))) (node (node (lf 3825475609) (lf 1008926172224684122) (lf 3825475609) (lf 3825475609)) (node (lf 97926681079912863791333380) (lf 981896874993238092) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8781695141208057757862) (lf 138003474743352) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3375425) (lf 122060555943968) (lf 3375425) (lf 3375425))) (node (node (lf 1351717) (lf 1008901980485533742) (lf 1351717) (lf 1351717)) (node (lf 12249124497688531386380) (lf 1144031961552699476) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 8523735143) (lf 855785093665849356) (lf 8523735143) (lf 8523735143)) (node (lf 3359083) (lf 127558114328680) (lf 3359083) (lf 3359083)))) (node (node (node (lf 598057) (lf 139646903238708) (lf 598057) (lf 598057)) (node (lf 11142328842871013425166) (lf 119855089664052) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 122609976631495) (lf 124809334849548) (lf 122609976631495) (lf 122609976631495)) (node (lf 2023657) (lf 7674728321559367811092) (lf 2023657) (lf 2023657))) (node (node (lf 14026940559) (lf 1144026463994478599) (lf 14026940559) (lf 14026940559)) (node (lf 105015642742935) (lf 112155823800378) (lf 105015642742935) (lf 105015642742935)) (node (lf 1585320401054597152) (lf 138001461280800) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3211535) (lf 7969930273233320935450) (lf 3211535) (lf 3211535))) (node (node (lf 3959644171) (lf 1035951068523839584) (lf 3959644171) (lf 3959644171)) (node (lf 98530627489893313900199942) (lf 8855401037858544992332) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16175145191) (lf 1022435875957178438) (lf 16175145191) (lf 16175145191)) (node (lf 3490125) (lf 1044956070835716132) (lf 3490125) (lf 3490125))) (node (node (lf 88859811120682653817520134) (lf 1008901980485746734) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8707854107422429315212) (lf 1144046255204073556) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13577312605488510795824) (lf 7305586271203111387150) (lf 13577312605488510795824) (lf 13577312605488510795824)) (node (lf 3539315) (lf 999917877820325958) (lf 3539315) (lf 3539315)))) (node (node (node (lf 7379454317793767374980) (lf 100064484622390) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 8781505959783715618958) (lf 1008906378532044854) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12691760790363645214744) (lf 124809469083662) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 1007675) (lf 855771900197208086) (lf 1007675) (lf 1007675))) (node (node (lf 14161191059) (lf 9060712526) (lf 14161191059) (lf 14161191059)) (node (lf 101717040758936) (lf 119852807913530) (lf 101717040758936) (lf 101717040758936)) (node (lf 123709622460577) (lf 1022431475628900388) (lf 123709622460577) (lf 123709622460577)) (node (lf 3195173) (lf 855780696961450016) (lf 3195173) (lf 3195173))) (node (node (lf 14832378005) (lf 1144039658604183652) (lf 14832378005) (lf 14832378005)) (node (lf 5973352521) (lf 9371981929517390020684) (lf 5973352521) (lf 5973352521)) (node (lf 109412288176133264657432618) (lf 127558584352872) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3473751) (lf 936853187909517360) (lf 3473751) (lf 3473751))) (node (node (lf 3288670247) (lf 9371972905825460846638) (lf 3288670247) (lf 3288670247)) (node (lf 62127843418185) (lf 9372026971011221946454) (lf 62127843418185) (lf 62127843418185)) (node (lf 958547) (lf 7305631307199385174030) (lf 958547) (lf 958547)) (lf 3473791))))))
set_option maxRecDepth 524288 in
private def p28538 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a1a896c50d224d44ae1d19006a25308a483f46898cf21a22806c2292019449e2af864d222541c611c859a8e631a1c83887308ecf1f3c3b35125834a0c6a891c7f50d820c62885c43b22154486156862ca23f00f40208291045e093288ec29d05de0b0a88dc70f0e6d1c2e3fc870aa2330cec6ab511783fa346a883d10700c1445603091070145444e2e5853ca22340cc39f478d8f1a1fe43cd84d48a43142c29047b58f6a1f8c3b245218c7a158c29047ad8f9e1eb2877c5bf0a5d1b263f086c900c1102620490ef00c143d603090f50389443e3d587e30fdd443613281f48ddb1f9437650fd82a643f23ebc7ed0fae183a365c6cb00c1442e88581130f0a1b8e3f386e2a2170dec241510980c2027c883c6d30d8d441631f864715b5440e14f82a31425440616287fd0e4f1f8c39347d98fc61f64307471b8fda1c6a3c3c7e10f0d1b763f286dca1ff0c4413c477f8c8a11343bf852e8da71f9c36950fd81ce01fa87dc0e900fd43e6199843ea1ef01840e390f58dfe1b1a365c6cb02261f1437350f3890641ae030906b0f1143c6030840b21df1b243f0876aa1db0a5c03f50eb92fe260c03f5001a0020c62874c15700fd439e14885cf04f9410680386332081125e18290db092d4396216832d06c9438e86584b30b3610d4219823321c308c401850df81d206bc03d841ea1bb05b40bc8f1ca1b71cec3a58796a06340c43c642c78c920b1a86cc0e7035d1df63f1877c8ed31e943b447f78e961cea3dbc7cf0f6d1cc63fb87310d2b19ec34a86070601435e3ce84d8a1ab40cc3f4507f8cfe41fa81ec67f02c6400c181857d2079434e215848ea1a319fc0b184928d871e340d286c30f36136a867c7ed0f391af63f586bd0f3a42ea3b0c7f90ec142062849080a19b037405e50cb8b26189c25942c7823a0b1a864c35d0a5d431e1c8807e8f8741ac030472d8f321cb2346c5b90d1915fe3e1857ea18b173c13c50c38cf2190434b50c18d7a1faa84dc3f30bbd422e33e83a10b52422a3d1d09f0b351a3633e87a30d1a426a85fc73f06391a363c686930d8617ec34650bd8ff21e3284dc67d092612442bb909a8d3319ec34c50bb834a136a85cc5c50d3142de3f587ed0e81410e81887608f4719e43fb87fb0d861af43f4878f20851afe35f87a2a16b040409650b388ee113a238c78d0d861f1c2ef446b88e2187c23550b18b8e1a6a342c67b0d0a4214857c67b0c7e16fc34a45338a1214ca856c5a90d1f18cc34750ab842e084429150a98a1a14440fa47bf8d861efc2bf50a78afe1fa43fc87be8f2b1afc3ca50a58cf6428c34287e90d861e343fb901ea1470e8c2e2867b0bf617fc349841d091d42863f6878ea13f0eac1d38030883b10743c7509da1061ff284dc6050d25426628785110061425e3208692a12b1fc43aec7cf0eb9424e2ee90918fd61fb43e4508f9ffe1f1a846c11d08a1422e3fd86bd0f1e1fdc36187e90d0a17fc24750898b721a4a843c0ad0499421683887f6a1071f8c3da47c18f8215fa840c35d0a651dfe3db87cf0efd41fe1518300a0fb15f41f4430984520a8c184507b8296049283cc42508991a4e33d8692a0ef3bfc83ace9103223b32839c78d20e31fe43f4470f8f9e1c3a837c0c1017e00940398126a0db03e408a506b8f8a1b2a834c2ab0c5a04141725067864a0d9a832c041042206d40e7506385a20bfa830c42d095d03f607f80fd0c59417e092865d024d3fe632d8ff8a0bb188431584689e0f417477e820f1e0d4176105820d1e25416e08484a7086d14e628685390b35416602a9058a0af3c5c1bb8f209e73415c79583791e7141661958364a0af0e041be8f22a0ab12a42cd5053845e16d4231c3a90b35117e231845f0c5941462f88420a09f01541c5807ea09b1a8c725504b8a1a1a04329862c8dff1f9c37f435f84220d7a824c153035d0d7e02981b503ed00060068003000201841af86c50ea71f943a947338e661fb437b50478cf2411424983030f1a1804361868d8fd21a32822c6790e621ce436186bf0fd21e54821c491092617fc820c5710d1940fe05b819aa07b183424a469b8cf6190c34d456f8ade1a343f486c30e621f54180857b0c1d15be2b785730c1e0c043ec87e30e6940ee039848aa073109423b844ca06f193c2438468a06b10b434184b5075a0d9a819c7f90e6140c63fc879a883b1af43fd4417882e01dc20e502f87e20e741df4ffb9ff612d2816c3f109b540ae33d85c704521a648098304a0530bbc18d44458a0e169c19d844505621472813c47709a940962858520a047197431650218d060ea4259501f8cf617141d186930c0a123a3a4c803063a1b063608748a03b058c184501b9ffe1e6a80cc11d0331405e3458573060129c661c8b2f0cf630dc53887e90d861cc43fb86970d32181c2bc830094e319ec344863514e1405633d9014a01f19ec80786c30fd2402c39986bd0ff6405634b86990bf615b4343500b8606180480550138ff640463f68732a01f19ec39887f70606181c34b500d853e0c02805c3050ae61a1a804c67b0f1a1e3c36186bd0fd21fec342856d0d251f063f687c0a00f19f4213848ea00b0c941c2863d0691400e33e81630609400639f8fff8ff21fda7fec6430d2d3fee219843500613fe628685d303e2150a7fbc6570d4d3fd61ce835d07c92eb62db85bb1759) (ReplayFast.packedGroup 6 0x1a228e2c3a92361470e34b91c1a03613628decad7227a46f435851bf875212ec25951bd898a2ad456381a5155646ee319847723731a248dbc7eb09b144f655f913d0d562b6456b8aa1236b428c85c9181a10a1a2289ec4cb227a2b5a8bfc093018144f655f8ac7155606948c08ab522fe44f28d4c4272351451e1d49146a34719348d151ad8c66190423b91ad09b146ce1948344a36316d405683dca013402424785710aee46be34390850d2546a63198ffb2012123c3fd91a8a35b1e743cd90c11ffe1a1c2b68692a3573ffc24791a98aee1a4a8d3c5770d3146962a2834f0a75468e2ae9198a3431e5424851998a7615042c085d3215646640f9519f8d0e46763f48fff0d31466e3ba87f2a33306d42915197853e46428cac32506c945668ae83f122b21fca8c9c191089d4646343918fa1aa0c0a3b9c5a708ee18dc212833b087e0ee43ae87728fab1e043ea43978ba2194c1c483970a754636850848ea3170cf439e8060868716c41a19024a31319ec14f8693230f1f5c3fd5185812202ea8c1c1490249460623b90d79ff6435a8bfc7950fe6459e8b38688a2fb087c17f517b8d8e1c240ed517984fa09fc11a81f6a2ef0a7c181517581220302837c5a720dd3fee85090c11ff545ce19d8477084a18dc21f5171823e45be37686b8a2db08bc2cd516b812243328b4c0910179459e3198aaaa2cb0fc47ed5163853e0c1a8b0c50b045e457e2d9859aa2bb16a434347e387e21f8a8adc0df017d456635f84d4a2af10ac8aac3a1091d451e25b84aca27b1314550912b157d44de0d284d8a22b08842b5510d8746123a87ec43f0ee21e42877c1010249438e1d08492a1a716a434250c9898210b4256506f8676145a831c229060d416e06e80be82371e5424741198232046c820c6b30d7140d61d09006a03b00d488a50178d06438a24bc67f092d403633c856ea01719e480b44458c7211127fec50b22791dfe284877e9ff719e48204ff58d063fea3fcc67920151fb632290c88fcf015481a47e58cfe40723f1c5c11fe91f8628491468fbf193c89b47dd8cfe40323edc50921dd1f3e029910c8f9b087c87e47c58cfa434a3dec14920c51ec6028906e8f5319ec7fe445388a6416a182c67f0609145e2838516822300dc088452f8a1214ba0e3c039038d072601c81c8838b00e40e2433f80760cfa19ec03b0679027e01a809e814300d405040a3806a028a08fc049023d02e602380b883bb012c0ee41df8096077a0edc04b03b5078602581e0822700dc0894361809a0d8234bc67b0d2d14c628485308eb71fb43ad47a58fda1ea2366c7f90d991de63fc87b08e9f1fe43bc47238ff21c8a37ac7f90de9004e3e280128e9b1f143a747018f8a1c0236bc7c50dad1ade3f086b68e971f843a646e58fc21b92390c74b0e411bee3a586fa8f031e943c047758f4a1dd23afc7a50ebd1be63d286f88aff1f3c2bf47ab8f9e1f3238ec7e30e391dc63f187708ea31f8c3d5473d8e7a1d423ddc73d0f791e2e39e878a8edb1cf43b647578e7a1d5a3ccc7990f751c5e3cc87168e131e6438447038f321c0a35ac7e70d691ace3f286b28e0b1f94382460f8fbe183a3eac7dd0c1d1b3e3ed860e8d9b1f5430740618d9e0182363c6cd00c11b1636380608d731b1403040138d72004a35dc6bb00251ade35b80128d6b1ad4009473b8e761d2c4018692a2a7058c181860d0cf60c142be86070af21a4c3c7c7fb0fda1e3c24a50b98cf642e2180c67f06010c0e33f8302860f19fc183468b8cf21a2a249c67d0925123e33e848e892319f424844958cfa125228cc5070a31146e283851a8a3b141c28e432b80aa0caa8a1c04f228541ee028907aa19b013c86651138a1a444a872c05521c9439e11790e6a0bf014482f50ab8a1642aa836c03f20d9419e02a9066a16b014485a51518b8a425a830c68320c107ce02981f283eb014c0fa41f780a607da0fcc05303f10da602a836886db01541b6436780aa0d9a1b2c05506c90dae02a836a8d4f1a043534ff78d023fda258c683096112be34184ae896b1a0c25a44ad8d0612b2259c683096506f628881bc8663143c19840c1809e03022a1c50d0a85049e028812682530144094412d80a204b2095c051025502fe02780be8177013c05d40bd809e02f208ac03f0229049602881248a47142c29145278a16149a2a0c50d0a8114fe286853e8a7b143429e453b8a1a14ea0e7c041039d0d1e0218346868b010c1a2434b80860d2a1a4c04306910d36021834c8a4b142c29245298a1614a28a2c04f228914862d58520a23f16bc88f50cb8d06432a854c0532151401602190048d671acc009514f812a166a196c3690a1e0cb4316514d8c5a042c8a4514b885e10c401851498b2a4522885c13d0076442a8a4c593013642628a3c5bf0a61451606f914286570cac1b35143812a02f28a0c04f00a609ea893c50d03e2449a899d133227f0154235513d8a2216540e7824c985f141c2848c2ea2770e741f883e8a27318fc3208bf89cc70bf4731513785fa048417351358b8e16fc5004ef19e4e145477851338c9e11ac236832d06cd398e17d807e9baf399c6eb83e31cc53b1e78b8dfd07c63c62743cec71d0e065c70151318a12170c3239132a19f1694318822922611fae86787eaa267076429851318b8e1cc633c8730a25f18c42d286878cf2)) (q (ReplayFast.packedGroup 6 0x13048a352bd85424102389c20d019e027c14586d30e254aee34992b98af20c0255ad255053a2ad23d7c75f0f5d4ade1c8834ca56b157433b52b386ba45443ff876707c90b162368727022e0b12958c33307714abe0b19176a55b0d743bf52aba2220c62954c1b503e51e963d287c8a54f0554952c0e9035d4a8e30f86768cdb10b48df46658cda052c093907b08ae0b6c332466d82060414332c66d0cca18b2950c2b103894a7e08281030c594a762e98278a52f4a5c35c43e18b02163c1ed43d987c2161c1ec529b85520bfa375c3710642044c375833ca53316cc29152978e0a076c12780ba8eaf16242cc83dc8de71d5c3795295809a012475752938ba21a9a939c6c70e2e0a2a2a8c04b007206c493981dd0e0a1bf435c8551038d1cf619e873d0db54a460758420a51f0f4c210528d81ca107a945c07d00f2122a90dc07924354a260aa81aea38b12ec8e2528787160daa942c5810b1e0f728b6c5b522d94a0e03d81ae8dd71cf4375527d8bae437a93dd03324ef1cfc18d527583020932939c0390a9a151c87b527180fa49ae03a841ea127168484950c786ee1b2285bc07d0531415e81490b71bfb168466fc6350d0d1c0e32d85d303e214f2374c7ab0e890ba61038039009204d43e142e185d2188417046e5827a03c4225811e8d9f16d41ef45358f6e1b3a1e2c36f0a6a3c8482b837d1e2a0c941e283648db3041c31643c5878a3c6c22c8f1e80bf06dc0e7405d80ba016c02f81c50e061ba436c81110012027a16bc63d0a450b3616b82cd0c590b7616e862c8a6b0f143378f1a878b0dfc78c83c501be37f493a9270879f147c1a443c5a4f639fc1bd8f1506ea3c5c192805506fe3c641c18f210dca0dbc66e8cdf218e085c10e822304423bdc7768f091dfe06c415f926b07620f441e283cf1b6249dc6fe83670a6a49cc2cd527780b6017c12a808324fa076a938c3831e420dec78a83751e2e0c941b783470a3e3bb4289837f1e32017c1b392770a5614dc0758ef71dfe06c412a9270a5030f341a2527f81e6044a938c1dd24e2071a93ec0a10da61c1a93dc3751e2e0dbc1bd8f15064a3c7c2328364a4f31b8c089527786ce156c20d46e58dca3c6c1bd8f1506ea3c5c192836f068a1b9478d927586f63c541bf8f19079a3c72939c093017949c638286fca4db1c0c37446e589120dbc9368f190dca3c541be83711e423c5c1b580730abe49be27e841e8dcb12249368f1900e60dbc37284fd08311b96937802f029639fc0a88e4301e2055c784807900ba0d0493886d50dca044415881cf1dd949c6244926d1e320f446d8926f076200a4039805b0142020c05e8dfca4df0dbc244919520ae49b478c814b1cfe054472180f102ae3c2402e805b00be0d141d883d11b620d24289851f1dda0ac408886e70dae1c04050800b039149b61b7837306f23c5c8ca8f14a4d70c941a25269810602e2933c6d30141499604680d901791a567ff90330d29498e314861d05cd498633f925d24bf15fc39b87ff0d294976301860b24b71a4c92cd0130601495e10c81cea127424c3435255853a0bbc15952538ca20b8a863c043218d10261bf84d301aa1022928c51f0699493e25e91b0a49b10b4236524b885610945e25249a21e145a923c6070601393e01b803b0072393a0f0c1ff03c149161bf8d6ca487357c68a852d1ae94906168812aa47f1b1c3cc85588fb718fc857909d0fb548f60858030a47708a412e5239811a02ea91bc1b1038948d631a8a5aa46718c43425231808600f41ed522f845240fc3998304a45b069434c901b09b548ae0a3812aa453036c05f4b6797862d9c31985a90d0e1fa47ff8b9da1722e72913c1971bf9489638e82b4a4470fc45af5221856236ba3acc7610eb1484e23b92132165487e23b84d8a43b169c521521b80e60a6290cc11d0c92483a8e6c1632399485e2d4868aa42b0404093521389b21d3c3cd52118c0a15dc247520f85de0a74162520d8d22132a905c8010fe64052904c5fb0d0d481e57b83f115d1480e3cb87950fee200490143078afa0c1a902c16323e5480e34c86970af2181c18352018b8e1a628ffc6670a7547f631e8528a3f70aa40fa51f98ae61a1a8fbc22f04f947d606680a2a3e7109c2484a4386761472519ca3307e2290a8f8c3a30b920fb28f2c2a323c947be34390850d2d468e31e91a2a3db16a45b851eb811a00c28f4c11d06ba11428f3c145024947963cb87950fee20043f285790d3544c684e9130a3c7142432387d8a3c318d434451df816e172412e51dd83223a7a163c2a3058d1f5605b85c92275113e3ea844ea167109485951db874602dc2e483e8a3b30a8c18151cda08a0c0a89ec14b02552afe1598ab58e42183a555c07308412a861f784da95232aac56b8abf239a44f43558ad915222ad43198689210a430a548c633085a451c5508a9123af16a434387e91ffe42e28eaceb7032a38ba8e9c50309fa3cf28e8c2490b35473e0a38124a39b473455f8ad7155644f456381a51e7e46ec0b690611569473655f84b9157e2b5c5558ac709762a4431986890fe61afc0d284db07e22a828e5c5b30a5147262d88348a2cf18cc8b351bd873646c28b3c5a90d0e1fa485e9034957f2aac56b8abf0c661a243f490bd22562a8289ed13d237a130455a84c315b22a848a887fb2182459c56b51c78c66) (ReplayFast.packedGroup 6 0x154196473b8c861cea959c5a127bd49762e292b28aeb15d492e4ffd8b063ff2a0ec5b90d3503d609b80f487a30e341e850fb80a243ea9bfc13b26fd506e06780a0a70b032c9c252a1840e4a828e9c4ed23a502a61d580a8a72705149c9538789ce4e1a974c4ff25d148de0fe9236a63b160c98e47ed8b821fb2934c0c524d149060a492408fc318fc3f047cf84261f3a184c67f0611114e1948452a553084495452e7870a4b9aa0cc38f263d4a4e3299292a82f0e1c1955067870a419a39dc73b20fd5056084809902d1504e14294109c2f065470b50e1850a448c6fe4bc997922f2c2d08bcc97932f245804165815a142c1d4901707be166c0b2816706824382a08d2ab0fb92f265258bc90d522f3aa07c2971cc52f2614f8bc8a81b1fdc3fa8688a81740cc1805401875212ec2584bc9a80e190c31f8aa71792449ca0089dea8134ea429d54078ada15cc92d54058cb6150aa00c5c704525004303940386024f663fb93d8a803171c34987fb20221f7452550e9843e43a29ffc7d70e4a0b0a9e0c34527820d2207ac44b01ea047a9fec6590a814fee02481370d914fe61018515038f06c40e34273846e09cc8a753f780a600c40f78124a7eb037c8b453f3890a11aa928c39124a14fc62d785f8a7df00ec3a586c9000e0cf29f6c0dd23094fae2eb841a87a3010c07283d100fe008c1a353e98c9e11ca9f3c0df0175025e04c80970b354f9606f8418a1f7051c87d53e3873a0ee29f0d0910bbd4f7e14285dc84ff0e1c1b3427784fe164413b425d8b7a09729eecc3b15b6281c61a93db8aba1c0a542ca85138e3fe459953d990061a629ebc7fb202247629eac4b1096610b426653d3839606f28e4d1c907b94f463f887ad0a394f3e06d9168a79b10b426284aca7971be44004fdf8c320b92054c0a90466026a717ce2f1fd20f8c7ef477f86ba151c3bf53c982920b4409253c78da64e8236cc7990aa9042608486d8a787020c9e153c580f201d40d753c3818a02829e0c5b10a454efe0d881daa77b00ec1bc87c2a7770e2403f53b989de06ba9dbc7c30f1212029dac38d07a20d129d9c3b101414ec62eb8416a75f037c05e52798cd2198494f4785804a02f2379c11f0de60d8223fc47f24f21e129d6c39106914eae97581cea7530c941c28344a74f0f4420c53a5871e122a9c1c0d127054e8e27881aea7430214050539f844601fa9cec1552737036c0d75399842a0bfa9cbd29f024d4e561c48364a72703e409342d385a60b2431650c7809a431a9c8c017003e01fa9c7c1b705594e3600a801d00fd4df694f937ca5d30e4c974538b8c9e19341b45051872a13dc828527f827249fa9c4c45b24294e1e1c9814b08b6122a1e7c391079d1b2e01b86caa70b020c9c1c3b7014148560a59214a7030e4c27e8420a003190c17790010d2509b6194834a84c7098c136859aa6ff03cc1588110a6fb052c22d8126a6f7012c1bb852d0d8e077e38481de88c311840828126a6f3040483d537786d60db403b8029017540ee03b903a839307f40d881c8a6eb107c20c93738b5a0f7a8cac38523294a061c69280a6e3316c2698c5ca6df35242698d46a6db024484c536b9996134c664536980a2014c931536781ba0a64135826724a54b2e21392caa6cb013c031828105314d8e0638c7aa6c31764672535f990a04f467340a3876e03440515351821642629a6d34d1ab60de46b65117a6a2445c682535d828204e464c41138dce044a9adc0d924714d660669357810a027a92bc50b0a22495a9aac0d7019231ea9a9c2bf14154d46104820319e14d3e01d803919f14d361c0837d1aa54d2e0d890f4a693033406a8c5aa68f0f541a55345806e00ec648534381ba09ac14c53178bb24c5a9a0d3411a5607fc68d5341841a080c683531b87124c6a99fcceb267b35ac2698d72a67732642698c96a67303cc88553379ad2176469453358f12120a999c3730d894cc6285851125f94cbe8198718a65b34d469783b718a54cae28a8ce0995701340248caaa6531874313850d0a1e0d9c23753278c3a18a4286851103ee07d418582e4a64b33a46b484d31ae14c8e2858511043a073a990cce10876339a98fc50b0a1e0d2298ec06b00ea03940758ffca6334c6466b47998f321b1a98dc50d0a1e11641b453198a5a338a98bc25524e54c568088300a6271b4c04f5311879a0e341a34d419a0a327c1588d40a61f142c2868bd717be151c5ed530d8ff64044181530b8a16143403480670ad54c266a083171a554c1e67a85151a5d4c166748d3b062e34a2981c1f704f14a3e072928ea603039420c52ff83ea0b9a97ec21b039d4bee66d8cd50562321297ccd631ae6112c659439f8b4e0cdc1cf83c0a5ef142c28692f580f601e42b552f38f2e1fdc18152f181d6107a977c16702ca00c2835d06b08f94bb683292eb8b664092974c0e908314b9e1928348a5cb4a7c092426984d20a62971c21503ed0b7682f82dd024941b60a2906ca5c3073c832821d0a794b7e20083f9139147fe32691ff0c594b76331866b0c594b6e2d6841501c303841ee52d9875212dc25852d78856125296ac3a909594b4e32882e4a5a3190421590088fdb14243f652cf828e049a966c68720e64432965c78d221915461048550a593131435352c7829204aa962c7f10f56176a961c42d08d14b062609060a57f))) (q (q (ReplayFast.packedGroup 6 0x68c0c883f7031e40748368d96880702b42da84bd050609340df82b3056e0c5c086818f09e2140ca438ff30bb21d2a19ad0f706320c742ef840305ea0bdc1ff8334a1ef0a1c14493ff07fe176483790f705ee0cd636486b90daa1acc04f8335078143de18d82b3034243da9ffc3b927fe0efa7ebc1ed0c6616847eb8a42a7ff0cd404f86b30da13f062ec8fc0a56f16d405692a3a4aa0c640df8283049946f681e8ba0950b1214327924c94871aac52181ed09da138c2d08633237a2c7c26093ff16262bec2dd83f3073a4adc343831306221fc412782bb0ece0f941a7835d150946f631986870fd242f481a9007237a2bb2872c6172545290e3559475163e4ffca3d86ab28ea2c7c45f88bd03da18cc2d086870fe21eac3d684b928660aa4a4890e5037e072c5218b2ca923271c142909b15f551ee3559475163e12e4a3d548986764f8aa3dc3111f7951d635581ed0c66168434387e9217a44ac57d546586f64edaa2cc1bf24a9515e326853aa8ab012c023825e8c4318643108676a88b0bbc18c53ff95da22f445f8268a7bb065c7184fab8c663eac34452b98b9215fa95bc3f31f6948ee324900ca3470bbc15a4a9f8b762a7a8a3c5450e05150e02980550a8544862cc824c8a4b149440f5105850a16f4a42947b24753f5e3438faba07a1fa27d2c07d03e93e7606992729a7f195496145258b661492201c403019a177c2bb83be8e971d2c27d84f71e6d1d2e7f685031e7d148e18b8f1c882700dc01d8442867f1dac3a5833e83db1abc35589a3133e30f40f68d3f182e09a61d48683097a16d405686cf236213b4209840d228e50cca1783490c2e18ac11881cb02ca093429181bd044209a269fc6ab167229ec5dc8abfa55e1de639c87950e8b058ca2f471f8fda1de42ee42c58a1251d20f6c6ab14f62e0c16281ec8d771c2435d42c58d5612e460b8d3f167107b63558a7b17063e7460b81ed0ca20aec3558b3928b2093c14f85a30cfe0b1461a93dd27b616dc5dc83f30e3e151433785650bb61f2c84187ed180210b426090c9065611a238fc5090b6618f431d89a3133e148c0df81cb286613a4260867718020bb42128645157d0b1631d946520de1e9c3a890330f960b12366c2a921c90b1614f85a3060215e4a2a85da83db1aac53d8adb05de2ce47ce8c1717065164127829f0c76168c33f81ed0e360c6495c87450e861d043d5871d20220ad48bb907f021e05642bc857b2582177c6008403084a19242a893fe83db1aac53d8adb05de2ce47ce8c171706516414f863b0b4607b461a863d0b662ee42dd83f3073a1b3438f84230c0a10942ed8c010f96121432784c1058907b63558c171706144c19d948903da4adc1888fbe83db268c4cf85450bb2151c61d864d0ba614f429d81ed275250cc18884ed1f553e763558b39170629ec69fc16328ae2ad686d91768d9b18f453d829f0c762e0c33f8adb05de511438f8ab50666409433786710aba3e9461d91050d992ad653d8adb05de18f42858ab50cbe19c42b28d3f1f3a0d148d98d7b805a00bc8904ab595b618f47eb85231af64ea40df8ab52346191c61d471f8b4615142ec90250a460ccc0df83b90e3e4952a47c3ef077151962a2854728c951662d18a07050a16f43ee87370f565162a46c237046a00c2a45c3f327c55226355833b06223eb2a43c0ad23621d5c1ec824d074e0f3aa42c22906093cee21d8f3aa90714242e0857ea90310b4316547f89824b0a81ed0bd206640f298ac19106354ae618c92b90e8215cc98a547d855600c295cc3190e8a1d043d5901125721772a3dc193063951de24a857d06091d7e2dd94768e3f1d7c38f547983e20b8aa3bc3f30bb551d632287d8a55708a414292ab060151ce2e886530a7951c608782b4a8df0e3c1a2546d805251027fbc5d506163fdaa35c32907220d12a34c5a30b3e2de2933d2670d89519e0168168a8cb1c0c61d44638b5a118a366c10d03160ad43668718a8c704049e45461850a26ca70bcf111c2e3a62a2fc4270746125284dc5bb21355176707945b832a3a42a2cd4550bbd515e21383a1092951561f98bb8a8a716042c783d68e370bbc92a871b06315146193834aa89f0e3c1a4544d8b7a1772a25c32706895126030876d0809511656d82ef053a0c643a1871d23c6495461d81bf2889511e25c92c0a88b18f42ae91a30a46149c1c283250b620d1238dc71b0e811b661c086d8a53b054408a47798ef21f1a69ec14b024d34e60f8929c8d9b34f469c86cc9f4b3e9472c843b1f39510e2138494886f0cbc21b544184f2433414050aba15607d28c6d097085646343fd543f8292049aa1ec6431ffe40cc349857920fd439611a81eb037941663818ff90716439482c84b2a87744bc3f490331ffe18c42d29191060a181c2bc8692a87316943188518a86f12e4a1954358636064416052b38b7a4acaa19d42f25de12bc258843528630ebc018542f88660eb425646cf875202b4367542ba8561a1aa16c229225e50ae86a907ea8531a1c3f490330c8641fc2bc91aea8171fa42bc940aa84f08bc2d7859aa84b058c34c86970af215dc3028496a8473fe4381838b06c950862e185472565507e84287a8a57f10b495f541599be43543ee4119809204629efc597282911fe09e847ea6f7080c9bd536580ce4d928ffc50d23fd10260a08408865b) (ReplayFast.packedGroup 6 0x7f49a5552d80961f0aa95c12b024a193c94f50e9871e010c02780dd21d1424e2dd9092a9431e54a50552988564432a93d10726b154963d58736aa4703c43655475874215fa8fcd011218247e483f5423a95a508a829c68320a5118e3418462a8d316aca3a521d8c6e4872299c63f0a652a162608a84a0df18dc83752fd8b4251a20dbc1b725f94a5e0259296aa4304e4365551393d228041ae89daa9ab169ca8f43518546535489440b5873a0fcc2dd83e907ca02c405a8350a37b194c8de53cd80f6544a195c32b2799547e19d9518aa3b1fc43ae9518aa3701cc20c551987e24f8aa8bcbb122b22deaa8ac7ab2a1d544e039841aa1ab435489455118b424642a87c5bb07f2176a972c5b70bb51c463b48710a0bb1a0432a862d08e641740a592e4aa1b08a4180509b8b46426a8c7d18f0d11542e14893f0aa130c941a34307a0224284183550787de17e2a82c60922a9540e1fc85deaa0316e42ed54ff8d0614342e99052a9fb0fe45c054758b9651d2183c307092953ee28385a729ed53e62c783dea9ef19fc2e382290afd2d0e1fc8401168553d62008a26a9e75244a5d54f1823a2f9aa12d153202650921a8c351208153be11785cf052209e2a76c5cf04f553ae06b86c4a9cf171ca7354978546525aa74c22f04f5539e2e289da8a7f172c29f54e5814e0eac1ee54e3816e387a8f8c0b723e15386a0391aea9bf08a4a6e46598b9619642ad853a8207040c09654dd8602435434354db87e62e5a445c12d216a222aa6cc5a10d0d535e021803d07bd489691287eea33340949d49198a9ab076439a87270585534e1ce85db234a0f92a68d29f0259533e80890c1299b47e418054cba4ca4fd41ee54c984521efa69fc4c51a7d531e14f82b6a4b7171c114925aa98b1e44247544d815e0a023dfc5c9073a1efaa21c5cf0d0616b4a26500382c6400c39c87f70f2a1fd4a2152b987464ae2a21c6870ae2510a96ac4bb25a9530e2d7824ca98307ac17154bf8c5651f41d684b4a97b0d041985431a85e50c425652bb9ffe40cc95d416782ce0ebc25a544183d65102a5dc5c50d2514ce2df8532a9730a7c15354b787524f32367c4bb0d9d52d62cf857ea9670d2c1cc54b181b602f2a57cb7317520fcc61354aba95628b2a56c4c51fed51f6154947ca957299c1f98a3ca953195431654a7895a05e425a54a5885a131425a52618b8a0e7493054a387e62e3a964c65525915176a2e8efea9431fcc8ae54098b965022a4fc427293950262ad9409204952760b192030921526e3ca9034a93303648a1460f8cf6183aa4bd407285152568578beaa227196c88954938d06173c8295491883a44322bdc7350af5183e2ba860f0fb21fdc2bdc7fd257515d62bd8574a81b50343ee548d87224c7aa13c5cf284d521e1d484bb279942de03b90b6a8f71a042ea905290bb404433f829f10ba1f5aa3ac55b0bf151361d484bb237e432c2198435291a166aa1ace1d1d42065478e44978746058c24b53ff8b522db2391c7230e7d48ee0d2831ca40b042404b8168a37b174429d5137a26e1e748509204a1ef0a14a264fd7871e0d326cbc7ab0f411f4e3e487c70fa640443858c398d8244125ffc28517fd30561f8878d20692ffe2de85de96ff010c020852888e30a142de847083db1abc0f64b37837e0ada521c0630061222e21a91be882310444454a37836a0932502c3a907b9274e9d484689203053c08a488b8752493a444c1230862042a19ac6890e421fd218ac2830bf109a6127831483db09a435581ed066a2cdc53c86330d121fbc3f4903311122b643ee8a05053e45dc0ac84b925822ffc82c82a7187122268ec874b02b212e49608bfe8adf19e415186490add2216819885c90c3164c316474b854618cc3a5440387064eda19ac26903da1aac3198c150d121fa481e8b36854f18cc33c82c484d3100c0f686330b42290c34387f50d821fa481987f10e1e1fbc3559105110a0a9c19a815909724b0451b829f04d2416443083a925b213b492748618c6619e45b18b7f058b10941624269905609a242ec57b0c160c0219ac5a10d0e1fa48199177146d09a6417826913a50a9e52181ed0c66168434387e920661fd436087f10fde1c743d587670eba1eb435582a702be056c19a829f054a291c1ce885c866b0c042bc857d045621744308335006e00e415b48618afa15e4026804712020fcc1f3485d90ba2182153c1ed0c66168452186870fd240cc3f787710fe21eac3ae86ab23220c148bb860d054a0a9c2be822d082621864308a4707e6426c14493fe910b290c0f686330b421a1c3f490330fea1b043f8870f220a100c25c86ab062222144458a37053e22242d086870fea1b043f787270e3a0bbc92a90291f2a06840d18671286a15447df4a3790be218c1348a3691174764444c887111609a454a48858d56290c20184b903da18cc2d086870fea1b043f490330fde1c9c38e87f10f561d743d68d9702b2057c0ad92c11fae0a7c18085790afa08ac87b888511120cd287bc2ef24aa50d401c804b06693f5e3198a1514ae0a8c3a54d97a3b245dc50a474b884a48ea201c1ed0c66168452186870fea1b043f490330fde1c743f887ab0eba1eb43558fd712aa2564530829f22ee0c040ac815f02b608942bc857d04560cd45b584bd015a46f42018319063a177c17a82f7033e)) (q (ReplayFast.packedGroup 6 0x142c286959d80ee01d42b550938d6240dc358850b2a4e0e440f68bd70a8a16542c190930ea250e40df824d2b37060498250938fde44ba81bc1ed17c12eb617c872b246d0e46286850b2a4e15149f485930b060a0c88a839507160e44358871f07ae07b45ab8b8d07e635a238fc6270a1614342719037212630c461a8bb1175a2fdc2d0871ea127566c61d8bb50c62424aacdc59f0b6e17743e587c9210643048978bb90fda3002accc1ed17ad565e97790caab2b06946125567834a307aa93c61d0c2a19dc35884e91fc635faa8ac61d0c5209ac13382e2a66f4cdc6be536199de4d8466c53e98d624db60f68bdea31b340c28a8d56a21b164c28585830a1e0e34852c3dd0695408e6708c57198a033409c9526a03f04049b64fe383da4c3a68fcd2d1a3e0c5c66e48ad83da1ac2452c393083d227e2d090a4913341cc8e348938c6e41bc34388d48f8b51f4811433f8fc61ed43f64067867e22ac24288bb113e019c3e288a4911f3fb471883e31fc51f1619f88ab0d562264aa888be80cf019c19f88ab07521f149274067912622b4459888f00c601a420d83f3067e22ac033804f00a238b475a81952acd22b619f86af11551f1619f84fd11550cfe19f88ba8a27015402887c4867f019c02a80510a26229419f87c5885a4fa219fc4d1067d196632a842d2b15144e449806700aa11d41d187c509aa0fe445986a9117e17148c690a5113e169445686590a251f161d1805500a21e743cd90a11ffe44343e2901f0846227c45f865508e5019e03388928a7f42bc5504513954218fc8d48898867f01a4032848a80cf22ec03386331131019e23a84e911564564033851300ca015402980690d121fa43f98fff0d7e136426a80d507f222cc2b1853f09162264550833f215e229426288be80cf22ecaca806309d201a4033841f115a014c89695151541565603184e900d2019c354841e80cf22b445d806700a644b455086a92a2b169445f90af0ff64304347889880cf22b445d84e91156015402988b300ce22fca8a8aa10c9a19bc2a055158b4a42bc2a395150ffd019e27488ab11660fe4456806700d2194c550856b0a8e1a8c7dc5593a4ba2a82ac8c64d0aba1502329c5d10ca6150a796c1951e5a0f8c79a558f87c6378a374c2850dd22ffaa2bc55f28ad5636321911cab17014402a8472ab1323e447b8030a3cf03e48f353bb80aa4eeaa6bc5990b12535aa26d4a50b1e4b2288dc1d12899097e0d2902884b3097c2bc8258892f08a424b45c38b86446a398c5c70e61561e0c98e1eab0b42bc84e87e0aab30e1c1b450818c8a4202430c68310c212d2a5ac4250c82183aa14d0cb0d0612bc25983ad075e1334a3e86570c590d463238350a14f141ca5a505181ba0a62053c0a707bd221633f86870fe21fa444295588c17141c2d290a7225d182630485fd0c06182c80643c381ca41421ddc3c30ae20eea887d0ad221e487292cc63128511cc639895850c024962ac2c6930bf61cc2ac1c79510021e5c3fb9246a23744a40ec911b04b542062e09080ab030e8c249408f811e00c2919c5a5246552063419480aaff06fc90e557d8c1a18142ff940ba80e5384a0586868dd31ba418e555780964d2a3c9c59f0cfe1e4a843c1632aad418e2da90868f27058c1d195590e6e1e4c831557ba2224492abcc1a502c60e8c81f86f721424044831c4950c1a418aabbcf1d0d463cfaabac38b06cd1ebe2d387af20dd532633f94c8aae744dc59c556faade0f5aab8c5a5259955be0c683daaad355a4837556d8b320f5aab5c4b9219155a688790acaacf13f42808f36a35742f48d5441da2561074a5d55658b8a171c4db54fb873a53eaab1c9e90e062adaab0c7e92abf40cc7ff9246aa3f169434747af8f5e547aaaed0070f2a482aaadc6410d2d491e34c86970af2491aaacc2292571555e248860d2399555603b9282aaa7109423b843ea4bf19ec2e2839d24bd1cae380872aa12b167c19d9095215954de2dc9536aaa319048d4554f8fd6487a227c42508ee113aaa5c5470fd9409e1fc868f0fd6409a227c67f05460474324844ea12342448ae5095a12a522aa99c5d90afa0ee2a98c2a323c551e62a392e4a59b109c96651c38b9e118a8dcc5a10d1d46de0d291b896671fac34445338c321844a3c43a5809a012c299433f884e1fbc3f48771217a10fc886900706f2101c1d2833e862b0fbc18a4b31834a487a597c7d3256512de25b902096471a4c58cd085238d2c360d28b03a36e471a57ac7f10f564aca3ccc42b02c612523b9c3f1073a1dca2abc7990aad2a865508b3095cf06948e14aa1961a2c8c58191c70fe61afc0d2954b15ce2bd458c8aa123892bd658191c70fd242f48958af4961b2ccc58695330c82552c5738b0323522c64a988633235e16842088b2eaa63171457a4b33aa962b9c5818633257e2c64213954f16661ab457a8b2f2a624b32aa7d54b15ce4afc58c8b031ff61fec85c8af4aa9b0e241b4554b960642b43f986bf0fd23ffc57a8b03217255240f68b22aa9306948165547850a426aaa2c64f0ced550e1f791c4a12342445ff5541820202440b4539f872a4e7aa9fc5b9231954f61f89026aa770fe42d084d50fd61a1a3ebc29d0c761f5aa9cc285063954de34c8ffb0ff554d62dc8698aa6707b458155318b422cc2870c2ef21c154be32586a6a697) (ReplayFast.packedGroup 6 0xf443398d5b1a0e35d2684c187196d330665b8187198232dc10883910a160bec17e83d10486162c2c186710bf1330665b809d007a084401983910b16142c2c18cc1193e356c12185f90ce61abc0728d7508762f5c4948bcf0b4a44bc73187f1081e1d745ab902f1719341e21d8be0996f0e44108933105da16542c1824d05060a446608cb71672281ca088a7a998319c41084cb78422160c2ca9331072200cc126906b18c6341488b86730bee1abc6ba8cb7028204f4677817d193d32de0198d751ada0dfc0688d1b009600d410882ed2aae407431a85a92655290e65b819119a5152e288850f00d6290a18fccbf19820c5c65c42118a960c7c108818d26090846108831f19e716542c1824c99e3061c1264ca1994231a40ca8cb892ff189c2ca86290b061444287824d030e02940ba923c863f0e44108831e8a970e44286851112fe152c10883910c3a18a41718181212525fe10885950b0649d23c4c207041633ca204ccf71a5a0ac464742118c3a185410893230ced084610883910b16160c33792570bf108461c88219042213fc95342198c3a18542f8867684230e4401982110be217dc98442118be233ba019c3910c3a143430a85450f1200cc33b84750d5e084410c83ef081225fc6788c25225e1fcc35f84dc99e30e4430a85450c3a19dc357897f07261874314850b0a22073c832931d00f20b9c4b881af263125fe30e85450c2a19dc1c983910bee1abc314850b20ca0b9c4b8850d2b2a155e2ab83171a4614b468345579a1214b469844098722187430a8545006608643578677254e0e4430e86150a8a00cc10c85f7042219dca0c9307124e0c5c67985151a41086610883910c3a18542a280330d5e19dc9b4858b0b0617e497b814b081225c410c94190aad0866020821921d9155e2c585830a8a0e442fc85d70a1a14442ab854b8426152a2abd3070a8a4d3415d90d90aad25c6286850f08ba0da2204c61d0a8a00cc30a86770b16160c1c885f925ee052c10886af0bae0aec286851100ee01f41b7838f071210243e781af24ae4c1c2abc20f269e249c09f8809009625c467f8cfb01aa14b42ab49718a2a06c46a98d5101aa4dea404ccf10a2a3432204c58b0b0615141c885f90c3a18a42868511101108461c8861d0c2a151401986af0cee1e242858211090e0e4c5eb840917ed2026171854b852207d2204c58b0b0615141c885f925ee045c286850b1862191460f91c70fde1df485942118066142c1c8861d0c2a151433b858b0b0608442fc92f702960a5414b90ea8423142c1c880330f1208443198bd6842318742a286150cee142c3578c1f2ace152c1f78475081243ac0d7850d0a1630c423a8ceb09ba4c6c3ce8ce3218214b48ae8cd716f60844056906a8a97142c2448bf723762f5a204c4152a2d0c7e30e862905220a5412190a921260b8a019c58300664cc43c4831f0b2a44bc204803d0499102601987e9206610242c5859510c6450441787dd117d102620485450b060e442c580330bf24c747314409863e1e2489787f10eba0e442c585830a8a00cc2fc840f071a01dc35793310f120c7c2d283ef2092249c0d28bab16ea52245e7431f8a8a160c1c8858b006617e43c4850b12fe260c3578c1f17ae471c3f986bf0812398c207831e8813142c1c88415063f2ec4aa48b7a838f0e3498f403385060bb43c483910bae164c28585830a1a4c3c0e38043006620244bf898f0d5e19cc2fb854b225e25c491887f10fea249446e875d0d820ceca6a831f1aaa10246a9530f8a16260c891d123225d071e99883910a8a087c2eb850b0d5e4c3c03b836f052242a488b93e90ab21ee437f9567209233540e38cd6a7d30e443c486af05da1694318932b87220a44141932b14d62ca4a0889faa6570a0c34387f50d82069418f530fa81e0e4297bc61d0c52143428882e50f9e498a3c4c78914f5249e9958cd48f13142c1c886af0c2a151430e858b0b0614443c48677124e495c0e785f900fa01d403c81af260a106423a8c2b09762f84ab98c16924f30ac49383912126090c88cc18d2b35424e2ca8583049a0a44189492787221874314850b05c64194493906b8b2a160c1268291052a42a2493c50b0c5218741719065030e06040d292fa8f13142c61a83910a1e1e240c680ad17060d2c88c8be08f134cc417685950b062ce412682830522504450345318a16143429840a78b26160c053472f8a22143cacb453194de151c53a4391872219c41c882fd26620bec35884d105da4fa4397867303da167c2c585950b0614349878be1124a24a4528892717b6248c6828d750c6237f42db81c30fe21fbc3d687b70f561c7428b94210bb61774199837b13ca0fbc1418289049a1e24298852f03a20d3c13d839901b201fa3c4c6070c8a0ad409e906a8e5f142cacc471f853e0aca241cc8b087634821c8d5272b3e0e44286850b25ee4fa433790930d62134427b84fb0e5e349c68e8cd91a4a050c0f680d506fe120c3c4871f0ad607ec10e821719e6341c01c952c8e3f15141c5871e8e5f13ec27b84d10576568c39780d303da0a1c18b93232b411cbe2688ce519b6339c1bf820b02860be4397878b03da120aad1c4fb09ee134499181ed05120a1cad0831703164beaad0ccf51a6e336c69a803902820dfc24187890f86013402588091a62342410b904eab3f)))) (q (q (q (ReplayFast.packedGroup 6 0xbb430e861515b3055433b46fd81ce1bf412782210be60a6237ec6fd025e04fc0a18ce11aaa1ca628090d88dfb1bf43948ad90402012c5fd824118ae00d436286b90da61c140ed800b013d2fee0258cf9269e06c48bd47298e520aec15f91e719512b66285850d06de28541b78d5b269a2fec07585f724dd2b566a983731aa11ca611f8729057e32a46488cf9056204ec9a2804b0dfa4d2c54ac50b0a1a0dbc53c8a151ab529e61b78bfb06ee25c64b88d508e53324409d820119f206c415881db0e0a1ca417c46fd84022a5467c81b114f2348456a86fd19c21c142ab81db19520bbc56c80f902023244662937f0dce1c0491b4ad985760afc8e78ca88dfb2b5467086fd152a33e40d892a102fa324256ac0cd0486315a565c26b24712a5611f8d2114f3034c0678a6f99c2060462b4a15844217cc2b549a1862e34823a4c32d1aa1155e10082bf03b511163a490ae862b031c0698c708393346c0c8819318cd03ee0f68aae806700cc28680fb15aa142c56883150a8a2b6c2d2912f0fe21eac0e482830be6268456c41c98b2a160c019850b01f62b4456d83150a8a44bc3f887ad287206fc12681c922310c5601980fb0a1a2b542858ad114de151c56c8adb0d5e2b2c30e81c90c2a19dc23a850f225e1fcc3fa86bf0d820c54222835f047e155c1c48366888b00cc07d8a150a1a2b542858ad114de151c56c861d0392185433b8adb088a17dc1c98cfa888b00cc07d850d15aa142c568854715b218740e486150cee11d489787ef0ee21fc43d6858b0b26160c2fc828322465064ab78a95088a2aba18ac58b0b06137c18a831c94df00cc07d8adb006603ec2858ad1225e1fc43d69439037e29bc01981c91a822852537c18b1af927fe9b78cdc8a631434288821303ed07660aa90d881f707640f680fb0506142c5288be10a622f5a0ecc0fb0392187430a86b10be619dca0c829101f608fc0ec80330a1627fc1878d4f19ee14546a1453185de448a07dc033193e03ec1888d0881f7327c6698545039200cc30e858b0b2a142c2c1850d0c2a29bc2988a790cee17e41c980fb19f5346e651819718d503ee1af90fe812300fc288850f012203ec0184d098b16165413c8a751a9d33ee2ca850b0b06143c126818d015a0d1c8c64cd385de072401983111a59327e0ec803303920c3c69682ef135d29d62868511042e07da4d0c5b70bb915666968d0b057e329a0ecc50d0a2200cc12781f9061e342c0ec81c91a5a0bbc53a41c98ab200cc7ce86712662445c0e49419263e0dbc1c686af1fc6346c6828d751ada012c01c8d7f09a213c4677814101aa1f0c0f6933492df01ec03e82fe8ab30724285850f069619c40198f9d0a1a156461d81c9193e0e341c28c410d625064921836f00ee175c4d09331222e0ec44b79049130131066208d5c930326046714c9fa63e07222acc1c92832072428592e70ab130c661883830702359a618d2451ae915663588559193e0a0c176850d0a16448c6184c9f839219c42c58583038e17e22acc6b1039200cc7ce86712486156464f81c71881327e01986710392162c2c183ef0bf2087c64f496f8282134c06a896f21e1327e64f931e990f142c2879310988335b42968d129303335c2968cee90130ec41a545598d62175c0e4850b0a1e0d2c6b084bb03924c7c1c68d5d0a1e142c1a58d6107aa316406883b1266233ec01c80331f3a343c02586711aca0e0c88b8333101215645e7480980ee134c8248ce28ab318cc60f8c09081644bc213876b0fde1b243b8813d08850cd603d931e83ab169431893d1225d072699882ed0066142c4048ad103920434537829d186a18d419a82b4839319cc019850b10122b442868c3113023e743389117269e075466985d717ae07b460f8bfb190e34246208c99087a10e461a91c70ab21fbc3dc91e30dfe0a740e44d09887611ec64d923f035206146424c8797f632446aa813d1aae48fc0d4818519c12fee1be83831aa907265fd8c870392345421d8c8897f733e40e48d0c901314340ea80331f3a2024811906b1a623424296861d0c4e19cc5ed81ed1a0e30946aa847717f611bc849c14905fd41ae0a782fea04741ac0ea80331f3a20246988d090a5a14343388bdb06ee012c88b934f0ce6341c648918d031a05e40c29022a0d714340ea80331f3a20246988d090a5a19c42c18cd30b16087c5ed81ed0bf201d403e8593030e062c9ba4f9d8a1a14449714d3199a61abc3388cd303aa0bb42c58583231a06144938d2b070e17e414181a5224630aa695c50d0a1e0d9a691c3671aa134266a8851519f5341e28a8c879a0210ec643439198ae317421d8c4483ab19cc1c881d4993f01ec17f43918ce2334c6ba8d5b0b2a160c10f821b049a19c41c88187193d0e4633882151a36012c10f8d2b03f601d41bd803b0bae00cc286813d08760e4493986af01a6412467741d58ce2356c6ba8cd30bae00cc286851103ee346c17f804b06f600ec33882ed0066142c286812f02a6053c6778c9f08762f5c5ed8aaf17c20e440ea8f9d2245334e3388d0702f2062c358867309a23f8c6ad8d7519a64ce464f4d078ce21ac47f18d7c99834c846424cb7924e33ba241c4831a4d0f4699c8cbe87232f6c0ec8aae842305249c893c8806708443388cc104220bf417d8cb700660e442c5850b0b06342464f82430bf2) (ReplayFast.packedGroup 6 0x34949aa820d2832359c09e86c90daa142c287834b1ad20ec41ea93c318b51e16a0c87498c3a185433b47078262548a380c147035d17d6285850d0be91bf60e38ce48beb17d488a46ed85aa3e7236dc00506e61bb4674948d07de032c285850f263e0d2c1d883d51896020c05086d10db61b743b680b9080e093c2eb90b726c11bb637680048887109422146ed87de1b86285850f0dc20d2c30584bd0dcb555498f46e18b26060c232d1b108c9182e2c9850b0b06143c85244eb8bae15aa232c50b0a1e0d2a1dac6a309950cb628592e684d335ac1f18d6282af0144080808e828b2da40b18aea800b00146488d5904d2111c1968d5502ae051407c84651aa201341ba8d5702e605fc0c48cc519c2315c0a08035019a4d6409286d50f0e1b2424084d31aa613ac697933105aa19c488b43698c3a189c028805508dd0cb61348d5908b6055a134c00519224e4c0abcca91aae0014648817f02ae338212bc04f23d507162fb929082af00146488191032a331463a8091809e0242071c50d0a1e556202ec6d326ad001600280e31a5e082c1038d21047e33e2002c05d01c634bc09d8005195203c412b8c5704d204440ab81c484d3038c69782b1048e33e212bc005195203c4024805d1aa6038c697813b006e30fc2c5850b0b0603440e28111056233e411f90652646348468692631ab64d342fc82bf0bb24074566927315ae0ed412b82510c15071607880491aa6038c697813b006e143428786e10dce1bb43e1836f269a0dcc6a88369088e047c15d82bf14ea3432002c05d1aa6038c697813b006e09a419686e70dca001463a80470d8a1bfc37e8cf90562044400781c4811f1444287803d011d1bf602e8d530dca09a40028c7501c608fc69080471a5e04ec01b850b20ca4c8c68693171ab5001602e8d530dca0cb4373826900a2038c697813b006e142c37e8d21000a33e4020901f198a41949918d0d1ab6091c5fd8c570da60782002c32d0dce01746a986e504d2038c697813b006e0ac40888005001e43d237ec05101c634bc09d823f19f20ac49bf8111198a03bc80f806d27da545409246e581c634bc06180d70196034406a8d2118ea315c67086fd011a343413380ba865b01740ab832c8ceb084c13390a8865b01746a9826901c634bc09d80370c3a18543e1804d1aa20cb41c4838b0ced0cb601b805d1aa609a40718d2f02761f0c0268d2b1aa109a61b7837f06e625c46aa405d81c634bc1968ce11342017466280f301c634bc09d826902221b9c380823f19f214342888d430f9e48dc686432d81c634bc074832d0dfa343429892f7028e1ca2196c05d198a03cc0718d2f027609a408886e70dae34840c081e118ad09a602e8cc501c634bc275813b006e142c28685110a1e0ac467c823f039e4c8c1238d2100fa356c62b80cf26ae1b548638d2280bb09a402e80c7065901760718d2f027600dc2868511062e350c690823f02ea1f3c67c8c571a1a0ac40d8805d2aad13ae285850d03f6083c1058d5b1a4217d41ca856a865b4fd463a426982da3382108c26b2309038e10880e283c3033c9ab40e381c6078467040e3998a09a462b80e30da64d62134c18119c23314932819318e908460bc8d5683c306146ab41579aa6034406a8a6e81c7038c7ce82cf1a85038e0ab8c57007a34340718ca902620cb401b804b03c21b1408686270c52350c6338d2101a603246708c75009e02340b5935083c31434287836f03c219d46ad83771a4507861b7861d0c52188c286861504d235520abcd0d01c632a4098832d009600dc30e86290c46143430a821103c201ec0ab81531aaa338406686c504d30dd499487488423030c362821101be03a46694211952a354a0f0cd0d01c632a4098832d009600dc0f08d2109d635620f0c0e31952319c6a140e383c21b7c0a48d4304d21c1c69080e30dca315c1088c7504d602ec01281248dcb1c1c1218d2084231b7c6a182690e0e3484108836f02920784686804b006e031409584871aaa04f4372421181c6087c10840e38a1a143c03b80dd01d6038c63a8d5318ae49a41f18d228e0f05240f08d0d009600dc2c585950a1a143c14181ff0e0e09ec092802514f21e1403b80db01be0d9c6708d531aa204e49994785829207842ca858b05061c1c13d8785024929e606180bc8e0f1c1c06180cf0192315c91c8c748e0f343401b86711ab629e43838bfa84d305240f08d0d009600dc12782691a4207fc12a8c75024a009405d80c301b6037c6708d5302721b1454ac37f269a19d46aa4269849e350c0f08269043e343401b86a90ce22a5433982991ab63554061813d17f51ca628181ae8e0f04f43398d548dcb0cb436241e183c20b446a1435588ca0db2196c2030e51078615d8d0d00961c1c37780370c3a18a4311850d0c2a32a4175813101e2047c2238c671a4207fc6ac86e509d601dc0618ad5065a1b1463a8d5104aa0d540f044eb993e13ac669cc75032a3382372c13101e2047c223861d0c52188c286861500f6055c1968d550dca354256ac61d0c52188c286861500ee030c06f832d15aa1b1264fc4eb19c206448b48cc489d706bc27584ef1aaa354c1bf94ea98cf319c63a8c7184d6416a633c19519c235640a980e727452fee02582030d891ca63388d5a8dfb1bf45fd82ed0c3a185439486768e570be439581c497f7)) (q (ReplayFast.packedGroup 6 0x1d5400781de862b0904108807d018641246514241829a02440e3874883ab187431381d508dd05360e3821101c2033c06280d100fa030c0008ce5195a31ec6928d670cea344c8248d3525ee0afc0d7814d192e08fc21d8cff0562282a0e3c24101c2034403e8ce502aa08440e3424181860844944839304220384067807d018633642fb841e8423038403e8211048213fc2738cea8483034403e850119c9084607080d100fa1874313821108de11b40d484f119c90846070807d042209041968347062a328c27c8cb0868f339c27c8d70865b000419985930b0613dc1ef431589a2033c062807d00ae016c000850b0a1a140c6358cd919c6024433a8321089626041b08b5d17e61d4c19d878308f9090607080d100fa33946b484e51ad50846286850f06d907561c3932881c3038462c8c4700fa312c0ea8c4902de317a0eac0c3032e315462181a918b602fc06b826b18a10386070807d189631840ea8c430422316c06b8c510cea313c18a824109ca317a18acc45188e0004199815302aa08fc62992f7072231341589352848301f40e38c4a8423318403e8c4b01c2015c02d80c309de08441d89289188e3114078800106660e443754211988e3114078800106664ba41c88c5d089611fa0eacc6100fa312c06180cb0192316c62884ef035e024430e861502a62b620e3c0c3035d038603e8c4b02fe317a03ec0e1019a01f40638c4326923154135915a81c303540e3807d01c2030c5658d46838f144403e80c70a1a071c0ea87cf18e5075606381c7035231dc000807d012232041208c6d0a2a016c02c8c6f0a5a15543dc86ff27f1071e04690cd00f906a6286850f04fd02461ca85f480fb0c549328346800b17c420f4001800a5064002948d000201f41018749012206a4000807d04121d247ce82cf266233da0d4c1c7268232940c88cbd032a31bc0d48d0a838f1bb468581fb0f7901f60008749266201f20d4c0dd042101f688b8f9d059e353a000c1c7031600041968d5f012200140e38c871ace03546ba850b0a1e4d7464c8037218e1b541a583b107aa101462e4001812200040d4809100021d2400281c7190e30c419687870dfa0504285850f00fa00dc36286d3069600140e38c87065a0244269933d09a20504021861d0c4e0ec41ea8c5b0c164f0c24e8c7b009e407c23784c680fb024400084d30e9200140e38c8718620cb43c3814105da142c287934706961b842328c5b076201869e386c480030014285850f101200140e38c870122142c2878785038e00146438c310e921bf419680010f0e02440a082ed09021b9423281d50d8a0184369876d274201f46498173198d01f6643878b26624c7c370817300ee01f420583e3197631a42eb85d9197e19d414c8cbd049e15423c5cc971906102c1f185d918ca45ac64541d58f0e02440a082ed08ca01843b6878b0f760752372c6e5000912060e38005190e30c43a486fd065a00043c380910282142c28780370d8a0184369876d0f161eec202934703ab02440a08005190e143462d8c5908160f8c2eb85d918c2310c62884e301ba087c33a82990902313c127835d0aa215540ea8c22880b47d404840018f0e02440a082ed000a321c021850b0a1e4c7c1a5806907aa4d2423286c500c21b4c3b684051aba316c9d08cc901424f0c0008c7b0896407c6564465807200d42324787866a1bb46554785a68e4d2237ec0050a164b9c0488005038e321c6b680d5028230c4285850f1aca013437e8c63006a1b14369931f069601dc1d880a12786020405e8c808dfb00140e386e58a16143c9a346cb81e61b2a370cc9702e63322196c32d0009182e0488005038e321c066936b0c16021401a850b0a1e431c36a87848db7142c28682190ad51196626933118a509a618b8d36838f00140e38268868f034c0668c50866b01340258d0e84d30d1c00240e7827e34da070c0d526c5024600280e101224c7c932910c8123024427d800504d2038604880e7000a038427d86e481c303842788c7e81c30cd40d7850b0a1e01dc070409181ce0014285850f18d64eb404840f98a16143450a4091838e33bc2328cd5041200e467283810db6506467380f919b2035c04893fb0dc102460488cb90daa33a4285850f268e0d2c62583b1010a506a07ccce501f20344625808d219903e62328cd50cea335c0d880dd0db65064673809119de33941c082090072013c02185110a1e1bf4625808d006203e46518137252e0aec15f8cdb043e41aa37eccd7009632e46778ce50702335410480390a16143c04286fd0d8a1b4c3c2d3b306951bf6a0c8ce7026e1b868368ca28db733bc6728381190a1b6c62580d10dc21bf409d813d19b643a467346fd88ca335433a8cd7009633bc10480390a16143c36286d30dfa32e440493a08dfb03741088cdc8dc31b6c2328cf28db7143c285834b07aa33a2232d3310f090d1e2c9846481c30d1c2c9858301d20382134c0db25064c7a073c0050a1a039c83386db263e0e3413484f10dca001236dc50d20ce338c1f186fc81cf001428580e70db64b9c67146db800a071c37080048c17142c9738d5c81cf001436d86fd038e039c0bd817f0c15039ea4681c71ada0ddc1a78d47192e143428887870f9e31040738d35047e33fc1588a4081cf039c285850f069635a425e90488f0f00dc6b68047015e) (ReplayFast.packedGroup 6 0x139e11485c280b301647114439853e496a087c4390b8e043c273885927b21f72273c10f116d10e600b8827021f10e42b584e70b4213e444b810f0752228c2488890821f139c2b5810f29b21fc43d585a1087216d401e804307b60fbc5ff410f8c5e18cc318810f121d1b963fd95348dc342b43f48fff2a6915ae00b856b102a139c00b881b0426207c84a88168ad7139c2d084f90ad6139c44b90ad0fe21eac142909b112115ae27385a109f2223221cc439002e206a273c43909ce010c2b585a50a42243a2b5c839002e206ca0a88968aab172ca2b44f984521cc2273c4391231124631992cc8873471c3f490331ffe005c21c9247102110e67ff920087ab422484294d8821f010402185b10a5101b63219496802f139c248911f00da265400b95350ffe1fec3d687ab2182167c1178555002e00f4020856b0d7a0f54449406d89ce1244036806f05fe13e437087ff0ffa1fec3d6871d0e4e21fc42c80170c86167c2dc85550c6e141c33d824f007a0104021829d05de56343eb82b50872043c7a785171b82154406790008dc3005ca0e887e89cf15542488637002e169489787e91ffe447c27386e1283a1b9434288768dcb155431b86e510ca53fc437957110cd1b962aa909510cd1b8600b887b0c8647ba273c7e91ffe155400b90af0dc22614381854509ce55a4a7f88ce8dc354d400b44e78aaa18dc4a3957109cd1af62dc85dc8c1713d435844918922084c4244491842612444bd80170beb16e48ce8dfc8ad715142a387031315155648f88390c6a005c88f89190a7316e42d0919e8a6f0744896453180921c1a293c43b1fa913fe024917089f3447c4ca44e7a23e23da248d11f12e90f5614183d489031684345440583263862196c1971d11095e76086a31d91090676092271cfd005e120801704ae241c3548919123e168444b8321a10e41cc3454257802e247c354891900da01ac355890b034a06bc12b8ff710d6415c41c425780d6006c0388257098a1a8c1b288e3083e3b1a00bc40506421aac35488a9116e01b400b84811fee049445881a523721fcc35f921f113a10b419692d508ea223420084de890313148e387f30d7e2cc444e432180da01ac20286ab035e01c4354848109220c8427c8257098a1a8c20f84e689f31aac19084f9238e1fcc3fa86bf0d82069490f831b10da0bbc41f44f980da005c092832d08ea2c32190c06d002e0494354806b035e01040218995034a0c84262842d065a4b54337866927022354293840112f60cec791432180da01c42458320892301b403581af003601c418594ad04ae0d9420f84e7092223f2273c07100360d9402d88e70923069476344818d56006c4b189690b4218cc34387ef0fd21fd481986c1090252b4a118845125a52e44af448180da005c037812510e647643a5884505fe24b481482ef098a064474c432190fe0c8449c447d82c611969798490887b18cc2b744058d521aac202893f12c625a431994d90fd242f489588ee880b1aa420288eb11fa23dc8dc87e9207a2242202c041008610141fc843d129e113e361912a887b0fe435e91b8881718cc2d092cc880b251c4ca86332ae24b344ba859d23f90e1e2d09026870b3c9c79d8e488483249442f899f00da01ac020804300de01c412090eb0c7a472a120d11f133237f43f490bd0fe21eac117803d00820e1c4438241070a55a414188dd07ab16d41264387a23e26646fe87e920661fc43ae85a1045e00f402082ef22460a0c12685b5117a237483f9569067654ca1c2c9990b42010c12095690bba23742bb86cf200e255a120c5450e0609021b0cef11e810d1e09f8e56865b19549264321823a00fc0218477195e38ec753843d089d0c561ae907884af01ac00a80bc842718f410942419332151c4c742138b662dfa108c5a10d09071e14f94e08313014c02785990b1e0a0206cc1c71b3203640258e8f252a16d42d785b304263aec120838704223ad40c488d0848303642d985af0b6a011c6f292952a123aa41208eb501be106a120d29500963a3c06c85af0b66084c75d85b5038e36640c483b711a1084e10b838b0a6e15aa0e3c0471bca071c9ad4211870e0e1475a83b71d51071e0238de50096071c74741df870a542206cc0471bca012c74780d9038f09c475140d9808e37940e380d901ba01d40258e8f03be07cc95481b90499077e0238de5038e036c74480dd1d2a012c7478ea3059e0c5c74c41c7808e37940258e8f252a32d40e381de831306242ec8e9483bf02ec01480270126025429c8fa506cd071e0238de500963a3c65a8cb304e602f20c4c5d700963a3c0238de502f7099c1099050829b4a84936937e81c30aac085405b834a46ea02ccfcf07c63f1a007c07d001e0164651818319610166007805900fa05ec0c48ce880b3003c03e805902d605dc6744059801e01f431386290216015c02c86270c52042c007818300b6065c666405b8306015c63e4059839232e202bc03d0a22143c12b400f80fa0384067800f19b20614694400f829a071c0ea80e3042201f406180010666142c28680910482003c15d85312092328c6738cef1302338c2258bf3047e249a007c24104220384062807d0186003c33a904918d5003e120814d0122071c0ea80e3042201f402b805b00b2030c00083152092339c66b898119c60c8422583610de6))) (q (q (ReplayFast.packedGroup 6 0x213447988ef126e23dc01c80370ca2215c47e863d0cee1aac176899d22a21ff438e891d0c760ae247ec9790a8e23f2477c8fd11f61aac4ce90b90ffe1fec3ae90a1120e234c95f891d129a23bc47d4907806a00ec1dec39d0b460fcc1de48fd8d5e264a47bc54511e723ec479884c90bf217c3f648f38d56267485c87db0ff60d3c1ae893711ce253448e90a111df1d1445a48eb81fa4a72473c64f28fd110601d803708ea12142208425126d238e01c8037298d0eee20083ba909b21344c448dd806a00ec01b8dc7030e398246ac039007618e428e48d1884e104a426c039006e244c319884d238e1fbc467c7710e3a104c30682b6802b005480f48cb802a25fa397c0150e5d230600a93ba8f8b00543e248bd802a50a245bc01528f922c600a943091530054a5f48a3802a510a44ec015286d225e00a94329127005487d4891802a4fda0b2c01502c9223600a92ee911300548a54887802a3ff243fc015229921ee00a914890ef005473147cd802a1f32439c015202d21be00a909e90db005484c486b802a3fd2433c015209d00c600a803080ff005403f48658d0252a242fd09d22a12166127915b29c5214e313861f0c4a185ca6848498b8a1904349901b2a7921162ea85d103e920fe2d490909073341c00048338b4e5222415c6372ae1010e1f980428db70e5436d48278b4a4962412c6350e3d208e0fe93be903f0aac44440d98092036232cc4c50cb1206e3209192902f18cc80148158c6a5032408c67d2571202e2d594088a47148c7c140a18b264f7a00bc05326c900362d1948a80070edc9f786d50142000c0068016821f0edc08747d7a182404414f8cdf0ae60c023e8c30b0baa47da3e1c6412815041617582e3020a50fa3dac1931bc51da6290899a8ea71da43a988e112061f5c4b947698f6a1f443b48055009e0144ac78eac8ed31da43da806500c6013c3e181af034a380a3a9d1c50ea51f463e887b49013184430b846e8fa3013c02887d08f6b1ed447988ff10121fec860951f11c9202602a87a9240242bc47a88691ff220623ebc04f00a20fc43e8ceb31c561f0e032806300aa06bc79647bfa38a23623dcc05500a21ee23ddc47509b11ed63a9802300d21ac42d585210f6a00f23dcc42d0f451ed61a2824714091da63a988f10ed224323d1c64f08dd0fd61ce83f501620fa23c5ce2b032a3aca3b4d1c5004601a446683450ed20cec4ae85210d611da602a804f1f9a38841f18fc48eaf112c7174753809e014426587530ed2250447887830eae42e43fd90a10f1637940c8945f12191e2e02a8051032a1e1675783e31d691e0e0328063035d1da60328063035e1da23b6c1a50ead1da60d28f3e8eaf015402787559e6e38141f18f2e8ea7132c481873180aa013c44746fd84c6416a16dc2db0c5905360d8814c8dd7036c82444678292118416681250256119c94f45c38ed21f42297c01520d21e8a292c42b29e5117e00a939e80c300d403043e786f200ec06a813f0d890d9e01a80c50d710956328867684a714bc3da83e484a30b848fd82e484271d5c94283d9049a147c9f841c587260712087c0cd274101c61bc83811f9101be01b80351b0d01ae2dd87ab0ece0fcca694043873a16ec1f240418192033c6c2403f88020fcc579403d8b56158c16b401b9f6a37141db8fac802f00ec1db83792315005600a803d002a006c46086eb119e005c40a85a10dfa37f43f887ab17fe0fe446586ab0b8500f646a801b802e01ac03786eb053200f4020804300e216d4126859929ae0f6c25e841e80332bd46fe4015802e005440b86eb11ee16f447e85a90dfa043c6fe82850fe21eac2ef840111de07b44714015802e1bac00a882507e616ec41385a9073a01ac03883b10836170c37e8019008201bc109801b04a61fc43b387ab07ca176c1a7854504a246f40fa88230a5a3d1200dc6fd007e01040218f5b1cbe0ac47cd86710b86005c02186fd00823d6c01f8e5f05623e6c00086810032006c03780711fa209548de947306ca07cc165866b08bd095600b80190036010c037807103ea0d9c4118f6f0a5a3f0a129c5a919bd094600b80410086151428a85248427005c3758015104a0fcc2dd88270b521bf431a806b00e20ec420d804100863f3c7ae86870fe21eac10985db0a2a207a00ac0150dd626542d486fd282a22c200ac06b00e21bac1d8841b002a005c05d804107e6094412980b71c11094e3758253002e01ac01f806f05320a1472942538dfa1bac00b806b00de0ac41298299050a3dea129c2530dd6005c035806f05320a14109897b0ce214547c542538dd6005c035804300de0a641428f8684a3168c37e86790c6a1a1c1f985a30b920e7403580710dd60ec420d85c3002a005c05d86fd003201bc3f887e90ece1eac2ef85db0a8a094c1f38c79069e1efc8de825103ea382a129c3f30b46005c01f8019008201bc12982550f7e34446a28c9519fa07cc16782b11a65170e08786eb13321bf408780171056267c2e18dfc8e0f0ac477546fd8dd6214c00b880b050a01ac0378299021e217c00a80bb0dfa20cc05b86a31c251bf600b880b002a01ac05d86eb10a60a1403782991c1e02dc41946eb821e1bac354885e8de70a7c3ee932f05651bae08786eb0d52267a375c10f002e1aa44158925238e170e3f490330fba22f22b5c3a121a1) (ReplayFast.packedGroup 6 0x3dfa64bc5d918f5325618b8f909927064c7714c918486063a628cc511ca11c1e71f87071df9321e2d092c51bf931be0138c6e990700dc01d80351b1530fe9d5805f187d31d670b831715e9035606a8c749903065470c4131826238dc09a8e4098ff01340248eaa98fb175ca5583f929e931ee18b8f98952b2a547194c31987230c206ac0d301a931d606a80d7019e36ca16cc037007200d46c442ad8052519a0ddd473209606ec16c82ac98cb3ba40c88eba835b0cb40d68c650bb2318a639cf210bb23c62038c37300e12dbe5b78207041e3d7a637c02b02d131b62c4956c98d7195c1284c69821621b2633c50f1af5319654a8df898c73b8c0c88eb498c339ec2ec8e8a98b73c0c2ec8f4085d304d49de82e91ddd2dfe0248b7e98b337bc0ca8e6e975b01245d64c579d56064476e4c47a52617547fb91788bc7311c2f14bfb97f63912629c1911db1314618b8e54988f0c5c70b4979827225e257acaf51d2930e61068205041630e47a94c439b2a17646cd4c418bae3cac2ec84171e4530c661c8c30812f025c0184c3f8a2218b261cd2ed133d30c6103820f1e992fee71f85d91c992fce77e85d91e251b760c88da486cf0d9c36e9268975b01340258e8c96ff012c0238dd8929f253c5b64b6f9ea208247d4477f8b6e1dfa28ac5151dd92d169108da896630fbc79c838106e64654798470181b61c024d0d45b1bb62bd43518e0e933b134c7c6434793120d1a1f3cf3913420f9c3624131827604e40988e7c810706540418e9687cf26741f341ad835a1a8c2f14133826615424b4c04f12d11cf606180c5009e01fa2abcd9f1b1e36846ce81b10aad0906120873c81ab2cc406680d51b752cc66d680d11e01031659880c501a2032c6c040c59b6603147004b31819a03540638d8295ab0cb456a4af5832a384a4bcc13f026638e22f1c32d12f106b61208978835706ac0d6807e8bc3178c2b685e08b0b16142cb83dc95b344bc31892488a87174c2a14a79827229e256acdd31c7a065471a49cf846e453c13d493f8bae4b7c49f89ce95970dcc7f04ab5832a39ca34ec681024e1a7494f4aab9b2a4d647394a95832a3aea53cc13d02623a12537c133028238ea3a6c10102511b2e2d9833d8c7a4092003c13924fe1b2c37380070e9a0cf250ac19119a1282e2eb86b093b305549d2458d8d0216342c286b105b719bc2fc412585b604924e4c2df0249268602580471bf5267e4cf89a1041a07fc7b449a1933e3d841018f7c933f0804107820b1ec92676101820f1de90f9e77d82011e25020e0238d931d363a9474e8083041e4e0c36983e691df109c477473d9cda3b040ca8dec848309040c981911bb90b6e22b82da865b0afc19681911bc90afe764832d1c0902166d58d871b2236bc6d48131057e08041588bac802302140418de68013442c21d800900221cf24ccca2713922b74a098b4480070de40014995a0de1d442bd49938f96543a4c7c5c12559117e0a980e908bd262e285915e8f8344c4858467d8cfa10041d085df0f924284a8287c0931304f40a081431c812616072838d274d00161ca800492ff4a7c967447f889603c423f497ba1a2058c55a47c3853e18d43e1432d83260cb24bccdeb1d7e06547354975884a19248f44957804e255a4b8c1171d0e06440ca8df4867f283c5048a11067e28324b4c0dd00fd258e4b18d8d01aa361a4b1c0d1019a39124afc05100a60b824abc0250559253e2a38b6e928f16f42dd85b713b124fe4fb83f313ad24e601f9207164900fe01f8ae507f22b72161c6430585145679085151e2924b67848eed0562390a493ce77032a37da492ce5d05623e62491c51506fa48fa137c26f228a166a48fc5710bfe123a48ed27b22ed07ce06080bf004e01d40f94919853e0c023f5c4db0fd61a2a24bc427092d245e9eb941c922701cc17f490f8c860a8ca1e94070fd21a2a485c63b053e52d2483c07b155523f62d1840125c923ee349901322ed23de11893d286930ca41a440ff896603fc08a40f5809203d41ba916e8e7b4e0c1db873c91e7142c31e862c91df46843f248e3a9361f9246ec7e50d2e1a643ca921085af16cc16b415182a24e92457c60d06051f9640095350fe61f9445790b90d2e1a642fd856d0d0e233c5db48af90021ea23f2c8010d3220043f9856d0fca482434b47e590021a5c40091350af21ce430387e5115d233ea739127154522be8578aa12a6a1ea459a9127150522860ef826d1fae11a22b0c60129b107a60f485612225226e18e91110fb922561ca84208d77012c35d882290a3168434588378fe21fa43fa870f206630e22d5c5ab0ac617e23bbc67d28e91c8633088ea8883372c6db852d1ba10eee01a803b07750ae615c8441106e1abc48b863311a21ddc390885111c622ba41bc89b106e18d46fe87ef0e3a238c44a4837906e226e31988d12336536242bd3cd0a09213610d82fe8edf1a4c3fd90110887430434486012015110615c884d08821aac49186af122e084431a883688830ae4319803b006e471c3f787710826110c220957d03d91d3e01c8037119d1106450889b0972121447392bf2752237215cc2b911f6213424289370c8a247423a835d10ae11043b7874f20f1215e48e863b10ad0ae642688fb11de24dc15c887d123a23cc8a881ec91e710941ae86450ffa1df484642b991f6)) (q (ReplayFast.packedGroup 6 0xf9e932818e84bb0a1412e43c99d263b3c0cb8e1087133a0c70081971d89020e04189710f6a3a1a1b0cedb03223a92193cc731dfd09962f182be849750640fa424987b200a41d591c8847b127425f41e78756026a076d1bd28e6079c13880ed118108e68a184b483eb160c2c983d6836b160c2c983de835b18a43138c68826703144c54017942e100450f40118d56175c008903b0cde005c09980ad270104ce121818d266d005e35580110c3a005ca0c85930c4e142c2c186150d02175c81d928b294e30fc45283db097e027e6be8d69231a2d0a00bc01128321874313850b0c2a1a042eb84e920764a2c339801702fa062c8368887187e003c9938299049e32c468b8d031afa04cc674401789d219cc94586a30022506430e85930c4e142c2c186150d02005c9c383db187e102463e8d46802f13a4339928b20761a8c00894190c3a162c2c986270b2a142c2c186150d02175c9938887187e005c14c8aab049e445c286850f2a9a32ac00784e90ce640eca0c85d727024d3404f816d02f204c468b8d030aa235f204fc00f000200ec3138629021621b404084c70e5e061409886c90daa027c62a41519fee4bfa062c38f289500463558010810725c473a4011802205d40414085871e0ca49e04083802219a43308083010a175434085b528f64812042c0850cc2020c008903b22d205b42eb88a50baa19a434081091fee41ec1178159251619bc19386cb018a054414182450b36481425584a30c5a0a6c0d6878b25fa175c49c8c7d16860c0c31c903323221cfca228ca2835b3cdc1b08b4282a319bc81d91690bae22940b6867302a1020e04180110cd2198481d85d7114a05e48e280a12361020e81d85d727024a2c14c8085002205b433486730cde020c34e918502a305e463a81f4818b092411d8c3f09564812041d03b0bae4e049458299010a1a04008816d0cd21984339866f2a5e4a4c2c08591049a05443658c3f0c56031492981ad22d2020a0d6c14b0e99020e2eb829902f206b454a808315ea176471641ad988e3cda0a8c109071e3f5c24591b3039642ac0a5862d05c24e3a042c0110d461a7c0428681045e40ec8b491f7048a166c25484c6810b1a8c334866100224a2c339866f2076175c14c81510b6a4a2c81d8681114a06b4365808507b506b62da93890d02042422991950c5a46f46358179271e32b41ee4151802240ec8b4903b002205b433993890d0219bc34f83272516175c14c93810d4605e40fa89a1010603c618b8e14810b04242548cad086e30fa008c669002202142ea86a116da4d6c0c08240810b19a45b68011047a1a04125859b010a1a8c932903b030219bc12185d701e206b415f4085802208f4340824b0b3606041218085293209f2094c5231f2903c61e49380810b4d6c1204071933e07d2008d28b0cd21984339866f20761a042eb80110b0216442ea86a10532093403886cb187e18ac042814b24f204a492980c5836a2112042c0110d4240ec2ea9289192d01c681d85d50d4227641c7848b0296325a008d03b0bae2294334866107121a9c34e866f02a21b2c945867320761a042eb8085076216d41ec83db07520e9c9ca8185031630e40988c83195a450c14c80c5049e09940088c6300e2385c1078c6480e301c45d686b9203a1c141968556810b19a433083890d4e1a7433781510d964a2c339903b0d02175c3908b311862063c25f80f1048a08e414c859b04ca09ac1d680c516fe4e540088c6318fa2d0c042855318c90216038813119061b2470b832d15aa1b541588da718b24e146f44011818a04c4641808507ce004498940f1986219cc3378669124a03c4174cc6318ca1764088cc571d2903c606a8bfb1e723cdc0988c8317e6318402480f105d21b2437386d502221c1c5a280a31881315e0c88ed0986340ec9444b318d964a2c81d8681047630fc61c849f16610e260a883890bae40ec2da8c31098d30e661f93ab005610da618c3a9155722941ed43898d46054433486610d02316c0c584bf030a126424d937d07120e5e122907087134a2c340866f0d9619a43308c3f20760e241cb91bd06ca00a436ec0bd04810e2633786730cd2249481d85d7270203540988389192e08bc13e80bd01021b746684925986230e47a482091ef91b7664189251f72315c86386d5013e1b74555492598fa41d42ec892499a33c644968c7c992f02fc1204c5ba07619a4340872116634a240c7499f8a46325c7d041f598b63cd20a8d28b0cd219cc337903b0d02175c4ec8151071e0c9c24583b1025e052c66882d727824b9c014802f074e46f48b6829903ea334c0c783cd017606b406a8bad133e021479b8b312039334e33786730cc219a44ec8151071e1a04193848b0296334416b92e7237a4f0494583a722da0ca4351825118cd3346340823b0796063a193c38f1fae0d1416b832704752db60a58cd096872d0c5d18b4307e62db2668c681024e44f432b929e92f30b7c0fb413192f204c21c4c38906d508ee11d91d08d3b052c34e4cc78b6a0f72662c095018132fe7c283171e3d32be65791bc997b4e449c681689977009c0499302837746f40dd8caf88b24a4a492c9251eb1328e56483f91545311e623952f250a328a656c587224132a6142893e9947175c63e8939127e327e142889a9933365c2ef4c97992e3e0a64acf19192a) (ReplayFast.packedGroup 6 0x11742af8464887f109c5d48633238e1fbc3b8843f066614845a0833b174507a62d68ba915e618cc8e3806d0fd22a6c7ff90af174a15542e5855f03d2230420a85f8813f16b43468af92352027c31f83ef1542172c2af85f88d1b109cac187e511ba123c35f87750ff615f41cd84d520220fbc180956f0c0243e2303c06d15761dbc34486070c7e1fa46019033224e54344f6454ba25630548da958315d5119622e92cb0b96541a22ed12b083a560c31f8aa088af109c87e912a885f2c7c59c8327913244aa16ed1ab0f35098e61e826317bd0b5e31f8ae684c718cc8db8c2884932c940d2824884971fec46e4249960a2c0c592409f89aa027c3cd85ff0bf646aa04fcb3309a902165218cee80e301c4042823f064e164c2c18001066655bc505850b0a1a175c2439115013e05e4a5284be848b03748a18262829b561c76c408580e2175c042842d0cd21ac443284c50cb2121c244816706c2163c1d6952f116e21fc1864085810a01c40ec84bf029a116c26586a3286a03748b58844815302a470e414d810a12fc03881d914161a043348489029a17547fb952f2a5609ac0fb414d8cd201c40ec905b03ee0d1c7de4085864e4714042807103b20c9c2eb86b10d020914124814d0496063a0a6c085029a175c35885d504921a04244866900e207647fb952f2a5609ac09842498bae121c3588681064e05d41248b30848b061c55a83d8829b0c9c03885d72436436412291b10486193c2cb858f074e0f64a27863d240a23ac648408580e206140bc8487091202140a6804f10fd06ee2db8a9e829b175c35885d50caa19a40a686a708b609020a6c6a308ad02162eb86b1097606340c5817900e2061482d81bb0bae01c411f866f05ae122435886550d0219cc33483270506117465786a7128e0f842178085253e0b740a68465185e30746038ba913f21e4c59344658b4212043f887e90fea1c3c3d590330d82177434e91051542151c590414d834a053222ec5d700e2416c358866908af0d1c0984455a53a063a1b0c42d294d0cc62d0868c865b10b496a43278bae01c41c992f083ef3cfc75c81951c61079e2d093e1090102a6750819521b901c62eb80710152160c313859328321ac40f382bf098a529a0f3c07102f201c42eb80a90c4e18a40c581f70216079a0fbc5d7114a02a42eb8071090e4a3c2c586b10c3a116c3538051031614342ca851110f649c440f81f704f60c3215fd56f097d079e1c98595083e079c2a540a98cde02a2132c2651bfe3a040cb8ec284cb09946f881951ce109960c981911bbd04c61968927057d03460b18464815301c40c28a0b0d0202a4038818d02f2062c33486730912193c098845b01a227ca098c131024a116435184c5064e12fc83a836106620ec42ec820d1d56310c7398c7f04c903b622a80550912121c3f383c701da0c321e3c16711510cc683a836103221764769426586ee0182054c071030a282c03885d70daa22941e383cd04ca01c40bc86690d0202a4120845708ba0cc456a42658bae01c44528a0b02f219cc33483470d460992273c28509cd239e216902083cf229494681e7082d211693280bd031e009494e474f916e0b921a3c6550d02052c068412585d22492068d29f0249000e0688002820b18ac082413982720d1a196c15906591cae2d28ad88e4318ec3a7458d827229ba297c3a7297913f624288e6838b13f40e244ad828e43620e6c567039900560278014886f257c29741658b660592109c5b30425094e2e0825280c3033403041c78c6a071a103c2070e550f2631f91a880e319cc03883c90b1a19a433793370e410f262eb841700e2061c03885d70cd22aac35886810e4101c657a866f00e228ba195c247037901c6038818102ea175c358824ba4ca06ee22d86a304810266216864f285e144c25684af0132164c34184870cde19a435881090f8a06ec195905c80e319bc57a807108b628ba038c0710cde2bd4517407184962bd42eb866f0d621a7c35183c902da01c21e4c9d9108a0f248fb8ca9086d092e57a824b0b6a2812125c6690cde2d140b6939d15ea28bc1258585090e092466383a715aa175c358866f0d462a544228fbf0bb210da5a2caf50b0a121c124824b031e2cc63278669021205a257ac4870bae4a3457a4ad589122b5257ac5d715ea50640da841695eb175c20b8489254a175c32786b1296e19a42eb86b1031e16d434092050d4204a256ac0512a56115c3e24ab5871e4c7c3348720955750640da4a959d223b340cb8e0e885f513c973842f08e528c6074841e945f3fb47c785d91fe5229606f88a4942f3abc75d852d1d1d27d67f68dcf076e3f524f9ccbf1f2d05367648f111c963bcc0a68ef893b3063c0aa850127352686844908f0d79267e7db8fc11f0921164228ee092e316042c48278924b3d0c78285d91e6d21fe147828d00fd211676785d91dcd1ed609c8e588f1728bc2a38a30839b073416b4529839614a2099c13325d51d366328f4288cb109c23247078b424f84a6c46d589e6105a35dcc931c5904460888f048d3b27d42a389f28bc716442c0938f0499155e03a82fe8aa70ea426341838306514a291c6150c52189c43f41c983923282254c0ad031d114e2c094f8836306c435d43898712114c0c98ab488a737cc0c88de0886f38640cb8e9c8813381c76581971d15))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4a922abc96f120e155c210486580f601cc20f47798ef23c62422ce1d1d42065c76b46d58daa3c6a30dc61b1e3520ce70f8ed9032e3a8a40fcf931e360c5c7c04817832232ca3f3c5f724351cbe3978c531ced16462d091ec8b1316242c885f88f27293c23b8a548f1f198c3358149272d1de676981911d391cbe0c88ea28dab477476a461b9daa064c70d41959c3e3a8c0ca8f1e8c2716949ff45298b6614a2304c075039d181e9e581988aff184c30d86768a970ea420b45318cce197c31644d78ca20942170c1f105c102261bb8fd8810f0224043857e892b0aa41734489956e11dc55641d9846a0762243c58904f511ceace889488b308d48e1441588b23cfa03fc415081e01fa232c07b2a350826104892288b708c401844599fda134c7f842e58c420b9222ad0a325a10f161d1878f29750e2623b8e2e865b455c16dc7950fc90b5e3ca8494855b2be41f88aea852f396c7cb82b11ead09862f38260852b083410281ff1e8d0a4e0008333015a06d2131ceb927ba3b92130c5ed0b35025e63782ad0202025a066c0d3019a36f20f1c39327c907660f1827a818b00041be83711ac902a63eb87412051027e486895d06762332033cc1b06762dc2019c033090e019c2c98489013e1aa41b0845b263e02a40bc84bb030a162c2c1866f03924f942fc905b052625a2054d0cb0e5e05d40318753036a106204fc033090e019c98f85930b061224354809f03b217dc14a829704860afc65e939108a900ce03380010a16143403880a9018a2f2c6138c2118360cec9198b71290e00ca062c0670b2602a40388475018a13141b040c58066143416b8a70815301c406282608133309c5928fab1809019e13186a9090e122404c80a904c60a4411f82db103a00f44b6806712e6433c4ae4263815201c44b2838901321224243826310fe27dc262832c84c702a40388b25090e122404c8c2712ca098c533887f0fae27dc3fd9200865b2c946138a67065a47b4a0a438987121aa4265809903b20f14217c051009e007400f816902610f16243848901320b6c1c4c0a900e209866028bcb164a3eac61340ed87e20e22054c0a90d5202a434080990912121c062842d098a19641b081670b1e0eb443f92c9078a0c32062c07108ea098407640a9818a02642448487085e076414a829105b625a418980510a26090424e80a8885f076414a8291052e0b6c4b48313197a014412042db852a0a5c03f40c581320a0c03880c517be092458240c580e2026414182db08ea0314131c07108ea098a16dcc3d166a09260d2955f217d03168e395610491026606286a905b601c45e58b25184e3eac04c8c04868f06147de42db818a01c423a809905b61aa4076cbdd160a1b545e14099818a193c21684c5065a1aa41b084170b1e4b24334866f013252041a38179031a0614076847285b70314354807104c311d45868b35182629dc14f80d0818b03141308bcf16022f345c390b908ca1fea130c6b1013e0314130842d0d06069421782db06220c4c2e79427045e0ebc1d69141078b19a43e242db89121ac404f82db018a1a0c3278487078a3bfc78f86690cde19cc22d8f071cfe23ac72185310186035c20c8c9485b70614952816d05b64f52217c1a5065a10fc22c8fff2abe155429f4261971a06945f08b0901e22d5c3368159245e524c4f240f18b520fc43f540c5813e03c4217842d0d061ac426b80c50c66098485c87fb218242b457287d7145909865798b4100da16a454d868509f22e9489389d6818b193c2438b73164e2ea413089f90a96308c85787ff0f5a16bca13822f018a0b6c2909301183a55fc126454b96e61554893845927520c442908faf06763072130c39d0b8a08a405b826118461424857925f0ff6169c8088c1d0a965432130d12d0aaa07441a782610e220fb226bc09f01e210bc34186b118562eac5ba8b290c6616a430486870fe21fa43ae94c913f6509c5ba80c505b614841f78833183d03c607886b1085e027c19684590aaa135c2d683a90912121c25d866d02b205d480783dd00ce2a8420a923300fe073459044d7964e308c85787fb2022135c8bb8a688a970a6c47940f1885e1ac45d585ad013e0ea4594832d08b612ec3368159299605b4a49831313f6517405b922f0ce603c226bc1590cd910be3588475085e069422e87bb0f363ffc3d490b9215e1a644678bb288bb06942a5443f88ea10fa217c09f0d061ac423a81a5085e2c0c22e42db8b0e163c16d445d88ea2e0c5dc83f109ae1e843ae876710661f5461a8a07007a14842e780c5047510be358809f0b5e0cb425d866d0752524c22d94cb01530c4c05441e99ff655743fd91a6813f10bc04f81e9160250945e041e988ea07a457f81a52abe10fe3cd84d883d3509458391b515dd027e21786b1013e07a45cb8b15180e18cc2e2860683d3122423a845d03d210fa22ec3a32aba2c9c3bc9152813f11d404f845d034a2e7c2a5c4d90d7e482a22ec1a5238242e204fc47508ba027c0d2913721ae238c575409f88ea027a22ec45d0b5a152a217c475085e2c245e78bc717c21b568e68601236d10be23a842f0daa1dd66158b291f56302236acba108ea2c3423a9572885f10bc6158b29181212442b98816885f10bc89b8b0d182d1a9e345891f0d111a7631a8a4a8d1b19ec31f9187215d11963eb8a4a88bb) (ReplayFast.packedGroup 6 0xde4000803b06660e643c3873d0145003e11f86710a46445c1bc8823000200ec007804901471b14369800126ae028c6644085a6e2312a004c67100ae0a0c1bc88230016000419985930a16160c11f818d2ade1c240048523185e027c88b804b021e111c042924117e502161bc8709000200ec41186c50da6002c199850b0a1a06b4042808107a20e4441c9383247e306455a8c1c80af063409e401580fa339406b8cd8801700543a4800b0db6087404880570b2a160c07181570499038e00a874900161b6c35584ed042e498c187401580ae05c402b800b0b161654357810b01d6087c14c80e328c61bb400a828081c7134441186710d5e002c08580e509da03ac149823f001e07540718787018a4be40e4841b12de0b3c6a541c9800200ec88b86c5276e1bfc6808d1527f235d2085c10b0279053e10d8c3e821705d402b40e589ee002a053c0010a162324482833b1261015e00585950b06015c05387490db6024410e8cf0814f015c0a7811520da009405390cd0391029e09e818700af1344005805709da1d24048831f000235cc99c8c9c80af002c02b84f7031d015e93286270c521abc00584f700ae042c37682430b16165413d86ab09a2205a02bc00b00020ccc288850f00ae0394053803100a20722072c0e5083601a4052886c86e30dc400043d186f2000401d86c521e61b4c6b3938318b90c3e1888d4a8443442c64d414199ce321499c8cb881cf349c1e88c8a8017002c0b8800b02821aac073906d25ee0c4466e8cc30322329a073c1410e924c8c2c180e70403165412641fd974a1e241028cf48283039c00586af029e05c4836813d043e45f40a086750391050630e862905d64d0c0e4413da66233ca073c187001502360a080e719cd002e1bc84d1011a002c0bc8c2c80171344046813d0e924c8c1bc87090d5e208c0c784e3001629d4617804b03fa0de42ac8d7280130de40008ce719ca0024642400b8e924c8c1bc87092616567c41180010c52143428882bb061e088414c9367049e21ec077800b185e1f3c64e910b0c350136026804718ed002e00581fd840207f467a430f8e924c8c679408d8d5e04f43a4930b2b3e1aac268824302ea023453a830e86f300041bc837b1acd0c3e2c5859521fe0c3a046c7490a161434288808d042e419446589791a3d02362c585950c52494c189827b011a02f209ec4d10ce204f4443800106664d3461648878d5613442c585950a1a1444121888725c643fc0ba830f861e2fca443c2470486221c02986ed1195221e12382430b161654443914104f20b44465488789a205d4355881786262fca09ec001066619c49a688230d5e134401d84e302f2063409e823f0e12148c88b8c2f0096221c40b8ce717f643ca443c52300020ccc338934d0e1208fc41182bb12c6093c44345238c3a188c02986750dda148a4b1c00106664d3488b800b185d221e10f829900c6300c5f94823a6ba4d7a384c00100fa258c6738ce500130024625400b8096000401d86c50d8e1b4c38481db1046002c67f9383189904f60c6817900020ccc9a6803b0a1a144406a888725c64d04617804b102e339c6428bfb0279205e286851125c630bc025935d021e111c9638816985f00046278d151a260024644410f800200ec36294650da6359c665810f18b9221e0c682fb110d30b60008d711ad2326c0048c5e827b04f48794c1586f20022601c61d0c461ef49a1852297f700041998cc097e700046a48c8f2672330a1e9cce9199a064465843c387a60f0a0a0c1430282336a5d2c7891a390126025804919492e8e1068205266234122acc001007643cc21d8c9c83f32a44286851103f215625bfc68320a9239e26588e709992b2e662859a8bd317a41cb41b78c324bac0db437186e20dec6af4a3787020dfc565407180e2004205dc0bb0481229632e82e68f6b39447bc82b11e9506e60dc8a36827704ec09f87b482773c3c09d8e488b1b163445245279cd2149c7f84a799fce399421d8fcc9313000464d8ccd267235c2452ca79114a04dc71b437d93122dfc7f5837d1f952e465c88f3306f63c8a5c8c37f06f23c924c4c37f172104e609c89891e1a04ec09f8e4697230de41c08fd296ff0dec1c18fd0880708342014b6d8aba0cf234dc64322021a6a444c1ed14a108c61188888946328c4a554a3388d644cc236838b21c928c62688c7d1465244e1c68a3080eb01d448945159e42145478b8ef70a5a30b218ac64506292d1680889189667326426d4993a10615c44c94b3196622cf42008b9096630fe49114b0d8a8a4baa538caa114e25592581d3d92a192bd61f894fc868718f42b2834295b3423c8a84ad583da2f1a55ac5b703cd2aae0f689e4953f0d743b387b707da446c8404a9583da2e32538c70314f91a36284868c94df54945ff425d84520972457c7f920e622ba521c7372a1928beab48bb093b30ccc4ebc5450d9522be457947692bf0d74021495d86660cf20c4c3af075a0624018494787025122035c5a300d5249e212890c84a70d74129492583a202bc13b4535884a14d234ec6330d39248e326863d2569243631d885c91d7192415187d891bb4c3434c48cf87524dca460d43d05de49da1b3c04706cd1cbe3978f1e902f205c667474f92be1d3a452c58d14f2391a44cc03500bb017436248959d8a4d5c6d9487f920e)) (q (ReplayFast.packedGroup 6 0xa8c18f82031e3e3edc7dd81a103460ffc9db420385e2080c161431f8b461d7c5cf430f982e2f145f38641163a249c52f4211a1722e7a07ac105097212f41878b67061e041425c84bd0b720c7ca6c87e91ffe0cd419890b9042203d49ed87030a8a2cfcab48b98842316e418f94d90fd23ffc85c821117350cd6a0e90b915310cc62dc831f29b21fa47ff90b917090c7e2fd86330ede2bfa187c10509722b52169c5452ad10b36ab48c0c820b12f4166810505a60cc418f82d385a6015ca128b04859b40dc25e81ed0599041618783a1020a109c15f949d16690afe15f90348663109ca4e953715d10b4e1698b52863f0e84aae430f95d6527c5aa4105960e058c08242d395be058c19842cd96ae16a41908b08857f1e544009534852727bc1428c1285030a144ed42758c8a094a10bd15b04ea085a13dc163208d00060008b7e84e70004565426f800217a2134c0010f1d09860008458848b00048e1423d800214c211dc00104c1088600092dc812f000404b421f80020e5a10dc0010475086600089ce842f00041374209800225fa100c00108cd07f600086fc83f3000421b41f580020b320eac0010f8907260009480838b0004a9541b58002524a0d8c00120a506b6000947a8353000423141778002509a0b2c00104e50426000810882af0004169415180024a7a0a7c00122d90536000866481fb000407e4141800241a209ec0010b3504ee000862c826f02bc1f44125825a04ac01280730179043e2e7950a805f00a401783ad10d5042e098808d29d20b7c1884105a406124a07cc3c710c103d6578885113a903be15d811d216a3a22075c5b9233a1202073c0af23ed039682d80010489038e05e8130818b475479e40a78b1e0ebc448853c814704c49a18124813f0b7ca748312812307b45df408f9cce10ec7e7408d829a3c7a042c275062501f62e38b0280cf18ac1e3400f8d06003a030c61f0209015e84590890bf60e8430294a1091d00ee32b81508073168c33e4033997645e200ac13701e9003e25d816480170dd423f4007807206c2001c6450a49000600180010a02003a000c00700061e0c003836900aa01440018001066613ec28184f103ea002a007c0070f06000a005d2f9014d001e003800900060554280903b035d001e001861d0c2a001c005867702a6140c952400b8006001c074839508be0864281841e800f000c0be80070016000c0c28001066607d411f850b030235c46be8d6918be326c8c683b708762d3a005c00302fa001c07c8003048601ec007801521b1001e2ca85830016187430a867701c6001a00ac37909a230b2007c1850005002e99185950b06001e126818100070004199800700660054286850f00060024aa6866f018a002c0e286730066061c007823f000e05c40008ce91ad234ec5b78c5f199a04fc1db80608067001c286850f00060024aa6800b001e08fc000803b0ce619bc0198ce91a0604ec6be807d041201262eb80710d6100ce001800709d235da00ac1870369002e0018673260a001e0c580068013121401940078006001c2798393001217dc97840098006001c27980330cde012494580010666187431386230a16185461f400780020ccc2c985830006002427a800b047e005401980110d5255bc003804d034a00042858066809b06945e54015800613d401980010666164c313858302f2133402b400b8006002400584f500660004199858b0b26189c28585830bf205e400a804920ca013402bc4b5057d013600180110b16165431486a324a609e489e81f88093160c0c68200802b160c2c5800b0bf2182c001400b8cde000a004c673000700240b880028013005400180090e92002c0bc8049264900560018009001605e43a4801500931b6c10c839524d50056000833306f207d40244003801600243a48003002a14342858219052611ca00ac0150006027c648401580121d242ca8583264609340019325030e2622007c04d0cea0cd2001c18b00121d242ca858300061b6c04883c3043a0932001c6150c3a00243a4800b00020ccc2c986270c52160c15f8861031a4c8c00180e50d4627fc5f9400799ca4bec518400380120234000801503fa001c042800f19ca2fec001400f80020ccc051933b26d6015c996937f0dce1b5c9ac40078012003c047801506f20004199831f062e323469b932d0876001a072c5f30d61028e0fe837900020ccc99d936b000e10ec1348482801300240b88009013e062c004409fa0da0f4a02bcd0109a633fa004c09f00ae002400581750145038e00083330c3a189c311850b0c2a053a051c0010666164c2c183df027a17dc20b409f82f2015e02b8c9119d2015c338818f048e01f400083330a1635c464d8ccd1a5235f41bd843b01e62e8c8c689112a41015e004882300160004199850b0a1a063402b8091047e148c88b85f7082e0ec40d4809f17f632dc4c08bd0813f01f4000803b06661e1c1b886c5203a1b8c1c88c4524fe3122047c0e70001003e0a080008013002c000833306f200240fa9325001e012661680010a16027c04780ef044235c2007c9890013002400580010666164c2c1800f267e05dc1ed823c801f002400580010666164c28585830a22143c0bb83db013e223425f4009801219c402b821f047e06342919117010a003c0a48085267e208c286850f06aa) (ReplayFast.packedGroup 6 0x3cdc7448ef91e5e38140eb81d306e60d6c06580b30231002e0bf800b057a019403181af0ed90af63298055009e01444a089610cb224bc1ae845b1c4e047405b88751fee2072005c17f0ca6015402782bd001638bc1c483f91fb64b2c33789150b66166a1c4c6a9132e19bc48d8633092220ac22b859d12ba25da005c17f07120af402a805108ea11ac00586a91269002e02a804f00a211d4235893b111e116c1fc85a11fb61244005818b1bad0e2615e804f00aa014422d844707120fe400887571fb50e2615e842b088e194ca9487910efa1aa44c3835d0c8a165422642bd92da1aa41db840b12c905fe1e4817f057a10bc1ea845512e6111c0328055009e01a4245838912510f56217817f057a0f241ea8973127a0f6c23a89290c6620ac22b953b13060ccc3b443d582fe0af41e483d500aa227c49a89050aaa46a431f893287ab05fc1e482bd00aa014c02883db214619bc327867327fa562c211862b20120b9c321863f10f10af61e48921018e268a0bfc2bd12a60f2449083d512da05fc3a942bd857a174c28989088ba70af41e485d300aa013c1db89090972223a2e9c3c909a21d4c268806500aa013c02880691212241424584bb1c5e116c461844b22c90af61e4806500aa013c03486330ba61344447817f12b60af4495848b07110af602a805300a20f6c327866f0ce6562c9fe859b084618ac4a188a50d1a16cc4388f71057a3e7a0bfc02300d212ec1a2851300d20194268848b00aa013c028805902fe05cc09845d3879210bc4b989410a2624bc8a887fb218242b446685c389761d4a217c3c907aa013c02a842f09f6223a1eac4b90e610f2600f801d0042008c48188ff079223c42e188ed07aa1abcac443d591ca174c47486410c660f522e9c4b9009e01441ed850103ed170e02a890300a2170c9f988e88b87554447243c991fe240c2e188e509a20194027805100d20f2424588e9235a11dc8ea43c980aa155428988f5079223b22e1c8ff120623e447285b9233a46e22d9c053009e14b470683e31ee9166e02a804f1fca38cc1f18fee8a8719342a14595926a11dc48d459383da24a2132c055009e0144132446785a24b1c8c184670621162e2d4951d0d1d160e2dd95028ac310b4341864f11e515662d8833c8a7b435434442f9a2ee2692119c91920fe0be2118c5b5027a08cc1184537880229bc3ee42c58c760b1229ac7d317fd14c61f7922c8a4b171c84b4523898a2be45118f37278a52c471680b7138a52b454182ef1f4614460a982fe8a1f02dcaa385c30a1b16ec1ce83f307d1142e18984ed10b113ce39b87ff248d139e0b1849285af0e8c16b4493a08a22ba247cf1b21be3eca16bc163207a1fa43fc94d90e7217fc16b44839e32320474e447f8d463c62239c273043202f2233c65502a1118e2628010820304048e7445f86fe050c363445b8f0a379222cc4d31f4d10de80e8db480b301646eb843b1c5d106e0049544871b0e34367841687d720dca6c43db80a244fa1e8c15102590ede5808a4b17922f3466f87e9076e2f3c3548bc9179a337c3f4941513be0edc5e783db206606b45a689190afa2f2c5c383f307a10f6e5e08163179245dc3fb87f519be2f321e9c30b1a710f465c385bb053e2f2434e8dfd0e0e1fc43fa8283050a1d9c36089df23220fa405781930fa240a455343c7a80212ec47343c3845240fc3999162876f3ffc85c8b86873308a444285fd0c02204452143978c6253621c5d12b09221e5c2b987f720fd09de2d1875e8447174c0f8853d280a0b84111838b0f9a054c43380db04ed0b6e14f85b905de50f448b869b0e7e4c52063c2db225500565b080c716c61aac00a40c7818e2b82178c635283e1a220cdc0f50a0904feaaf87d70fd21fec80a40c7aabe1fa41cc401596b204fc5b18a2b16c2231457080c7034a02a43eb8a8b0dee1d043b1879d06360c7417a8283167a1f4435480af16be2cc40cd819d0b760a2426e801507d504fe5158b610c6a2b84063829f072e502c3eb863f0ff62d74893953516bd031e57089cd16c2031c5ad85a5027e44bc27c87f516c61b04355831d034a2d6209fc9cd050a2d7c2d284f90d522d8a063cb61018e2b844e686510c7a04fc1428b5f0d5228ac5b184390c7e202c5ae413f85e204fc176941114550bc62a28563165e2d7a12dd01121821584a86413f8c7a08a412a813f16c613e42d08b5f04b61f74515425b8b8e1cdc3fb870f100642bc12d853716b904fe354801116bd031e57089cd0452231c4628a8b054641fc39b87f720661c3c3d588030e7e0edc8588b630d522d7c14285bd0b424aac273953904ba4acc2ef82f1027e031c36c43b795162734a168ae084e745fc1394397872e2a2a1ccd1c716950e5e4878b608727142432285350fd90e4623b864115cd0dee20083f9167d0de614f8635244a37f21b8cdbf1b720c5c6d843698ffa1ea21aac23308b50cd665a8a1519d90cc62d485a516ed0c7e319863117a50c3e0bc813085c7186417142c3a36623ca108c177228a439a101d4f70c064222082c63d0aba16cc8cc40f58d5612e425e84d1020a03d46098bc516d2305c27184f704221ffc3fd87ab20220c3c3278203163a0c7c2a28a5f0fba27bc3818c0f0c7e151c4868c0b0846274c3654203888e305c10887fd0e4e1ffc3d58951129a2da45608b1d0622))) (q (q (ReplayFast.packedGroup 6 0x6949098b06855b003415685d708990ab60068af90762110415686550d56175459a841708ae2c7422a90bb07aa2a8222bc0e70d56003422081a507620ab421681670a45115620085a3074242ec3d0875d0f560ee4a3c88fd0666275c59540e7801a039c226c6a91669039e22084010b461a8c00685d515f2069485d85bb0f422ccc3b3828301ce44ea220c00d0d562c9a006c6ab08821aa45928af3076e16a485690950fe22c843ae87ab0c7a00343af83331619110635486ab076224e40d285a90fd510861f887e32086135220fc5c12906089454f438787f242ea0b9c9b702e6271c85c87fb218227148e389b882e726dc2108173083e26f20b9c6a9138605cc4dd89b713721aac1c389be885f553c8dc4173936e108435489c307f213444dc85bb085a131496a89b5082e05cca5289a70b0e271464390950b1615144ae89c082e70fe47f68173138a399c31991590876162a210c6ab137d107e35489c307f2113c4dc4387870e271220ec57d1231102e3088fde83eb0904046846103e910261fc8a8687b71aec79b43d580d61e821e6c401217640c42b542e18e0619c4170411b82361f921aac465254901460288f10822b03f408a41058c9a041212ccb55079a0d520cdc4850335089e8ef91f1016e0ff4113937b04b10f361e686ab076d0f3659d838907f206945aa85a10fd50d565ab835515bd0e261c48b5287933a7c3518eb687130e243548b5687132b7c5aa835586aa1fec8578b51079a2d4c1c483c9169d0f361aa86e48793209c2d284f91512449c4e5438987121fec8578b510c9a18f4405438996aa0d563eb8a2885bb0d5416e8bc686e7069418d87d70e810d5635583b7178a1aa41aa42dd85ba2bfa1aacbc30b420d541adc1a50fd50d561fc8b8485bb2f1409f8a48819b033478280cf1b690af61bf83831fb9099614f807c8463138c27b84fb09ea066a111c0fd1201002e005823083af002c11141d580160d5207cc00b01f100be005802e80ff002c03f40978016025a033c00b00cd06ae00581aa83a7002c0ea4197801622f20bfc00b116d05a600588b081df002c45440ed8016228a065c00b1139021e0058896801f002c007406980162232032c00b10ed018e00587cc80af002c4394055801621ba018c00b0061014e4ce8f8880a311647d1404f9f76134c7db404187f21faa011c5cd027900862cf9478803f0b7426a400b803e002c2768041009e01440118130803f002c010805312da002c032898d254a007a029c00b004201545508065254a22ac00fc01f00821a440058053009e014413281a50d6217c4204852d1cf237ec0cb8ebc80ab002c010801f00160fbc09f8847109e16fc916402180c601540348020808b056480740418082002c0328063277201040ac801f0d2201540278051008a1274a1a831106263fe402b8087003e002c1f7922d0b8a16fc47a4087803e22ac807896c80af015c02040458082011402bc4ed00150116906801e8083013c028802302f207da011c00b00ca018c394401f8196007c0058053009e008c2fb85e7134653a441788bf102a218a011c00b003e015c4b9806300d210844d1801f133616dc00583ef0b4203bc011898301da51e2011c5a10cf20ec42db8509003e201c00583ef00aa014c0228023009e156449493b5079a46e422087f10fe6021c3d586bf0bbe176c26a80410a9a153c23d926681df007c4cd85a100160fbc2a285db01db1f2486091b91251015e031805500d22644010c555083d007e35586a900c6002c034841e803b0634656400b8016008402b801d0d621e0c26585c300aa1554011804f00a201a41a28521003e1d4c24e84cd0f7211d422e890301da238200fc97312c20edc30986330d090076010800b0d4600740328063035e013c0288241093a50d200ec00b0d4600840328063035e007c00e804f00a205a412040b389220eda02bc0570042002c4cb896d01661a8c077806500c6013c02881af090503be1fc88fe81670084358405780421aa449089a300aa15544c6863f12da015c47f841d0b86254a02bc0550aaa263485787ff0eba008c03488d9068a14844be94d511fd008600580b3019613c400f801d0042008c3578057132e5624077894b098224d41ae826502b2403c45940efa15e1fec7fd891a80af015c85787ff0ece03bc4a988ff1242109ca4890ae8233091c0c740ef898223fc49d835d00861efa02bd0af0ff643040e990af0ff643046fe85a1023205fc26080ef00ae210a0e9cdfd106905fe6fe8840823342bc3fd90c11bfa16843ff876706ba010c077c831107a12448e2884281971aac2c940b38d5e02cc355890311ea015402985430c9a15042a288f911fe2064959908f2a6902ce06580b313221abc4c689870bea213a065c00b09d2194c02a80530d5e150c32685410a8a15743388593019603bc08c880f1042209c4094119a1721ffc3fd87ab21824acc897897681df265c4be88831052167c32182851341032e02a805300a20b9c31590b908de1ffc3fd87ab2022430406588bb10521f7442d40cb819624d445987c310a9032e9598dfd101902ce348865303da2452005c17f0d5605fc005878300a2013c02a813111e2194c47a8053003e00740b4865911d202cc434811d01de285c75a84d30cde0312059c04f00aa194c47a880500a601447fb8819034a) (ReplayFast.packedGroup 6 0x12ac06a81bc80b3028c16782fb0f7a19ac33182c9039219c43418157086619cc111803500ee0d945d680ab086a075417e94012366320c02c8185093e1634098874d019e25a406f811106fa083405d8081006206f410d86a10109016603b9401236602ac176809b031e12c4013806301d2036c2c7838127e20af44fa8059133100d6335868302ae10cc33182c903920b3c17e86730ce201941b7803502da06140d7850301361aac27892d903960c4c82c836c806b10cc21a81d5006a1264253809b0656063a01ac6730b1a10cc21a81d50d0619c401a809b037a091c0c784ab01ab086c350808503ed00d60bc818d02621d346388111041a033c06c80350176020405e40cf9b6a36640c88da68177033c88440a38cd6198c3418673044619c44b78331017618ac216843504d20754051884d27320bfc8be836508224f047278bad03f6026c03486cf030a12e40c6849901c604442c694c30e9a0c342ab824f06fa035493986c505d217643698894814719ac3318331017610d40ea8683085a09a4315807502a6028c03484a10956129c08491690329042618886a1061a086c0de827103ed028e0a9812f00f21a0c05d842d04d219ac331833112de19cc111867101c60c4418686ab0d521a8c12781ad0aae04c43a691b306fa028c138934306ca2eb4088820d24ca320c06a927281c70904397849907cd02ee03a86830442255c05d81530292042436e83110d46038a084c14902a6255c03a817902120c4435180bd03ed042605e9434817719c4335866312de1a0c1108469036e255c1988075038a4e6417f917d08da529c05d810902ea1274034816d0bc645a40ec830d286902eea5384b3030a063405d822f0882093411886a312e102ee18680ba88db163c656914329d206040ba830d048111ae341822f0312087c13c40ef8552529c0b38087094603ba234c3310d064f041a2938f021246fa208c84d273206f21c0c18f096252c411bc58f29d10296219868308d6129413e84f1031d026e219843503aa01a411b8087006202940c7809b09e21baa0ffc20d03fe3db2198c6830866319a044c38107060222197d43527ea3ed211bc32f086a1042011d15b228a4ebc20b8023046e1a0c11d4023a2b645149d78417099608dc2f6802284071ec48ba872e82d707ac24a4147828e171424284c1097241840ac80cb00560404270942f085a55ac32e846908da045c090820302d6505a101c505033e181c34c41478d5e1a0c2168101257e130425c9061020e55ac1cd815909c218bc0a380cb005650bc32e88f3150a0cc409086870d0a1fa4819820322ee50ec51f4203954205ae33380a6828f197457c8a45168e2e2c8bb87370fee1eb440186af11e62edc5d792fd040642bc19d851713b6451c5d94005898a193c358842d0cda0ea496d85ad02d606bc9449049140a0f7c0a3800508de17368028676889f0fe422745c385ee51c2196c32d05b917060068ae48b670ebc1d681d28b37143c00645999fda1a8c7da45958b32163c1d783ad288205fc0c484350275164e212863708c1160e0c080828b03132c7de4307834a0c1a2b5d3a916d9156628485bf0eed151e2a3906f0f4a00822a6c16312390e4e2a3839289cb068417b831a89c34b0426081070a9903d627280f48397072c47b8619253107e627b814103f208dc01843098612436c96b41698c76462207ac4e101e9041e31582a9020e05a2183c2a30856058c18386f72031040654286af020108e606d93cf0471040625c84c1257e4b04080937910ae43ba2a7c6ab26d9153632e81c8801b00340b945438322364a2a0c1ed04b1014e0298f048a731e348ab452d8ffe4222208c3af006101165678539157a104456280450a5a1aa4566453989ce2a02208c52d159a1ab42088ad0808b0114568452d8a5a2b1429c86ab15a114b65678a9d0a822af42d0852c8a8314e456885a1034a11344d880f1035a2a3a29ccacf0b42104455e852d9552124454e4411882205648078a808823011456284b90a5a4b0454e8ab30b8a19048d785390b522b342088a8e808b2a040228a8f0a5a1502022c4d10d22509455e8045078d15068eb8a9c8a5b18cc5544523a36202b465645138bca17ac09e427384e60232280c087004e08d4a2081eb0b1e432403094a6876b175c432427d8d464f541da4165846e08640b2827c89ef0aa4a60434d940e02dc5dc42c385860d32243c581090d13d62809288846308c435842bd93ea09620efc37d03be0af2011c6810045134e1f7804f809e3c7a1b6c36d2965120e5c68a2f169111ae253806906220aa409d4465839a1b2c2b281aa88973c6c73f844b1e2d0b9e0bf82e684f716a41d0827a88af1a0c22b44618cfe23aa1bac5c508c1066e357819a8017189400541d78cb6075a15ec37505790cc62d0833088c316fc538445b986a039c60b43d78b5a0f5a171c61105c5099e133905a80bb0a1c02e44598bae241a1eac3d517ad115e21692c3040211ba129c54704a5115617b81a70635113605b82850b760fe42c187c70e161d8483e91de88830a4411794c281cf1104073816315f5039e1ea80e7225511061ea91f301cf1e543f980e7225e2ee41d1897b16710f565f08b0914a2169414f863902c64642156c2ef2545044e009811281cf44bc53d400d801a039c7fb8a83055a2c443248441023a)) (q (ReplayFast.packedGroup 6 0x309c0d290dc83932cd43558c3d019e304c0dec16324062f743a28bb6819f07240de80cf09821ac20e4c0cf037a30f45db85c5085a072425a83a9028e309c57a922c8393056453b81bd187a2edc2e28b35053e23720dec1c9176e033c262842d037a4b545c041bd834a134406784c5085a0ec41f884171e6e08e471680b7140652b454880231f460bbc53b40cf837a30f406781c98d56309a067c0cf186e29dc5db8bdd17fa0d74322842508ee18ec83c877b10ba2cd2067ca7717fa2f7423b81bd187a072460980cf15ae174459a81a50cae1a045db80230396280c18584f705c24f6c299814125c24e4c967892c839706943ee87370e721d9c35f87d509ba550c5c041c997fa2cd45ee81c588ee44da0decbb7166a17145fe86410d261fec53b892717b9033e15d80cf037a30f2067c2bb166a0da45488bdd17fa2edc39382c703a21df408e8649084a25d40678451186e30cc1a79590837b2a445fe86ab184e069408e864924262f720dbd2290405069e3208ab6832f4b9c491906681bb0fe413a89930fd903660d28b26804b009406c80dd004a099c06c819703e648a416f89f2832f009413380d904e227cc38084fb1f79037610a82d52125009606e922900963be406e905b01823d8c012804b01b23dac9e4819681bb012c7b5804b034e3be413580dd1ec5069e02581851eed03760258d1901b20c5c06e8f66832f0c5c7b3418988020fe45a340ef8c5603ba0c1c65b0a7505a63ea8759205d055e212900c82a7060c1f040a58d463fa203ac2ef014a01d2097c09b284a1fec29f41138136092a088cb27180e125c4fc41098c2e529a07cc63d00ee158c35840478fea1b043f986bf0fd21bd47ff87ef0ee218cc0d2845d2a6a480485d831b063a11ec23c869701ae082c302828b08261c54023927281d3026c3ce84db06fe03a437d8633238e459c19387ef080e1dc43b588d10d92011e9fd8047033903ce3fa8803202903a63cb87f50d4d038e1a384d281c347843fa86c104bd0376335846681ab52940ac869d2321002e21880550015034e212864102d1033e28385928187191412940ab8b8e02ac3b787e90bf61a2205dd129073214f439c8795123d02ae11485c70d29029648c831b0456069c089409ba142430435340898c6a18c4510406580ca2bb404490b915b90226575918115d60206319825880cb1aac5728065002a2bac0d286a901122ba2032c06515c602043548ae880cb2bac3548ae90b420194ab58ae504b21a3c3f986bf127242ea044c42f04b1020657585a115ba124412c4077804619da032c3a90bae1aac49c807700ca166c575407795f22b74577800d0c6620fa032c5a10bae1aac1d4893906b62bcc2e0850f15c901865308061115a0b72030c09b05ba2c7c044822913e20bbc561912718220bb460b86350ae61a1c3f7871d0fe21d742be829f0d5e0a9c5f48065037e0adc086806116d6002403b8080814718f42b1825480c316bc60b910f00c23034087833d07de4ac2032cc17163e022411489f105de2b0c8938c11053e18d42b986870fde0a9c5f48441031a0024032409b982e18d404485730d0e1fbc38e87f10eba2c7c3eb8741053e46442eb822913e208ac116895512b20c6418d8825056a034c10281bf01e60a2c220803d0e2a02740568c0d0d6e0e7c5b54089963e246460b87f70fea02168e382dc80ef305c31a86890fde1c7414f82dd0b861fa481987dd0fea1b0460485d712aa25640d28373063a0bd405681850506132c0668f3d08f249ca032cc170c6a019417686af00ee2c7c14f8081021a0adc38c871d20661fbca664081982e30240d28b1f0fae1d0418e8283053e197431a918f102a05644f884a90b9e449c265858114661c0404f4077982e06fc01e8c0d0b4a02b42208b1f282a27c2032c06505b901d614e91a280cb2dac60b81ed215a30243f986bf2a922e82031c7130781018660b85450ac60b3202cc02d004a048c3a74035966a0a8c56b402980ea25bc20c40238d06198c33580a305fa0bec01a80230052021c013929b04420724134806103d601640b6917503290166060883280531a0c331866b030a05e407c872f085a09a2011c03501460bf433586630d0619cc1118671040201640c284b902f212ec0c68499093607d401180e104420aa41658063017e037401482310b121334a618457275206da014c66b0d06080433986d500461de41bf858d0ce21aa4a26869f28e603049bb917f0436262c0148081175a0b641a59077052a32a405d85150a86368a031d4ef08d6175411840598cd61a0c100803501460bf4331822300b20604055817503ea038c8a184b280b319ac3418201006a028c331822300b20b2c11084a7031e13c4375884480b319ac3418201006a028c33182eb05520aac031846b0baa0162031c66b0cc61a0c11180a3006a0804175862b00c61a0c0b684f1096616cc0cb4063831e45d4a1a4059814600d433586830402198c17582ab055218ac33982230ce21c0ca7781890d6212cc54284f100b245a4a1a4059a9de1ac415c84ed09e2093c03b80c3051e0dac0318059146e02247dc406383fe3e0a02ccf830b1a2eb49398fbf0bb20cba01ac0a305f619ac331868304461ef40ab80350156016424c86a30149016605182cf05f61ef433582c90d06055c219843503aa016403484a102da) (ReplayFast.packedGroup 6 0x168c28789b32a9217543d0875d0f5601ac9f1950f13b2053a05fc6ab041a07cc05f8ba9076e301c59387450f2e1fdc9578a68817f02fc5cf8b8b15f2058c8f987970fee4abc52240bf834a0fe405f8b1d03fe07f47fb816483fb2c740d281fd02c907fe25f93b10b3107f634085d50616002a05fc44f017e2c1a0f9cac915822a8c2278aac81672a6c0598aba82cb0a4c4f7889b14bd054e013803a828f0fd435c413d87f216ec3b387ab07ca4694a8740bf87f2058c3619580812b06dca744093812a4f9c049823a806720cc3978a0b006608140f981fb01b6353405f8165296100ce06d81af00f6282c9e29049065213d401980db209213d487282390afe04f40e5914302a607f40a3413d897e3ef2019d0e504721884969857f24520bac0ef91ff1f7a00cc1e584be8067077ca588093006607fc09e432981b613d428191452092282c100857f02ee02fa192c1b7059e09a415e9064812b02549f3431f82ee06dc11b9145021d0bfe4fc80b717510bf6266819484431a8c505414f808a2b4c5498547155901661698b0880ab00340b981ad00c9002e0a7804d098e0eac1d38055001605fc110805885f73254380840a85d70c949c585cc85d32a4c1778a3485c3297c1778ac0806b53b401a40cf8bae033a051c0a300690b661eb8034821f043c01a417b8bae05ea07ac5d701e908c62eb823085ab144c01a42d38bae22b2167c44100690b362eb848e8597175c1c642c9a18a00d2108c21100690a4e2eb8292857b16ac01a426f84de00d215ac5d716610ab646780348557175c43f42a98bae152a130c261006909161228034847708ec01a407f80fe00d2153c5d7295d0a662eb928c852b175cace42918bae4bd2109c213006900f601e8034851f155401a426ba8d200d2134d4ef006903b60768034836b06d401a4267901600d20d4c1a9006905de0bb803484bf175c9b342578bae486a129d1270069092e2908034848f44b401a4241a1ce00d2119c55b0069086e2b18034842b157c01a420d8d5200d2105c6af006908162f98034840317c401a41ff8bde00d20fdc5eb006907d62f3803483e7179401a41df8b9e00d20ecc5cb006907562d78034839716b401a41c98ad200d20dec5d7053106de14880348317103c01a41478bf200d2083c1b729c5040e1fc83e881f71aacacc404d846a0132048c6ab012103a635580fa81cb1aac44440e38d562aaa06bc6ab152902a623a81de814f1aac81b40598cba016204fc10700cd026604f831080df417c053406d81ca11ca026c027288100d6037804d006a139c5824057a4321c8c12f404d80de2c1402b806d00de00d4355804d01522932036c0d700de2eec02b82bb0622035c08e823100da42d4750406d8462015c15d83111d4208c435880990d06035c02b82bb00de00d4429812b025a040c25b84b300f600b411e83450b0e2c145ef833d063e01b206bc06f05ba015c01a806f057604041db80e11499015e037803500ae02645488a4d01ae2f7c09f8b0481af01bc52684c51fee278458288150069015e02b809881a3082c363820b0e2e1cb411982290515026603782dc80af02640378bdf006a2c142a783b7009a015c4f081ad071203c45c44057806a01bc5c480f1245e0e240ac83a90b6a12eca00869f00ad02660378bbb00de00d458287c3149901be04c81a5006a18cc34487f50d82038c18d87f30d7e136c18e80d7041603a426c847908f611d40688147037a06140bc818d031601bc826843b0132134435182571b6a3ca40e484bf275234fc59841c9876250049d08949220d06f60a380e3006a02640d295770c661a243fa86c106360bb43f986bf09b60c7406b820b050603a426c83ef08f211ec23a816d02fa060435185271dca373c0de832921ca0f3c291946a837b1a8c25789491131051e04c84d10d61038e0748035013218cc34487f30d7e069426c847509b6034426880e30d6200d404c86330d121fd436081a5063a035c18d820b08f211ec3f49033028e25244a2845f0e5a2c6c1058233045249ca0a3c0990d3e0fbc26892c91662154c25d91b081d300d404c80d58c661a243f986bf034a136423d84db0fea1b0418e831b0416035c07440d18132016c01a40998132072401a90c30ff643040de4099828e02640e4803503d22f9204cc1c9028e03445878641013205cc01a86330d2e1fec86090ad0d0e2ba42b891c529fe2bdc1f7959281a307240688034813302640e480ab006902660a38b0f01aa072429287fb218200d48568099049e2ba48e2850b15ed07260f68098828f02640f68035013207a458c8147173906f68e3803481ab1aac04cc099164a03544fb8229006a18cc5d385c9016e06f414f8a66837b00d4a6794dd0ec615c42c8954307d1035659281bd006a471c3f481c90fea1b0481987ef0e3a18cc0e58bed098a52b42168ac725aa0a8c83f91d90b2208940ac80d5095e161c533818d0559072e59281bd006a471c3f481c90fe2175433c874b158e0c2c5d381ad16e216441ce841f18424f6c38182d318350726592903d180906f6592803518520346ab091c6819f16d4663891307bd00d659a81c9184e033c60981bd187a00d45019579176d00d60e58b35019e304c185803501a22f720dec0cf182606f459a41cb966a072461380cf1826072c0b181a51d82061476b41cb8392)))) (q (q (q (ReplayFast.packedGroup 6 0x2f406f8505004619840b5866f04161aac8668311133d012601a84b903ed01163558310806b011435583130196009c015812700e602f425c8d3d00f61414022812d05be490411a86cd047e00d411b84b0806b50bc0ba823f046e00d4243810927d60f7c1e78254808b12e4065802b024e04b469e81490a0a14043f38128807711ec23c83fb01a10066860809b0109002e106803b0d56011405980450d5600ec10685a1009237f43f887f50e1e1d9c3d586c100160a14a0a801917fe54e40d281a115e6229c1138b1480171a040268173001a17541858ff700160192026c0491bfa1fa48198681255e013403585d506163fdc005837b29b62d92035c9ed07f22752026c0491bfa1fa481989190afa15e411292af0fe21d9c31a864b190e1c1c2a28283009a06941b982ed03fe418c03886770c7a4194171804106162752026c9ed172e04dc3e840498d02012402985d506163fdc0058c7d09021fcc35f90bb14b2170413d8a2c80930a14024825b04520fac38691df0c6628e2024c06b143d0116355803b041a0114024804d143e0154035c14f1431013602685a10a6a014c03581ad27620c2c0268ff708c63ecc0118f9102860314333863d0a660b8c05f8fb901521e2c0bd82830486083c84d8e1906ce370a062cff708c608bc18585d50c961a0403b85950a8a087c2ed83d30b6e16ec52040539356030c4d4404d87de471463e4049841a00ec355804500a615146fe87f50d821fa481987f10f5618d42d0864b018a03fc1f791c5007e50548cb8919063a0c6449f8225034a064c0c885d506163fdca56804905da1c0c231828d00ee18841db863d0816097c5a1894f27263754158910e809301340118e9104f201240f280770c7a4e4c0e787b481ff2ffc2ef80550af22462062c0530a8a18d42d082850bb201548cb8159018a4ec415482cb076a49f414c84bb01fe063a062c28500aa168431a919702b20a0c6fe87ef0e3a03140a8801108c610b40a041518c9601dc30b86a30283056414184af096a00740df8825062e03760c28f36818b51340118011192a09548728185030218f417184b320ca32b205fc30b1fee06b43e8802308c64ec417d825480a737f43f490330fe21eac2d0864b0032014c02a89190af2176c2ee83ef0506471449f830b1fee1f440118c7b1e42118c38082e480a700646fe87e920661fc43d585a100a6015448c82250af2176c2ee83ef050647141e9893e80a700646fe87e920661fc43d586350b42192c3408055232e24640ac82250af2176c2ee83ef0506471449f85d506161f440118667028209e4932805320ca2d0c14882950e5604540d7892d06e252b433781270daa069460a8c5080a71a0402a89190af2176c1f791c500a624fa022c20d0d5600ec32581d7002202fc06280450c7a01dc2a2855d037603740a88c8681bb28245078a0d01ba2842062c397018a05461f791c508122a32062c7e9206605443f887ab0b42192c5ff85db0a8a01dc02a8617018a46fc0d6815905f105462bc85bb14fa246450440bf8022168432580bf03e601141cb87f10f562ffc006815302a107ce05f863d00ee15142ae81bb190e0cfa0ebc20d0d5600ec325842d098a008c96a80091a7e065c06280bf02a218cc41f800d02a6011431e89230d960cc4aba4153a15a1fa481987f10eba168484a813d083a28220a8c3b701862a5a09ec33b077103165468a870187069402040bf87e6100454d40b38b4202cc0d2804114fa0c8454c406b8f92430424040418b42010201dc6ab017e083401d8b2715f2053c02a403b817e0834035803b076e030c60e80c514d252b45f7830b0baa18dc5d4867f053e0e4c611822f284607c4a3640c593f20bfc12e870d20221f7453440c39752192c31e81d700222fbc03b84250a8a157461186450fda1ecc4868a688077083405f806b0c961a0409e80c30c7a00ec029c5d5061616548b0403b8c9618f40eb801100ee1574943856727620694340803b0d46014c01187b102a2049c10482571d8e07e440f40538046135a01dc64b0c7a075c00880770aba4a1c2b393b1034a1a04011805302a6031401d809f02de019a01dc0230c9618f400880770aca159c2ae8681058614a401d4153a2ea03040338152818b1d540fc80c480a71ec40a881270412095c3aa828100a5075e26280ef0ac1030e10680bf00d604f49d8864b25fa030c26294ad1142075c5a38a450a6e276a0ebc3f9029e3f3c4e889e3067627f2061d3b1034a07cc0fc83f9029e030c5de89e917ea00543d785470a8a1c0c5fc40c3829e0fe40d2847713c62f5412c830b073a3c64061822f17b20f4c25681d683f32e2c23b8b9283e700449d880a517162ebc5a38b9322e610043b8879f09b902961fc80a5059904f60d681f9290e0694325823907f2053c4f189e913fa11dc212859f0efe137450087a10f3a174409e90110afa07ca0a7c14f089907e6a4381fd03f208e422689e30c7a192c00889e900ee11dc21285450aba263c50041f98b6218f41a1864b0d02175418594ad27b6008c1b581f9086614ba0fec1ad04720fe40fe4239834a276c64f8a4483fb06b42b8856d0ae6053c0fe83e50976003ca5b85d12a2507f63b1901103e724644d6414f8ae215b42b98285016e477c388810280d72a8c6518ac9034a01ac0d689b3193e284a035c64b1526) (ReplayFast.packedGroup 6 0x3601a86ab001a2c9c5838af9029e113c02a8b1c801b002c2d0800d0026005c50d8045143e06940208a18808b031450c84911439005e31a8dfd21c20bbc3f787f502e61c74360822f256d003600583b1001a16f414290e10d56005c0f3403580b2282c072806b0b4218d46fe9415053e1f5c8c887e90e4a1ecc0ac81632066018448c8579141601ac03784b9009a00d403880450122486425c804d05a6038c06b809101d203ec82c954b17b50116505863d008a4a62038cdfd0fde1c7431a81bf056e043408c406f8972009c6fe87ef0e3a18d48e286cf20420fbc20684ef0c2e321c1a484a90a8a043459b929880d7029c5054065884e046a01cc5770afa0a7ca01402d869e0d747fc8bd8803b300400e8bb908ea0054330866900262f8421087731876099c61a401d98022ee400983f1002a2f8423b8773005a108461a8c3b046618f40594015802a00742688a0a805b004c29c8c16803b00540538c2a802b01bc3558039164e2b2400a8bef003a00fc08e93b100d600b435180d0805b2b245f7811d276201ac0088065002648ac23f812d005a04ac03d8365024a42d45648bef023a2ea403580710d463b4a038c681080a064c352850d18f238941e88765089218bc230406b9d6a42d4915812507b501969d88eb1216a48ac0928edf1e66064c71440398d564ec4355801d007e005401c80111f66008c2448f9105de1e4a01cc6ab003a00fc35181a501ba166200ec6ab002a00746038ac117ce53c40328459025600e400883c880cb301c0098401002201947f486a31f6501965f3803988ee0b7200ec015003a2c443558013079a2fba00ec00b0026007400682a300260e840b192f30f31007600986ab003a0e8401c8b2702c60c2201cc5a3080211c48ab401d8b7a093c5418ac90452518401c40158d560054262808503fd0056042801527623e8c01181fe802b002c1778a690026100417782bb0caa069400a84c500e20d849268d3f0552479c9d48a45149e023c052401585de069400984010b461ba400683cd14bd004e009801d1706002c15d82e9003a01ac5b9806500262e0c0058081034a030c00a91250e8240448ec8159028a529401f8023098a0aa483081851e15030e009801d17060204032844700d62dcc00581a5023a0aec1838b69007e030c0698e891e6e116409540d38186004c00e8b8300d602040328b7300160c1c5b4803f0576047422382ab24563ad2061c013003a2e0c035808100ca2dcc005830716d200fc15d81a5088e4ec423f822124560342040c01d002608345c1401d803a0192035c0130a8100760098541003a01ac00a401d803a004c46d88df0c9e037c5b5804d16ea069412c91c70fe61afc5a4803b09b2169423a8080807706948e387f50d820c7418d87f30d7e1fa4819804109b200ec3f5408181f22dea035c01d00262dd402d8258803b0834355806500160a8c2d0801d02b2020200ec0f5007e034c2dd806500160aec06182590c6646e438387ef05061c740358015098a52948308a2d28b20072035c42500d5030e06180d281eb019406982d716ca0fe40ff40d38d56034a040c0812321037e7d5825881a7002c5a081a520ae289a068c11d1d39032602081930205031626180268027019400980f30fee491c22187fa8027004c5498a35018a2dcc03281a51181004e06286911416031451a82bb16e6235c46981a500ca09942ba955f0492274439f825308aa0c6c5be82f5215e16fc31f87fb100223ec80886f902b6057c48c822b04b2034c48684290d6e004c38a86f10516047c064819c818b28d406280150c82019410585b90d261fec4938258819754d43fd90a10ffe1eac320842b25ae0f142b890f7128e2ffa062ca35009a2da406286990ff640449578064818b17145a340bf809a02f63488a0a8167193403b40a983960f7204fc2d50ced026e1ca84ea81331a0c0bb408583120a9a01fd543007d01be15d800a80d72dcc21e8a8c807f002c106803f08020fe45a380e118f900fe10682a70b4200fc1db806b0c6631f434387ef0fd21fd438e90330d82002c8bb874b05de49540ac8085063206fca528283003901ae106803f00de10b42628c7d095e18ec0ac806b08020fe45a385a1232d01be106803f00de0a9c3198085084a15bc0054085a9460052037c20d007e004420083f9056a09645a38477084a46e43198d6f0fde1184005406b98fa0a7c1db82a70c765442023c047238d013626080268093077c0db80990481011601384c3098201140f6854504b22e345f08bbf04ee0fcc1ce82750f922f6c86083970aba2f5a022c545006a0114a9a8259004e130402487ff0ff61eac86082771bfa28e2022c5b9004e151426080450dc2013421286410d261ffc3fd87ab04ee2be44868a44809b15145c982770f961f1c3a88fff20de52ec5fa855d2271011601384c1002a15142dc86410d261ff43fd90c10ffe1eac212867b01ea1a0c8dc8b4710be2df42ae92fd16f21af4283863705061f6414d8023047a129c87b812913a24164022404984b22ef45c58ad904ed00d627880268057514413684b2804f00d40658027296200ac25c816d288e4b3c1314035806a2a1401a81010242032c01584b9013e50bcab5842d0d06066c11e84fd00de09fa01ac6ab0092032c013803501820c4c0ca4049806a032c25c8049004e)) (q (ReplayFast.packedGroup 6 0x23200bc01106210056945848b00fe0e3c16c401180160832006c125216a0232005c00d01d6002a006c00b001a1a440088013238a282c2768026802300440058691062254d440186c10ff640443fe87270ffe1eac3b385a3002a005c509887d11022adc5518a8309ca426c021926122ee0a1c1ab822b02b602d200bc01714aa2914511850f2136143416389ad0506249200bd21905b62c4200ac017001b002c008800d1582297c16d8b1c801b002c008953510061b043fd901121421ff4393800d255e2be4541864305de483c18d819128be00d2006d5350ff64284511816300190046008802d163a297c00580212a6a200c36087ff0ece1fec8089177123215f43488b9f002a00c418e828906360bd4176848509a2056c115857309ca25344a888010df21eac22382bb0b7208c40208013015a0114a8083e508060ddc44c91d31b99010624284d10cba111c15d83f304ee010c2a28403069e4dec87291d31f6611bc7b9812302422722018c19300621434009402d801602fc01040118016509400585b90d321fec8088035084e0104009802d097a134405688030d82200437c90a10ffe1d9c0108447057622e445a8a2315f2004431d83a302ba0584242803106360bb417b82f5008a476c1f283e902e60d3c0588ff915420d6434683532579011600983ef07fa0fdc1ec84ff203a4edc0cb819d07c63722018c48502b212f405685b50cba002c2dc819f0326063c1f483ed20da0fbc1a7924f0b0a539440483a7022a03f4018817f044601e403987df02d606f40dc402d801616e434c87fb202200b401a88ef089e058c57c4041801616e434c87fb20220afc01acb07255e293a016c00b284a2c9a010c00b0d22282c0058021008a0a1c1448283006a15142dc869910061b043ff87ab0ece1fec328804b2a020fbc02091c5002609dc5228af91726190401640418f561514a8083ef045e093c80887b70f5a0aec029801307fe0154272805900824f6c15c8037074a561435c870503b606cc150855906022c7202cc7ab2a020ffc3d685b90cf618e446a85190a2e07041d98337214e0164588953f16390166a129177045a25440ad904080ab288ca128a5e80a715140569063097a06fc1ec83330a3e146c020404b80160114141822f0b3a168c2cf801320c612f402980410096147c2324053843a4714a7f86cf0a3e026a025c00b008a0a0c1179063015a1a4402084cf0c7a147c1ec83df08a64514050810a808b15142dc869910061b043fd90110ffe1eac34886bd0bc20c742b985a307de067c0d28013238a00fc25e84cf0cde141201fca6912322c9a01ac0210ca2002c01f82852a6a423c01a403f935a05cc02289e8806b002c34883130a8a1af42f0859d0b46167c1f78013238a0054020924f0c7a15940e685970b1e028426781ab04e5008600585b90d2219ec01a8021049e0a14189804b0e1e5154a9a87fd0ff6200c3be90110d821f74272953906322c440d282ed05ea1904593803f0c5e18f4171840b160e41945959393084a141c14b87d909c60abc7aa403f834a2c9c0d188b50016095423a84e9160e009c212803f163a206c065404b8e6e1ffc3ee9097162100860058035009644e4010852c80970aec381956302e6011648589e28043002c01a913921121fec01b802102e627a449389e2806f44e45508bf9124e2f62010c00b006a44e484488030d82139440086f90ff640443db87670eba0aec2dc83a500422c4449b942511f62464115822d17ce05640ad8bbd121a108c21491bf0d661ad400986d10dbe1bbc08f8037088a0674144828703c202e435c8339077900de0c9850d1725008600580352272008401b403f921600fa020cc0b284a2caa01fc2bf163900de005913921121fec8508037163a54a457c4037a1121feca12892705b9008684487fd0efa1fec3d58651006e47141f78021007e249c01c925d171500fe5958af90c7a01dc5838475062900de3b38013005a257c57c402da1121fec4938b8b005a010a01ac6510b72288c52a9425212e13cc52f87fd0ff6200c38787b70efa40443609105135a1c0c539803514da552c522403594e6295431e8077148a11d418a8a4e802f013400ac0bd00150046a2f8af8801b297c527945f1489002e01a800b001a0a8c00885a1002a18d46fe94150fae0bbc82b919728561fbc392874106f206840d18191044a15e4115871d063200dc160920f0e3e0a0c143804b0c8e06fc2a881dd20c6321c382801307fe1ae200ac6ab0b42002c1518681002a004c325868b06421fc43f4875d0f5640cc83f83030af215f400b83b714b21d2c01f8a530bb604f4004842d0a8a298c011862111e5005e2d0868b0fea1b043f986bf0fe21eac3ae81a508020eec892923b09be176c1df83b905e60a242a2838306660174365884b027a20ea00ac5a10016005401f8535035a014a00ac5a1054600548fc942b23221d8c2bc857d02c629640648a3a802b18cc27382dc802300d400680150d56005c5348a4f0022297c2278a44802302b453481a500160aec25d83a9035a52dc44586cf019e0c340088a55232a112a00bc00b05de504c02089f9034a44942a681650e8612eca5b8727002d010600582ef0baa01040d2854d05de44943a386bf03620e1c5cf40418baa0edc02081b1180d010655f8ba8802f0bbca09921913d1) (ReplayFast.packedGroup 6 0x4c03c8091009a009c1f8865d0d0600fc0418177093606141d681a504a60024961827f1e6d00fe03c8091009a009c012801307e219743ea87630ece1d6c3d094d5019213540058475043618f403b40358016009400980790122013401383f1007e027493280350106035c0b48e2b0b4e261412580c8807f002c0438091004a004c03c804d004e0fc434181a51e6a3c7405081d5059e077c0db8217007e53a2043c091004a004c03c804d004e0fc41aa800b1f6a00240be80a114f20b3c928810e804b002c04881b50016082c01381a5012201fc04180250cda01c40ac83c300f1020606592d4804b002c04080830122082c03f867f097601c414f87dd0e6a0b1403d80250196021a048c07f00e6109c038829f08f902360ca80970119017604880cf00b9039602c8053102a0112071c643034d037e246924b084e2ef2019c4d101363ef2008c01100650076008801c81bb004407c40618022018206dc0110905035e008834c81a7004422d40d180220f52067c01101cd033600883c68197004426640c9802230d2062c011155d030e008882c817f004458940bd80222e5205cc01113d502d60088a568167004455240b180222ed2055c01113b902960088afa81430044189409b8022132204cc011135d02560088ab8812300445d0408f80222f82042c01115b5020e0088a0681030044600407f80222ce203dc011187501e60088bb880e7004460b4071802229ea037c011148d01b60088a2480d70044596405f80222fda02ec011176101660088a5080a70044584405180222e32024c011177d011600889e4804b07bc12340018022012400582690002009c188822f048a014c02081df03aa132c02e906d05a249940228041045e0914aa0818f036e033401283b104d207540bb8217063e05341e5813900a2069417a8b91086d014e008800b045e09142658269062206dc831804103aa077c02e805300b245a4637860880b3002c0ea81b703be0cd40bb831f0432194433883a705cd014e00581d500a6016202ec0db030a35e4036405980160cd410b82bc80a749940bc93f504250126008800b045e014c1208001048a0124265805580aa0c3c0fb405582da06141314053a4ca09c4029800b03be0844192405380221a0c2658d4c8003000400581b7006a061401482cf007e01040ea81df0ca201140bb8217063e0af410e866700be04ec24f84be808b004401386830996069467640018026002c01a82cf037e00a401f8041000207540ef8045031e036c8a1806d04fa35e2022c0110b5218d434387e9217a1fbc38e810d056e183414f9155008a2bc48eb8b1e808b002c02081d503be1a0c18f806d00e619443338114800316a431a80270d0e1fa481990bd0fe21eb400581d5036e077c117815902f205b49fa90e322ee043c2a2866f057a50e420a8001162d00fe008800b03aa077c11781e503e207ac138897920ca00fc0bc816d03ee0004265403f8022002c01f81850262132c24d8098807f002c0db81df01060d5415e40358022002c9328049031a05d42c140298022002c18881b7048209a493282cf20ca0d7c1358233005208440f1857e8063004405b83c7097645d470e402d86660cec3678012804f0044005802d03be009c34180450ca2094c0188c2b184600d460e863d043601dc85787fb202200fc11281a9026500d6008803114d200b40058045004e2c9c14f86391856094c611863f0b7e259c4b590af11f6183c95d87ff0ff605640af815b0f4e1cfc3b3901101da13941808013076e2ea4115921d085241bc0e186b30a92051a018c0310b4a00b400580270d060edc0da817700260e6c856956906761fc42a2875d291e043a018c011008a002c0138031085a00b41298683036a05dc00983af075a16a40e9869d0c7a307c3428c18806300440188a6b005a002c0228b29053e18d45f88253184a19140ab83b68063002c016802700a61fec8608035008a094c50f8031076d014e005802d008a094c8619494806b18d434385a90069012e00884cd05fa45a4019404380220c44341800b03be010a022c0110016009c341802d03be0c44021c21104824994192404183be0252018c0310b7e18fc5914035836a004a018cbeb0f862992016c041006a00c40168aa1002202ac612402d80220104018802d00862ca40228011183e1694a0a8a6a808b004400581d9001e29ac0098635053e16a4a6f40438016010c0ec81d5008a2c84119800f143e0bc453f856b0305011689787e91ffe42e4579404383b213e42d480130d9e003c973828e808300c40b989ab002204fc4fd4035806a05cc0088035006227ec31f85bf038e26aa01ac02d006200d4020866d00260edc00885a90a1218cc85686850fd22ca4a648baa80830044018831322ea05e40088e1d016e2eac0558af2806b00d400884cd00620c4c0838af3171e1f0c51e4035802213342958bf1175602dc1ae83131f624ddc70f4031964e004461589f90b8e00b411480310e762b22018c011076e08a4615800b007e29a439b890b08722fbc31f8c23051e091c1b181ef175201a433680111856004c9d4824b29f63072016c00b004f0edc0168027180e2c9c0188c2317521d1408891e504a62b22018cb2702c6109c31f83c51751009e01381e9027e2c52016c0110eea0eda013ca59284a287a010c195242a))) (q (q (ReplayFast.packedGroup 6 0x2c001802700020014aaf873f09e61d743d6864f001a0374008815902be19b40098015171629145d782490072099419d906f0b4e018a00ac013004e0004aaf879b2059004627987ad0576004485c87fb1002404437c830322ee0c140cc831b0c020a945278a6d0ae604d401682070a390046005902b148a276c14f825311ba16fc5d9400d804e0004aaf843e800b00240138001163a036457c90b910021afc3dd800b160e000485c88010df21ffc3ae8003085a0364013864f01ba2caca6a80130cda12ec96a8159000a066408b87a325ce0ab40c38384801300040898001284a12340124003801a000c0098001242e1fa47ff90c3001a0004089800d0012000c00992170fd23ffc000800b240242bc3d489e7002a2f8a006c00300260024000800d17ce238c5de400d8006004c0048001001a0cb2001c009002e00940058027003600043f28781002e037c0088003051e091c129834f03a2038c34b87fd0ff61c9c0109039155a447452740038036005c0018bd9003a2fe2001c001002e44e434b87fb0036037c01080031716002c00880170036037c0008009004e1a5c3fd8021000e11dc015801e80432ef44868a54803b0714013401b8012000400b82dd17ce2c744858a5e802f002c00880090002044c16e91c70fd23ffcaad90af16162f8c487801584a62ac2008c00b0012026c0e580a11a9a00540fa8093031602349e28893002205bc7de40158142002404d8027002a013c1018020802b00240508027030a00ca004c00b0012004c0408017075212ec00a814b02aa40ec21980cd00d2012c13080a0802f002c1d484bb00461a0c30b861f0866439406e809f04024eb46364009802e002400092170fd23ffcaaf955b15f9005e0048bbd00120004aad87fd0e4e005c52792191559005e00580012ab61fec3ff8767004e00245838a4f04ca278c12980370fc62e2a004c017019a004c004800d80020e4401340098016005c00686510046006c12580cb0011006e000801b003a2e4a00dc027008e0002004c68300ce00bca00834b001223ca00bc01b001a19440bc801701961a0c96a80ef285e23cc1a5401b801a1a0c014817902e2032c077801b0a4d00a60068017801610cc03484ab0c56008c341826f02ea07540bb81b90142494a006c00d0052128425380171f7900a6006801710a6032c008401d804e212485c87ff0ff61d7486094d5215a2fd200dc6610cd204ea006c01701964b540b3802901823ef402a818500190026005821b049610cca3790e480030024013801d00b6006c00e8001006200d405a805f017e002c0048027238e1fa481987dd017206d401680130b1602f201ac00b00461a0c0048027238e1fa481987ef0ee218cc125821b0c7a028c1999553016a02fc3ee80b903be06d411781328063002400e8061064e0004013805b017900060058009004e007400080d500c100ae1f7810e80030024013801d238e1fcc35f87e920660004036802b0132521403781592a9219b4009402b8016009c0da80132a9201ba000c009000200740158009004e471c3f986bf02e6028405295490062004a015c009004e471c3f787210fd240cc40a829f060200042b980c3007602aa00ec00900b20004072401b804e006c00e80c50092015c02c401d804e006c004805b012a038405a401b8036018400e805d00120c9c068401d8016002400d8061000e193c125803d0c7a0ccc0df801d002600ac19380c500a6002c12583410c7a002424980bb07160564022810f039a02b420d906b0a224a040c7402b801201440598633238e1fbc38e925500dd007600580090cf2009c1d885a9242e099c3f887ef0eba546402880b3014a02c431984272a61006e00e863d002e00d40b68185030219b4015801306aa006a01ac017004e06940218f1d004e069400484bb006a03c4009401d804e0694011841b001610b42a2821b003a12ec01f401d801608042a2803f204205d400e403f8012009c00980f101b500d600480ab014a2054037402580122be458e80c7160d007600580a907b20e9c9d640078016001c00480610436033c273806a801f011c16e400780161514102821b042a07ec003812f001e29cc550803900ca2f62007c00b0416009c10a8545040a086c32f81fb000e19c40e490af0ffe20043db86f90fc20744a12800f001609a402080af034a005c0ce811702d6073c93282ce801f009c85788010df204bc0b987c1150602840d28251022e067405b8af8800f002c1058027003a25344a88c0b181e297c58e85bf0c7e561485787db0c720a7c21c88fb0c1e15ec3fd8803280e27bc19180f70ea21c7480886c1045e146418081bf01160934003800f00e90076012801d215e48cc2b987fb14b62d1458b402594ba04fc550401d8c7e16fc8d792332469003e6058c0f14be18fc0568b1d00260a7c4ca400980160024007807b004a0074042808f007a06fc1af80710c7600d438d80830506005c164400f80160074004808503b201e4038829d011e18ec01e8105037e003c177807305660e8c213871d298900d60388009010a0bbc1a8807e804b08bc0418071001601fc00e8009010a023c31d803d037e0bbc379401d80160024038807f0416009c04282ef003a55ec48c401d80fe002406982290086020a004c08f004a0024053801d004d00260058035004a) (ReplayFast.packedGroup 2 0x2001c0050002000c80780f32abe05643fb87e9248e485c3fd80130cda0062002c00700020014004955f0e7e440c03e800d002a009c00081a500210056881807d008626b2008c8c1008626ca006c02705c24492003c00b000a00240138001001a001c52f826513de094c60785bf0a62043a006c027034a)) (q (ReplayFast.packedGroup 1 0x1400080090402086c10a80891542434c8e28012801300040138005000600240238a1a8013000417883750d321fec86091e0800f00140048027001e) (ReplayFast.packedGroup 0 0x16082c00580070006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28538 : (runProg 6 (evenMask 217) (s28538,get4 s28538 0) p28538).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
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
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6693 := (m.poolC false [45, 51] [48] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h31 h32 h46 h47 h64 h78 h86 h94 h96 h103 h106 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u22 := (R u86 Z1076 86)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u94 (R u86 (R u78 Z1534 78) 86) 94)
  have u90 := (R u94 (R u86 (R u78 Z1543 78) 86) 94)
  have u126 := (R u94 (R u86 (R u78 Z1546 78) 86) 94)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s28538 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3885,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u4 Z978 4),(R Z5305 u126 126),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2044,(R Z5816 u126 126),Z2044,Z2044⟩,⟨(R u57 Z2918 57),Z6940,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z175,(R Z4363 u126 126),Z175,Z175⟩,⟨Z1181,(R Z5425 u93 93),Z1181,Z1181⟩,⟨(R Z2267 u60 60),Z6094,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7195,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4551 u103 103),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1469 u30 30) u31 31),(R (R Z5544 u93 93) u106 106),(R (R Z1469 u30 30) u31 31),(R (R Z1469 u30 30) u31 31)⟩,⟨(R u128 Z2499 128),Z6382,(R u128 Z2499 128),(R u128 Z2499 128)⟩,⟨Z3493,Z7428,Z3493,Z3493⟩⟩,⟨⟨(R u94 (R u78 Z692 78) 94),Z4691,(R u94 (R u78 Z692 78) 94),(R u94 (R u78 Z692 78) 94)⟩,⟨(R u4 Z1837 4),(R Z5703 u126 126),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2737 117),Z6716,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3722,(R Z7655 u31 31),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4232,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1015 68),(R (R Z5334 u90 90) u93 93),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2082,Z5843,Z2082,Z2082⟩,⟨(R u121 Z2938 121),(R Z7012 u46 46),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z250 u14 14),(R Z4389 u93 93),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u57 Z1244 57),(R Z5460 u103 103),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2328,Z6170,Z2328,Z2328⟩,⟨(R u128 Z3246 128),(R (R Z7261 u31 31) u46 46),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨Z529,(R (R Z4584 u106 106) u126 126),Z529,Z529⟩,⟨(R u1 Z1663 1),(R Z5566 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2607,Z6462,Z2607,Z2607⟩,⟨Z3570,(R Z7459 u31 31),Z3570,Z3570⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R Z4731 u126 126),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R u53 Z1879 53),(R Z5731 u103 103),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2755 53),Z6768,(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3761,(R Z7719 u46 46),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4280 u90 90),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u86 Z1114 86),(R (R Z5368 u90 90) u103 103),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z2160,Z5935,Z2160,Z2160⟩,⟨(R u57 Z3011 57),Z7071,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),(R Z4470 u103 103),(R (R Z333 u79 79) u103 103),(R (R Z333 u79 79) u103 103)⟩,⟨(R Z1362 u31 31),(R Z5486 u126 126),(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨Z2428,Z6250,Z2428,Z2428⟩,⟨Z3339,(R Z7298 u31 31),Z3339,Z3339⟩⟩,⟨⟨(R u4 Z564 4),Z4624,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1744,(R Z5656 u103 103),Z1744,Z1744⟩,⟨Z2663,Z6526,Z2663,Z2663⟩,⟨Z3615,(R Z7484 u46 46),Z3615,Z3615⟩⟩,⟨⟨Z873,(R Z5229 u93 93),Z873,Z873⟩,⟨(R Z1949 u46 46),(R Z5761 u106 106),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2818 53),Z6831,(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3803,(R (R Z7794 u31 31) u47 47),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4311 u90 90),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z1155 u31 31),(R Z5396 u90 90),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2228,(R Z6018 u47 47),Z2228,Z2228⟩,⟨(R u128 (R u124 Z3084 124) 128),(R Z7148 u46 46),(R u128 (R u124 Z3084 124) 128),(R u128 (R u124 Z3084 124) 128)⟩⟩,⟨⟨(R u68 Z371 68),Z4512,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1388,(R Z5523 u93 93),Z1388,Z1388⟩,⟨Z2481,Z6318,Z2481,Z2481⟩,⟨Z3412,(R Z7384 u46 46),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z614 15),Z4656,(R u15 Z614 15),(R u15 Z614 15)⟩,⟨Z1789,(R Z5678 u126 126),Z1789,Z1789⟩,⟨Z2699,(R Z6638 u46 46),Z2699,Z2699⟩,⟨Z3680,Z7567,Z3680,Z3680⟩⟩,⟨⟨Z942,(R Z5273 u106 106),Z942,Z942⟩,⟨Z1976,(R (R Z5788 u106 106) u126 126),Z1976,Z1976⟩,⟨(R Z2884 u64 64),Z6911,(R Z2884 u64 64),(R Z2884 u64 64)⟩,⟨Z3854,Z7825,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3971,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z986 4),(R (R Z5316 u90 90) u103 103),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2055,Z5822,Z2055,Z2055⟩,⟨(R u57 Z2926 57),Z6953,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u1 Z182 1),Z4367,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R u32 Z1202 32),(R Z5444 u106 106),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u124 Z2278 124),Z6118,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R Z7199 u47 47),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4560 u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1473 u31 31),(R (R Z5550 u93 93) u106 106),(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6406,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3505,(R Z7435 u31 31),Z3505,Z3505⟩⟩,⟨⟨(R u78 Z696 78),(R Z4701 u126 126),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u68 Z1853 68),(R (R Z5713 u103 103) u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2741 117),Z6734,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3729,(R Z7675 u47 47),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4248 u126 126),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u53 Z1038 53),(R (R Z5353 u90 90) u106 106),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u57 Z2091 57),Z5849,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2943 121),Z7022,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u86 Z264 86),(R Z4394 u93 93),(R u86 Z264 86),(R u86 Z264 86)⟩,⟨(R u121 Z1276 121),(R Z5467 u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2336,Z6202,Z2336,Z2336⟩,⟨(R u128 (R u124 Z3295 124) 128),(R Z7269 u47 47),(R u128 (R u124 Z3295 124) 128),(R u128 (R u124 Z3295 124) 128)⟩⟩,⟨⟨Z543,(R Z4588 u106 106),Z543,Z543⟩,⟨(R u65 Z1694 65),(R Z5571 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2611,(R Z6478 u46 46),Z2611,Z2611⟩,⟨Z3581,(R Z7465 u47 47),Z3581,Z3581⟩⟩,⟨⟨(R u32 Z778 32),(R (R Z5197 u90 90) u103 103),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u117 Z1905 117),(R (R Z5736 u103 103) u126 126),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2761 53),Z6779,(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3776,(R Z7728 u46 46),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4290 u90 90),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u94 (R u86 Z1120 86) 94),(R (R Z5374 u90 90) u106 106),(R u94 (R u86 Z1120 86) 94),(R u94 (R u86 Z1120 86) 94)⟩,⟨Z2191,Z5966,Z2191,Z2191⟩,⟨(R u57 Z3015 57),(R Z7078 u46 46),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z340 4),Z4480,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1368,(R Z5492 u126 126),Z1368,Z1368⟩,⟨(R Z2450 u79 79),Z6270,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3353,(R Z7304 u47 47),Z3353,Z3353⟩⟩,⟨⟨(R u68 Z580 68),Z4635,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1762 u106 106),(R Z5662 u103 103),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2669,(R Z6582 u31 31),Z2669,Z2669⟩,⟨Z3619,Z7501,Z3619,Z3619⟩⟩,⟨⟨Z888,(R Z5247 u103 103),Z888,Z888⟩,⟨Z1954,(R Z5769 u106 106),Z1954,Z1954⟩,⟨(R u53 Z2822 53),Z6864,(R u53 Z2822 53),(R u53 Z2822 53)⟩,⟨Z3827,Z7801,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4328 u103 103),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1162,(R (R Z5401 u90 90) u126 126),Z1162,Z1162⟩,⟨Z2236,Z6038,Z2236,Z2236⟩,⟨(R u128 (R u124 Z3090 124) 128),(R (R Z7167 u46 46) u47 47),(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4520 u103 103),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1392,(R Z5528 u93 93),Z1392,Z1392⟩,⟨(R u128 Z2486 128),(R Z6334 u46 46),(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨Z3418,(R Z7395 u47 47),Z3418,Z3418⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R Z4666 u126 126),(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨Z1815,(R Z5685 u126 126),Z1815,Z1815⟩,⟨(R u124 Z2710 124),(R Z6658 u46 46),(R u124 Z2710 124),(R u124 Z2710 124)⟩,⟨Z3686,Z7586,Z3686,Z3686⟩⟩,⟨⟨Z952,(R Z5283 u126 126),Z952,Z952⟩,⟨(R Z2001 u47 47),Z5795,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u128 Z2894 128),Z6918,(R u128 Z2894 128),(R u128 Z2894 128)⟩,⟨Z3873,(R Z7834 u47 47),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4198 u93 93),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u68 Z999 68),(R Z5322 u90 90),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2070,Z5831,Z2070,Z2070⟩,⟨(R u121 Z2930 121),(R Z6978 u46 46),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4378 u93 93) u103 103),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u86 Z1212 86),Z5450,(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨(R (R Z2318 u46 46) u47 47),Z6138,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨Z3211,(R Z7229 u31 31),Z3211,Z3211⟩⟩,⟨⟨(R Z461 u14 14),(R Z4567 u106 106),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R (R (R Z1602 u79 79) u93 93) u96 96),(R (R Z5557 u93 93) u126 126),(R (R (R Z1602 u79 79) u93 93) u96 96),(R (R (R Z1602 u79 79) u93 93) u96 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6425,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3542,(R Z7441 u47 47),Z3542,Z3542⟩⟩,⟨⟨(R u15 Z706 15),Z4708,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u68 Z1860 68),(R Z5721 u103 103),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2745 117),Z6749,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3737,(R Z7699 u31 31),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4268 u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R Z5358 u90 90),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R u121 Z2125 121),Z5856,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2951 57),(R (R Z7031 u46 46) u47 47),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u15 Z290 15),(R Z4406 u93 93),(R u15 Z290 15),(R u15 Z290 15)⟩,⟨Z1302,Z5473,Z1302,Z1302⟩,⟨Z2345,(R Z6218 u46 46),Z2345,Z2345⟩,⟨(R u128 (R (R Z3314 u96 96) u126 126) 128),Z7278,(R u128 (R (R Z3314 u96 96) u126 126) 128),(R u128 (R (R Z3314 u96 96) u126 126) 128)⟩⟩,⟨⟨(R u4 Z548 4),Z4600,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1706,(R (R Z5579 u93 93) u126 126),Z1706,Z1706⟩,⟨Z2635,Z6506,Z2635,Z2635⟩,⟨Z3589,Z7472,Z3589,Z3589⟩⟩,⟨⟨(R u1 Z814 1),Z5216,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1924,(R Z5742 u103 103),Z1924,Z1924⟩,⟨(R u117 Z2785 117),(R Z6784 u31 31),(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3784,(R (R Z7779 u31 31) u47 47),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4297 u90 90),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1130,(R (R Z5381 u90 90) u106 106),Z1130,Z1130⟩,⟨(R Z2215 u47 47),Z5982,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u124 (R u121 Z3029 121) 124),(R Z7109 u31 31),(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨(R u4 Z347 4),Z4499,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1373,Z5498,Z1373,Z1373⟩,⟨Z2454,(R Z6284 u47 47),Z2454,Z2454⟩,⟨Z3372,(R Z7340 u47 47),Z3372,Z3372⟩⟩,⟨⟨(R u68 Z587 68),(R Z4643 u126 126),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1770,(R Z5667 u106 106),Z1770,Z1770⟩,⟨Z2678,Z6602,Z2678,Z2678⟩,⟨Z3641,(R Z7518 u46 46),Z3641,Z3641⟩⟩,⟨⟨Z917,(R Z5256 u126 126),Z917,Z917⟩,⟨Z1963,(R Z5774 u106 106),Z1963,Z1963⟩,⟨(R u117 Z2843 117),(R Z6879 u46 46),(R u117 Z2843 117),(R u117 Z2843 117)⟩,⟨Z3831,Z7806,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4340,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1172,(R Z5408 u90 90),Z1172,Z1172⟩,⟨Z2240,Z6054,Z2240,Z2240⟩,⟨(R u128 (R u124 Z3096 124) 128),Z7181,(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4528 u103 103),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u32 Z1399 32),(R (R Z5534 u93 93) u103 103),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u128 Z2490 128),Z6350,(R u128 Z2490 128),(R u128 Z2490 128)⟩,⟨Z3427,(R Z7407 u46 46),Z3427,Z3427⟩⟩,⟨⟨(R u94 (R u78 Z684 78) 94),Z4670,(R u94 (R u78 Z684 78) 94),(R u94 (R u78 Z684 78) 94)⟩,⟨(R u4 Z1822 4),Z5689,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2724 53),(R Z6674 u46 46),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3710,(R Z7615 u47 47),Z3710,Z3710⟩⟩,⟨⟨Z961,Z5291,Z961,Z961⟩,⟨Z2032,Z5801,Z2032,Z2032⟩,⟨(R u128 Z2902 128),Z6925,(R u128 Z2902 128),(R u128 Z2902 128)⟩,⟨Z3877,(R (R Z7843 u46 46) u47 47),Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4212 u103 103),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1008 68),(R (R (R Z5329 u90 90) u93 93) u103 103),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z2078 u103 103),Z5838,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u121 Z2934 121),(R Z7003 u31 31),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4384 u93 93) u106 106),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R Z1233 u96 96),(R Z5456 u103 103),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2322,Z6150,Z2322,Z2322⟩,⟨(R (R (R Z3235 u31 31) u47 47) u64 64),(R Z7245 u47 47),(R (R (R Z3235 u31 31) u47 47) u64 64),(R (R (R Z3235 u31 31) u47 47) u64 64)⟩⟩,⟨⟨(R u15 Z500 15),(R Z4574 u106 106),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),(R Z5561 u93 93),(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64)⟩,⟨Z2582,(R Z6440 u47 47),Z2582,Z2582⟩,⟨Z3563,(R Z7455 u31 31),Z3563,Z3563⟩⟩,⟨⟨(R (R (R u15 Z728 15) u31 31) u47 47),Z4718,(R (R (R u15 Z728 15) u31 31) u47 47),(R (R (R u15 Z728 15) u31 31) u47 47)⟩,⟨Z1865,(R Z5726 u103 103),Z1865,Z1865⟩,⟨(R u117 Z2751 117),(R Z6761 u47 47),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3756,(R Z7703 u31 31),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4274 u90 90) u106 106),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u94 (R u86 Z1104 86) 94),(R (R (R Z5363 u90 90) u103 103) u106 106),(R u94 (R u86 Z1104 86) 94),(R u94 (R u86 Z1104 86) 94)⟩,⟨Z2145,Z5865,Z2145,Z2145⟩,⟨(R u57 Z2955 57),Z7042,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z304,(R (R Z4415 u93 93) u126 126),Z304,Z304⟩,⟨(R Z1314 u30 30),Z5480,(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R u78 Z2378 78),Z6234,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨Z3323,(R (R Z7287 u46 46) u47 47),Z3323,Z3323⟩⟩,⟨⟨(R u4 Z557 4),(R Z4614 u126 126),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1723,(R (R Z5586 u93 93) u126 126),Z1723,Z1723⟩,⟨Z2658,(R Z6517 u46 46),Z2658,Z2658⟩,⟨Z3595,Z7477,Z3595,Z3595⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5225 u93 93) u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1945 u46 46),(R (R Z5752 u103 103) u126 126),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2808 53),(R Z6820 u31 31),(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3794,(R Z7785 u31 31),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4306 u90 90) u126 126),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R Z1150 u31 31),(R Z5390 u90 90),(R Z1150 u31 31),(R Z1150 u31 31)⟩,⟨Z2220,Z6002,Z2220,Z2220⟩,⟨(R u121 Z3039 121),(R Z7124 u46 46),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4508 u126 126),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1378,Z5505,Z1378,Z1378⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6302,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3378,(R (R Z7367 u31 31) u47 47),Z3378,Z3378⟩⟩,⟨⟨Z599,Z4647,Z599,Z599⟩,⟨Z1777,Z5673,Z1777,Z1777⟩,⟨(R Z2692 u60 60),(R Z6618 u47 47),(R Z2692 u60 60),(R Z2692 u60 60)⟩,⟨Z3671,(R Z7537 u31 31),Z3671,Z3671⟩⟩,⟨⟨Z935,(R Z5263 u103 103),Z935,Z935⟩,⟨Z1972,(R (R Z5781 u106 106) u126 126),Z1972,Z1972⟩,⟨Z2878,Z6904,Z2878,Z2878⟩,⟨Z3837,Z7818,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4352,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1177,(R Z5414 u90 90),Z1177,Z1177⟩,⟨Z2253,Z6077,Z2253,Z2253⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7189,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4540 u103 103),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1418 u60 60),(R (R (R Z5540 u93 93) u103 103) u126 126),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2495,Z6370,Z2495,Z2495⟩,⟨Z3465,(R Z7420 u47 47),Z3465,Z3465⟩⟩,⟨⟨(R u94 (R u78 Z688 78) 94),(R Z4685 u126 126),(R u94 (R u78 Z688 78) 94),(R u94 (R u78 Z688 78) 94)⟩,⟨(R u4 Z1831 4),(R Z5696 u126 126),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2729 53),(R (R Z6692 u46 46) u47 47),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3716,(R Z7634 u31 31),Z3716,Z3716⟩⟩,⟨⟨Z969,(R Z5296 u126 126),Z969,Z969⟩,⟨Z2038,(R Z5809 u126 126),Z2038,Z2038⟩,⟨Z2908,Z6930,Z2908,Z2908⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3886,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u4 Z980 4),(R Z5308 u126 126),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2046,Z5818,Z2046,Z2046⟩,⟨(R u57 Z2920 57),(R Z6942 u46 46),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4364 u126 126),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1182,(R (R Z5429 u93 93) u126 126),Z1182,Z1182⟩,⟨(R Z2268 u60 60),Z6106,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7196,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4552 u103 103),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1470 u30 30) u31 31),(R (R Z5546 u93 93) u106 106),(R (R Z1470 u30 30) u31 31),(R (R Z1470 u30 30) u31 31)⟩,⟨(R u128 Z2500 128),(R Z6386 u46 46),(R u128 Z2500 128),(R u128 Z2500 128)⟩,⟨Z3495,(R Z7430 u46 46),Z3495,Z3495⟩⟩,⟨⟨(R u78 Z693 78),Z4692,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u4 Z1838 4),(R Z5707 u126 126),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2738 117),Z6725,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3725,(R (R Z7656 u31 31) u46 46),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4234,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1016 68),(R (R (R Z5338 u90 90) u93 93) u126 126),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2083,(R Z5845 u126 126),Z2083,Z2083⟩,⟨(R u121 Z2939 121),(R Z7013 u47 47),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R Z254 u14 14) u22 22),(R Z4390 u93 93),(R (R Z254 u14 14) u22 22),(R (R Z254 u14 14) u22 22)⟩,⟨(R u57 Z1248 57),(R (R Z5462 u103 103) u126 126),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2330,Z6174,Z2330,Z2330⟩,⟨(R u128 Z3247 128),(R (R Z7262 u31 31) u47 47),(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨Z535,(R Z4585 u106 106),Z535,Z535⟩,⟨(R u1 Z1674 1),(R Z5567 u93 93),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2608,Z6466,Z2608,Z2608⟩,⟨Z3572,Z7462,Z3572,Z3572⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R Z4732 u126 126),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u53 Z1885 53),(R Z5732 u103 103),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2756 53),(R Z6770 u31 31),(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3762,(R Z7720 u47 47),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4284 u90 90),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u94 (R u86 Z1116 86) 94),(R (R Z5369 u90 90) u103 103),(R u94 (R u86 Z1116 86) 94),(R u94 (R u86 Z1116 86) 94)⟩,⟨(R Z2161 u46 46),Z5954,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z3012 57),(R Z7073 u31 31),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z334,(R Z4476 u106 106),Z334,Z334⟩,⟨(R Z1363 u31 31),Z5487,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2430,(R Z6258 u31 31),Z2430,Z2430⟩,⟨Z3341,Z7300,Z3341,Z3341⟩⟩,⟨⟨(R u4 Z566 4),Z4632,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1750,(R Z5657 u103 103),Z1750,Z1750⟩,⟨Z2665,(R Z6570 u31 31),Z2665,Z2665⟩,⟨Z3616,(R Z7486 u47 47),Z3616,Z3616⟩⟩,⟨⟨Z879,(R Z5231 u93 93),Z879,Z879⟩,⟨(R Z1950 u46 46),(R Z5764 u106 106),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2819 53),(R Z6850 u31 31),(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3806,Z7797,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4312 u90 90),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1158,(R Z5397 u90 90),Z1158,Z1158⟩,⟨Z2232,Z6022,Z2232,Z2232⟩,⟨(R u128 (R u124 Z3085 124) 128),(R Z7155 u47 47),(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4514 u103 103) u106 106),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1389,(R Z5524 u93 93),Z1389,Z1389⟩,⟨(R u128 Z2483 128),Z6322,(R u128 Z2483 128),(R u128 Z2483 128)⟩,⟨Z3413,(R Z7385 u47 47),Z3413,Z3413⟩⟩,⟨⟨(R u15 Z615 15),Z4658,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1805,Z5679,Z1805,Z1805⟩,⟨(R u124 Z2703 124),(R Z6642 u47 47),(R u124 Z2703 124),(R u124 Z2703 124)⟩,⟨Z3682,(R Z7575 u47 47),Z3682,Z3682⟩⟩,⟨⟨Z944,(R (R Z5275 u106 106) u126 126),Z944,Z944⟩,⟨Z1984,Z5791,Z1984,Z1984⟩,⟨(R Z2885 u64 64),(R Z6913 u46 46),(R Z2885 u64 64),(R Z2885 u64 64)⟩,⟨Z3861,(R (R Z7827 u46 46) u47 47),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4190 u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z987 4),(R (R Z5317 u90 90) u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2056,(R Z5826 u126 126),Z2056,Z2056⟩,⟨(R u57 Z2927 57),Z6965,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u1 Z192 1),Z4368,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨(R Z1205 u22 22),Z5445,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R Z2290 u106 106),Z6122,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),Z7200,(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨Z436,(R Z4562 u106 106),Z436,Z436⟩,⟨Z1597,(R Z5551 u93 93),Z1597,Z1597⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6414 u31 31),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3536,Z7438,Z3536,Z3536⟩⟩,⟨⟨(R u94 (R u78 Z697 78) 94),(R Z4702 u126 126),(R u94 (R u78 Z697 78) 94),(R u94 (R u78 Z697 78) 94)⟩,⟨(R u68 Z1854 68),(R (R (R Z5715 u103 103) u106 106) u126 126),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2742 117),Z6740,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3732,Z7676,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4250,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u53 Z1041 53),(R Z5354 u90 90),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u57 Z2095 57),(R Z5852 u126 126),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2944 121),(R Z7023 u46 46),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u86 (R u78 Z268 78) 86),(R Z4396 u93 93),(R u86 (R u78 Z268 78) 86),(R u86 (R u78 Z268 78) 86)⟩,⟨(R u121 Z1277 121),(R Z5469 u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2339,Z6206,Z2339,Z2339⟩,⟨(R u128 (R u124 Z3296 124) 128),Z7272,(R u128 (R u124 Z3296 124) 128),(R u128 (R u124 Z3296 124) 128)⟩⟩,⟨⟨(R Z544 u79 79),Z4592,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u65 Z1698 65),(R (R Z5575 u93 93) u126 126),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2613,Z6486,Z2613,Z2613⟩,⟨Z3585,Z7466,Z3585,Z3585⟩⟩,⟨⟨(R u78 Z797 78),(R Z5201 u90 90),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u117 Z1907 117),(R Z5737 u103 103),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2780 117),Z6780,(R u117 Z2780 117),(R u117 Z2780 117)⟩,⟨Z3778,(R Z7770 u31 31),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4291 u90 90),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u94 (R u86 Z1122 86) 94),(R (R Z5375 u90 90) u106 106),(R u94 (R u86 Z1122 86) 94),(R u94 (R u86 Z1122 86) 94)⟩,⟨Z2198,Z5970,Z2198,Z2198⟩,⟨(R u124 (R u121 Z3026 121) 124),(R Z7079 u47 47),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R u4 Z341 4),Z4486,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1369,Z5493,Z1369,Z1369⟩,⟨(R (R Z2451 u79 79) u103 103),Z6274,(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,⟨Z3355,Z7305,Z3355,Z3355⟩⟩,⟨⟨(R u68 Z581 68),Z4636,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1763 u106 106),(R Z5663 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2670,(R (R Z6590 u31 31) u47 47),Z2670,Z2670⟩,⟨Z3620,(R Z7503 u31 31),Z3620,Z3620⟩⟩,⟨⟨(R u86 Z897 86),(R Z5248 u106 106),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨Z1955,(R Z5770 u106 106),Z1955,Z1955⟩,⟨(R u117 Z2833 117),(R Z6865 u46 46),(R u117 Z2833 117),(R u117 Z2833 117)⟩,⟨Z3828,Z7803,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4330 u106 106),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1163,(R Z5402 u90 90),Z1163,Z1163⟩,⟨Z2237,Z6042,Z2237,Z2237⟩,⟨(R u128 (R u124 Z3091 124) 128),Z7176,(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4522 u103 103),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1393,(R (R Z5530 u93 93) u126 126),Z1393,Z1393⟩,⟨Z2487,(R Z6338 u47 47),Z2487,Z2487⟩,⟨Z3420,Z7399,Z3420,Z3420⟩⟩,⟨⟨(R u78 Z680 78),(R Z4667 u126 126),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R Z1816 u103 103),Z5686,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2715,(R Z6662 u47 47),Z2715,Z2715⟩,⟨Z3691,(R (R Z7602 u31 31) u47 47),Z3691,Z3691⟩⟩,⟨⟨Z954,Z5284,Z954,Z954⟩,⟨(R Z2002 u47 47),Z5797,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u128 Z2896 128),Z6920,(R u128 Z2896 128),(R u128 Z2896 128)⟩,⟨Z3874,Z7835,Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4200 u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1002 68),(R (R Z5325 u90 90) u126 126),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2071,(R Z5833 u126 126),Z2071,Z2071⟩,⟨(R u121 Z2931 121),(R Z6979 u47 47),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4380 u93 93) u103 103),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1215,(R Z5452 u126 126),Z1215,Z1215⟩,⟨(R (R Z2319 u46 46) u47 47),Z6142,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7234 u46 46),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4569 u106 106),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R (R (R Z1603 u79 79) u93 93) u96 96),(R Z5558 u93 93),(R (R (R Z1603 u79 79) u93 93) u96 96),(R (R (R Z1603 u79 79) u93 93) u96 96)⟩,⟨Z2560,Z6426,Z2560,Z2560⟩,⟨Z3546,Z7442,Z3546,Z3546⟩⟩,⟨⟨(R u15 Z707 15),(R Z4713 u126 126),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u68 Z1862 68),(R (R Z5723 u103 103) u126 126),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2747 117),(R Z6755 u31 31),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3738,(R Z7700 u31 31),Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4270 u90 90) u103 103),Z35,Z35⟩,⟨(R u117 (R u86 Z1059 86) 117),(R Z5359 u90 90),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R u121 Z2126 121),(R Z5858 u126 126),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2952 57),(R Z7034 u47 47),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u15 Z295 15),(R Z4408 u93 93),(R u15 Z295 15),(R u15 Z295 15)⟩,⟨(R Z1310 u30 30),Z5475,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2346,(R Z6222 u47 47),Z2346,Z2346⟩,⟨Z3317,(R Z7279 u46 46),Z3317,Z3317⟩⟩,⟨⟨(R u4 Z551 4),Z4604,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1712,(R Z5580 u93 93),Z1712,Z1712⟩,⟨Z2639,Z6509,Z2639,Z2639⟩,⟨Z3591,Z7474,Z3591,Z3591⟩⟩,⟨⟨(R u1 Z823 1),(R Z5220 u126 126),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1925,(R (R Z5745 u103 103) u126 126),Z1925,Z1925⟩,⟨(R u117 (R u86 Z2786 86) 117),Z6787,(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩,⟨Z3786,(R Z7782 u31 31),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4298 u90 90),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1132,(R Z5383 u90 90),Z1132,Z1132⟩,⟨Z2216,Z5986,Z2216,Z2216⟩,⟨(R u121 Z3036 121),Z7112,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4505 u126 126),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1374,(R Z5501 u126 126),Z1374,Z1374⟩,⟨Z2472,Z6286,Z2472,Z2472⟩,⟨Z3373,(R Z7364 u31 31),Z3373,Z3373⟩⟩,⟨⟨(R u68 Z589 68),(R Z4644 u126 126),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1771,(R Z5668 u106 106),Z1771,Z1771⟩,⟨Z2679,Z6606,Z2679,Z2679⟩,⟨Z3642,Z7520,Z3642,Z3642⟩⟩,⟨⟨Z924,Z5257,Z924,Z924⟩,⟨Z1965,(R Z5775 u106 106),Z1965,Z1965⟩,⟨(R u117 Z2845 117),Z6885,(R u117 Z2845 117),(R u117 Z2845 117)⟩,⟨Z3832,Z7810,Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4342,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1174,(R (R Z5410 u90 90) u126 126),Z1174,Z1174⟩,⟨Z2241,(R Z6066 u31 31),Z2241,Z2241⟩,⟨(R u128 (R u124 Z3097 124) 128),Z7182,(R u128 (R u124 Z3097 124) 128),(R u128 (R u124 Z3097 124) 128)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4532 u103 103),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u32 Z1400 32),(R (R Z5535 u93 93) u103 103),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2491,Z6354,Z2491,Z2491⟩,⟨Z3430,(R Z7408 u47 47),Z3430,Z3430⟩⟩,⟨⟨(R u78 Z685 78),Z4672,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u4 Z1825 4),(R Z5691 u126 126),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2725 53),(R Z6678 u47 47),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3712,Z7618,Z3712,Z3712⟩⟩,⟨⟨Z964,Z5292,Z964,Z964⟩,⟨Z2033,Z5802,Z2033,Z2033⟩,⟨(R u128 Z2903 128),Z6926,(R u128 Z2903 128),(R u128 Z2903 128)⟩,⟨Z3878,(R (R Z7849 u46 46) u47 47),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4214 u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1010 68),(R (R (R Z5330 u90 90) u93 93) u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z2079 u103 103),Z5839,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u121 Z2935 121),(R Z7004 u31 31),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z225,(R Z4385 u93 93),Z225,Z225⟩,⟨Z1235,(R Z5457 u103 103),Z1235,Z1235⟩,⟨Z2323,(R Z6154 u46 46),Z2323,Z2323⟩,⟨(R (R Z3237 u31 31) u47 47),(R Z7257 u31 31),(R (R Z3237 u31 31) u47 47),(R (R Z3237 u31 31) u47 47)⟩⟩,⟨⟨(R u15 Z506 15),(R Z4576 u106 106),(R u15 Z506 15),(R u15 Z506 15)⟩,⟨(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),(R Z5562 u93 93),(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64)⟩,⟨Z2583,Z6442,Z2583,Z2583⟩,⟨Z3564,(R Z7456 u31 31),Z3564,Z3564⟩⟩,⟨⟨(R (R (R u15 Z729 15) u31 31) u47 47),Z4720,(R (R (R u15 Z729 15) u31 31) u47 47),(R (R (R u15 Z729 15) u31 31) u47 47)⟩,⟨Z1871,(R Z5727 u103 103),Z1871,Z1871⟩,⟨(R u117 Z2752 117),Z6762,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3758,Z7706,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4275 u90 90) u106 106),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u94 (R u86 Z1107 86) 94),(R (R Z5365 u90 90) u103 103),(R u94 (R u86 Z1107 86) 94),(R u94 (R u86 Z1107 86) 94)⟩,⟨Z2151,(R Z5868 u126 126),Z2151,Z2151⟩,⟨(R u57 Z2956 57),Z7048,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z328 u79 79),(R (R Z4416 u93 93) u126 126),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1341,Z5481,Z1341,Z1341⟩,⟨(R u78 Z2383 78),Z6238,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3325,(R Z7290 u47 47),Z3325,Z3325⟩⟩,⟨⟨(R u4 Z560 4),(R Z4616 u126 126),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1729,(R (R Z5653 u103 103) u106 106),Z1729,Z1729⟩,⟨Z2660,(R Z6518 u46 46),Z2660,Z2660⟩,⟨Z3596,(R Z7479 u46 46),Z3596,Z3596⟩⟩,⟨⟨(R u65 Z851 65),(R Z5226 u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1946 u46 46),(R Z5757 u106 106),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u53 Z2809 53),Z6823,(R u53 Z2809 53),(R u53 Z2809 53)⟩,⟨Z3799,(R (R Z7788 u31 31) u47 47),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4308 u90 90) u126 126),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R Z1151 u31 31),(R Z5391 u90 90),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z2222,Z6006,Z2222,Z2222⟩,⟨(R u121 Z3040 121),(R (R Z7142 u31 31) u47 47),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u68 Z365 68),Z4509,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1379,(R Z5508 u126 126),Z1379,Z1379⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z6306,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3380,(R Z7368 u31 31),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z611 15),Z4648,(R u15 Z611 15),(R u15 Z611 15)⟩,⟨Z1779,Z5674,Z1779,Z1779⟩,⟨Z2693,Z6622,Z2693,Z2693⟩,⟨Z3672,Z7540,Z3672,Z3672⟩⟩,⟨⟨Z938,(R (R Z5266 u103 103) u126 126),Z938,Z938⟩,⟨Z1973,(R Z5782 u106 106),Z1973,Z1973⟩,⟨(R Z2880 u64 64),Z6905,(R Z2880 u64 64),(R Z2880 u64 64)⟩,⟨Z3839,(R Z7820 u47 47),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4354,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1178,(R (R Z5417 u90 90) u126 126),Z1178,Z1178⟩,⟨Z2255,Z6078,Z2255,Z2255⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7190,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4545 u103 103) u126 126),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u124 Z1429 124),(R (R Z5541 u93 93) u103 103),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R u128 Z2496 128),Z6374,(R u128 Z2496 128),(R u128 Z2496 128)⟩,⟨Z3467,Z7421,Z3467,Z3467⟩⟩,⟨⟨(R u78 Z689 78),(R Z4686 u126 126),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u4 Z1833 4),Z5697,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2732 53),(R Z6693 u46 46),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3718,Z7637,Z3718,Z3718⟩⟩,⟨⟨Z970,Z5297,Z970,Z970⟩,⟨Z2039,Z5810,Z2039,Z2039⟩,⟨(R u57 Z2914 57),Z6933,(R u57 Z2914 57),(R u57 Z2914 57)⟩,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3930 u103 103),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z982 4),Z5309,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2052,Z5819,Z2052,Z2052⟩,⟨(R u57 Z2921 57),(R Z6943 u47 47),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u1 Z180 1),Z4365,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u32 Z1191 32),(R Z5430 u93 93),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u124 Z2274 124),Z6110,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R (R Z3179 u46 46) u64 64),Z7197,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4556 u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1471 u30 30) u31 31),(R (R Z5547 u93 93) u106 106),(R (R Z1471 u30 30) u31 31),(R (R Z1471 u30 30) u31 31)⟩,⟨Z2502,Z6394,Z2502,Z2502⟩,⟨Z3498,(R Z7431 u47 47),Z3498,Z3498⟩⟩,⟨⟨(R u94 (R u78 Z694 78) 94),Z4694,(R u94 (R u78 Z694 78) 94),(R u94 (R u78 Z694 78) 94)⟩,⟨(R u68 Z1848 68),(R (R Z5709 u103 103) u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2739 117),(R Z6727 u46 46),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3726,(R (R Z7657 u31 31) u47 47),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4238,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1023,(R (R Z5339 u90 90) u93 93),Z1023,Z1023⟩,⟨(R u57 Z2086 57),Z5846,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2940 121),Z7016,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u86 (R u78 Z262 78) 86),(R Z4392 u93 93),(R u86 (R u78 Z262 78) 86),(R u86 (R u78 Z262 78) 86)⟩,⟨(R u57 Z1253 57),(R Z5463 u103 103),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2332,Z6182,Z2332,Z2332⟩,⟨Z3256,(R Z7263 u31 31),Z3256,Z3256⟩⟩,⟨⟨(R Z540 u79 79),(R Z4586 u106 106),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u65 Z1689 65),(R Z5568 u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2609,Z6470,Z2609,Z2609⟩,⟨Z3574,Z7463,Z3574,Z3574⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R Z5193 u90 90),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u53 Z1888 53),(R Z5733 u103 103),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2758 53),Z6773,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3763,(R Z7723 u46 46),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z88,(R Z4286 u90 90),Z88,Z88⟩,⟨(R u94 (R u86 Z1117 86) 94),(R (R (R Z5371 u90 90) u103 103) u126 126),(R u94 (R u86 Z1117 86) 94),(R u94 (R u86 Z1117 86) 94)⟩,⟨(R Z2162 u46 46),Z5958,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z3013 57),Z7076,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z335 4),Z4477,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1364 u31 31),Z5488,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2439,Z6262,Z2439,Z2439⟩,⟨Z3351,Z7301,Z3351,Z3351⟩⟩,⟨⟨(R u68 Z574 68),Z4633,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1760 u106 106),(R Z5659 u103 103),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2666,(R Z6577 u31 31),Z2666,Z2666⟩,⟨Z3617,Z7495,Z3617,Z3617⟩⟩,⟨⟨(R Z885 u22 22),(R (R Z5233 u93 93) u126 126),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1951,(R (R Z5766 u106 106) u126 126),Z1951,Z1951⟩,⟨(R u53 Z2820 53),(R (R Z6852 u31 31) u46 46),(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3823,(R Z7799 u46 46),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4322,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1160,(R Z5398 u90 90),Z1160,Z1160⟩,⟨Z2233,Z6030,Z2233,Z2233⟩,⟨(R u124 Z3086 124),(R Z7159 u46 46),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4516 u103 103) u106 106),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1390,(R Z5525 u93 93),Z1390,Z1390⟩,⟨Z2484,Z6326,Z2484,Z2484⟩,⟨Z3415,(R (R Z7392 u46 46) u47 47),Z3415,Z3415⟩⟩,⟨⟨(R u78 Z632 78),Z4660,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R Z1813 u103 103),Z5680,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u124 Z2706 124),Z6646,(R u124 Z2706 124),(R u124 Z2706 124)⟩,⟨Z3683,Z7576,Z3683,Z3683⟩⟩,⟨⟨Z948,(R Z5276 u106 106),Z948,Z948⟩,⟨(R Z1998 u47 47),Z5792,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u128 Z2890 128),(R Z6914 u47 47),(R u128 Z2890 128),(R u128 Z2890 128)⟩,⟨Z3866,(R Z7830 u47 47),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4192 u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z989 4),(R Z5318 u90 90),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2067,Z5827,Z2067,Z2067⟩,⟨(R u57 Z2928 57),(R Z6968 u47 47),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4374 u93 93),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u86 Z1209 86),Z5447,(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨Z2295,Z6126,Z2295,Z2295⟩,⟨(R (R Z3183 u30 30) u46 46),Z7220,(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨Z440,(R Z4564 u106 106),Z440,Z440⟩,⟨(R (R (R Z1600 u79 79) u93 93) u96 96),(R Z5554 u93 93),(R (R (R Z1600 u79 79) u93 93) u96 96),(R (R (R Z1600 u79 79) u93 93) u96 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6418,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3538,Z7439,Z3538,Z3538⟩⟩,⟨⟨(R u94 (R u78 Z698 78) 94),(R Z4704 u126 126),(R u94 (R u78 Z698 78) 94),(R u94 (R u78 Z698 78) 94)⟩,⟨(R u68 Z1857 68),(R (R Z5716 u103 103) u106 106),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2743 117),Z6742,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3733,(R Z7679 u47 47),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4251,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u53 Z1043 53),(R Z5356 u90 90),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u121 Z2121 121),Z5853,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2945 121),(R Z7024 u47 47),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u86 (R u78 Z274 78) 86),(R Z4400 u93 93),(R u86 (R u78 Z274 78) 86),(R u86 (R u78 Z274 78) 86)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5471 u106 106) u126 126),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2342,Z6210,Z2342,Z2342⟩,⟨(R u128 Z3298 128),(R Z7274 u46 46),(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩,⟨⟨(R Z545 u79 79),Z4594,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u65 Z1700 65),(R Z5576 u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2623,(R Z6498 u31 31),Z2623,Z2623⟩,⟨Z3586,(R Z7470 u46 46),Z3586,Z3586⟩⟩,⟨⟨(R u78 Z799 78),(R (R Z5206 u90 90) u126 126),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u117 Z1914 117),(R Z5738 u103 103),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2782 117),Z6781,(R u117 Z2782 117),(R u117 Z2782 117)⟩,⟨Z3780,(R (R Z7772 u31 31) u46 46),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4293 u90 90),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u86 Z1125 86),(R (R Z5378 u90 90) u106 106),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R Z2210 u47 47),Z5974,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u124 (R u121 Z3027 121) 124),Z7080,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u4 Z345 4),Z4488,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1370,Z5495,Z1370,Z1370⟩,⟨(R (R Z2452 u79 79) u103 103),(R Z6278 u46 46),(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,⟨Z3357,(R Z7334 u31 31),Z3357,Z3357⟩⟩,⟨⟨(R u68 Z583 68),(R Z4641 u126 126),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1764 u106 106),(R Z5665 u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2672,(R (R Z6592 u31 31) u47 47),Z2672,Z2672⟩,⟨Z3635,Z7510,Z3635,Z3635⟩⟩,⟨⟨(R u86 Z903 86),Z5249,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z1961,(R (R Z5772 u106 106) u126 126),Z1961,Z1961⟩,⟨(R u117 Z2834 117),Z6869,(R u117 Z2834 117),(R u117 Z2834 117)⟩,⟨Z3829,(R Z7804 u46 46),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4334,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1165,(R (R Z5406 u90 90) u126 126),Z1165,Z1165⟩,⟨Z2238,Z6046,Z2238,Z2238⟩,⟨(R u124 Z3092 124),(R Z7179 u31 31),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z384,(R Z4524 u103 103),Z384,Z384⟩,⟨Z1394,(R Z5531 u93 93),Z1394,Z1394⟩,⟨(R u128 Z2488 128),(R Z6340 u47 47),(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨Z3422,(R Z7402 u31 31),Z3422,Z3422⟩⟩,⟨⟨(R u94 (R u78 Z681 78) 94),(R Z4668 u126 126),(R u94 (R u78 Z681 78) 94),(R u94 (R u78 Z681 78) 94)⟩,⟨(R Z1817 u103 103),Z5687,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u53 Z2721 53),Z6666,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3696,(R Z7603 u31 31),Z3696,Z3696⟩⟩,⟨⟨Z956,Z5285,Z956,Z956⟩,⟨(R Z2003 u47 47),Z5798,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u128 Z2899 128),(R Z6923 u31 31),(R u128 Z2899 128),(R u128 Z2899 128)⟩,⟨Z3875,(R (R Z7837 u46 46) u47 47),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4206,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1004 68),(R Z5326 u90 90),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2072,Z5834,Z2072,Z2072⟩,⟨(R u121 Z2932 121),(R Z6983 u31 31),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4381 u93 93) u106 106),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u86 Z1221 86),Z5453,(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨(R Z2320 u46 46),Z6145,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R (R Z3233 u31 31) u64 64),(R Z7235 u47 47),(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R Z4572 u106 106),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R (R Z1604 u79 79) u96 96),(R Z5559 u93 93),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨Z2576,Z6430,Z2576,Z2576⟩,⟨Z3547,(R Z7453 u31 31),Z3547,Z3547⟩⟩,⟨⟨(R u15 Z710 15),(R Z4714 u126 126),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u68 Z1863 68),(R Z5724 u103 103),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2748 117),Z6758,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3739,(R (R Z7701 u31 31) u46 46),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4272 u90 90) u103 103),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1062 117),(R (R Z5361 u90 90) u126 126),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u121 Z2128 121),(R Z5862 u126 126),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2953 57),Z7037,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u15 Z296 15),(R (R Z4413 u93 93) u126 126),(R u15 Z296 15),(R u15 Z296 15)⟩,⟨(R Z1311 u30 30),Z5477,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2347,(R Z6224 u47 47),Z2347,Z2347⟩,⟨Z3319,(R Z7280 u47 47),Z3319,Z3319⟩⟩,⟨⟨(R u4 Z554 4),Z4608,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1717,(R (R Z5582 u93 93) u126 126),Z1717,Z1717⟩,⟨Z2645,Z6510,Z2645,Z2645⟩,⟨Z3593,(R Z7475 u46 46),Z3593,Z3593⟩⟩,⟨⟨(R u65 Z840 65),(R Z5223 u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1928,(R Z5746 u103 103),Z1928,Z1928⟩,⟨(R u117 (R u86 Z2789 86) 117),(R Z6790 u47 47),(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩,⟨Z3787,(R (R Z7783 u31 31) u46 46),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4300 u90 90),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1135,(R (R Z5388 u90 90) u126 126),Z1135,Z1135⟩,⟨Z2217,(R Z5994 u31 31),Z2217,Z2217⟩,⟨(R u121 Z3037 121),(R Z7119 u31 31),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4506 u126 126),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1375,Z5502,Z1375,Z1375⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6294,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3375,(R Z7365 u31 31),Z3375,Z3375⟩⟩,⟨⟨(R u68 Z590 68),Z4645,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1773,(R (R Z5670 u106 106) u126 126),Z1773,Z1773⟩,⟨(R Z2690 u60 60),Z6610,(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3649,(R (R Z7535 u31 31) u46 46),Z3649,Z3649⟩⟩,⟨⟨Z926,(R Z5260 u103 103),Z926,Z926⟩,⟨Z1968,(R (R Z5777 u106 106) u126 126),Z1968,Z1968⟩,⟨(R u117 Z2847 117),(R Z6892 u31 31),(R u117 Z2847 117),(R u117 Z2847 117)⟩,⟨Z3833,(R (R Z7812 u46 46) u47 47),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4344,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1175,(R Z5411 u90 90),Z1175,Z1175⟩,⟨Z2242,Z6070,Z2242,Z2242⟩,⟨(R u124 Z3098 124),(R Z7184 u46 46),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4536 u103 103),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u32 Z1405 32),(R (R Z5537 u93 93) u103 103),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R u128 Z2492 128),Z6358,(R u128 Z2492 128),(R u128 Z2492 128)⟩,⟨Z3460,Z7412,Z3460,Z3460⟩⟩,⟨⟨(R u94 (R u78 Z686 78) 94),Z4678,(R u94 (R u78 Z686 78) 94),(R u94 (R u78 Z686 78) 94)⟩,⟨(R u4 Z1827 4),Z5692,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2726 53),Z6682,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3713,(R Z7620 u47 47),Z3713,Z3713⟩⟩,⟨⟨Z966,Z5293,Z966,Z966⟩,⟨Z2034,(R Z5805 u126 126),Z2034,Z2034⟩,⟨Z2904,(R Z6928 u46 46),Z2904,Z2904⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4228,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1012 68),(R (R Z5332 u90 90) u93 93),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z2080 u103 103),(R Z5841 u126 126),(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R u121 Z2936 121),(R (R Z7005 u31 31) u46 46),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z228,(R Z4386 u93 93),Z228,Z228⟩,⟨(R u57 Z1239 57),(R Z5458 u103 103),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2325,(R Z6158 u47 47),Z2325,Z2325⟩,⟨(R u128 Z3244 128),(R Z7259 u31 31),(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨(R u15 Z512 15),(R (R Z4581 u106 106) u126 126),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),(R (R Z5564 u93 93) u126 126),(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64)⟩,⟨Z2585,Z6450,Z2585,Z2585⟩,⟨Z3566,(R (R Z7457 u31 31) u46 46),Z3566,Z3566⟩⟩,⟨⟨(R (R (R u15 Z730 15) u31 31) u47 47),(R Z4729 u126 126),(R (R (R u15 Z730 15) u31 31) u47 47),(R (R (R u15 Z730 15) u31 31) u47 47)⟩,⟨(R u53 Z1874 53),(R Z5728 u103 103),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2753,Z6765,Z2753,Z2753⟩,⟨Z3759,(R Z7708 u46 46),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4276 u90 90) u106 106),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u94 (R u86 Z1110 86) 94),(R (R Z5366 u90 90) u103 103),(R u94 (R u86 Z1110 86) 94),(R u94 (R u86 Z1110 86) 94)⟩,⟨Z2156,(R Z5871 u126 126),Z2156,Z2156⟩,⟨(R u124 (R u121 Z2974 121) 124),Z7053,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R Z4418 u93 93),(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨Z1343,Z5482,Z1343,Z1343⟩,⟨(R u78 Z2389 78),Z6242,(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨Z3331,Z7294,Z3331,Z3331⟩⟩,⟨⟨(R u4 Z561 4),Z4620,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1734,(R Z5654 u103 103),Z1734,Z1734⟩,⟨Z2661,(R Z6519 u46 46),Z2661,Z2661⟩,⟨Z3613,(R Z7480 u47 47),Z3613,Z3613⟩⟩,⟨⟨Z859,(R Z5227 u93 93),Z859,Z859⟩,⟨Z1947,(R (R Z5759 u106 106) u126 126),Z1947,Z1947⟩,⟨(R u53 Z2810 53),(R Z6826 u47 47),(R u53 Z2810 53),(R u53 Z2810 53)⟩,⟨Z3800,(R (R (R Z7791 u31 31) u46 46) u47 47),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4309 u90 90),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R Z1153 u31 31),(R Z5392 u90 90),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2224,Z6010,Z2224,Z2224⟩,⟨(R u121 Z3041 121),(R Z7143 u31 31),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u68 Z366 68),Z4510,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1381,(R (R Z5521 u93 93) u103 103),Z1381,Z1381⟩,⟨(R (R Z2479 u47 47) u64 64),(R Z6314 u31 31),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3382,Z7377,Z3382,Z3382⟩⟩,⟨⟨(R u15 Z612 15),Z4652,(R u15 Z612 15),(R u15 Z612 15)⟩,⟨Z1782,Z5675,Z1782,Z1782⟩,⟨(R u124 Z2694 124),Z6630,(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3675,(R Z7554 u47 47),Z3675,Z3675⟩⟩,⟨⟨Z940,(R Z5267 u103 103),Z940,Z940⟩,⟨Z1974,(R (R Z5784 u106 106) u126 126),Z1974,Z1974⟩,⟨(R Z2881 u64 64),(R Z6908 u31 31),(R Z2881 u64 64),(R Z2881 u64 64)⟩,⟨Z3840,Z7821,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4361 u126 126),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1179,(R (R Z5420 u93 93) u103 103),Z1179,Z1179⟩,⟨Z2264,(R Z6086 u46 46),Z2264,Z2264⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7191,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4546 u103 103) u126 126),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u124 Z1430 124),(R (R Z5542 u93 93) u106 106),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R u128 Z2497 128),Z6377,(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3488,Z7423,Z3488,Z3488⟩⟩,⟨⟨(R u94 (R u78 Z690 78) 94),(R Z4688 u126 126),(R u94 (R u78 Z690 78) 94),(R u94 (R u78 Z690 78) 94)⟩,⟨(R u4 Z1834 4),(R Z5700 u126 126),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2735 53),(R Z6694 u46 46),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3719,Z7641,Z3719,Z3719⟩⟩,⟨⟨(R u4 Z973 4),(R Z5301 u126 126),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2040,(R Z5812 u126 126),Z2040,Z2040⟩,⟨(R u57 Z2916 57),(R Z6937 u31 31),(R u57 Z2916 57),(R u57 Z2916 57)⟩,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3970,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u4 Z984 4),(R Z5312 u126 126),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2053,(R Z5821 u126 126),Z2053,Z2053⟩,⟨(R u57 Z2922 57),Z6944,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u1 Z181 1),Z4366,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u32 Z1200 32),(R Z5443 u103 103),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u124 Z2276 124),Z6114,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7198 u46 46),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4558 u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1472 u30 30),(R (R (R Z5549 u93 93) u106 106) u126 126),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6402,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3500,Z7432,Z3500,Z3500⟩⟩,⟨⟨(R u94 (R u78 Z695 78) 94),Z4696,(R u94 (R u78 Z695 78) 94),(R u94 (R u78 Z695 78) 94)⟩,⟨(R u68 Z1851 68),(R (R Z5710 u103 103) u106 106),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2740 117),Z6733,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3727,Z7661,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4246 u126 126),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u53 Z1036 53),(R (R Z5352 u90 90) u103 103),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u57 Z2089 57),(R Z5848 u126 126),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2942 121),(R Z7019 u47 47),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u78 Z263 78),(R Z4393 u93 93),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u57 Z1254 57),(R Z5466 u106 106),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2334,(R Z6198 u31 31),Z2334,Z2334⟩,⟨Z3263,Z7267,Z3263,Z3263⟩⟩,⟨⟨(R Z541 u79 79),(R Z4587 u106 106),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u65 Z1692 65),(R (R Z5570 u93 93) u126 126),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2610,Z6474,Z2610,Z2610⟩,⟨Z3575,(R Z7464 u46 46),Z3575,Z3575⟩⟩,⟨⟨(R u32 Z777 32),(R (R Z5194 u90 90) u93 93),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u117 Z1903 117),(R Z5734 u103 103),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2759 53),(R Z6776 u47 47),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3775,(R Z7724 u47 47),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4288 u90 90),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u94 (R u86 Z1119 86) 94),(R (R Z5372 u90 90) u103 103),(R u94 (R u86 Z1119 86) 94),(R u94 (R u86 Z1119 86) 94)⟩,⟨Z2189,Z5962,Z2189,Z2189⟩,⟨(R u57 Z3014 57),Z7077,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u4 Z339 4),Z4479,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1367 u31 31),Z5490,(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨(R (R Z2449 u79 79) u103 103),Z6266,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨Z3352,(R Z7303 u46 46),Z3352,Z3352⟩⟩,⟨⟨(R u68 Z577 68),Z4634,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1761,(R (R Z5661 u103 103) u126 126),Z1761,Z1761⟩,⟨Z2667,(R Z6578 u31 31),Z2667,Z2667⟩,⟨Z3618,Z7499,Z3618,Z3618⟩⟩,⟨⟨(R Z887 u22 22),(R Z5234 u93 93),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1952,(R Z5767 u106 106),Z1952,Z1952⟩,⟨(R u53 Z2821 53),(R Z6859 u46 46),(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨Z3826,(R Z7800 u47 47),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4326 u103 103),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1161,(R Z5399 u90 90),Z1161,Z1161⟩,⟨Z2234,Z6034,Z2234,Z2234⟩,⟨(R u128 (R u124 Z3089 124) 128),(R Z7160 u47 47),(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4518 u103 103),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1391,(R Z5527 u93 93),Z1391,Z1391⟩,⟨Z2485,Z6330,Z2485,Z2485⟩,⟨Z3417,(R Z7393 u46 46),Z3417,Z3417⟩⟩,⟨⟨(R u78 Z634 78),(R Z4665 u126 126),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R Z1814 u103 103),Z5683,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u124 Z2707 124),Z6654,(R u124 Z2707 124),(R u124 Z2707 124)⟩,⟨Z3684,(R Z7585 u47 47),Z3684,Z3684⟩⟩,⟨⟨Z950,Z5277,Z950,Z950⟩,⟨Z2000,(R Z5794 u126 126),Z2000,Z2000⟩,⟨(R u128 Z2893 128),Z6917,(R u128 Z2893 128),(R u128 Z2893 128)⟩,⟨Z3868,(R Z7833 u46 46),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4196,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z990 4),(R Z5320 u90 90),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2068,(R Z5830 u126 126),Z2068,Z2068⟩,⟨(R u57 Z2929 57),(R Z6973 u31 31),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4376 u93 93),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u86 Z1211 86),Z5448,(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨(R (R Z2316 u46 46) u47 47),(R Z6134 u31 31),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨(R (R (R Z3184 u30 30) u46 46) u64 64),(R Z7224 u47 47),(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64)⟩⟩,⟨⟨Z456,(R Z4566 u106 106),Z456,Z456⟩,⟨(R (R Z1601 u93 93) u96 96),(R Z5555 u93 93),(R (R Z1601 u93 93) u96 96),(R (R Z1601 u93 93) u96 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6422,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3540,(R Z7440 u46 46),Z3540,Z3540⟩⟩,⟨⟨(R u78 Z700 78),Z4706,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u68 Z1859 68),(R Z5718 u103 103),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2744 117),Z6748,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3735,(R (R Z7682 u46 46) u47 47),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4252,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R Z5357 u90 90),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R u121 Z2123 121),(R Z5855 u126 126),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2946,(R Z7028 u47 47),Z2946,Z2946⟩⟩,⟨⟨Z281,(R Z4405 u93 93),Z281,Z281⟩,⟨Z1290,(R Z5472 u106 106),Z1290,Z1290⟩,⟨Z2344,Z6213,Z2344,Z2344⟩,⟨(R u128 (R u124 Z3307 124) 128),(R Z7275 u47 47),(R u128 (R u124 Z3307 124) 128),(R u128 (R u124 Z3307 124) 128)⟩⟩,⟨⟨Z546,Z4596,Z546,Z546⟩,⟨(R u65 Z1703 65),(R Z5577 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2634,Z6502,Z2634,Z2634⟩,⟨Z3587,(R Z7471 u47 47),Z3587,Z3587⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R Z5207 u90 90),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R u117 Z1917 117),(R (R Z5741 u103 103) u126 126),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 (R u86 Z2783 86) 117),Z6782,(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩,⟨Z3782,(R (R Z7773 u31 31) u47 47),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4296 u90 90),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1129,(R (R (R Z5380 u90 90) u106 106) u126 126),Z1129,Z1129⟩,⟨(R Z2212 u47 47),Z5978,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u124 (R u121 Z3028 121) 124),Z7087,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u4 Z346 4),Z4498,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1372,(R Z5497 u126 126),Z1372,Z1372⟩,⟨(R (R Z2453 u79 79) u103 103),(R Z6282 u47 47),(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨Z3359,(R Z7339 u46 46),Z3359,Z3359⟩⟩,⟨⟨(R u68 Z586 68),(R Z4642 u126 126),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1765,(R Z5666 u106 106),Z1765,Z1765⟩,⟨Z2673,(R Z6594 u31 31),Z2673,Z2673⟩,⟨Z3637,Z7514,Z3637,Z3637⟩⟩,⟨⟨(R Z914 u90 90),Z5251,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1962,(R Z5773 u106 106),Z1962,Z1962⟩,⟨(R u117 Z2836 117),(R (R Z6878 u46 46) u47 47),(R u117 Z2836 117),(R u117 Z2836 117)⟩,⟨Z3830,(R Z7805 u47 47),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4338,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1169,(R Z5407 u90 90),Z1169,Z1169⟩,⟨Z2239,Z6050,Z2239,Z2239⟩,⟨(R u128 (R u124 Z3095 124) 128),Z7180,(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩,⟨⟨Z387,(R Z4526 u103 103),Z387,Z387⟩,⟨(R u32 Z1395 32),(R (R (R Z5532 u93 93) u103 103) u106 106),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2489,Z6342,Z2489,Z2489⟩,⟨Z3424,Z7403,Z3424,Z3424⟩⟩,⟨⟨(R u78 Z682 78),Z4669,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1818,Z5688,Z1818,Z1818⟩,⟨(R u53 Z2722 53),(R Z6673 u46 46),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3707,Z7606,Z3707,Z3707⟩⟩,⟨⟨Z958,(R Z5290 u126 126),Z958,Z958⟩,⟨Z2030,(R Z5800 u126 126),Z2030,Z2030⟩,⟨(R u128 Z2900 128),Z6924,(R u128 Z2900 128),(R u128 Z2900 128)⟩,⟨Z3876,(R Z7840 u47 47),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4210 u103 103),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1006 68),(R (R Z5328 u90 90) u93 93),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z2077 u103 103),(R Z5837 u126 126),(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u121 Z2933 121),(R Z6989 u47 47),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4382 u93 93) u106 106),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u86 Z1224 86),(R (R Z5454 u103 103) u106 106),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨(R Z2321 u47 47),Z6146,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R (R (R Z3234 u31 31) u47 47) u64 64),(R Z7239 u31 31),(R (R (R Z3234 u31 31) u47 47) u64 64),(R (R (R Z3234 u31 31) u47 47) u64 64)⟩⟩,⟨⟨Z493,(R Z4573 u106 106),Z493,Z493⟩,⟨(R u32 Z1623 32),(R Z5560 u93 93),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2581,(R Z6434 u46 46),Z2581,Z2581⟩,⟨Z3550,(R Z7454 u31 31),Z3550,Z3550⟩⟩,⟨⟨(R u15 Z716 15),(R Z4716 u126 126),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u68 Z1864 68),(R Z5725 u103 103),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2749 117),(R Z6760 u46 46),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3741,(R (R Z7702 u31 31) u47 47),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4273 u90 90) u106 106),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1065 117),(R Z5362 u90 90),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z2131 u106 106),(R Z5864 u126 126),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2954 57),Z7038,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u15 Z301 15),(R (R Z4414 u93 93) u126 126),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R Z1313 u30 30),(R Z5479 u126 126),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2376,Z6226,Z2376,Z2376⟩,⟨Z3321,(R Z7284 u47 47),Z3321,Z3321⟩⟩,⟨⟨(R u4 Z555 4),(R Z4613 u126 126),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1718,(R Z5583 u93 93),Z1718,Z1718⟩,⟨Z2649,Z6514,Z2649,Z2649⟩,⟨Z3594,(R Z7476 u47 47),Z3594,Z3594⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5224 u93 93) u103 103),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1937,(R (R Z5748 u103 103) u126 126),Z1937,Z1937⟩,⟨(R u53 Z2807 53),(R Z6814 u46 46),(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3789,(R (R Z7784 u31 31) u47 47),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4305 u90 90) u126 126),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1136,(R Z5389 u90 90),Z1136,Z1136⟩,⟨Z2219,Z5998,Z2219,Z2219⟩,⟨(R u121 Z3038 121),Z7123,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4507 u126 126),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1377,(R Z5504 u126 126),Z1377,Z1377⟩,⟨(R (R Z2476 u46 46) u47 47),Z6298,(R (R Z2476 u46 46) u47 47),(R (R Z2476 u46 46) u47 47)⟩,⟨Z3376,(R (R Z7366 u31 31) u46 46),Z3376,Z3376⟩⟩,⟨⟨(R u68 Z592 68),Z4646,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1776,(R Z5671 u106 106),Z1776,Z1776⟩,⟨(R Z2691 u60 60),(R Z6614 u46 46),(R Z2691 u60 60),(R Z2691 u60 60)⟩,⟨Z3651,(R (R Z7536 u31 31) u47 47),Z3651,Z3651⟩⟩,⟨⟨Z930,(R Z5261 u103 103),Z930,Z930⟩,⟨Z1971,(R Z5778 u106 106),Z1971,Z1971⟩,⟨Z2859,(R Z6898 u47 47),Z2859,Z2859⟩,⟨Z3835,(R Z7813 u46 46),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4350,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1176,(R (R Z5413 u90 90) u126 126),Z1176,Z1176⟩,⟨Z2243,Z6074,Z2243,Z2243⟩,⟨(R u124 Z3102 124),(R Z7185 u47 47),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4538 u103 103),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u32 Z1406 32),(R (R Z5538 u93 93) u103 103),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u128 Z2494 128),(R Z6366 u31 31),(R u128 Z2494 128),(R u128 Z2494 128)⟩,⟨Z3462,(R Z7414 u31 31),Z3462,Z3462⟩⟩,⟨⟨(R u78 Z687 78),Z4680,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u4 Z1828 4),Z5694,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2728 53),(R (R Z6690 u46 46) u47 47),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3715,(R (R Z7627 u46 46) u47 47),Z3715,Z3715⟩⟩,⟨⟨Z967,Z5294,Z967,Z967⟩,⟨Z2036,Z5806,Z2036,Z2036⟩,⟨(R u128 Z2905 128),(R Z6929 u47 47),(R u128 Z2905 128),(R u128 Z2905 128)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4230,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1013 68),(R (R Z5333 u90 90) u93 93),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z2081 u103 103),Z5842,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u121 Z2937 121),(R (R Z7006 u31 31) u47 47),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),(R Z4388 u93 93),(R (R Z249 u14 14) u22 22),(R (R Z249 u14 14) u22 22)⟩,⟨(R u57 Z1242 57),(R Z5459 u103 103),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2326,Z6162,Z2326,Z2326⟩,⟨(R u128 Z3245 128),(R Z7260 u31 31),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨Z517,(R (R Z4582 u106 106) u126 126),Z517,Z517⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),(R Z5565 u93 93),(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨Z2602,(R Z6458 u31 31),Z2602,Z2602⟩,⟨Z3569,(R (R Z7458 u31 31) u47 47),Z3569,Z3569⟩⟩,⟨⟨Z758,(R Z4730 u126 126),Z758,Z758⟩,⟨(R u53 Z1877 53),(R (R Z5730 u103 103) u126 126),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2754 53),Z6766,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3760,(R Z7715 u47 47),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4278 u90 90),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u94 (R u86 Z1113 86) 94),(R (R Z5367 u90 90) u103 103),(R u94 (R u86 Z1113 86) 94),(R u94 (R u86 Z1113 86) 94)⟩,⟨(R Z2157 u46 46),Z5923,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z3010 57),Z7070,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),(R Z4420 u93 93),(R (R Z332 u79 79) u103 103),(R (R Z332 u79 79) u103 103)⟩,⟨Z1349,Z5484,Z1349,Z1349⟩,⟨(R (R Z2395 u106 106) u126 126),Z6246,(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩,⟨Z3337,Z7295,Z3337,Z3337⟩⟩,⟨⟨(R u4 Z563 4),Z4622,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1735,(R Z5655 u103 103),Z1735,Z1735⟩,⟨Z2662,(R Z6520 u46 46),Z2662,Z2662⟩,⟨Z3614,(R (R Z7483 u46 46) u47 47),Z3614,Z3614⟩⟩,⟨⟨Z864,(R Z5228 u93 93),Z864,Z864⟩,⟨(R Z1948 u46 46),(R Z5760 u106 106),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2817 53),(R Z6830 u31 31),(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3801,(R (R Z7792 u31 31) u46 46),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4310 u90 90),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R Z1154 u31 31),(R (R Z5395 u90 90) u126 126),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z2226,(R Z6014 u46 46),Z2226,Z2226⟩,⟨(R u128 (R u124 Z3083 124) 128),Z7146,(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨(R u68 Z367 68),Z4511,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1384,(R (R Z5522 u93 93) u106 106),Z1384,Z1384⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6316 u31 31),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3384,Z7383,Z3384,Z3384⟩⟩,⟨⟨(R u15 Z613 15),Z4654,(R u15 Z613 15),(R u15 Z613 15)⟩,⟨Z1787,Z5676,Z1787,Z1787⟩,⟨(R u124 Z2697 124),Z6634,(R u124 Z2697 124),(R u124 Z2697 124)⟩,⟨Z3677,(R Z7562 u46 46),Z3677,Z3677⟩⟩,⟨⟨Z941,(R Z5270 u106 106),Z941,Z941⟩,⟨Z1975,(R Z5785 u106 106),Z1975,Z1975⟩,⟨(R Z2883 u64 64),Z6910,(R Z2883 u64 64),(R Z2883 u64 64)⟩,⟨Z3841,(R Z7824 u47 47),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4362 u126 126),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1180,(R Z5424 u93 93),Z1180,Z1180⟩,⟨(R Z2266 u60 60),(R Z6090 u47 47),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7193 u31 31),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4548 u103 103) u126 126),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1441 u90 90) u96 96),(R (R Z5543 u93 93) u106 106),(R (R Z1441 u90 90) u96 96),(R (R Z1441 u90 90) u96 96)⟩,⟨Z2498,Z6378,Z2498,Z2498⟩,⟨Z3489,(R Z7425 u31 31),Z3489,Z3489⟩⟩,⟨⟨(R u78 Z691 78),Z4690,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u4 Z1836 4),Z5701,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2736 53),(R Z6702 u47 47),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3721,(R Z7654 u31 31),Z3721,Z3721⟩⟩,⟨⟨(R u4 Z976 4),Z5302,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2042,Z5813,Z2042,Z2042⟩,⟨(R u57 Z2917 57),Z6939,(R u57 Z2917 57),(R u57 Z2917 57)⟩,Z3884⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28538 ok28538)
