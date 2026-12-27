import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s28154 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3522881) (lf 127553281785876) (lf 90117)) (node (lf 10847144904496058220550) (lf 139646903238746) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1026932878649892996) (lf 8412553066105004310580) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 66528037642341) (lf 1022401787338113038) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 13624254603) (lf 3539313) (lf 7674737335355692335136) (lf 13624254603)) (node (lf 97318524477583) (lf 837768490630152220) (lf 97318524477583) (lf 97318524477583)) (node (lf 121509793800333) (lf 8412679170193105797178) (lf 121509793800333) (lf 121509793800333)) (node (lf 17114718415) (lf 1022424878559035428) (lf 17114718415) (lf 17114718415))) (node (node (lf 29139004465171) (lf 6040158213) (lf 14765506622) (lf 29139004465171)) (node (lf 9002857884217955877012) (lf 1117018059967332380) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12544182333624451366932) (lf 1035941170838716494) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16712130775) (lf 6936669403027247153164) (lf 16712130775) (lf 16712130775))) (node (node (lf 33537319477269) (lf 1026932874152804428) (lf 33537319477269) (lf 33537319477269)) (node (lf 8389107757) (lf 1135030259721961516) (lf 8389107757) (lf 8389107757)) (node (lf 8523571279) (lf 9372081014206750490710) (lf 8523571279) (lf 8523571279)) (node (lf 3211529) (lf 7010555459613533536270) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1204363) (lf 3490125) (lf 14765178902) (lf 1204363)) (node (lf 7046897705) (lf 1144039658604183652) (lf 7046897705) (lf 7046897705)) (node (lf 1646665) (lf 98963563380788) (lf 1646665) (lf 1646665)) (node (lf 909411) (lf 936830092997951508) (lf 909411) (lf 909411))) (node (node (lf 79174300680324) (lf 3391869) (lf 107763145932836) (lf 79174300680324)) (node (lf 7583703087) (lf 102262098051100) (lf 7583703087) (lf 7583703087)) (node (lf 114912858300559) (lf 9371981919621785370682) (lf 114912858300559) (lf 114912858300559)) (node (lf 974947) (lf 15235153968) (lf 974947) (lf 974947))) (node (node (lf 118207768879251) (lf 927837189676056622) (lf 1044956074325377112) (lf 118207768879251)) (node (lf 1107989974287270038) (lf 95663149137964) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 135804116066455) (lf 9371981930616901648462) (lf 135804116066455) (lf 135804116066455)) (node (lf 13872496542763149099064) (lf 96766418878476) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 270351) (lf 113258624057422) (lf 270351) (lf 270351)) (node (lf 516143) (lf 7896044228741662457902) (lf 516143) (lf 516143)) (node (lf 123709823844560) (lf 138546787516506) (lf 123709823844560) (lf 123709823844560)) (node (lf 3227927) (lf 14765113358) (lf 3227927) (lf 3227927)))) (node (node (node (lf 122887) (lf 3293529) (lf 96767358402586) (lf 122887)) (node (lf 3959808043) (lf 1144050653854679160) (lf 3959808043) (lf 3959808043)) (node (lf 14564270277) (lf 9150611980239078457396) (lf 14564270277) (lf 14564270277)) (node (lf 2056395) (lf 1044959918186889238) (lf 2056395) (lf 2056395))) (node (node (lf 2214731791) (lf 95666571690012) (lf 107763951239216) (lf 2214731791)) (node (lf 1482931) (lf 113257214492700) (lf 1482931) (lf 1482931)) (node (lf 62127843418185) (lf 1008918473160212556) (lf 62127843418185) (lf 62127843418185)) (node (lf 1859795) (lf 1022431477910601798) (lf 1859795) (lf 1859795))) (node (node (lf 12416393367) (lf 98961684070405) (lf 12416393367) (lf 12416393367)) (node (lf 136901614280857) (lf 1008908577555300396) (lf 136901614280857) (lf 136901614280857)) (node (lf 123709622509769) (lf 136347495645268) (lf 123709622509769) (lf 123709622509769)) (node (lf 2072827) (lf 5903624714399380570126) (lf 2072827) (lf 2072827))) (node (node (lf 6509830173) (lf 136348368306260) (lf 6509830173) (lf 6509830173)) (node (lf 4094107681) (lf 9150512897748741242926) (lf 4094107681) (lf 4094107681)) (node (lf 107598678076773038304280644) (lf 1135032458745348196) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3211559) (lf 7674566191972782178324) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1384581) (lf 3408231) (lf 90170691190816) (lf 1384581)) (node (lf 90673421238059478307651596) (lf 138546786959388) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13893197963) (lf 927843783457488954) (lf 13893197963) (lf 13893197963)) (node (lf 15906676941) (lf 1022407286104293408) (lf 15906676941) (lf 15906676941))) (node (node (lf 11879587985) (lf 126452897726492) (lf 7231979464182001549372) (lf 11879587985)) (node (lf 93091568025198314593337364) (lf 117655261069340) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 941365585509941392) (lf 1144026463994773580) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16712114405) (lf 5903597691702104670220) (lf 16712114405) (lf 16712114405))) (node (node (lf 6107389979) (lf 918836587491065914) (lf 6107389979) (lf 6107389979)) (node (lf 9224227823600260169882) (lf 125351037141036) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 138553499295948) (lf 1135043453861691476) (lf 138553499295948) (lf 138553499295948)) (node (lf 2089087) (lf 84671925010446) (lf 2089087) (lf 2089087))) (node (node (lf 8338730055520019054755) (lf 1144031962157006934) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8338874188302428700867) (lf 1026916379263713326) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 65427989127207) (lf 1022399588180606988) (lf 65427989127207) (lf 65427989127207)) (node (lf 3391797) (lf 8560081965106489327636) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 548871) (lf 3227973) (lf 84672461881366) (lf 548871)) (node (lf 15503581351) (lf 1144037459580928096) (lf 15503581351) (lf 15503581351)) (node (lf 98530627489893313900199942) (lf 7600977391653600460852) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136904835915977) (lf 1022431474152505358) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 11476885643) (lf 3539315) (lf 114359947362336) (lf 11476885643)) (node (lf 105015105904783) (lf 1008905279020367900) (lf 105015105904783) (lf 105015105904783)) (node (lf 8707800064226900869260) (lf 1026922976333479994) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129856716849) (lf 1022413883576811558) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 46732801155093) (lf 125351036813317) (lf 108864805060676) (lf 46732801155093)) (node (lf 12819308711) (lf 1117019159478976540) (lf 12819308711) (lf 12819308711)) (node (lf 12544308436063486509076) (lf 1144027563506221134) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2089207) (lf 6936696424625011425292) (lf 2089207) (lf 2089207))) (node (node (lf 10478020867438799962132) (lf 1117004866700378188) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 68723570810909) (lf 1117018059967332396) (lf 68723570810909) (lf 68723570810909)) (node (lf 712783) (lf 1135030259721961562) (lf 712783) (lf 712783)) (node (lf 3326217) (lf 6936804512115580141582) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597587) (lf 3244369) (lf 6936696432321592819738) (lf 1597587)) (node (lf 15637749927) (lf 126452763590758) (lf 15637749927) (lf 15637749927)) (node (lf 7047028807) (lf 9371909858729212428340) (lf 7047028807) (lf 7047028807)) (node (lf 614443) (lf 1044959918052671508) (lf 614443) (lf 614443))) (node (node (lf 1171471) (lf 3506557) (lf 96768163708966) (lf 1171471)) (node (lf 7583703057) (lf 927853678659469340) (lf 7583703057) (lf 7583703057)) (node (lf 131405532684431) (lf 927853679062138956) (lf 131405532684431) (lf 131405532684431)) (node (lf 811059) (lf 1022431476971077688) (lf 811059) (lf 811059))) (node (node (lf 1253401) (lf 95666437832750) (lf 1253401) (lf 1253401)) (node (lf 1515577) (lf 1026916379263352876) (lf 1515577) (lf 1515577)) (node (lf 9076770979996205891734) (lf 9298276019115222040654) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 136905641107641) (lf 990895281510252556) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 221207) (lf 1144027563506122759) (lf 221207) (lf 221207)) (node (lf 69823216705583) (lf 9371783754641110941742) (lf 69823216705583) (lf 69823216705583)) (node (lf 123709555343520) (lf 1144052852273938522) (lf 123709555343520) (lf 123709555343520)) (node (lf 3391773) (lf 82473304375316) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1171591) (lf 3473755) (lf 990895282449776666) (lf 1171591)) (node (lf 12550791339) (lf 95660598984732) (lf 12550791339) (lf 12550791339)) (node (lf 15638143177) (lf 9150620987438333214772) (lf 15638143177) (lf 15638143177)) (node (lf 1941613) (lf 1022408385213284378) (lf 1941613) (lf 1941613))) (node (node (lf 3288473613) (lf 102263507337244) (lf 990910677089189936) (lf 3288473613)) (node (lf 1466531) (lf 6040485916) (lf 1466531) (lf 1466531)) (node (lf 101553310987325458780586000) (lf 8412724216084984234060) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2007157) (lf 16845946950) (lf 2007157) (lf 2007157))) (node (node (lf 14563877013) (lf 98964972716084) (lf 14563877013) (lf 14563877013)) (node (lf 94905178124558541550665754) (lf 1144016568389681196) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 136903762043033) (lf 1144037459110920276) (lf 136903762043033) (lf 136903762043033)) (node (lf 1711436586065756268) (lf 81373390077966) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 123156108083344) (lf 139646433132551) (lf 123156108083344) (lf 123156108083344)) (node (lf 1441185969646010400) (lf 1008901980485746734) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 107598678076771388835266596) (lf 9372081021903331885156) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3375405) (lf 87970862596116) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1646737) (lf 3359083) (lf 96767761055776) (lf 1646737)) (node (lf 26941189349415) (lf 918829986595848220) (lf 26941189349415) (lf 26941189349415)) (node (lf 44535388872717) (lf 8486430117691059191866) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523751535) (lf 1022420480244023328) (lf 8523751535) (lf 8523751535))) (node (node (lf 1812111379) (lf 138547391594524) (lf 990899682778054716) (lf 1812111379)) (node (lf 103915996995749) (lf 126450683035676) (lf 103915996995749) (lf 103915996995749)) (node (lf 1728595) (lf 113255738146894) (lf 1728595) (lf 1728595)) (node (lf 16443547829) (lf 78074720927756) (lf 16443547829) (lf 16443547829))) (node (node (lf 10403070090) (lf 1026922978548154426) (lf 10403070090) (lf 10403070090)) (node (lf 4094124061) (lf 139646433132588) (lf 4094124061) (lf 4094124061)) (node (lf 138553499295948) (lf 1035945568885227606) (lf 138553499295948) (lf 138553499295948)) (node (lf 140204511772862) (lf 7010483402019495477262) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 55528894308389) (lf 125353251864666) (lf 55528894308389) (lf 55528894308389)) (node (lf 55530505183301) (lf 1135002771931217966) (lf 55530505183301) (lf 55530505183301)) (node (lf 108203214782563297027211302) (lf 1022408384273760268) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3309881) (lf 7674692292762348781588) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 286739) (lf 3211591) (lf 96767089967126) (lf 286739)) (node (lf 3288670247) (lf 1035953267681312868) (lf 3288670247) (lf 3288670247)) (node (lf 118211393167559) (lf 9371864822732938641460) (lf 118211393167559) (lf 118211393167559)) (node (lf 1117020816129425576) (lf 15234875406) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 42333143932939) (lf 3408249) (lf 6789194542823244169252) (lf 42333143932939)) (node (lf 8781505959783715651750) (lf 1135006070465789980) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1695823) (lf 1135009369000984634) (lf 1695823) (lf 1695823)) (node (lf 111225344864161882050265136) (lf 1044959919260631078) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 83418980840614172431630340) (lf 8926396460) (lf 14765555780) (lf 83418980840614172431630340)) (node (lf 16577405079) (lf 138546787516444) (lf 16577405079) (lf 16577405079)) (node (lf 48934106488855) (lf 9371954909019137376334) (lf 48934106488855) (lf 48934106488855)) (node (lf 2039929) (lf 7674584201973245181964) (lf 2039929) (lf 2039929))) (node (node (lf 2214813719) (lf 1144026463994478599) (lf 2214813719) (lf 2214813719)) (node (lf 138551150198964) (lf 1144050653250650156) (lf 138551150198964) (lf 138551150198964)) (node (lf 6510288977) (lf 1117018059967332442) (lf 6510288977) (lf 6510288977)) (node (lf 3162383) (lf 990896381156114446) (lf 3162383) (lf 3162383)))) (node (node (node (lf 106501) (lf 3424597) (lf 8560009910810986151962) (lf 106501)) (node (lf 12416589993) (lf 1144040758250029158) (lf 12416589993) (lf 12416589993)) (node (lf 5973352521) (lf 1116991671688183860) (lf 5973352521) (lf 5973352521)) (node (lf 1941707) (lf 1022405086409916438) (lf 1941707) (lf 1941707))) (node (node (lf 113811198697611) (lf 3408255) (lf 101166881374256) (lf 113811198697611)) (node (lf 97318457376912) (lf 112157702848540) (lf 97318457376912) (lf 97318457376912)) (node (lf 1071971074416656526) (lf 8412643151291691417676) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 2007267) (lf 15235219512) (lf 2007267) (lf 2007267))) (node (node (lf 2214797333) (lf 1116988374025961518) (lf 2214797333) (lf 2214797333)) (node (lf 8120639513) (lf 98961684070444) (lf 8120639513) (lf 8120639513)) (node (lf 66526426882133) (lf 1008923970718318676) (lf 66526426882133) (lf 66526426882133)) (node (lf 1121531563521802424) (lf 104463000387596) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 4228046863) (lf 8926216276) (lf 4228046863) (lf 4228046863)) (node (lf 140200551866543) (lf 918829989012013102) (lf 140200551866543) (lf 140200551866543)) (node (lf 811075) (lf 1035951067114553440) (lf 811075) (lf 811075)) (node (lf 3522845) (lf 6936669407425293664276) (lf 3522845) (lf 3522845)))) (node (node (node (lf 598057) (lf 3514795) (lf 990896381961420826) (lf 598057)) (node (lf 26941055131685) (lf 113254932512796) (lf 26941055131685) (lf 26941055131685)) (node (lf 6107553867) (lf 1144013269855240244) (lf 6107553867) (lf 6107553867)) (node (lf 7584194605) (lf 1022421579353014298) (lf 7584194605) (lf 7584194605))) (node (node (lf 5436219409) (lf 5637373959) (lf 127555160834096) (lf 5436219409)) (node (lf 1482805) (lf 7516880924) (lf 1482805) (lf 1482805)) (node (lf 114912858317001) (lf 8486529206778466173004) (lf 114912858317001) (lf 114912858317001)) (node (lf 8121131061) (lf 15235416144) (lf 8121131061) (lf 8121131061))) (node (node (lf 1269787) (lf 98963563118597) (lf 1269787) (lf 1269787)) (node (lf 105016045559987) (lf 1144026463994478636) (lf 105016045559987) (lf 105016045559987)) (node (lf 1008925627905540248) (lf 1135032458745249876) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 14020088513050675347516) (lf 7305586271203111387150) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 123156108083344) (lf 117656804606038) (lf 123156108083344) (lf 123156108083344)) (node (lf 1597507) (lf 1116988373153251374) (lf 1597507) (lf 1597507)) (node (lf 128108474179749) (lf 9372063008604333998182) (lf 128108474179749) (lf 128108474179749)) (node (lf 3522861) (lf 990882087907393556) (lf 3522861) (lf 3522861)))) (node (node (node (lf 7379454317793767374980) (lf 3539307) (lf 990895282852429856) (lf 7379454317793767374980)) (node (lf 34637904994319) (lf 95663551791132) (lf 34637904994319) (lf 34637904994319)) (node (lf 121510062301387) (lf 9371873833230728282170) (lf 121510062301387) (lf 121510062301387)) (node (lf 7449927759) (lf 1022435873407041568) (lf 7449927759) (lf 7449927759))) (node (node (lf 14161191059) (lf 98959536521221) (lf 108864268189756) (lf 14161191059)) (node (lf 101716973625493) (lf 139646433181724) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430134467) (lf 963883575995449422) (lf 14430134467) (lf 14430134467)) (node (lf 8121147495) (lf 6936642381429482881036) (lf 8121147495) (lf 8121147495))) (node (node (lf 102264984453258) (lf 1135009369605242938) (lf 102264984453258) (lf 102264984453258)) (node (lf 68723570860085) (lf 123151745499180) (lf 68723570860085) (lf 68723570860085)) (node (lf 794715) (lf 1144031961552732246) (lf 794715) (lf 794715)) (node (lf 3227907) (lf 6493992582353198022670) (lf 3227907) (lf 3227907))) (node (node (lf 810740302977712260) (lf 7516930053) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 97926681079912863791333380) (lf 9371954891426951331886) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9076870068535266394278) (lf 1022425976460066828) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3473723) (lf 990896381558767636) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1335429) (lf 3195211) (lf 103364159832086) (lf 1335429)) (node (lf 3825541157) (lf 1117018060839911524) (lf 3825541157) (lf 3825541157)) (node (lf 8486430125394151096454) (lf 9150512901047276126260) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1117020815994978472) (lf 1022413882368851988) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 80999653353768227677749252) (lf 3506553) (lf 8560081973902582349860) (lf 80999653353768227677749252)) (node (lf 8781505959233624260750) (lf 963872580610506780) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 44535523106831) (lf 1008908578629353530) (lf 44535523106831) (lf 44535523106831)) (node (lf 1007733) (lf 936845487771353136) (lf 1007733) (lf 1007733))) (node (node (lf 98966046916740) (lf 139646903238700) (lf 127556637229126) (lf 98966046916740)) (node (lf 16577454231) (lf 1144052852273938460) (lf 16577454231) (lf 16577454231)) (node (lf 135804250415303) (lf 9298185947122674466894) (lf 135804250415303) (lf 135804250415303)) (node (lf 13872496543863466164312) (lf 7231916387398939181068) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 2214780943) (lf 113258623877198) (lf 2214780943) (lf 2214780943)) (node (lf 1564735) (lf 8264952088618760306734) (lf 1564735) (lf 1564735)) (node (lf 123709890961617) (lf 1117019159478976602) (lf 123709890961617) (lf 123709890961617)) (node (lf 3227925) (lf 107761669537806) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1155205) (lf 3178841) (lf 6936768489915630878746) (lf 1155205)) (node (lf 3154485291) (lf 139647037456496) (lf 3154485291) (lf 3154485291)) (node (lf 14027399367) (lf 9298167918430513791028) (lf 14027399367) (lf 14027399367)) (node (lf 1958091) (lf 1022425977131155478) (lf 1958091) (lf 1958091))) (node (node (lf 927837190414786694) (lf 95666437472263) (lf 103365904662576) (lf 927837190414786694)) (node (lf 3959857203) (lf 113255738097692) (lf 3959857203) (lf 3959857203)) (node (lf 53331750412365) (lf 1117004865827668044) (lf 53331750412365) (lf 53331750412365)) (node (lf 2023635) (lf 936853182742134846) (lf 2023635) (lf 2023635))) (node (node (lf 5972959257) (lf 837768495663366196) (lf 5972959257) (lf 5972959257)) (node (lf 16711622837) (lf 1116991671687872556) (lf 16711622837) (lf 16711622837)) (node (lf 103971162662587912732344344) (lf 123151745499220) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1024123) (lf 118756651761676) (lf 1024123) (lf 1024123))) (node (node (lf 10551816850932691550222) (lf 126452763508820) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 4228325425) (lf 927837186790375470) (lf 4228325425) (lf 4228325425)) (node (lf 1859779) (lf 9372063005305799114848) (lf 1859779) (lf 1859779)) (node (lf 3195173) (lf 84672327663636) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1384583) (lf 3457381) (lf 118757591285786) (lf 1384583)) (node (lf 26941055082509) (lf 125351036813340) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893214411) (lf 918836584605384762) (lf 13893214411) (lf 13893214411)) (node (lf 8389501005) (lf 124809334964250) (lf 8389501005) (lf 8389501005))) (node (node (lf 14026940559) (lf 123154362794012) (lf 107764488110136) (lf 14026940559)) (node (lf 31339638464533) (lf 117653784674332) (lf 31339638464533) (lf 31339638464533)) (node (lf 123709085556937) (lf 1035940071998275660) (lf 123709085556937) (lf 123709085556937)) (node (lf 7852564565) (lf 1859804) (lf 7852564565) (lf 7852564565))) (node (node (lf 3959644179) (lf 1144013269854748677) (lf 3959644179) (lf 3959644179)) (node (lf 105015911276699) (lf 1144027563506122796) (lf 105015911276699) (lf 105015911276699)) (node (lf 1117015867454455960) (lf 1144040757645852756) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 1139548161054703804) (lf 6936669404126758780942) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 2886000675) (lf 1117010363385823237) (lf 2886000675) (lf 2886000675)) (node (lf 13624713411) (lf 8412679163596036030510) (lf 13624713411) (lf 13624713411)) (node (lf 8707908163813707907236) (lf 1144052852273938544) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3522863) (lf 6936768486617095995412) (lf 3522863) (lf 3522863)))) (node (node (node (lf 2885787659) (lf 3441009) (lf 104464342564896) (lf 2885787659)) (node (lf 97318524510375) (lf 95665028186140) (lf 97318524510375) (lf 97318524510375)) (node (lf 114912724033677) (lf 1135009369000935482) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449731119) (lf 16845635616) (lf 7449731119) (lf 7449731119))) (node (node (lf 12013756563) (lf 112155286667269) (lf 127555966140476) (lf 12013756563)) (node (lf 6936804533563976614036) (lf 1135030259721961500) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48933972369429) (lf 963883577471844430) (lf 48933972369429) (lf 48933972369429)) (node (lf 7986798679) (lf 81373255860236) (lf 7986798679) (lf 7986798679))) (node (node (lf 15944730714125) (lf 112159112200268) (lf 15944730714125) (lf 15944730714125)) (node (lf 4094074925) (lf 136347495645228) (lf 4094074925) (lf 4094074925)) (node (lf 1040481) (lf 9371981935014948159574) (lf 1040481) (lf 1040481)) (node (lf 3514795) (lf 7305658328797149446158) (lf 3514795) (lf 3514795))) (node (node (lf 1026919682362613892) (lf 136348368306266) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 918844288368394372) (lf 1144009971320356910) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 66527500755045) (lf 1044959917515800588) (lf 66527500755045) (lf 66527500755045)) (node (lf 3375425) (lf 114359142055956) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 90119) (lf 3547567) (lf 6936669408524805292054) (lf 90119)) (node (lf 10847144907794660253702) (lf 139646433181703) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1630279) (lf 837768494254080052) (lf 1630279) (lf 1630279)) (node (lf 66527500738601) (lf 1022405085873045518) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 10403045515) (lf 3359091) (lf 8560181050895361425440) (lf 10403045515)) (node (lf 105015240155279) (lf 918833285130780700) (lf 105015240155279) (lf 105015240155279)) (node (lf 130306960629901) (lf 8486466146488078221370) (lf 130306960629901) (lf 130306960629901)) (node (lf 17114718383) (lf 936838889090973732) (lf 17114718383) (lf 17114718383))) (node (node (lf 46732801122323) (lf 8926216236) (lf 127556100358206) (lf 46732801122323)) (node (lf 9002857885867424645268) (lf 1135032458745249820) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12544308436063486623764) (lf 113257214591054) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2040055) (lf 990876589812301836) (lf 2040055) (lf 2040055))) (node (node (lf 33537319477261) (lf 112157702848517) (lf 33537319477261) (lf 33537319477261)) (node (lf 8389107741) (lf 1144037459110920236) (lf 8389107741) (lf 8389107741)) (node (lf 745551) (lf 1026943867054456922) (lf 745551) (lf 745551)) (node (lf 3227913) (lf 7674638246268285353998) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1335435) (lf 3539277) (lf 127553416003606) (lf 1335435)) (node (lf 11342766245) (lf 1144039658134208519) (lf 11342766245) (lf 11342766245)) (node (lf 4899528773) (lf 1116991671688134708) (lf 4899528773) (lf 4899528773)) (node (lf 909387) (lf 1022431474555158548) (lf 909387) (lf 909387))) (node (node (lf 918813498284261508) (lf 3416479) (lf 14765293604) (lf 918813498284261508)) (node (lf 3288702993) (lf 1116994970222805020) (lf 3288702993) (lf 3288702993)) (node (lf 114912858267791) (lf 1135009369001164858) (lf 114912858267791) (lf 114912858267791)) (node (lf 974931) (lf 16845766704) (lf 974931) (lf 974931))) (node (node (lf 14429659287) (lf 927837185984806919) (lf 14765719640) (lf 14429659287)) (node (lf 1107986675349635222) (lf 963865983540641836) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1108004270019068102) (lf 1117005965339525198) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 136905775456473) (lf 7674674273965792755724) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 516129) (lf 1135020364117164037) (lf 516129) (lf 516129)) (node (lf 8523341871) (lf 837765194242801710) (lf 8523341871) (lf 8523341871)) (node (lf 1013430876934635680) (lf 139646433362010) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3277079) (lf 127552879132686) (lf 3277079) (lf 3277079)))) (node (node (node (lf 188423) (lf 3359067) (lf 6936804518712649908250) (lf 188423)) (node (lf 3959775267) (lf 1144052852273938437) (lf 3959775267) (lf 3959775267)) (node (lf 15638012101) (lf 9298185932829023305780) (lf 15638012101) (lf 15638012101)) (node (lf 2056363) (lf 1022405086678351898) (lf 2056363) (lf 2056363))) (node (node (lf 3288473615) (lf 98964972404764) (lf 108863462883376) (lf 3288473615)) (node (lf 12550840499) (lf 1117005965339246620) (lf 12550840499) (lf 12550840499)) (node (lf 62128917192781) (lf 1026932871938129996) (lf 62128917192781) (lf 62128917192781)) (node (lf 1859763) (lf 1022435875957178438) (lf 1859763) (lf 1859763))) (node (node (lf 14563877015) (lf 98964972666932) (lf 14563877015) (lf 14563877015)) (node (lf 1116994424494424216) (lf 1026922976333217836) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 136904298930391) (lf 138546787336276) (lf 136904298930391) (lf 136904298930391)) (node (lf 2089211) (lf 6493920524759159963662) (lf 2089211) (lf 2089211))) (node (node (lf 794657) (lf 136347495596039) (lf 794657) (lf 794657)) (node (lf 4094042145) (lf 9371873826633658515502) (lf 4094042145) (lf 4094042145)) (node (lf 107598678076773038304280612) (lf 1144039658134306916) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3227943) (lf 7969714097152671875092) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1646725) (lf 3424615) (lf 6936768493214165762080) (lf 1646725)) (node (lf 90673421238057828838834188) (lf 139646432804892) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1679437) (lf 927843783860142138) (lf 1679437) (lf 1679437)) (node (lf 16980484301) (lf 1022408385615937568) (lf 16980484301) (lf 16980484301))) (node (node (lf 14027071633) (lf 7516422149) (lf 990896384243122236) (lf 14027071633)) (node (lf 93091568025196665124454420) (lf 1144031961552699420) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1008921229322190992) (lf 9372062994310682837068) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 16712114357) (lf 6493893502061884063756) (lf 16712114357) (lf 16712114357))) (node (node (lf 50031738707987) (lf 102260621656069) (lf 50031738707987) (lf 50031738707987)) (node (lf 1548349) (lf 7516880940) (lf 1548349) (lf 1548349)) (node (lf 15034196172) (lf 1144050653250650196) (lf 15034196172) (lf 15034196172)) (node (lf 14093884496544902529086) (lf 6493974567954688507918) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1351717) (lf 123154228576346) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 1035923578652672046) (lf 1613893) (lf 1613893)) (node (lf 57731273252903) (lf 1022401787203895308) (lf 57731273252903) (lf 57731273252903)) (node (lf 3424565) (lf 96766955749396) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 155659) (lf 3260741) (lf 6789122477532624715798) (lf 155659)) (node (lf 8486285992611741450374) (lf 1144037459715145824) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 98531217785703672605851654) (lf 918833286070501428) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136904835915945) (lf 1022435872199081998) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 13624369291) (lf 3252619) (lf 118757993938976) (lf 13624369291)) (node (lf 105015105872015) (lf 1026919677798285340) (lf 105015105872015) (lf 105015105872015)) (node (lf 8707854109071898132620) (lf 1035930175722438714) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129454063665) (lf 1022421580158320678) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 46732801187861) (lf 125353251864620) (lf 114362363281476) (lf 46732801187861)) (node (lf 12819308695) (lf 1135033558256893980) (lf 12819308695) (lf 12819308695)) (node (lf 1761367) (lf 8412724217184495861838) (lf 1761367) (lf 1761367)) (node (lf 16577781975) (lf 990879888347234316) (lf 16577781975) (lf 16577781975))) (node (node (lf 10478020867438799962124) (lf 1135019265209892940) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 68723570745373) (lf 1144039658134208556) (lf 68723570745373) (lf 68723570745373)) (node (lf 1040471) (lf 1144037459110920282) (lf 1040471) (lf 1040471)) (node (lf 3178765) (lf 101164599672846) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597603) (lf 3293521) (lf 7010483408616565243930) (lf 1597603)) (node (lf 11879653541) (lf 1135033558256893957) (lf 11879653541) (lf 11879653541)) (node (lf 5436416069) (lf 1008905279020679220) (lf 5436416069) (lf 5436416069)) (node (lf 109412288176133264657432618) (lf 15234924564) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 5301985295) (lf 3539325) (lf 101166210285606) (lf 5301985295)) (node (lf 91882494582086001678942224) (lf 112156226453532) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1071971074416656582) (lf 7896134317226884448332) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 679987) (lf 1022435875017654328) (lf 679987) (lf 679987))) (node (node (lf 1677910037) (lf 95663551791111) (lf 1677910037) (lf 1677910037)) (node (lf 8120639541) (lf 1116988373152940076) (lf 8120639541) (lf 8120639541)) (node (lf 1108004270018969750) (lf 9372062995410194464846) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 136904835801273) (lf 103363488743436) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 4228079631) (lf 1144027564110495822) (lf 4228079631) (lf 4228079631)) (node (lf 8523341883) (lf 7600977388355065577518) (lf 8523341883) (lf 8523341883)) (node (lf 1013430876934635680) (lf 8486529217773582450784) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3440925) (lf 5903651739295679725588) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1237127) (lf 3490139) (lf 8560136011600552755226) (lf 1237127)) (node (lf 11745452171) (lf 98959536521244) (lf 11745452171) (lf 11745452171)) (node (lf 1663051) (lf 9371981916323250487348) (lf 1663051) (lf 1663051)) (node (lf 7584194661) (lf 1022413882771505178) (lf 7584194661) (lf 7584194661))) (node (node (lf 5435957261) (lf 112155286536197) (lf 118759067680816) (lf 5435957261)) (node (lf 1466515) (lf 123151745450012) (lf 1466515) (lf 1466515)) (node (lf 101553901283135817486237712) (lf 1008918474234003532) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8389599349) (lf 1022435876628267088) (lf 8389599349) (lf 8389599349))) (node (node (lf 12416458905) (lf 1026919680013271092) (lf 12416458905) (lf 12416458905)) (node (lf 94905178124558541550600218) (lf 112156226453548) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 136904298930377) (lf 1035953265466703956) (lf 136904298930377) (lf 136904298930377)) (node (lf 14020088513050675347516) (lf 6789077437138304417806) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 15033704600) (lf 139647037456468) (lf 15033704600) (lf 15033704600)) (node (lf 1441185969645944864) (lf 1026916379263664174) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 130307766132901) (lf 1135033558256975974) (lf 130307766132901) (lf 130307766132901)) (node (lf 3440941) (lf 6493992585651732906004) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1384601) (lf 3391851) (lf 6936804522011184791584) (lf 1384601)) (node (lf 26941189349391) (lf 927837185984806940) (lf 26941189349391) (lf 26941189349391)) (node (lf 12249124497688531386436) (lf 927843785336537146) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7584211023) (lf 1022424878290599968) (lf 7584211023) (lf 7584211023))) (node (node (lf 10134659219) (lf 139646903238684) (lf 107764756545596) (lf 10134659219)) (node (lf 103916265447589) (lf 7516930076) (lf 103916265447589) (lf 103916265447589)) (node (lf 5839167571) (lf 113257214541902) (lf 5839167571) (lf 5839167571)) (node (lf 1135043461982748852) (lf 5682263784414951669772) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 12483518610) (lf 102262098051077) (lf 12483518610) (lf 12483518610)) (node (lf 8389107771) (lf 117653784674348) (lf 8389107771) (lf 8389107771)) (node (lf 6510305367) (lf 117655261102166) (lf 6510305367) (lf 6510305367)) (node (lf 140204511707326) (lf 7674566188674247294990) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 55528894341157) (lf 125353386082394) (lf 55528894341157) (lf 55528894341157)) (node (lf 55531042054213) (lf 1144009971320176686) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407277777063) (lf 1022413881831981068) (lf 131407277777063) (lf 131407277777063)) (node (lf 3359035) (lf 990895282047123476) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227975) (lf 7305757412386998288406) (lf 77978150488493595035746308)) (node (lf 3825541159) (lf 125351842578437) (lf 3825541159) (lf 3825541159)) (node (lf 118211393151171) (lf 927840485325258804) (lf 118211393151171) (lf 118211393151171)) (node (lf 1049465172316979368) (lf 16845488142) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 42333143965709) (lf 3424633) (lf 6936768495413189017636) (lf 42333143965709)) (node (lf 8781442908838841073806) (lf 1144013269854748700) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 44535523139655) (lf 1144016568389943354) (lf 44535523139655) (lf 44535523139655)) (node (lf 13577312605488510795824) (lf 15235072038) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 810731505810817156) (lf 136347495268357) (lf 8560226107782356140102) (lf 810731505810817156)) (node (lf 12819259543) (lf 139646433361948) (lf 12819259543) (lf 12819259543)) (node (lf 5839052823) (lf 8486529207877977800782) (lf 5839052823) (lf 5839052823)) (node (lf 66528440295481) (lf 7674593209172499939340) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 2214813711) (lf 1144026464598868044) (lf 2214813711) (lf 2214813711)) (node (lf 16912982202) (lf 7527082325669036064814) (lf 16912982202) (lf 16912982202)) (node (lf 6510288929) (lf 1135032458745249882) (lf 6510288929) (lf 6510288929)) (node (lf 3244303) (lf 104463134605326) (lf 3244303) (lf 3244303)))) (node (node (node (lf 172037) (lf 3473749) (lf 87971265249306) (lf 172037)) (node (lf 15637815465) (lf 138547391594608) (lf 15637815465) (lf 15637815465)) (node (lf 7047094345) (lf 1144013269855060020) (lf 7047094345) (lf 7047094345)) (node (lf 1941675) (lf 1022407285433204758) (lf 1941675) (lf 1941675))) (node (node (lf 783705509597364358) (lf 3441023) (lf 7010609521500759752752) (lf 783705509597364358)) (node (lf 11879694480) (lf 1144026463994478620) (lf 11879694480) (lf 11879694480)) (node (lf 1071971074416623758) (lf 927853680941187148) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 2007251) (lf 16845832248) (lf 2007251) (lf 2007251))) (node (node (lf 3825410069) (lf 1135002772535476270) (lf 3825410069) (lf 3825410069)) (node (lf 11511308765289616048152) (lf 98962086723628) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 66526963769429) (lf 117655261069396) (lf 66526963769429) (lf 66526963769429)) (node (lf 9187586568371679461560) (lf 107761535320076) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 188431) (lf 125351037140997) (lf 188431) (lf 188431)) (node (lf 17114325167) (lf 9371864819434403758126) (lf 17114325167) (lf 17114325167)) (node (lf 811043) (lf 9371981940512506298464) (lf 811043) (lf 811043)) (node (lf 3359007) (lf 7674539170375017906196) (lf 3359007) (lf 3359007)))) (node (node (node (lf 79791760605869320014184452) (lf 3375461) (lf 104463939911706) (lf 79791760605869320014184452)) (node (lf 26941055131661) (lf 5637505052) (lf 26941055131661) (lf 26941055131661)) (node (lf 5302214667) (lf 9372062981116543303732) (lf 5302214667) (lf 5302214667)) (node (lf 8389501029) (lf 1022425977399590938) (lf 8389501029) (lf 8389501029))) (node (node (lf 9731956877) (lf 6040027141) (lf 990895284463042616) (lf 9731956877)) (node (lf 31339638579221) (lf 136347495596060) (lf 31339638579221) (lf 31339638579221)) (node (lf 123709085573325) (lf 1026932872743518284) (lf 123709085573325) (lf 123709085573325)) (node (lf 8389566565) (lf 124809335472216) (lf 8389566565) (lf 8389566565))) (node (node (lf 3959660571) (lf 98964972896308) (lf 3959660571) (lf 3959660571)) (node (lf 105016045559963) (lf 113255738097708) (lf 105016045559963) (lf 105016045559963)) (node (lf 1117015867454570648) (lf 1144039658134208596) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 139104664395965) (lf 990874390923231246) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 2617548835) (lf 1008923973335646294) (lf 2617548835) (lf 2617548835)) (node (lf 4765294659) (lf 1135002771931168814) (lf 4765294659) (lf 4765294659)) (node (lf 134705543946405) (lf 9372081023002843512934) (lf 134705543946405) (lf 134705543946405)) (node (lf 3359023) (lf 6494001592850987663380) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1138699) (lf 3285391) (lf 8560136014899087638560) (lf 1138699)) (node (lf 34637770711055) (lf 1008901980485435420) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912724082829) (lf 102260621869114) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449927727) (lf 124809335013408) (lf 7449927727) (lf 7449927727))) (node (node (lf 10403111059) (lf 98964972404780) (lf 114361826410556) (lf 10403111059)) (node (lf 134702591025301) (lf 1026943867054456860) (lf 134702591025301) (lf 134702591025301)) (node (lf 14430134419) (lf 8265105228598277226574) (lf 14430134419) (lf 14430134419)) (node (lf 8121147479) (lf 7231790286609372577804) (lf 8121147479) (lf 8121147479))) (node (node (lf 18143888236565) (lf 1144016568860000314) (lf 18143888236565) (lf 18143888236565)) (node (lf 33539064438813) (lf 125351037190188) (lf 33539064438813) (lf 33539064438813)) (node (lf 8523620439) (lf 1008923971792142422) (lf 8523620439) (lf 8523620439)) (node (lf 3293443) (lf 6936714440123032567822) (lf 3293443) (lf 3293443))) (node (node (lf 1026913085091496068) (lf 8926396506) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 97926681115941660810297348) (lf 9150611976940543574062) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9076870067985174806694) (lf 1022431474018287628) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3506491) (lf 104463537258516) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1597573) (lf 3375437) (lf 990896381692985366) (lf 1597573)) (node (lf 7046766629) (lf 1117018059967332359) (lf 7046766629) (lf 7046766629)) (node (lf 8486466154191170060422) (lf 9371873829932193398836) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 909421) (lf 1022418280415428628) (lf 909421) (lf 909421))) (node (node (lf 81000833945388945089052676) (lf 3187075) (lf 96768029491236) (lf 81000833945388945089052676)) (node (lf 1450033) (lf 102260621656092) (lf 1450033) (lf 1450033)) (node (lf 5436465167) (lf 9298167921729048674362) (lf 5436465167) (lf 5436465167)) (node (lf 958563) (lf 124809335144496) (lf 958563) (lf 958563))) (node (node (lf 98966248267908) (lf 810743599364210734) (lf 118761215164496) (lf 98966248267908)) (node (lf 16577257623) (lf 810743593928343596) (lf 16577257623) (lf 16577257623)) (node (lf 119311441649815) (lf 9371972923417646891086) (lf 119311441649815) (lf 119311441649815)) (node (lf 13872496543863466164280) (lf 7674638245168773726220) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 4228128791) (lf 113255738097671) (lf 4228128791) (lf 4228128791)) (node (lf 4228341807) (lf 810743597954924590) (lf 4228341807) (lf 4228341807)) (node (lf 123709890961569) (lf 1135033558256894042) (lf 123709890961569) (lf 123709890961569)) (node (lf 3277077) (lf 108861181181966) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1220741) (lf 3211609) (lf 7231916395095520575514) (lf 1220741)) (node (lf 3020251171) (lf 1135043453861691397) (lf 3020251171) (lf 3020251171)) (node (lf 14564270279) (lf 9371954894725486215220) (lf 14564270279) (lf 14564270279)) (node (lf 1958059) (lf 1022431474689376278) (lf 1958059) (lf 1958059))) (node (node (lf 927837190347636870) (lf 2953019397) (lf 8560145030894435418160) (lf 927837190347636870)) (node (lf 3557187619) (lf 1008919572671741980) (lf 3557187619) (lf 3557187619)) (node (lf 62127843434573) (lf 1144026463994544204) (lf 62127843434573) (lf 62127843434573)) (node (lf 2023603) (lf 1044959920871243838) (lf 2023603) (lf 2023603))) (node (node (lf 5973155865) (lf 918833285130780677) (lf 5973155865) (lf 5973155865)) (node (lf 16711622825) (lf 1135006070465789996) (lf 16711622825) (lf 16711622825)) (node (lf 103972048106303450790821912) (lf 125351037190228) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 1040507) (lf 14765096972) (lf 1040507) (lf 1040507))) (node (node (lf 1318945) (lf 7516880901) (lf 1318945) (lf 1318945)) (node (lf 4228325409) (lf 8265069182209072152622) (lf 4228325409) (lf 4228325409)) (node (lf 1859747) (lf 9372081019704308629600) (lf 1859747) (lf 1859747)) (node (lf 3227941) (lf 6493974571253223391252) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1646727) (lf 3506533) (lf 14765211674) (lf 1646727)) (node (lf 33538124849165) (lf 126450682658844) (lf 33538124849165) (lf 33538124849165)) (node (lf 13758980291) (lf 8265060181606887161914) (lf 13758980291) (lf 13758980291)) (node (lf 8389500973) (lf 1044959918455324698) (lf 8389500973) (lf 8389500973))) (node (node (lf 10805715085) (lf 125351036682245) (lf 114361557975096) (lf 10805715085)) (node (lf 33538661720085) (lf 1008923970718318620) (lf 33538661720085) (lf 33538661720085)) (node (lf 123709085556881) (lf 9150621000632472748108) (lf 123709085556881) (lf 123709085556881)) (node (lf 7852564533) (lf 2056412) (lf 7852564533) (lf 7852564533))) (node (node (lf 6107127827) (lf 1144013270325116980) (lf 6107127827) (lf 6107127827)) (node (lf 9224227824150620029098) (lf 117653516222508) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6107521051) (lf 136347495825492) (lf 6107521051) (lf 6107521051)) (node (lf 1139548161054572732) (lf 7010456380421731205134) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 87650737709102135901454371) (lf 1117010364392734806) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 14161584323) (lf 963865985285799982) (lf 14161584323) (lf 14161584323)) (node (lf 9003056068993060733092) (lf 9372081032898448162936) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3309873) (lf 7010555462912068419604) (lf 3309873) (lf 3309873)))) (node (node (node (lf 9597722763) (lf 3457393) (lf 7305793446681575456800) (lf 9597722763)) (node (lf 105015240155307) (lf 1116988373152940060) (lf 105015240155307) (lf 105015240155307)) (node (lf 130306960662733) (lf 1144016568389894202) (lf 130306960662733) (lf 130306960662733)) (node (lf 17114718439) (lf 1022408385884373028) (lf 17114718439) (lf 17114718439))) (node (node (lf 14161240211) (lf 112159112134700) (lf 108864402407486) (lf 14161240211)) (node (lf 9002857885867424759972) (lf 1144037459110920220) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 46734814781461) (lf 9298122896727891165262) (lf 46734814781461) (lf 46734814781461)) (node (lf 13798732086666477748310) (lf 82472767504396) (lf 13798732086666477748310) (lf 13798732086666477748310))) (node (node (lf 33537051025429) (lf 112156226453509) (lf 33537051025429) (lf 33537051025429)) (node (lf 4094074909) (lf 139646433181740) (lf 4094074909) (lf 4094074909)) (node (lf 6107619407) (lf 1135024762163953750) (lf 6107619407) (lf 6107619407)) (node (lf 3547567) (lf 7674593210272011567118) (lf 3547567) (lf 3547567))) (node (node (lf 1368103) (lf 136348502523994) (lf 1368103) (lf 1368103)) (node (lf 8412634141899923931268) (lf 837768492375031860) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 57731273498665) (lf 15234859020) (lf 57731273498665) (lf 57731273498665)) (node (lf 3408193) (lf 118757188632596) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 155655) (lf 3490115) (lf 7231817313704694988822) (lf 155655)) (node (lf 11745419427) (lf 139647037456474) (lf 11745419427) (lf 11745419427)) (node (lf 56630151028807) (lf 9297996781644673400884) (lf 56630151028807) (lf 56630151028807)) (node (lf 108807751488355205353373736) (lf 1022408384407977998) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 11476787339) (lf 3391859) (lf 108862389141536) (lf 11476787339)) (node (lf 131404458762415) (lf 98961684070428) (lf 131404458762415) (lf 131404458762415)) (node (lf 8707854109071898132676) (lf 9371909862027747311674) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040714415) (lf 1044959919126413348) (lf 16040714415) (lf 16040714415))) (node (node (lf 29139004497941) (lf 6040158215) (lf 7674737355146901635140) (lf 29139004497941)) (node (lf 12819308723) (lf 1144039658134208540) (lf 12819308723) (lf 12819308723)) (node (lf 102762974708232082422267924) (lf 1117005965339344974) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 17114783975) (lf 84671790792716) (lf 17114783975) (lf 17114783975))) (node (node (lf 33537050976269) (lf 112159112429644) (lf 33537050976269) (lf 33537050976269)) (node (lf 33538661785629) (lf 1035953265466703916) (lf 33538661785629) (lf 33538661785629)) (node (lf 1040475) (lf 123152819290202) (lf 1040475) (lf 1040475)) (node (lf 3260681) (lf 8560081961807954444302) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597579) (lf 3457359) (lf 6493974574551758274586) (lf 1597579)) (node (lf 11879653543) (lf 1144039658738401380) (lf 11879653543) (lf 11879653543)) (node (lf 5436416071) (lf 1144013269855010868) (lf 5436416071) (lf 5436416071)) (node (lf 909355) (lf 1022435872601735188) (lf 909355) (lf 909355))) (node (node (lf 112159649513604) (lf 3441021) (lf 127554355527716) (lf 112159649513604)) (node (lf 7583703085) (lf 1135009369000722460) (lf 7583703085) (lf 7583703085)) (node (lf 131405666967695) (lf 1144016568390123578) (lf 131405666967695) (lf 131405666967695)) (node (lf 974899) (lf 1022425979412856888) (lf 974899) (lf 974899))) (node (node (lf 14429642899) (lf 95666437783598) (lf 15571058792) (lf 14429642899)) (node (lf 1107989974287171734) (lf 95663551791148) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 972895731106496662) (lf 1135020364117442638) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 136905641238745) (lf 101164465455116) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1812127759) (lf 1135020364721520718) (lf 1812127759) (lf 1812127759)) (node (lf 1040447) (lf 8264979110216524578862) (lf 1040447) (lf 1040447)) (node (lf 123709823844512) (lf 1135043453861691482) (lf 123709823844512) (lf 123709823844512)) (node (lf 3293463) (lf 5903633724897170210836) (lf 3293463) (lf 3293463)))) (node (node (node (lf 319495) (lf 3391835) (lf 101165404979226) (lf 319495)) (node (lf 90067113590792198824411146) (lf 1144052852743716988) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14564335817) (lf 9371972909123995729972) (lf 14564335817) (lf 14564335817)) (node (lf 1663147) (lf 1130491477735243802) (lf 1663147) (lf 1663147))) (node (node (lf 5435957263) (lf 98959536390151) (lf 990906279042613296) (lf 5435957263)) (node (lf 12148170899) (lf 1135020364117164060) (lf 12148170899) (lf 12148170899)) (node (lf 62127843418129) (lf 112157702963276) (lf 62127843418129) (lf 62127843418129)) (node (lf 1728691) (lf 1044959921408114758) (lf 1728691) (lf 1728691))) (node (node (lf 10805780629) (lf 98961684070407) (lf 10805780629) (lf 10805780629)) (node (lf 1531963) (lf 102262098051116) (lf 1531963) (lf 1531963)) (node (lf 123709622509721) (lf 139646433181780) (lf 123709622509721) (lf 123709622509721)) (node (lf 2056379) (lf 6936642382528994508814) (lf 2056379) (lf 2056379))) (node (node (lf 6509830173) (lf 139646433132549) (lf 6509830173) (lf 6509830173)) (node (lf 3825606689) (lf 963865983540953134) (lf 3825606689) (lf 3825606689)) (node (lf 107598382910851810972958756) (lf 9298276031209849946212) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3309863) (lf 990879888884105236) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1253521) (lf 3457383) (lf 7674638256163890004000) (lf 1253521)) (node (lf 90673421238059478307602444) (lf 810743593928343580) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 44535388921869) (lf 8265069188806141919290) (lf 44535388921869) (lf 44535388921869)) (node (lf 1957999) (lf 1022413883174158368) (lf 1957999) (lf 1957999))) (node (node (lf 14027202705) (lf 8926396444) (lf 8560145037491505184828) (lf 14027202705)) (node (lf 93091568025198314593222676) (lf 123151745499164) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1008921229322158224) (lf 9372081008709192351820) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16980549861) (lf 7674485122781442850828) (lf 16980549861) (lf 16980549861))) (node (node (lf 50031738707979) (lf 102263507599418) (lf 50031738707979) (lf 50031738707979)) (node (lf 4094124085) (lf 136347495596076) (lf 4094124085) (lf 4094124085)) (node (lf 16913268957) (lf 1144052852273938516) (lf 16913268957) (lf 16913268957)) (node (lf 140204511772910) (lf 6789122473134578204686) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 55528894275619) (lf 123154362794074) (lf 55528894275619) (lf 55528894275619)) (node (lf 55530505150531) (lf 95665028546606) (lf 55530505150531) (lf 55530505150531)) (node (lf 108203214782563847118798918) (lf 1022405085738827788) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3473717) (lf 6936804515414115024916) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 286731) (lf 3342661) (lf 990879889018322966) (lf 286731)) (node (lf 1384489) (lf 1035953265466703877) (lf 1384489) (lf 1384489)) (node (lf 98531217821732469624815622) (lf 8265060178308352278580) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136904835899593) (lf 124809334865934) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 7453250302387237781643) (lf 3309943) (lf 14765260832) (lf 7453250302387237781643)) (node (lf 131404458745999) (lf 1035926877187244060) (lf 131404458745999) (lf 131404458745999)) (node (lf 8707854107422429315212) (lf 102262098313274) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13577312605488510992464) (lf 1022425978204897318) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 83417800140907063963435012) (lf 126450682658821) (lf 118760409858116) (lf 83417800140907063963435012)) (node (lf 16577454265) (lf 1144040757645852700) (lf 16577454265) (lf 16577454265)) (node (lf 5973401671) (lf 1008919573745631310) (lf 5973401671) (lf 5973401671)) (node (lf 2023655) (lf 87970325725196) (lf 2023655) (lf 2023655))) (node (node (lf 10478020865789331144716) (lf 1144026463994478597) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 139100906021045) (lf 1144040757645852716) (lf 139100906021045) (lf 139100906021045)) (node (lf 1040463) (lf 1035953265466703962) (lf 1040463) (lf 1040463)) (node (lf 3195149) (lf 990895281644470286) (lf 3195149) (lf 3195149)))) (node (node (node (lf 7158066364012550996100) (lf 3342673) (lf 7674566195271317061658) (lf 7158066364012550996100)) (node (lf 12416524453) (lf 1144040758115811430) (lf 12416524453) (lf 12416524453)) (node (lf 5973286981) (lf 1026919677798596660) (lf 5973286981) (lf 5973286981)) (node (lf 1958125) (lf 16845537300) (lf 1958125) (lf 1958125))) (node (node (lf 81605370723237347941498886) (lf 3359103) (lf 103365233573926) (lf 81605370723237347941498886)) (node (lf 97318457376912) (lf 1008918473160097820) (lf 97318457376912) (lf 97318457376912)) (node (lf 936862535504150670) (lf 927853679464792140) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 111830139851395718072385586) (lf 124809335210040) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 2214797335) (lf 1026916381478387758) (lf 2214797335) (lf 2214797335)) (node (lf 66524279119913) (lf 1144009971319816236) (lf 66524279119913) (lf 66524279119913)) (node (lf 1108003719927611542) (lf 9372081009808703979598) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1121531563521933528) (lf 7674701295563557027852) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 221199) (lf 117656670355540) (lf 221199) (lf 221199)) (node (lf 12819325103) (lf 918829987535618094) (lf 12819325103) (lf 12819325103)) (node (lf 827491) (lf 1026943867859796064) (lf 827491) (lf 827491)) (node (lf 3473693) (lf 6493947549655459119124) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1368199) (lf 3539291) (lf 103364428267546) (lf 1368199)) (node (lf 12550758563) (lf 102258474057756) (lf 12550758563) (lf 12550758563)) (node (lf 5302231115) (lf 1116991671688364084) (lf 5302231115) (lf 5302231115)) (node (lf 8389533805) (lf 1022418280818081818) (lf 8389533805) (lf 8389533805))) (node (node (lf 3288604689) (lf 113258623778844) (lf 1044956071641022512) (lf 3288604689)) (node (lf 12550824099) (lf 125351037141020) (lf 12550824099) (lf 12550824099)) (node (lf 101553901350691461298454544) (lf 9298167931624653324364) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8121131109) (lf 120960238510160) (lf 8121131109) (lf 8121131109))) (node (node (lf 14563942553) (lf 1026919677798285319) (lf 14563942553) (lf 14563942553)) (node (lf 94905178115550791936065562) (lf 1008918473160097836) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 136904298930329) (lf 125351842578516) (lf 136904298930329) (lf 136904298930329)) (node (lf 1711436586065756220) (lf 6936651389728249266190) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 15033704592) (lf 117653784674309) (lf 15033704592) (lf 15033704592)) (node (lf 1441185969377509408) (lf 1035923578652622894) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 134705812644037) (lf 1144040757645934694) (lf 134705812644037) (lf 134705812644037)) (node (lf 3457325) (lf 6936714443421567451156) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1646745) (lf 3457387) (lf 101165807632416) (lf 1646745)) (node (lf 34637904994343) (lf 95663149137948) (lf 34637904994343) (lf 34637904994343)) (node (lf 12249124497688531386380) (lf 9150512904345811009594) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7584210991) (lf 1022425977802244128) (lf 7584210991) (lf 7584210991))) (node (node (lf 10403094675) (lf 139646432673799) (lf 7969885255928744820796) (lf 10403094675)) (node (lf 103916265447573) (lf 136347495645212) (lf 103916265447573) (lf 103916265447573)) (node (lf 6107603027) (lf 1117005965339295822) (lf 6107603027) (lf 6107603027)) (node (lf 2023543) (lf 5903624713299868942348) (lf 2023543) (lf 2023543))) (node (node (lf 12483518602) (lf 102263507779642) (lf 12483518602) (lf 12483518602)) (node (lf 33539064504365) (lf 117655261069356) (lf 33539064504365) (lf 33539064504365)) (node (lf 6510305359) (lf 1117010363385856086) (lf 6510305359) (lf 6510305359)) (node (lf 1148555360443678910) (lf 990879888481452046) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 88253503491431971867082756) (lf 126450683035653) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 55531042086981) (lf 1008901981559586862) (lf 55531042086981) (lf 55531042086981)) (node (lf 128108608413863) (lf 1022418279878557708) (lf 128108608413863) (lf 128108608413863)) (node (lf 3391803) (lf 8560136008302017871892) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1138821) (lf 3293511) (lf 7969840199041750106134) (lf 1138821)) (node (lf 7046766631) (lf 125353251962980) (lf 7046766631) (lf 7046766631)) (node (lf 127008023109831) (lf 8265069185507607035956) (lf 127008023109831) (lf 127008023109831)) (node (lf 9150634525732254580904) (lf 1022401787740766228) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 42334217707533) (lf 3449251) (lf 7674638258362913259556) (lf 42334217707533)) (node (lf 8781505959783715651726) (lf 927843783054671900) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 5436465227) (lf 8412724206189379584058) (lf 5436465227) (lf 5436465227)) (node (lf 13577312604388730732592) (lf 1022418282294476848) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 83572884127876) (lf 136348368306220) (lf 114362497499206) (lf 83572884127876)) (node (lf 12013854871) (lf 1135043453861691420) (lf 12013854871) (lf 12013854871)) (node (lf 119311441748167) (lf 1026933972255146062) (lf 119311441748167) (lf 119311441748167)) (node (lf 66528440164409) (lf 6789194529629104635916) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 4228128795) (lf 113258623828046) (lf 4228128795) (lf 4228128795)) (node (lf 138551150198964) (lf 810743596075876398) (lf 138551150198964) (lf 138551150198964)) (node (lf 6510223393) (lf 1144039658134208602) (lf 6510223393) (lf 6510223393)) (node (lf 3178773) (lf 7305793436785970806798) (lf 3178773) (lf 3178773)))) (node (node (node (lf 303109) (lf 3490133) (lf 90170288537626) (lf 303109)) (node (lf 15637881001) (lf 139646903238768) (lf 15637881001) (lf 15637881001)) (node (lf 7047159881) (lf 8486511179185817124916) (lf 7047159881) (lf 7047159881)) (node (lf 1958115) (lf 1022408384944848918) (lf 1958115) (lf 1958115))) (node (node (lf 927820697673220230) (lf 3473791) (lf 7231970450385677025328) (lf 927820697673220230)) (node (lf 97318457376912) (lf 113255335444508) (lf 97318457376912) (lf 97318457376912)) (node (lf 1071970524325265550) (lf 9371873843126332932172) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 2007219) (lf 124809335242812) (lf 2007219) (lf 2007219))) (node (node (lf 5972893717) (lf 1144009971790233646) (lf 5972893717) (lf 5972893717)) (node (lf 12416622761) (lf 1008905279020367916) (lf 12416622761) (lf 12416622761)) (node (lf 66526426865737) (lf 1117010363385823316) (lf 66526426865737) (lf 66526426865737)) (node (lf 1121531562716496056) (lf 108861046964236) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 516119) (lf 125353251864660) (lf 516119) (lf 516119)) (node (lf 139650796044462) (lf 927837186387722286) (lf 139650796044462) (lf 139650796044462)) (node (lf 1876195) (lf 1135030259722092640) (lf 1876195) (lf 1876195)) (node (lf 3359011) (lf 990876590349172756) (lf 3359011) (lf 3359011)))) (node (node (node (lf 1187975) (lf 3391845) (lf 107762474844186) (lf 1187975)) (node (lf 24741897609229) (lf 6040158236) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107521035) (lf 9372080995515052818484) (lf 6107521035) (lf 6107521035)) (node (lf 7315693645) (lf 1022431474957811738) (lf 7315693645) (lf 7315693645))) (node (node (lf 10805715087) (lf 8926216220) (lf 103366441533496) (lf 10805715087)) (node (lf 33538661834773) (lf 138546787287068) (lf 33538661834773) (lf 33538661834773)) (node (lf 123709085573321) (lf 9150611993433217990732) (lf 123709085573321) (lf 123709085573321)) (node (lf 8389566549) (lf 1044959922616074328) (lf 8389566549) (lf 8389566549))) (node (node (lf 6107144219) (lf 1116991671687872519) (lf 6107144219) (lf 6107144219)) (node (lf 103916399648923) (lf 1026933971449659436) (lf 103916399648923) (lf 103916399648923)) (node (lf 1117012018962432152) (lf 126451354222676) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 139104127525053) (lf 82472901722126) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 2885984291) (lf 1026938371845161046) (lf 2885984291) (lf 2885984291)) (node (lf 97322144410151951708749891) (lf 1144009971320127534) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 9003074085041039229124) (lf 1135043453861691504) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3408175) (lf 91269397528596) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1006739467) (lf 3375473) (lf 103364830920736) (lf 1006739467)) (node (lf 91277957943850287122169894) (lf 1026916379263352860) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 121509793849485) (lf 102262098264122) (lf 121509793849485) (lf 121509793849485)) (node (lf 8523735119) (lf 1044959918857977888) (lf 8523735119) (lf 8523735119))) (node (node (lf 12013723795) (lf 102258474057733) (lf 118759872987196) (lf 12013723795)) (node (lf 103915996881045) (lf 1035951066443415580) (lf 103915996881045) (lf 103915996881045)) (node (lf 117661905731730) (lf 8412679181188222074958) (lf 117661905731730) (lf 117661905731730)) (node (lf 8523800679) (lf 7674512144379207122956) (lf 8523800679) (lf 8523800679))) (node (node (lf 18143888236557) (lf 1144016568994218042) (lf 18143888236557) (lf 18143888236557)) (node (lf 68723570860077) (lf 126450683035692) (lf 68723570860077) (lf 68723570860077)) (node (lf 794711) (lf 9371954913417183887446) (lf 794711) (lf 794711)) (node (lf 3416479) (lf 7674584203072756809742) (lf 3416479) (lf 3416479))) (node (node (lf 8412526037914533249156) (lf 9060614234) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 97926681115943860034904068) (lf 9371972905825460846638) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1908841) (lf 1022435872064864268) (lf 1908841) (lf 1908841)) (node (lf 3522875) (lf 8560172037099036901396) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1138823) (lf 3440973) (lf 104463671476246) (lf 1138823)) (node (lf 3825606697) (lf 1135032459349426276) (lf 3825606697) (lf 3825606697)) (node (lf 8486466157489772093574) (lf 98962086985780) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 893003) (lf 1022420479438716948) (lf 893003) (lf 893003))) (node (node (lf 81000834017446539126980612) (lf 3219847) (lf 7010609514903689986084) (lf 81000834017446539126980612)) (node (lf 3288719405) (lf 1008908577555300380) (lf 3288719405) (lf 3288719405)) (node (lf 5302181903) (lf 9371954898024021098554) (lf 5302181903) (lf 5302181903)) (node (lf 958547) (lf 1044959919931719728) (lf 958547) (lf 958547))) (node (node (lf 1237015) (lf 837765197128482862) (lf 14765654096) (lf 1237015)) (node (lf 855785096216887446) (lf 918829986595848236) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 135804250415255) (lf 9150621001731984375886) (lf 135804250415255) (lf 135804250415255)) (node (lf 13872496543863466033208) (lf 990888684440387596) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 270359) (lf 113258758094926) (lf 270359) (lf 270359)) (node (lf 516155) (lf 7600896323561772761134) (lf 516155) (lf 516155)) (node (lf 123709890896033) (lf 1144040757645852762) (lf 123709890896033) (lf 123709890896033)) (node (lf 3162391) (lf 114358739402766) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1351813) (lf 3227993) (lf 7969786158045244817434) (lf 1351813)) (node (lf 3959791659) (lf 1135043454465704056) (lf 3959791659) (lf 3959791659)) (node (lf 15638012103) (lf 8486529193584326639668) (lf 15638012103) (lf 15638012103)) (node (lf 1859787) (lf 1022435872735952918) (lf 1859787) (lf 1859787))) (node (node (lf 1187857) (lf 8925839388) (lf 104465416306736) (lf 1187857)) (node (lf 3959840803) (lf 1026933971449659420) (lf 3959840803) (lf 3959840803)) (node (lf 62128917192783) (lf 963882476483821644) (lf 62128917192783) (lf 62128917192783)) (node (lf 2056419) (lf 15235268670) (lf 2056419) (lf 2056419))) (node (node (lf 10268893333) (lf 918833288956182580) (lf 10268893333) (lf 10268893333)) (node (lf 16711622809) (lf 1144013269854748716) (lf 16711622809) (lf 16711622809)) (node (lf 103972048137830297584074776) (lf 126450683035732) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1007707) (lf 127552744914956) (lf 1007707) (lf 1007707))) (node (node (lf 2214830105) (lf 8926396500) (lf 2214830105) (lf 2214830105)) (node (lf 4228259873) (lf 8412643134799017001006) (lf 4228259873) (lf 4228259873)) (node (lf 1876069) (lf 9298194966416557129828) (lf 1876069) (lf 1876069)) (node (lf 3309861) (lf 6789122476433113088020) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1187973) (lf 3539301) (lf 127553684439066) (lf 1187973)) (node (lf 90671650296583557193433100) (lf 7516553244) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 13758980235) (lf 918836586081779770) (lf 13758980235) (lf 13758980235)) (node (lf 7315497005) (lf 15234973722) (lf 7315497005) (lf 7315497005))) (node (node (lf 11879456909) (lf 125353251864604) (lf 14765457464) (lf 11879456909)) (node (lf 64324987297813) (lf 1026938369496236060) (lf 64324987297813) (lf 64324987297813)) (node (lf 1008921229322191048) (lf 9371981929517390020684) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 7852433461) (lf 15571116136) (lf 7852433461) (lf 7852433461))) (node (node (lf 3959644171) (lf 1144013269854748679) (lf 3959644171) (lf 3959644171)) (node (lf 9224227824150620029082) (lf 6040485932) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12765696388194831515674) (lf 138546787516500) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1139548160517701820) (lf 7231817309306648477710) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 11208532131) (lf 1144031962022789206) (lf 11208532131) (lf 11208532131)) (node (lf 14161600707) (lf 9371909855430677545006) (lf 14161600707) (lf 14161600707)) (node (lf 9003074083391570215076) (lf 1022395190134030348) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3309875) (lf 7674638249566820237332) (lf 3309875) (lf 3309875)))) (node (node (node (lf 10403029131) (lf 3482023) (lf 8560172043696106668064) (lf 10403029131)) (node (lf 97318524510351) (lf 1135002771930857500) (lf 97318524510351) (lf 97318524510351)) (node (lf 121510062301325) (lf 963872580879171642) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040911055) (lf 1022418281489170468) (lf 16040911055) (lf 16040911055))) (node (node (lf 7748434236364146507923) (lf 5637505029) (lf 114361960628286) (lf 7748434236364146507923)) (node (lf 9002857885867424759956) (lf 1035953265466703900) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48933972254741) (lf 9371909873022863589454) (lf 48933972254741) (lf 48933972254741)) (node (lf 17114800375) (lf 5903651734897633214476) (lf 17114800375) (lf 17114800375))) (node (node (lf 33537051025421) (lf 112159112249420) (lf 33537051025421) (lf 33537051025421)) (node (lf 8389107765) (lf 1026943867054456876) (lf 8389107765) (lf 8389107765)) (node (lf 8523571287) (lf 1144031961552912470) (lf 8523571287) (lf 8523571287)) (node (lf 3383707) (lf 91268994875406) (lf 3383707) (lf 3383707))) (node (node (lf 10846892702916925472774) (lf 138546787336197) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1026930679425286276) (lf 837768492777685044) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 66528037642343) (lf 1022398488803180558) (lf 66528037642343) (lf 66528037642343)) (node (lf 3440961) (lf 1044956069761974292) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 286727) (lf 3195205) (lf 990876590483390486) (lf 286727)) (node (lf 15503515811) (lf 1135030260326170720) (lf 15503515811) (lf 15503515811)) (node (lf 56630687948871) (lf 9371783757939645825076) (lf 56630687948871) (lf 56630687948871)) (node (lf 136904835916005) (lf 936826794463068174) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 13624270987) (lf 3424627) (lf 990906277968871456) (lf 13624270987)) (node (lf 131403519221903) (lf 98962086723612) (lf 131403519221903) (lf 131403519221903)) (node (lf 8117504253868195217548) (lf 1008908577555562554) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129856913489) (lf 15235055652) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 46731190542357) (lf 123154228576300) (lf 8560181070686570725444) (lf 46731190542357)) (node (lf 12416606359) (lf 126451354222620) (lf 12416606359) (lf 12416606359)) (node (lf 12544308434414017740820) (lf 1135020364117262414) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 17114783959) (lf 6493974566855176880140) (lf 17114783959) (lf 17114783959))) (node (node (lf 10477894764999764770828) (lf 1117004865827602437) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 68723570810925) (lf 125351842578476) (lf 68723570810925) (lf 68723570810925)) (node (lf 8523538511) (lf 1117015860944044122) (lf 8523538511) (lf 8523538511)) (node (lf 3293449) (lf 96766553096206) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1335443) (lf 3211601) (lf 6789122479731647971354) (lf 1335443)) (node (lf 12416524455) (lf 126451354222597) (lf 12416524455) (lf 12416524455)) (node (lf 5973286983) (lf 963869283820683316) (lf 5973286983) (lf 5973286983)) (node (lf 811051) (lf 124809334915092) (lf 811051) (lf 811051))) (node (node (lf 112159850864772) (lf 3473789) (lf 8560081975002093977638) (lf 112159850864772)) (node (lf 7583703081) (lf 1144016568389681180) (lf 7583703081) (lf 7583703081)) (node (lf 113813078204559) (lf 9372080998813587701818) (lf 113813078204559) (lf 113813078204559)) (node (lf 811091) (lf 936849884207251512) (lf 811091) (lf 811091))) (node (node (lf 963853893275631750) (lf 95663551791109) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1107989973884518550) (lf 1008901980485435436) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1108004270019068054) (lf 1144027563506401358) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 136905641238713) (lf 7010609501709550452748) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 4228079639) (lf 1144027563976278094) (lf 4228079639) (lf 4228079639)) (node (lf 4228341807) (lf 837765195719196718) (lf 4228341807) (lf 4228341807)) (node (lf 123709823778976) (lf 1144050653250650202) (lf 123709823778976) (lf 123709823778976)) (node (lf 3375389) (lf 6789077440436839301140) (lf 3375389) (lf 3375389)))) (node (node (node (lf 581639) (lf 3440987) (lf 7674692296060883664922) (lf 581639)) (node (lf 11745452195) (lf 1144052852273938439) (lf 11745452195) (lf 11745452195)) (node (lf 15638077641) (lf 1035926877858742324) (lf 15638077641) (lf 15638077641)) (node (lf 9224444023323630321834) (lf 1022407285701640218) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 2214731789) (lf 98965106622492) (lf 114361021104176) (lf 2214731789)) (node (lf 1532083) (lf 1144027563506122780) (lf 1532083) (lf 1532083)) (node (lf 62128917192721) (lf 1144026463994593356) (lf 62128917192721) (lf 62128917192721)) (node (lf 9224480056518695862450) (lf 15235334214) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12416393365) (lf 98962086723589) (lf 12416393365) (lf 12416393365)) (node (lf 94905178124558541550665770) (lf 1135009369000722476) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 136903762043081) (lf 123152819290196) (lf 136903762043081) (lf 136903762043081)) (node (lf 2072701) (lf 990873291411587086) (lf 2072701) (lf 2072701))) (node (node (lf 10805772432) (lf 139646903238740) (lf 10805772432) (lf 10805772432)) (node (lf 1441185969646010416) (lf 95663552102446) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 107598678058756990325784612) (lf 9372063007504822370404) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3162411) (lf 8560009907512451268628) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1384593) (lf 3309929) (lf 990888685782564896) (lf 1384593)) (node (lf 1433647) (lf 837765192095219740) (lf 1433647) (lf 1433647)) (node (lf 42336231399437) (lf 8412643141396086767674) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584211047) (lf 1022418281220735008) (lf 7584211047) (lf 7584211047))) (node (node (lf 1543675923) (lf 136348368306204) (lf 104466221613116) (lf 1543675923)) (node (lf 103916265447603) (lf 125351037190172) (lf 103916265447603) (lf 103916265447603)) (node (lf 1008921229187940496) (lf 963883575726997582) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16980549813) (lf 990869992742436876) (lf 16980549813) (lf 16980549813))) (node (node (lf 102264984453258) (lf 1008908580038639674) (lf 102264984453258) (lf 102264984453258)) (node (lf 4094124077) (lf 138546787287084) (lf 4094124077) (lf 4094124077)) (node (lf 16913244364) (lf 1008923970718351446) (lf 16913244364) (lf 16913244364)) (node (lf 1148555360443678910) (lf 6936696425724523053070) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 55528357437477) (lf 125351037190149) (lf 55528357437477) (lf 55528357437477)) (node (lf 55531042021443) (lf 1116988373153300526) (lf 55531042021443) (lf 55531042021443)) (node (lf 108203214782563847118798886) (lf 1022407284762116108) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3522869) (lf 101165002326036) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 548875) (lf 3162439) (lf 87970996813846) (lf 548875)) (node (lf 2751782949) (lf 1035953267547095140) (lf 2751782949) (lf 2751782949)) (node (lf 98531217821735768226848774) (lf 918833287546896436) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1117020816129425608) (lf 1044959917650018318) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1155085) (lf 3375481) (lf 127554087092256) (lf 1155085)) (node (lf 7010555477762724118670) (lf 98963563118620) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8707854109071898083468) (lf 1116994970223067194) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13577312605488510992432) (lf 936839988602601510) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 83418980732527781374738436) (lf 7516553221) (lf 1044956072983199812) (lf 83418980732527781374738436)) (node (lf 12416508055) (lf 136347495825436) (lf 12416508055) (lf 12416508055)) (node (lf 5973401623) (lf 9150593980134220103758) (lf 5973401623) (lf 5973401623)) (node (lf 2023639) (lf 6493992581253686394892) (lf 2023639) (lf 2023639))) (node (node (lf 10478020867438799912972) (lf 1144026464464650316) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 12685099188) (lf 139646433361964) (lf 12685099188) (lf 12685099188)) (node (lf 1843297) (lf 125351842578522) (lf 1843297) (lf 1843297)) (node (lf 3244301) (lf 103363622961166) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1089541) (lf 3375445) (lf 990879889286758426) (lf 1089541)) (node (lf 15637749925) (lf 1144040757645852679) (lf 15637749925) (lf 15637749925)) (node (lf 7047028805) (lf 98963563429940) (lf 7047028805) (lf 7047028805)) (node (lf 1941731) (lf 1022401787874983958) (lf 1941731) (lf 1941731))) (node (node (lf 113811198713999) (lf 3383707) (lf 7231952435987167510576) (lf 113811198713999)) (node (lf 11879694504) (lf 1026932871938015260) (lf 11879694504) (lf 11879694504)) (node (lf 8781587041621250719886) (lf 8265069198701746569292) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2023669) (lf 1044959920468590648) (lf 2023669) (lf 2023669))) (node (node (lf 3825410071) (lf 95666438012974) (lf 3825410071) (lf 3825410071)) (node (lf 8120639529) (lf 837768490630152236) (lf 8120639529) (lf 8120639529)) (node (lf 1777753) (lf 117653784674388) (lf 1777753) (lf 1777753)) (node (lf 1121531563521933496) (lf 990896381021896716) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 516123) (lf 6040485893) (lf 516123) (lf 516123)) (node (lf 17114325179) (lf 8265060175009817395246) (lf 17114325179) (lf 17114325179)) (node (lf 843875) (lf 9371972933313251541088) (lf 843875) (lf 843875)) (node (lf 3490077) (lf 6789095454835348815892) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1630343) (lf 3318163) (lf 7231979445490303877146) (lf 1630343)) (node (lf 12550758539) (lf 112155286667292) (lf 12550758539) (lf 12550758539)) (node (lf 6107537483) (lf 1135006070466281524) (lf 6107537483) (lf 6107537483)) (node (lf 7584194637) (lf 1022420479841370138) (lf 7584194637) (lf 7584194637))) (node (node (lf 5436088337) (lf 8926167068) (lf 14765391920) (lf 5436088337)) (node (lf 12550824083) (lf 126450682986524) (lf 12550824083) (lf 12550824083)) (node (lf 101553901350691461164236816) (lf 9371954907919625748556) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 8121131093) (lf 1044959922079203408) (lf 8121131093) (lf 8121131093))) (node (node (lf 14564139161) (lf 1035926877187244037) (lf 14564139161) (lf 14564139161)) (node (lf 94905178124557991190806554) (lf 112157702848556) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1117015867454570696) (lf 1117018059967332436) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 1711436586065690684) (lf 7231799294908138962958) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 123156108083344) (lf 117656670388310) (lf 123156108083344) (lf 123156108083344)) (node (lf 1441184869865881632) (lf 95665028497454) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 134705812644005) (lf 9298276032309361573990) (lf 134705812644005) (lf 134705812644005)) (node (lf 3506477) (lf 7231862348601457147924) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1646761) (lf 3506539) (lf 7674692299359418548256) (lf 1646761)) (node (lf 26941189316623) (lf 963865983540641820) (lf 26941189316623) (lf 26941189316623)) (node (lf 12249124496039062568972) (lf 9298086856935755857978) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8523735143) (lf 1022431475360464928) (lf 8523735143) (lf 8523735143))) (node (node (lf 12013707411) (lf 95666437472300) (lf 990900782289698876) (lf 12013707411)) (node (lf 134702859493557) (lf 138546787336220) (lf 134702859493557) (lf 134702859493557)) (node (lf 6107619411) (lf 1144027563506171982) (lf 6107619411) (lf 6107619411)) (node (lf 8523817079) (lf 6051198665889813790732) (lf 8523817079) (lf 8523817079))) (node (node (lf 102264984453258) (lf 1116994971095728186) (lf 102264984453258) (lf 102264984453258)) (node (lf 33539064504349) (lf 1144031961552699436) (lf 33539064504349) (lf 33539064504349)) (node (lf 8523620443) (lf 1135024762163773526) (lf 8523620443) (lf 8523620443)) (node (lf 3162371) (lf 87970459942926) (lf 3162371) (lf 3162371))) (node (node (lf 125906229436579) (lf 126452763508826) (lf 125906229436579) (lf 125906229436579)) (node (lf 97926090784102505085681668) (lf 9298167915131978907694) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9076870068535266394310) (lf 1022420478901846028) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3440955) (lf 103364025614356) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1204357) (lf 3342663) (lf 990895282181341206) (lf 1204357)) (node (lf 3288670245) (lf 1117018059967332357) (lf 3288670245) (lf 3288670245)) (node (lf 7896134315035445444742) (lf 927840486801653812) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1117020816129196200) (lf 1022405086275698708) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 42334217805837) (lf 3473785) (lf 990888686051000356) (lf 42334217805837)) (node (lf 8781505959783715618958) (lf 102260219002908) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5436465223) (lf 8486511182484352008250) (lf 5436465223) (lf 5436465223)) (node (lf 974965) (lf 936845486160740400) (lf 974965) (lf 974965))) (node (node (lf 810731505810817156) (lf 138547391594540) (lf 118760544075846) (lf 810731505810817156)) (node (lf 12819161239) (lf 1144050653250650140) (lf 12819161239) (lf 12819161239)) (node (lf 119311441748119) (lf 9150611994532729618510) (lf 119311441748119) (lf 119311441748119)) (node (lf 66527500640313) (lf 6936768482219049484300) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 270363) (lf 113255738097669) (lf 270363) (lf 270363)) (node (lf 16912982196) (lf 810743596478529582) (lf 16912982196) (lf 16912982196)) (node (lf 53332287299617) (lf 126451354222682) (lf 53332287299617) (lf 53332287299617)) (node (lf 3195157) (lf 7674728318260832927758) (lf 3195157) (lf 3195157)))) (node (node (node (lf 565253) (lf 3539285) (lf 91269800181786) (lf 565253)) (node (lf 1400875) (lf 139646433361927) (lf 1400875) (lf 1400875)) (node (lf 13490512069) (lf 1008905280094470196) (lf 13490512069) (lf 13490512069)) (node (lf 2056431) (lf 1022413882503069718) (lf 2056431) (lf 2056431))) (node (node (lf 7600842263877932630150) (lf 3539327) (lf 990895283926171696) (lf 7600842263877932630150)) (node (lf 11879645328) (lf 963883575726948380) (lf 11879645328) (lf 11879645328)) (node (lf 1712209) (lf 112156226519116) (lf 1712209) (lf 1712209)) (node (lf 2023651) (lf 15235252284) (lf 2023651) (lf 2023651))) (node (node (lf 3825475609) (lf 1144009971319816199) (lf 3825475609) (lf 3825475609)) (node (lf 12416622745) (lf 98963563118636) (lf 12416622745) (lf 12416622745)) (node (lf 66526426865689) (lf 1144031961552699476) (lf 66526426865689) (lf 66526426865689)) (node (lf 1121530463204868280) (lf 114358605185036) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 516111) (lf 126450682986501) (lf 516111) (lf 516111)) (node (lf 4228358177) (lf 7896134300734210031662) (lf 4228358177) (lf 4228358177)) (node (lf 1892579) (lf 1144037459111051360) (lf 1892579) (lf 1892579)) (node (lf 3424547) (lf 8559982885914686996500) (lf 3424547) (lf 3424547)))) (node (node (node (lf 1253511) (lf 3424613) (lf 114359544709146) (lf 1253511)) (node (lf 33538124898317) (lf 123151745122332) (lf 33538124898317) (lf 33538124898317)) (node (lf 99739700883462732043010058) (lf 7600977394952135344186) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7315693613) (lf 1022435873004388378) (lf 7315693613) (lf 7315693613))) (node (node (lf 11879456911) (lf 123154228576284) (lf 104465953177656) (lf 11879456911)) (node (lf 29140480991253) (lf 139646433132572) (lf 29140480991253) (lf 29140480991253)) (node (lf 123709085573265) (lf 9371972922318135263308) (lf 123709085573265) (lf 123709085573265)) (node (lf 8389566517) (lf 15235481688) (lf 8389566517) (lf 8389566517))) (node (node (lf 50031738724379) (lf 1135006071070359604) (lf 50031738724379) (lf 50031738724379)) (node (lf 103916399583387) (lf 113257214492716) (lf 103916399583387) (lf 103916399583387)) (node (lf 9150593986187843141784) (lf 1117019159478976596) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 1139548161054703836) (lf 6493947546356924235790) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 3422855203) (lf 1035945571099918422) (lf 3422855203) (lf 3422855203)) (node (lf 13356277955) (lf 963865983809404974) (lf 13356277955) (lf 13356277955)) (node (lf 9003074085041039229092) (lf 1144050653250650224) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3457327) (lf 6789194534027151147028) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1812045835) (lf 3408241) (lf 990896382364074016) (lf 1812045835)) (node (lf 91277957943850287122169870) (lf 1035923578652311580) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 121510062301381) (lf 1116994970223018042) (lf 121510062301381) (lf 121510062301381)) (node (lf 8523735087) (lf 15235022880) (lf 8523735087) (lf 8523735087))) (node (node (lf 14161207443) (lf 102263507337260) (lf 14765490236) (lf 14161207443)) (node (lf 134702322458773) (lf 123152819290140) (lf 134702322458773) (lf 134702322458773)) (node (lf 48933972369477) (lf 8486466157483194499150) (lf 48933972369477) (lf 48933972369477)) (node (lf 8523800663) (lf 990873291277369356) (lf 8523800663) (lf 8523800663))) (node (node (lf 33537319477275) (lf 112155823800325) (lf 33537319477275) (lf 33537319477275)) (node (lf 68723570860061) (lf 7516930092) (lf 68723570860061) (lf 68723570860061)) (node (lf 794703) (lf 9371972927815693402198) (lf 794703) (lf 794703)) (node (lf 3449251) (lf 90169483231246) (lf 3449251) (lf 3449251))) (node (node (lf 1026919682161262724) (lf 136347495645189) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 125907571876035) (lf 9371981913024715604014) (lf 125907571876035) (lf 125907571876035)) (node (lf 62129454243941) (lf 124809334849548) (lf 62129454243941) (lf 62129454243941)) (node (lf 3350935) (lf 107762072190996) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204359) (lf 3457357) (lf 114359276273686) (lf 1204359)) (node (lf 7046832169) (lf 1144039658134208517) (lf 7046832169) (lf 7046832169)) (node (lf 8486466157489704943750) (lf 1026919677798547508) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 892971) (lf 1022425976996937748) (lf 892971) (lf 892971))) (node (node (lf 81000834017453136398098436) (lf 3375485) (lf 103365099356196) (lf 81000834017453136398098436)) (node (lf 62125695688749) (lf 1026922976333217820) (lf 62125695688749) (lf 62125695688749)) (node (lf 100949364581849158054887438) (lf 9371972912422530613306) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 958515) (lf 11811971120) (lf 958515) (lf 958515))) (node (node (lf 10256777027746147745798) (lf 918829990421299246) (lf 127557308317776) (lf 10256777027746147745798)) (node (lf 1107989974287270054) (lf 927837185984806956) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 118211661586583) (lf 9298194954321929224270) (lf 118211661586583) (lf 118211661586583)) (node (lf 13872496543862660726840) (lf 8560081960708442816524) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 4228128783) (lf 1026933973664432206) (lf 4228128783) (lf 4228128783)) (node (lf 8523341883) (lf 837765193840148526) (lf 8523341883) (lf 8523341883)) (node (lf 123709622460577) (lf 136347495825498) (lf 123709622460577) (lf 123709622460577)) (node (lf 3211543) (lf 118756785979406) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1613957) (lf 3277145) (lf 990888685379911706) (lf 1613957)) (node (lf 3020251147) (lf 1144050653720461432) (lf 3020251147) (lf 3020251147)) (node (lf 14027399365) (lf 1026919678603984948) (lf 14027399365) (lf 14027399365)) (node (lf 1859755) (lf 124809334931478) (lf 1859755) (lf 1859755))) (node (node (lf 1140973581) (lf 95666437472284) (lf 990899681972748336) (lf 1140973581)) (node (lf 11289668610479358230546) (lf 1035941170838618140) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 62127843434513) (lf 9371909871923351961676) (lf 62127843434513) (lf 62127843434513)) (node (lf 2056403) (lf 15235317828) (lf 2056403) (lf 2056403))) (node (node (lf 10805780631) (lf 927840488210939956) (lf 10805780631) (lf 10805780631)) (node (lf 136901614280873) (lf 102260621656108) (lf 136901614280873) (lf 136901614280873)) (node (lf 103972048137830297449857048) (lf 7516930132) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 1007675) (lf 5682263785514463297550) (lf 1007675) (lf 1007675))) (node (node (lf 270365) (lf 136347495596037) (lf 270365) (lf 270365)) (node (lf 4094107697) (lf 927837188266770478) (lf 4094107697) (lf 4094107697)) (node (lf 57731139018789) (lf 9371981942711529554020) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162407) (lf 6936696429023057936404) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1253509) (lf 3359079) (lf 6936714450018637217824) (lf 1253509)) (node (lf 90673421238059478307651620) (lf 136347495268380) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13893198019) (lf 9371864826031473524794) (lf 13893198019) (lf 13893198019)) (node (lf 16980484325) (lf 16845586458) (lf 16980484325) (lf 16980484325))) (node (node (lf 14026940557) (lf 126450682527749) (lf 127555697705016) (lf 14026940557)) (node (lf 93091568025198314593337380) (lf 1035945568885194780) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8265082710607389065360) (lf 1117004865827897420) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16980582645) (lf 16846225512) (lf 16980582645) (lf 16980582645))) (node (node (lf 6107127819) (lf 918836583665713157) (lf 6107127819) (lf 6107127819)) (node (lf 9224218816401005428890) (lf 123151745450028) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 139103322218701) (lf 139646433362004) (lf 139103322218701) (lf 139103322218701)) (node (lf 9335178535360133824700) (lf 990876589946519566) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 12013838499) (lf 1144031961552699399) (lf 12013838499) (lf 12013838499)) (node (lf 14161633475) (lf 1008901980485795886) (lf 14161633475) (lf 14161633475)) (node (lf 1892455) (lf 1022398488668962828) (lf 1892455) (lf 1892455)) (node (lf 3375413) (lf 990888684977258516) (lf 3375413) (lf 3375413)))) (node (node (node (lf 11476770955) (lf 3506545) (lf 107762877497376) (lf 11476770955)) (node (lf 105015240155303) (lf 1144009971319816220) (lf 105015240155303) (lf 105015240155303)) (node (lf 130306155323533) (lf 8265105217603160948794) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040911023) (lf 1022421580024102948) (lf 16040911023) (lf 16040911023))) (node (node (lf 1220629) (lf 8926167084) (lf 118760007204926) (lf 1220629)) (node (lf 9002839869819446395028) (lf 125351842578460) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12544308436063486623812) (lf 1008919572671840334) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 16712130791) (lf 6493947545257412608012) (lf 16712130791) (lf 16712130791))) (node (node (lf 18143888187405) (lf 1026932871938015237) (lf 18143888187405) (lf 18143888187405)) (node (lf 4094009373) (lf 123152819290156) (lf 4094009373) (lf 4094009373)) (node (lf 745559) (lf 9372062999808240975958) (lf 745559) (lf 745559)) (node (lf 3178761) (lf 6789194530728616263694) (lf 3178761) (lf 3178761))) (node (node (lf 88859811084653856798556166) (lf 138547391594586) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1026932878448541828) (lf 8264979113515059462196) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 66527500755017) (lf 1022399588314824718) (lf 66527500755017) (lf 66527500755017)) (node (lf 3473729) (lf 14765162516) (lf 3473729) (lf 3473729)))))))
set_option maxRecDepth 524288 in
private def p28154 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48c93052698e02149c3598730a407009423092028e6f1c04292852707ba106239ac7350d5e1cda7f8cf2f1fe205fc83b5267829a0742906c54b241949960b9817f1e05498e0a181410e6149862a48524a4bf0cec038525da05e40340d28f6ca4b7007400f8168a4b306fc0e18af88ea31ce43a847eba256214a3bec77d0fd5495e35985170e61495636986530e971ce43a552538dfa463a928c7e50f9b21f43e6524fa13e3fbc16c90d4a49b070c73b524b837e385c6f2924982f2390a923c1bf20d149168128fbb02f23c1a921d12d07911d3639c874ca27f090489f52419f9205e4786523f837e3f247868179206543960f5909ea1c34384872482590fa2092870c5bf21c148f61d291b2a4773c04784817920513c060b9817f1e011d463a887eaa47322ac40083c6a3671ce48d9874aa46f1454363523183d648c291ac2b905bd48ce16f885990b221f43f252318db616b432b829d04720de42e1825f245f215c44a87caa4531b8c914522d8fae1fc2915c0ab134948a601d803d058248a23e9c8af0fa548a619c82fea44f16fc76e5225841e3a42904d20900a5488e13e828306c148860299209013d487e02e80610559487601d803d02160e5c7e6521b89c61fe290cc2c7063d485e43e8858a42b19bc2f2478391161e0c0295213899a47ce8f98052a3ef014c8fb81eca423215c44a88a4a41f0504038427f84fe082a3cec89b0f3948362a68070910b228c44286aca41720ec3cbc89d0f2d14fe216853ea4131e343c05207a40e15ac2b6856f19f9481e9038d110af635d2903c57d0b0233ca902ccff0b0e359a901c41b09694806025804d064d2cee1bd837f167547fe36d8887912a221c35647e191461f8241ec88b10791e4644d87908f1b22743c651fd87320c7a8fdc4450e5947e6071807098030df41b58c00a3ef1ee43c0478580a61e1441f51f3a3e61e0a8fac83d23e7222c41447bb91161eea8f8ca21144a01c28f7c0d900e147b689683c6a3d7053c038416d8e8a05ae0b6802102d547a611e83750695479e193831f01e6050409351e5838a0e0c83851ad8cb60e043a7518f8e861a0c8d647f58fea200c42647678e861c1433d876690d318ac346918f10d1458e39f815722c5478e40187f490cb21f443247638e761d8c3528346a3c3138c44f51618e7e0e740b091db069218a48b051df81ca139c8eec06f056d476e1ce9130a3b319448c451d781ae02d28eac4070bc9474e2fb868ea3a318448e7c2310685473604b83ed08dd472e1c091c9853a0f2a8e3c459090947163c280528fd3213c3f4476b8e8a0ec43b545ed8bda18523bec77d0f9121b6436862a91431c1c3b247758eea22828e1c4bb0d2547061248646908722bc42151bf80d201b40e451bd882a07328bec7390cb60e0414e874f079644f645088a30ff5154e3a2913c8a9f153c0368552856745f43e942af8566019c15751bb8e8a0ebc89351b98e8a1c1c1d787688a571d141d7876c8a4b14ac35c8524a36f118422f802ca36b1cec3a491b38fb246c639d86f50cde1d8a2f4c5af0bd146be2db867d082a1c2c2f951ad87621d9a8d5c3b30ecd46a611482230bad469e2db85bb041546963be88690c55212e41088510f9d1de63bc884a908b228c42251a3805205a21efc08b07be03ec01651a1854a1a3a8cfc5f70bcd467643188b2a33716e42dd802c903f21f440f475d8abe198c3ae51998ca212ec226809708d9465e34791959142228c43b5193a25621d28c8c7d3231f22bc43a518d8cd2462e39d8762a3130a9434951878b6a1b9432f85d6915b41e47f9817f1e611f668be88ac8ef71dec3ec4863912a218a13ac239053e09d2435c86b0c55461606e82b4a30718ac424887d10d9460631a862d0dca175a40dc843115e206a8bfc84322fb22bc44f47d790fa1f5a3c2c8730f0945ee16586c701ee0c828bcc3d708310c0e01e822303ba07d217cc2f90d6a0c0a078c0e103a103be07880ef0d8d45de161835aa2eb1c3c093517385820c828b8c03b0dc6046a0e6c70d0399420621384312101420e01d814700e141f60ee81f2a0f741ec841842320f941ee214842f20f5044e026822700e10036076811280030034000821903d945be0768147022545b60a581c6a2d7423c3459088a2d30d4c0b340a1807202823dcc89d0f71459e0a581cea2cb003c001800100a610243bf880f9136203a3a8c77d113e1d428b1c34d22c31aac2ae515f83d60e143bb515d8e82197c3728758a2b7111c038515981d604623bbc3ed0db2025c2d685c910ae1ddc8a0c7cb103a4504314846ea2af01942a8486f904218ac3bc886ea2ab1a1425a44e3915e1faa26ec4dd00d2138a8a0c65d228144ee2d686db0cae44ea8a9c2c3060117562da85d4a2a31c3c363514f8e760eac0a98373047a0d2a8a6c38503d6042c7e6514b916e0f2c400c77b1001452616386c6a28f1b5c32d83870e9545163a282c706b544e61a4869f2271450e45887ed91461fb28a0c09704c544fe15c8346a27b0b1c124835aa27707ac2e451398696187c3a551378886185a435c8a310d544d6368832b0e3944ce1eb84370dc20ff2898c73d02c20d2a897c29d0cee0e8c1e38763225b1fe4895c8af115944a61bf8097031507362db867f041217ca0e5c1cb00ca0732893c7090ed91846032806b056d183e307806f0c21) (ReplayFast.packedGroup 6 0x4ca61f685c8a64f070c0df8af6a64b0d543635323a0f20d4c81953218ef618aa98fd28106bd4c76269845925cf19f4973531b8cc24c6637485d4a62f0e643b453158dfa1da2989c07b00594af636b92bca62317d42f8530f815619e413b530d8d961b546ad4ca38f12227a627c0db0911300e6018c4f06de328a601c38906ee300a985c06907f54c2603284e6a60f0d4c0b553058f2e1dfa981c61d0e914c061c6875ea5ff0d9c97ec23d06954bee3428646a5f30b0c36344cba3e6132a97bc8b10eea1d2297ac6530da61d22979c08501754bc603f80a0a5df052c03852ed88d24bae45492e98f5e062a973c41509554b9633e86b30d5e10542f787250a454b8e36392e187b60fe296fc70525bb19ec3b252db8cb60e043a552d98dba221a96bc80310514b562fa92d38a5e1c62968c7d90e954b3e41688a8a59b036414a52cb8e9647841a452c987da13fc23592c7903e20ca90ec15324394b162af929aa58717cc2f782290c314b062a586090e594afe0c8901ca2eb03cc8ba52bd87121d2a3fbc3ef0fee014a95dc65f0dca1d5a95cc449222d4ade04180b2a56b1b7c8d684490e614ace3ba8890a563053c2ac52af846a184a956c6cd0bf21c6a955c2350c2d4aa6124835aa54f020c05d513f8caa44fa952d17f0e954a8e32d874aa5430fb4888529f8dc60bf294ec11f0f3a1dca94dc6630ead4a6604191d6a52f020c05a416781e6059a94ac4d308b212aa949c68325231bf43b2528f8d062282946c683224d4a1e2e0927989fe495e416885aa44719643a45221837e422a90ec24106ee1d2c90ad1e10695480e06c80b8a403198c3ac51e98d0222828f3c0e3039147567b7819b1ea946b636f872ea35708cc30951638d9e14cc38c513f87da170289cc6fd225f1a043b24f0181ae02e2256c639095922be1eb841a91471dbc3b9489d8a621c6244dc047250d2256018922091270b4490e40878092021a446c01d2405222e2279162911348048f348838e7244e243ec73b225d1be637c91d48eef19743bb487b8b5e49e2439c6b924ad21c63a191aa90db1d14911486783023c0242fc73f227d215e2d7921484ff013413f48558e7e47a2428c739235909d63368274909f01f48b4483581ba0ada1a5c73f069517062d685c0821b00cc08645e58b5e17920f6c03503d90fc601b83f087df00dc1f743f3806e0fca04ec031013902660188098813700c404d409f8062027a08fc043023d04460198110815b010405641ff808a07fa100c045040107f602281fc87eb00dc1fa4203808a080a087c033021d102e023840a881b011c2064409808e1022207c047081d179e2d785e68f53228c3d44831914621523c4c8af0f111e1e4578786902722bc42f47b3915e1eca405c87310151dc644587709013222c40447c391161f0a3d0c88b0f411e6644587989007222c40947e790061f9a3e8c8030fa11ec640187b087ab21441ea482d90a220d2410c85110411ebe42887ae903321f4436481790fa21ea0edc89503b5203644a88928fc722543f14807912a20c2402c89510ad1fde3fb880c8fbb1fdc41647db8fee205a37dc84f0df50afe42782be8f8f213c43347c5909e1f6a3dfc84f0f891ef642787bc88af227422b47b7913a201a122c89b04891dbe44d876e8f6b226c3df46fb911a1bea356c8890d591e2644186ac8c5721c431544579032115a1eac80507a90afe3ee82be848b1f1c12241db8f6e076a3c3c7b503b5014e3c480528f031e1c029477f8f02014a3b9c77f00a5004e3b980128ee31dc4009519f8cce16bc8cf43478e7e0d1a1a7c73f069d0d2639f8348869b1cfc1a647498e721d223a7c7390e9d157639e855c8b8716b42e145c78b5a171a2e2c5ad0b8917262d685c8a2bf19748af5273809249ca8ebc04923ad1dae341876a91431d0c4505175809645d2945c0dd014146a62da91a8a2f3013c8bc475d8e821d728bbc74522ed41f6111907ca2df00ec8b7400d80760032105c04d0415106e027841a883f013c20f4419809e106220bc04f082d1076027841c8ed31d0c3b447658e861d923b6c7430ed9449e3a1912683e700f40f943618e8a0d823adc7410eb5029601c80a4814700e405141e18b7607821f0c5b907c1046601d8118822b00ec08a40b7809202da05dc049017517ce2db85f2a2b300ec8ac41278096049a05cc049017102ce02480b2816b012405a40a78072029a08bc03b022d046e01d811a8baf16d42eb45db8b6a176a2f8c5b70be117be2db85ee83e300f40f841f9807a07e20fac03d03e907de01e81f687f700fc1fd43f9807e0fe21ffc03f07fd0ff601f83fc880300fc200435b8e8a0d6a1aec74506b90d7e3a2835ea28f1ce48a345d98b6a17622eec5b50bb91d7e3a0875e8eb31d043ac47578e821d5a93bc04924ed49ae39c926aa34f01348d35133807e44ca944c1c320d11dbe3b78012a50f03442129212810f02cc04280870c8d4a167d1819320b94a0e86890cb0e2e42c21eec41b0b720f74363527d8d8e03f493e52818c7e093c12686c724ff13c4279802ca4fb18fc31e808d233549ee83a90d5078a42e293cc66f0bcd49de06c84a124e549d635886b70e5949ce04380b484f309ec13c831ea4e301240268292a4df195c0f5825ea4db15e42c28d88a4d71cf439d8da88e6f1cdc92fc04f0a490cf619e925ea4c3)) (q (ReplayFast.packedGroup 6 0x29242fe8a77286a29a4227873d0c9e08f452482af054a097c74f9437a34a1f22a17c6ef285d50c63488a49055e0a94868469194e229b43068a7b0bea1a4444b858514fe4b7c53b86f10d321c642988a6f23d2160c53546918bea4b145348a71089e1cf4306869114ee292440b844f06c6193ca0e943114cd50d6334942ea86308f4a15942fa5be29faa0ec2a50d1e199433491bb14fd1a4640b881f0bea193c2ef85af0cce2064348846f1492094c34746918c1e205c3e685f507c617740f186908c1b4b145348a6d14e250741f6860c8d23193c1b18a49054a09942348690a83b4b145348a71283a1954306541d94f24b145348a71285e5074306ca75286229bc2a1860d285950ce97083f907ae148a306c7010e5a181c306873122721da41858736a86315f42bd8a7f227229aaa0ec6990b8217d42fb8a770dfe1cb42a1941d14dd50be227885b104211ac25d8a6b227250b62c28a7ea84b485c42454218b8211aca0fc82110b5507696f857d14fd1a66a1294210d3229a4a0e8a730d924b1234cc69914f14c5e38191ac8d33507c53e864f22ba29b41b186cf0dba29c453d8a65089e0e345338a49047a1a64a158a7e8d331bf434c86650ec91a6634f869b0d3220643f89317068d50ae334839f27495076a0e8a7f176e29e290dd21b078d50a63a187092771509e410887ea83b5074a12ca750db229b2a0ed425283a2992a12d41f14fa197ca1394251491509ea0f8a7d0d2e1b243ac838d14ce0e7c8c5866914f1509645887ed283e29f434f86c90eb20d8c1c68a67073e508e11e8346a84329f4a0fc6d514d9507636e8a6ca80719a437786012806462a8e3c4d3238d5026a0488b4a83706fc1d2914b23155066161915305f6051c08a54178c9a0e0c3a75415906221da9ced39d1165504630085c328221c6aa09c6010b8150464188890a81f05348f3540da256462aa05c5f70b81502640b868ea80f1c0c19c9172a80b1b5c1b8874aa807464c34654018daa1d22391d3fd0286049c28b83130e454ffe26e84e701b212d29fec0f501ee1c8e39287230d8d0486013802102424e429fdc0f701ea1b1a9fcc07b01a602829fbc67f05214fd606a81c6a7e7039c088448f8c5a18e42444487891e18c424353f1890611d432353ef859a09341af53ed828a04520ffc5e303fd4fae01880cb0ee54fa60bf809ea7cf111c27353d18f6e0fd42de81f88f8b1ba42ee44b389fa0f4c1f744ad895a12ca155c7810f8a0aaa9e6c87105692ede9e893cd054221c4384912f0aee2eda9f2c0e509cd4f8e0328556a7c311f427353df81be13929eec06f00d615429e6d3d527a24f349ee81c31ede06b40d99033201e03cc438812726cb01ac9b253dd855e1a0c1419126976f15d45db53db856a08c41198734a7b318b431c848aa7af1c2489753d1a7a24f562c781caa7a7138c3fc83c8a7a34f4c9e882a505424a3c8f481c3211212f458f53d3a7a20a9415482a10e0e1da494791e90b1e137423181c327a6139406c80df1ede3c3403a809d0f161e442bb80aca7a7111c21c8445211e148c84585250d661cb4185906d0e2e2f9c2b68bc087e317dc1f853d1a51e0abc9e653cf81d604529e6c1c30b1e072c83453cb81b6499a9e4d381022a156437180eea32f19348cb53c788521e0a9e2c64d0dae0df43a553c38e121da29e0c70d0cfe08242f8447f879e1a3c239c8170ffd0c96239847f0c8d0c7619286bb06394efe09a80e70a22047a9dec8290f431e8408f40f981f21b1a9ddc0e7021d4ee616086c683bf077c0fa53b78ba218629dac50b0aa14ece076811486230c4418386c6a76317441fe53af88ee0fe29d6c07d01454eae0448168815b01d405653a980f6034c05a4763a256138c3b153a78d861adc19153a58e7e4e8c40c87f1116a1d8a9d1c6a10d52450e8c59143068d4e8611581f4a32f465c3a4539f845a07ca9cec80d0e35308e36c86db0d9a308a9cdcb410702326a30dc61b2315419606180c120c94e660a382ed06854e5e06780c51ec54e5638685f2905710c476747c78f8e20aa864c2830165431683390c90b2e43129c9c6cf0da230929c8d27f0a4d467637a91b1233a215a9c7c24104ed4e3603d80b2915f10dc457538b8dea46c49569389901a22ca9c3c1d303d94e161b2837906f62932156c28301ae0ab29c1c37b079145463a282c722a14e060a4811aa6ff357c6708c511b86457c5c75363858e4d8a167c2cf06bd4df61df906ca6f71f643a6537981b6029a9bbc0d501714dd633e82070be54dce03e8168a6e31b9c1c682c30eb218cc1af536f82160b829b6cc2f22be2dda9b5c6cb0e994a8e36a92a2a68b0b1c1d7934523754da616383af06b94ca632a9328a6cf0ae41b28348a6cb019415a5363875a4d861248360a6bf113c237535d8216141a9adc8430f4d4d6607d84f5004a05a29abc6df0e594cc63819330a6ab118c2b353538cb21d3a9a8c383266d4d3e0798126a69b0e848be534b874208e4987529f86724a7a441c161073a220a9a4c1cb268f05ac81953458c760d82441c36b11054d0e1209130a6631b8c998534180ca045299fc67d0e1610542f7533d82162c4a99dc1eb0db6170a99cc37110bd4a7e160929ea66f1b543a653358dce1d62438c7090d0621c2999c6df0e614cc619c8730a65f1ba4363532d82c20d32995c1eb05bd) (ReplayFast.packedGroup 6 0x9f613e82870c8d099607482d90219027612c809c84bb097430f8264a76f110c9db54a183a601143bf87810f721efc0f6829d03f9482e087920b0a71527e0a48114a2af01a48ab549d8416008c059549b846a08b42eb515b81ca456a9d7c43f275d0bce17992d690cf219c77581771de107d637386e503e937be6f7818302ee378a9f4c0c727d1526619c92d6a92f164c76a519b8106466a7bec1c31efa2bcaa4ac0c11c11524e19c8a1aa8d3385c09a8e7099bf17f46a54cd98b6e3364a3483ed19be336e2fb8cda99b318042fc8cd907da3552912c5b50b6e30f462085fd187d39ee73d92251d09524609c81311c494e368e2879b021d393e069938c9bdf393c0ba8deea91f01dc04c53a18b6a16ec9d0548d82921562a45c11505f9522617e8321279f04f49e74c4d828a0742624cc4d1891521e2da85b928e139ee10d82151cf53a0601b80351d0147de0e991f69c3b38740c081771c29387670e81731c9d52160a393b2a907031c0678df2a903008408a547189020ffa748ce911bde05fc70e4e9183023a42a28c6b70d82148c31a863d0956385c7378e6d1ce25144a3842f185e2286aa3fcecf0b2e3b52a3ec04500823812748c1831bbd3a267448e9d04223a42744c21f042a3a22a3dc5950b263b2aa3cce6f02e63952a3bd3e11db951d60338065068551ce036806f0685500e3259402a7c316d42db93e0a8e3125c2868ce6a8df16743ab546d827e071aa35c14502350d261a481890f5e1fcaa34c5b50b6e356ca2ccd4f0bee355a9f0d3e128b2519e2fe860115f931362fb8c4ca8cb03b408c5463887e513a50dc5b50b76286aa30d4611b5618046d854618bf217f46d64e6b89c61f7a405c5bf1cd51e8e40587a2a8bf011c0218e38a8bb1adc3608526a8b73b7476b87171d6151662da85b728af2c1c2fc8afea8ab0d34314855ca50f19541f69286a8a73afc27e8ed6a8a339ac27e8e70a89f16d42dc83fc918f16d42db92af23562532460c8c3118e01c245fc8bf118201c2a26ced71da2165c73b544b88ee10fc1fd54498bee3b729f0c5b50b6e2c3e5808b0f0bee2c2296bc1470235481e45887ed069137de6fb817f1c4d48162f68732a3f73abc1e28e9c9f3316d42dc8ead88820ff274dce731d5a0f1474d4f7d95ea17dc57b4f7781be4f82709c6b70d62111c8fd4a1b845a07d24e1c11b1c5525563b092072409253673b8eb1078a3a8244dc155190d1e1624c889a8bdb16d42db806d00d6184a2e9c0e509c9173e372875e8b9b19a4377918a85ef010c17b8f54862b1e1429c4303a5ae132217bc0451efa011c7cd8315061e3e2c18186e30dd20eec7cf85cd087a10dc7d182f71f31173637486e3008a3df40238f9b0a423e642f68fa305ef1c5c2e989c31eee13f417b8f488777050c28d831b88761552181c0451efa0c3c7c58315008e3e6c8ac8f4907763e7c0a1851b0876155489986e10e4a3e64181831b1f450eee8ac8f49008a3df41878f8b062a011c7cd85cd09fa3e6421b83ba8b9b01147be894505b23ddc18185cf0dc23e8c38b89c2877745647a48315008e3e6c89983d70a4217341dd8fa28bdb08a42f645d38e2e16fc50d452187ae0ff21ddc315008a3df41878f8b0e2e270c4aa84fd05b23e647bb85d307f90c6e7bb82d90b7e253218ac3bb1ede04fc0228f7d008e3e6c7098e11062e0c6c18a830f22f6147c09343bb808a3df418b830f1f260eec7c5451f8a3e1484363544783ba07c21adc2c70e1a0c82126c2cd049a0d6aa22c5dd045e1752a09c6cd2825510e06e80e50911313e0718c4ea883035495b543f81c2499aa10c3ed284150f62b385a6a873118c2b15335871a4cd2a0ec70306411be62d786f894ff1dd49e24a6fa5b64654348452ba87229bc538941d14fe50f42bd852aa87b50743848a7ea8771d249598718a87350748dc8a7ea10f070c8435435875e1da2a18c403096e12aa893c681224d204e409889ea85b229c40b868c8a5729ac340852aa83b16145385317882a1c2c29152e38e0629d28a4c5f50d1929f6300871894f7058482d4a758e8a4522534c8b3101a1c62532d1e3116e462a524c20b063d1a6619493168c1b17dc33386908b8f29f427dc5c714ce18343728a7514da13ec3ae8a6907da19543738a650d6a1a6453884ed089e29242e48853108615740a8835d075e50b2524c1eb1491171e30686e714ca0ae43728a7514da13ec3ae8a6907da1b7c53d941d0b5a1a645248a7903d6180497188530b8d4b8e39f86990f1213b453844fb8c1a1b7c53d83630dca29d43738a6514da13ec5338a490cae4b8c53c44fba83a1a6427d8a78910b462c312834689f70ae439f832b0b5a1804325871b112e224490b87e1110a170427d82e089f31f8c406888705c213e438e542f8e3648d64068878a3430a9412f4857865648d2348c6512341183653c860d14f650749628a690d32193c348915d0eb229d431686310c0229b453883ed09da113c2e0885310b6204c410882d08d613fc25b84bb0a6229ac53784ab23d24b9c2018a7f10ae29da348c6910eaa292415782a5219d5076378942f14ed4b8e53d86010d320e34a0e8a6510f207ac40285c28d230d8c962860d14f61d045388691286218042fe8a7514ee16d42ea85d703c62924a1a8a67071a2994157832b054a42c411683430e1a0b1c03692e2a86b))) (q (q (ReplayFast.packedGroup 6 0x192c30084ed07da113c2e094250ab91dde1bf8776ab4719b434755a19f1a41c40cc9016ab3f07bc0164553875a154aaccd59920c55676ab1956b07f1468e01291a2ab3740940be8f06ab333c5c0ba9038ab2f0554817559580a61f74264559380d2560e03681c6a0cf1bcc298871ca07f419c7ef8173207d1f860df82e107921f843fd5575ab0655d45c754bd86f252f2ac8c227041555762fe955ca9eb037ca7a558fa0fa0a4414c822b2ac9563632585f70c1a505499d558b821606fc7dd55898286049aac3c6112b0b03840e353f784124fdaac1c2a5053a2fe2ac0c5fd1b7d55fe07c8168aafb01a48ee557b89da1572abcd4d10baa10f4960557781ca0ada99ed33d18a155d61508b2caae70a448eb8298859b0b34a9c8360aae3185c2eb4205840a0a3aab7c3f92583511430b85d4a303197c3729563007e55ac2da86c701f20f7c1ed864709ea55bc18f944725824602ab7c6e50cbe55aca4d81f10686460409192c1064d55aeab1806f088655aaab6d1a9041555ae0f885d6aad319441305567804a13d291ad2350e31559606b82b6aac71774a2281f09a6b1bbc37b8d348c57113c315881923c621244455561aa724e7aaafc07d01495576348951da34a21d2a45c55f2a395066300864b242e1f3440b941304c211a434a539f858650640769153273e0bf2a0cc2c3283207cc035822d2915556e104870d27820c7c2fa83290e3555662fa868ea2ef09248bb555785425022990c679053a08e499055558c024e8a0f0c247040a078265ccad31972025c5b255538ca61b4c2e155518cae0a74130954f82ea0f2aaa6c6ef0d961fec3fc87752256186c3a553a38cda4e8aaa5d4090dde0efcaa3532188a24c849875549aa724fbaaa3c601273b4e742e654098cd2192c2e68601281155161b2864b2a761df4a11554386f20a7411c926eaa830dec1bc8a52aa7f46ec31d9530aa7b1bf43b6553b83d608f48d051d38542474aa9cc023004e05a2a92c62d0d5e1db2a17d42f0d1d4e269c485ccaa0b0e1c11c829f228e49bc3e888aaa5a34b448c555038b0a34fa99cd40523c24ce2a11c2b906da508a66fc60119bd29961b48a648f4304ac3d0531f8e8a4c7aa5ac0cb29694a063a2928087bb013c1ee54df8c9a54129d1c64d2a05129e1b384a687e7109c1f9412180be0482310c621274547e602591f884cb04cc132409d81920272a56c42f29594cbe2da932ea58308a4a6f44b3884e12ca0ffc21503fd4ab637f92c08b671bc495641db8b66076a3c3c5b30f0d16c6220855487ab16c41ea54c181ba549209ec13d29814ede11793b687f7110c1fd44df8b3e137aa9bc707231d4e1e1079386a827192ca0946f98ce21be29bac70d26e902b605f80acaa6b08ac0f95065818a41929cbc0d1272d21ee37a887a84ff089413f5533846220d2533c52b14cd546e069951a8a4305149d942f780820bda21bc4370a4145e621b9178a0fb00f483e552b86ca0a84a95523986fa0a8491c93c4aa630ebc8a2552f8fe654b63bc855c90af1b4442b520b826a482aa95c39b2436528aa94c1bf079129961cf815714ca0d2a69cc5851a71549e2248558a3d708c48f5552584560ada179c14705e5548e21880d10ee5548606f80a6aa3f11142aa551d8cc61d7a179c2f3296d546e03d93a90d0a02caa8cc685256d545e037806905694c660f8931903e5545637085d6aa2718c425855118a8614921f7c685095d002601b88090f0600241f7550f81ba53d2a86c0d7256d542e31d86450969542606f847d2759456e11785d103e600ac9d843d987b20fe2045c23322b5022604580890c8d47e609f91f8a5f31d1497c5507889a11aaa82c2a525b64654349550385421a3aa80c6df258953fe35986b90e6121ce292870110e6148a21cc439083133f6a7f8cfd0b0635c2a7fc5890afe3422a7ec7430d061d9435b8646a7c705140e3429780d24f8a147c2970c760a3aa7dc5af0cce4692a7cc6072781173e32f85ce9f0302ac7c0540b8c96502aa7bc0d5252d53d603e80a0a9e71934a0254f18142121aa5ec1eb21254eee09593baa96b52d424b94bca9df471441f853ca9db0fe4a6883d9095503e607d80f8a9d701d405f809aa9d3074c0fe54e7806e10ac8e244178872128c20b54e5881e1f6c02941c98b1e0722904c17900ee032c90494cca9c7166c0e454e1894602d29dfc59b029a15623d1c49101690fce27e83d3277e1e8c1f954df8bd6185aa6ec021014152fe0a794bea9b7110c1fe54d9887a106aa6bc4810145535606d80a2a9a7036c050532f85824cbaa68c3d7086e0fe2a67c4410aa1533606584690135532e03b809aa9931c1ca5254bd9052209c401878d297a109420454c7846a01c2a62d3fb024d530e03d80d3014553060758126861b0c3418286c6a97f08d41a154bd801e026aa4fc0ed293d4f1e02393c6a977005c00f8070a973005400e8070a2e345c408a54b781de0452a5ac425092e1322a59c06500d2156226fc44501c6137aa58c11722e345c407754af89a6153a03fc07f0102191a3d0c0e70f410fee2e883faa763110c9d854478446511a9c6c033271952b61e985e3081552ae0a1934ea95300e406d8070894312842528646a94f108c1e9840907de1edc40854a58d021db2a51c3650736217a254c6cb0e95129e1cf823d0ec50a1e25384a90c8d) (ReplayFast.packedGroup 6 0x32561c6966e869f0d140df834e975f0a74aee4b7d854258523f0c0892b9d1c760c28efc85c30b8438e47cf95ca30ac19582b9073a1f823e2c6cf0f8a30dc57b837b2c024dba3e2c6cf0f8a0da4afb960f108e1f8c9b7887117311f16544832b2a5621c453945d7999636145bf8c9915ee0fde0ab95f7109221343e687b123c6507a1a7c1cb02d6054c817427985821c242b186e70e861c443e2968116fa16d432f85cf2ce20fdc1a782a5047a2ebc4f28ae51982025cae28f1d0f9e0abc2eb827910421a0c1d981ef0c8e46648bd91b719fd2ebe15287090e862df499784e92cee2ab4b0a8871175d0d3e3678b4d16e221c41a74b7dad022df464a8cc12b5e360a64ac2a52cee2ab466486012be92df65a68b7116fa295c0ab95a48f8b0b042b195610dce1d0c3888c5b190e2a745a08c9506fe025c152865f0f8a173aab0c38d0b9e5582b40c36906ce295aab0c6e7071a0b0c3af86332ac157ce19595f2abf3549c22495f8acff19ec2f755a38542568ab3ec441080121be4379506a46b199c2fe86f1246959ee1cd887710ea22043f687d3100258f21a7cb27073605841a756798dca197c2ee555d8b5e199caae5677847a0d9c1ce95e2ace70a84b3955afa8261804af6921719fe225c3798d6729920eccad78bdeaceb0caca9556738cda1a4ab38c03f007a1772af9c3792be5567eacf95d6acdf0ec48bb5433888650cab36c6cf07da49e4a094c658c9e470c3478c650bea4cfab10c7fd108e56dc4388ba50542588264acc99192a21c4ad78ba4a56351cc958566b8bea4f0465052ab8cb64b6c14e82392556229a451c12509e603f20f3c1e707ce0fac1518331114559a60a091ceacc70544b31566784720a74ae2407f80fe0292b32c1532cc706fc0c555d9891657642465661886a53bab2fc10b2c6559161b59644ab9b57341a6565d82ae1572b2dc6270d520d1ab2cc76f0f15595e0b0815315e159562198782aca741dc1a99070aca3042c4ad564f8d0a12c2b26cb8b0bee2e32b25c1330a05592636a9645ac8a1d32b23c67910315916b20889eaa9f08f415292ff2a9e55a2b21c1572c095906271884306d64582b1fc04d009e17cab1ec2a10cda58449c78193079556ee33395baac7722943a650678656419a5cdcb9b053a2cda5f2cb77053a2f92b1cc30b0a4d58de1d0930eac6b05442ae5633837e05540c4561bac3656dab18c1dd041558be33385fd0de2179ab16d217282558ae15095c8ac530d8ca9f5627870654a2b12c0e90219588e01980370a0d58860d781970799587e2fe86f10e35587633085d8ac3705449a25619874248e2b0bc5fd2745571e0a995c6ac2b055c1b4839b0cda581c3ea87fb271e06841e555c7873a4d9a164c2a502a60e7497f84e30ff2571a077c0ef0231078616481e08feb0584adb87f526cd584e25d9506a4af495c2e455ad8db2193cad6913e8d0f0fb436c85ad089e193c90b881f103244fc343846aac230e6c120834aa6df0cac9b7541f86d208f4ae28369012e4bfc1de818aa07f507c9af4f1da07e3c72b07c36907360904b0646718b5e19c440c560d82ae57dc3fa834aac17210cadb55f5873a06fc0a983cb0ffe1fec40b87ed0696187cafa55dd84820e6caee46f38d9e1bca91ad2350d2158261ce83c6ac0f21143f696058aba18a41a550678d9e419ab01c89d0fbd5806afb88430fbd4dbe15c936ea8270fb4a09485786ca215aaffc84309c64582afec209063d57ee2398690abef055cadb503f814e4de40528065004201f408a903ea8ab1c341048322a26f1804afb489d9086138ca2a46f38de62272170c6a505c1175e2eb85dd046653440e69136abf301ac30c55f78ca2170c42e88050fa221e412f95f58c4a1a3a955c7cd04c11f161fb87c525560bd4aeb80250052029408a86111e394aae7ef95a91ded1f1604b82a501fe0bfc0f1825d2bd21f221fbc2eb2bae1f142eb83f707b64aac386932eabe719440f586012822170c3529232abe30554adb935b031957be25d868cabdb19ac300864b07da12eca0995eba82a1a32af4c84302aa56daaf3d0d325ae3faa90dc3672436508aaf2c26103164c463d787ce84eb19b43eb881704ea1a440fd9310a30707ec194831e869f13b433682410e7e193cadb91830d421aa439f8847109a221c8f18627069d13e636784f8a307113c8c155b988b256e2aeec1532bb9578e2768161089e54bc89855e188ca1a4aaebc7c52bae175aaefc36906ce2982ae8c0252ba157761a584e30ff25722aedc3db2bad576626c83fcabaf110c1fc55d589a6116424555d38cda1a42ae8c02902e1573e07c8170ab5f19b415083ed2b5d573635488188f531ea43fd55cba8ea45b2ae4c3a12b8f06fc1e555c5812e19741305183a30656daae1cfeb1e5205fc83855c18cba2062adfc3c31ec956f60c290708fc31b74085837b0fc13d960ce81a11e993d2e7a5900b03663d927a5c19d03423d2a813c17b204d470e33591c2ab7717f434755b989a612c26eac4512b7137066ea8dc10bf2372a6e7c6011b9d56e611c86510cda55729b0c3b126c1509636c83ed284a56de27695b0ab6b05540df8faaab6706fc7de54118c965042ad8c44f0ab956be3258601282656b6a0a868eab571e244295425a84a1722ad4c0dd014d569e316863909095586ab0835ea38f198c8e355a58db2)) (q (ReplayFast.packedGroup 6 0x2be404b925903151f3e13c82c30d9e36245b88ae52446025c45492ab0f5e2f7cb3193608baf29943e787ef059a158c61d832b059a1c4492185d694cb1fbc3738ccc8fdf1fd413c82cd0ac229943f78a7b16820b34367855326d205445934b41859a15845328d8918560df483347ef9b761fbc61d4a7b859a158413c83af1872438a532c7f514ca09e4161839906ba05448bb82cd0d9e29ec593d5b70ef222a49b783a117dd29ee1d08bde94cb0b342b08a651b7643dc1c08b8294cb299416685610fea09e43679369075e054487195b70ef2557c0e588a91e5e41dc9b7818315f1299613c82cd0ac2362c6c483af2442438a3fac2cd199e1fd41cc82cd19821c242c194a5195d1fd61668ccf059a09e42b18aad075e072c0df90768fdf0df487b47cfaa7e09e21a7c6e7193509e61a7969104f10d3e3e7836304f21fd41cf86ef069e2dc452b84ed02ae5834b0386250fdd0d3eb3b82cd0ac60d3c57247eb8b9a1faca0947cf84f229ec2c2839f22ba360c6c287cf16e11fd61cf86ef059a33042768aad169a055c11e92ff14ca1fcc311952c8f9f0a94a0443f7859a16146604279859a09e46678d8b193a2bec1fb8b828f8b0e743fa45d7999e173c8698daf28e60fb420090e884f3175c13c8bff065632641668c5b0c9e321c227873d10e258845d28b41164e0abc406866d0472557474f8c7f10d6325c43b8c648baf09e43e787c5181909e661b82cd04f2175a606c2cd181a45ec5564ccd859a326e2b1875a986f0b343678c3706c6326c6678d8b193a36ec3a6889f108657dc57d4c9b86c61b3c4388ccd19362e943a688a7102e4b7c64c9617192d33364388363059a55846664bed964e2dfc14e8bec999b33346c48bef04820e6caf14c37986e4e0a9cdcfff224613f48884c37986e4e6a9c1c2cd0ac243da921c37b15f548861c08b708c431cec31051818cee462a3f7c8b123150b363f782cd1acf162c2c28d66859b0b3438887ef0a9e35d429881cb24422bea8b0c32b06f654a2688c5b50dca29d25f8c6690c9a4b42544c32b270522161c1874c8ffb042c7e447ef859a2fc433187ef2d1e4cd43fe88850b0a0cac572837b074a06fc92185cc910b161461547fd8e221c3c3678d8b18762bec195810b110a1ff243ec37910f922161cc8b8318762bec1bd8d8b14160b1c3a0968b2c664d8c12487ab2a721f8c8c082e503d636ba3fecc3b15f60dec0df96330f520f223f7cbf12c021fbcb48839f09f2173445a88b1116e1f3442287ed10021ff461584ed151257d4b2147fd8fda211433186e70eb20d8c8b08ae52a9e2dc23f7c2cd1a2113e61cf86ef0e7613e2356c7ef0ff9188631086ad110e478c3fec8b3110913e619582b906ca1ff427c86218c4e18823fec36506560e7c3f787fd26ce065c1e45601859a05ac68896012d23161464356018396579c57b52f7837e054c8154d1182d6072c64e95e715f52fc65f885650396068c8464bf1859a4bdcb478a7b2c023444b488bf0a5ef49b46dd4bf1859a1b3c3268bf125ee17325f8c6cf17e20a8433691970bea17f499f8db2ad2706fc8464d11859a33fe688858d0b0a33fa688cd8b0b063442b48c3ad0aca4402b47c2cd2d115a367c781a120e930e6b468c3906f22e02b46c37d07022cd2b45c3a1074a2fc2b44cdb72d0f16146c2537b8cee0e8c1c1937b23155a1687a9683a1d613f47f756818cb60e049685601990e161464e521b888215628e0c43d0a4940a6359852c9dfb149c29284f10831375684690dd078a433a61bc36b06ce2e0261ac7430d06470260ac8012b912e662fe8b7d8542465a166cb7d20520b8490d82cd0e7a21c4b4091bb055e2c9c33d86811d3e30dc0858b99166a30d46ea8c14859b58045be902905c25a0c36782cd0a623bf2b41cc390aca2be4195810b2687437496b8ffea4370b846158c8715ca042c5b882a5186f21c49a282af28ca3f8a170cd85193213b45bf8af7186e042c19582e10a6235cc383918f17da0abc14e90b125ae3f8a814c87116fa4d0c3e784ed243645ec814521b96fa486c9a1cc371b0a45ec57b4b7dac022df49a15681953a072cb37c16b2c0706fc0aa9032ab5f42347ff817f1e754d0e9a188712b5e198c99a8a9d174a0a8415792478396491aad7c8710aca580c5f753439b6a32645d7c66326692df643883452c0256bc2768baf16fa198c373875906c60abc593934302ae05ac820534390e24d0c5394b7d95f22df45f74baf90e22bdc5f68369175e2dfaad7c8712d0256bab0acb27219d5806ab08709286a5802b01c2a1055e433ab00cc9910e22e9433682a10d9e465c2fe92df192d57d61b283691511579e0df95dd82a640caad7cbdf16e22ebc57255618e8e29ee2b28345069e05ac53d8ae4a83f3e3c0d99018a0cf30ac572832b0216579a63fcc7f20ce2ffa9a1c39b02c24d0cb0387f30faa1fec3bc83cb0aba0684311938ea6df4b6c3a4865916994a067c8901b033241da44cc43f08011f9e0b095b685c31b3c195810b06f6140c41b882d0fce2264170523586d2577290dca8914ae0cac152839d243545ee1b4815709da1b3c15c960326dd40a65be8b989e3b0824ab94b27854a0a8459342cd8e861c4446b88d915122a7456d8707058e0ebc52b95f315e61b949408361059a460277ec6cf153a295c91a8af50cf646ea665c1532051) (ReplayFast.packedGroup 6 0x1eceadb917f2c8506e637483991a321b2435a8885070606fc44f88ab0f6620041e5962705360ca450f867f041251541d6811d193e054c90a81b9046e4da250fc1bf143d220e1978d190dd21b245828885037e22ac40088830652215450fcbf5269a2e2a441c1bf0706589c1e783a1073a0a6c5fa8c9f04924fda42ac6b50d5e57f22ffca6517490cbe1978d190dd21b242ff86ef0cee21541d1968114b1215619785ff0dde3464364937a8bff17fc374832f160a346437483a1037e45f45c545e9808e01142f445ff9a320cbc37486c90d5e44bc42a88830bfe160c68a4883865e1ba43578883286a3222441c3a11a321ba43648241242a2b9a42ac6af225e344c2c18d8c8bff19cc5cc432f8dd2220c1978bf50dd21abc8978bbd0b062f82197c87111061ba46df85ff1a321b8c6e1860f160a17f436486b50d5e0e0c40990f903f60bbc18f42ab910a22ac40088a90f5e227c27188a5101a229c40b886507060e740df966502a6589c1a583cb10aa0cbc198861f0c4a090c06482aa8bff1b243748d1911060eb41cc83b31446287c64f8b0506ee22140df8153242a229c45288a91156187c312823d0486219440b880d0f5e2004b3281892c4e0f2c099832f019236fc155c6f11ac20aac2ff85350e31220e6e492a90732346437486c9075a220c6418c6917de227c895943a9907320c8d8488387322a7c57e91b111621fb43ba888315cd4aa66e48d190dd21b2435a83a50b0a516464492a906c61d3444f912b23623632a2ccd190dd21614a1d88b10eea2fbc573543b8dde1b248d8918b0c4a485457e4dc98dd216145f04d938de219342fe943a90271934b1788130e913586b1785fd03fa1ed49554d198dce1ba468c8dc90b0a364a68cc6e70dd21abc8978d190b06364a5e1c66b0cda2f0a6adcd4d1ab617e46aa4cdf99be51626a8cd5d1ac218046a856a9914e205c9d14dc58bfa17dc6e2446f80da01ac309873484ab09542374c8b82aa07040e5903299071f644424c699916160c2c2857f18d232848f48c8282cf020c0b356a789565a9621d841aad470a848e156a181c20adab4fd1952ce55a7633482a506fe506ab4dc15502d6416aa63c447298d5a663ba92f4aaf31054abc51f7841e47dab4bc6df0ead5a5639485170d8d5a468658fe309fa4302b47d07f211613f47e4568b828a0032011c02500465672b3fd13f07da40fa8a0c0970cba4502127c0a52abe093c1af41178042019408b52fb84924beab33d55324224bd2b31c8170fe1511e8c394470be13f362da8fcc97df1b545f7434f8e820d3ab23c37f2ccd56f60bf95bcabbf0dacaef55578746555a090c05702414ca636c93288bd31bd42f456438daa488a89fc6d9227d4cee32b933aa94300d4a5056218bea17e42f78dccac37019c30c52338cae4cec0f59232910f0dbc1b98b3c8e0b1c14b3f4627908e213444391e30c4e0d32b0bc4b709155856373929aab3f01b4acf56078dce4b12b00c5fd0bf230faafad2c708dd573627684eb1ae14ace95992f4ab83197cb3852b38bf24aca437c44d10dd567e03284e0aae3199c346556d8c022c12959d2b322c555ae1208346a387193c8e1556186d20dac58c532d8e164cb2aaec36906ca2a12a96c4bd0d2554a6261864f0d252246334868c8c37224444787752256186a246c63909195356373875aa7071cfc11e8651103129f63668a7c8d5b20343564cb1897a130c658536f8b1635ba9b4c0a905254d8604b865d08d94d2e0ab95b0a65b10542965303a606053c2d252e9a5d21fca981c5a52a3e169a96ac17d1e194aae347868d2a461c6290ac37717de054c90a47f58dd21fd2951c15520b5490e07f82f88ea31d441a352218c9a1d22841c2312105328e2d68ca325e90f8620983e0a40f0e1c968517b8482325a8a1c23d06ea2e948f08346a1d31cfc11e90e3889a5702869c5fd0bc9419e1b9823d0ca257327e6c5b70c1e3b72797c07d29a939ae0f5933b10b20b8a6ddc2b9047a07ac1a68e6b05c536ae1d594229b0707ac1c28fcc999f55b41914ccd875219dc1209142995f054c1d592072315326e092802c992f19e422691a498ff058489887f323c61de44558c7e990f1144b234c7f8e961874abd4c658572188230dc61b0e91316e9e7831c98730e5c2a9487b8bf221ea61bd33f25aa4c5a2f4c66f0bd130364228775260655ea5ffc6011b552fbe1bb874c974b0dd49514b8189c64cb25a6c1f12ad655c25a0d0f521f21c5c86a4b278e0e1b1a57cc4a70f9129ee317875694cb478442a487d86561bbc43e47f5ace2567a174c2e90d8d1f3e35585068baf025c79543f7807a00ec180434f8dce4ee2170c4e328450b361d1918084f3175c17086ef04f20b345b8834f18560cac43e8bdf0ac630ac5b88cc115ca025c085936328ca557c77b434f87ee09e4166838d069d0fde1fb85d78b0a0b821fbc3f7059a158413c86cf1b12488c45387cd24422b945b880972cce3cec5ef955f26c50fde1fb82e18fea09e42eb836305c2362c3e7838d15f630ec5c18097021657c23e7c7f505c2362c3678dbb2446227c42195b702aa2bea170c5d704f21f3c1c682cd0ac609e41a28871055e585417047cf8bae1fd43e783968fdf0a749a547cf86c609e43e786cf0fde2e04911889f1086586a3f7c2cd0d9e4d140a895b7109a1de43d888a926de)))) (q (q (q (ReplayFast.packedGroup 6 0x56e45392170f9a22ac40081b90ca617c436485c107d6004c13b88a5101a1c6c38c85370e7213dc651862502b60ca427e82bf0a5e21ecaa981e30de6227c42182010cda056435a84131af22f74a2a8209027a3f52209c66d0cca0a8c0ac86b30d5e0e2c22c84d3146228b45fb84ab0962149c0f084130162326a151c66b0c4605645e18d091a26288c2ae816118e108060ac8d7d1b9a0e2c0afcc9f1b45056e0dc85f12aa6075c13b8603065200d432982d10d6a1abc02281fb04021f043da87b90ee64e1c1c082a304c2031c8fe83ca802706e432985f10d92229c90b85c107ce554c01a8277114a203444f88430e72056416886f10e3213dc65181d70bce188c3338a371b4615740af816102b6004a2f3c6c9037209dc452880d0be2229c90b86530de2170438c85370a5e35841f586f3102e219464181590d661abc2f284030bce1a346bf45e784ee1bc42f888a710ca179420185e7114a203436487190a5e06e490b85b30c06554c0ac82d10d661abc66e80d1232e35fe2918d7c99bb011401a8783294220a48cb84ce90f706e432985f10d92229c90b85c107d6554c452880d102e2194641815904ee0b44670887b19ba1bc4333919f0e321a3c346820f0a6e0344a504d618de24aca695c5831a59348e69182769a530afc13c86532802229c4529217100e2034aa991630e42078c35183292486140a691c57104f134662c18da886b705ac1a9835a9a2734842c18d9c868f478c1a34c83990644fa049c76f01261dca682c3a72439266e6be857f1b4517c64cd81b904ee18042fa81590dd21abc6d18d052c4217c421b907d27820abcaba8c869a0b19f464fc5831a4d321e86085bf2135266e0dc82770bf205643008dcc932f31ec56e8bd4910b15c42bb8d0890f7056496f8cc725be056465d82770b0632d42b8857f04f20e2c65f45ff837e45f20f3d3c118d105763778c9e82b3161413b86ef03721b9c36486b30d5e0564936858b0b1a0e946b78d07071634146cd41598372194c13b887b0dde1b242c683a5110a19bc33b8c87132e266c5dc8d0116a6288c9e0838125b6318c2fa954d114e22942ff9143242e20340ac815d032e0af4aa985c10e36079c1e54c87910a19dc13b887b0af209e42c586c90372321c68c8d13237a35aa68cc8850cde09dc36481b9190e365a689c38b17ad221613b83a503721bbc442918a993f4e2453e4c878ca6180497a86690dde229c452889f102e2034895868f0e360ee42e64c83a422590a536c6012bdd21ee13b86ef0372321c64f887b070629b444282cc90f7320c64f81b9190e194c13b86ef0d924954452889f101a44ac1668bc70afa2f145cc8bcd23660e6443d4c83993e06e4643865304ee1bbc364858d1905327e64f85850b1a33a264fc3a504ee1bbc0dc86c90d661abc64491bd193e34162fc919d2362100c4598523101a4b4a64fc5851a7932262c2858b1a5d321e37385851a85320e5da867707464b441c18ab49903098c064825e8c07180c10c9552857f14cc13c4013857e004a636c37f2b9121ee406886304ee06e435a86af10f6460c2d94c6786d22b5261bc6690cee2f3a60ac5670b410956314825497eb105499692e726ea04948db486f87da21ba5f9c3af29912fbeaff889e97cf09046434bd98d5e463a283c4ed07da141a5e5d0e121392f061f6903f26510ace1bb815325a21a94965427784ee0e9437182b304ee15e46c3858b1ada2f2c68281b91782194c36491b5071636625e5c58d04ed2f0615986e30dce3692442d69911610e2e33e86e90dc61acc3579317082a150496143758b5a0dd49c188a724a90ace2c2827783721b8c357838b1796194c13b88851a46341497a88a7113e205cb208c6d231e2f0433691d325be347213bc2770dc60acc2c18c8e85670e2c357943484ef1b8c13b85831b3d09de5e581b90cd62f6405583a704820dac1509255056609da5ecc38b0dc6160c4388be68df317dc37c4bcb8dc61b9c6d286e70dc60e2c357912f0b0634a25ded69f24452d86a8b8a6581ca1382442c38b0d5e44ba3d9c583225e348a1c5c6e30dce358c6ed8da7110a338c1c587b2910b1b8c0dc86e71bb6369c2b88db91bae4bd445388170b0634ac4428dd10c1a2e42442d31d0afe35fa1c5c155162d0cbe2fb957083731b8c0dc86e9065e371c1c5887117e50e2e37481b90dc62c0437481b90dc62e2414e8d1907022e94442432f8dd21b8c0dc85851b2106e60dc86e9065e2f2c68c8a6516c22b341c584a9053a2e9660a88aa95bb0dacb0891e10951299637481b91a32196c5b0432f83721ba419788711aa5220e452880d114e219437886c90d6a1abc2f391830e350cbe37481b90b0a34ea0dcc885113e44ac452880d110606e4377832f0dd229942c0857d15ba2e641668bd897331b243598c3694cb221444f912b110606e437786e914c92b761668bbc94cb0b345f048858dd234643648a64910706e468c86e911061b24442858515cd29963a6838325b62962511c3ad0aa60bbc42a4883910606e4377832f0d921ad4452880d075a556a441c1b90dd2220c2c28c8891071ba468c832f0372220c3648a1f86d61d32441d3c10bea1bbc36486b5114a227c406912b2ab61bcc1cc918b0c4a19d444191bd1902485456e488398ce485455e41b983724b7c19741b98dd2220c19781b91609) (ReplayFast.packedGroup 6 0x4b6213bc47304ed1256120930f245a44c2239c58327ae343a22bd4a32cc6568a229c5b70b6a1852228c64d0e95104e11781f287d719dc8e581bd0ff21a5ca0643bfa5d6451a167c11928ca0b3a1c5c2a117490aae32c92bc84ef16146dc425180fa00b2100d561154e0e0c65341d7800200f401d82fe837311cc1e54159847a5832002c64b0c020942000c159000a09dc3648201075e0ecc1c580010372160c5d1892b124e4b7c5f182ab14e106e6000858303ae0e2c0dc8653000a08041d786c9191a341457541d7800219e413b81d70715057e02291f68003080400283af07660e2c0dc8653000a1b24357912f00022efc6358d0515810006357800502b21d94332912f04ee06e416886c90c0200045be8bb88003180427692f5232e229c452889f11520a8490b8817100e20343d7892302be00021c5c38b000a08041d983af07321b9c35783eb0b06001413b81b90dce4b7c6e58601077d0fae89792dd1a3d0e2e0028201075e09dc0dc86e90dc61b9c35785df0bf244bc1c5858318de0584307816b20b90e2e13b81b90bf2001410083b3075e0e641c583bf83721b9c6d08be91922192c15095a304824644987438b800a1abc89786e71a0d0dd61d0932084030014357876882b305641ba8c7306ea09dc10081b90ca60dac2548d3f04ee229c40b81b90c020e2c335869116ba0dd60028871071609dc10081b902b21b241ba8b9f0cf231d43008b7c86eb194c39c85ad06d612a44538be7179e16b439c865306d612a44538be708a219ac1ba8b2087170e2c00286af225e33a21c5c57f0716056400283bf10e22e7a1dfc38b000a0efc673928f17690efe0b081b90402194c00282770d921abca52839906d612a4965889f0d56210c27196048717056400286af071644bc630438b83720804329827702c22b72177c5ad002621d40ad42018dce08045e9815918f206e437486e31aba354432595a318ce59ea128c2a10cda50ba100c871000906f696d913d2395056610081bd02b22f3a100c201037a0942151c1c32119094656883a10bfe2d8a100c6e71aba06f613b81b90dce192c30081bd04022b54ad182a1110220046368b66840309dc0de866d03af06e430086c916f906f60de80050dce1abc8c78bd2837b06e400292f5114e205c0ac83af164218343b38bcc82b32f64002c159000a35140ac800504ee1b9c6b281b915ae0e0c92a88a7102e06f40eb8bd52aaa357a0ebc159000a2da43738d6503722b5c1c19255114e205c5118d590c1a357a0dec1590dce00146b28ad716d217c4364827703720e0c92a88a5101a227c27188430ca61ad463d823d02ae0d2c1a6899707321aac352955b0aba35643118882830f0ca42d9415b8cd629b204ec43d0831004e39f917a800b056437380051a321b9c002815904ee02742988d810a6e14d429780130b1e06e46ec864b1486291c2f886c90d661abc69693170a46374c20186f10cce1794430886310ca20c443c88972826170c347868d0b6608640689594813b004c2c78159000a1b9c6d484ed24d6290c5238dd90be209dc0dc82d10d922c640aa966d19ca3464696815b013a225c3798a7d1b021bc498e8dd2813b192c2d692170b82170c1f5809c82b713b431186670aba374c423931d101a1bcc6c0409d902e0554276868f0d1a085c06884c91052209c3dd87830f1a09440de81071032140c22a8837013a1ec40c3401382b200143738d231b5100160dc92f50be2056413b88a5101a1bcc0098005040200466db85711b45001613b80050d4a1a8c009887b0372194c2f886c9114e485c2e083eb2aa600d4452880d0de6227c421880702b21ba437186af03ae188c332866b0cda057c0ad8279057e34a4390801106c60bbc30182a308260efc6b8838b0ab9104e2b88d9c877f105499f85f30452186426884492236445c26394e4854719ac31281b90ca605643648bc31a42288c42a8c7107321d420adc66d0cd6188c0ad855d0716188c2ae81510cda05640b082a3263a2fdc9b18ca0871705646bc8bdd02c2288c642415b82b2056a0ebc277114e205c2f881b90ca6075c347868d01a2485caa98217000a1a8c36485c107d600d4452880d113e201c39c81590b5a0b440af85e70f021ef412884952349094610b825103aa07b20ebc277000a1a8c00985f1114a203437988a90f5e201c4538817242e227c0ac81b905a21b240af8001145e277c4d4801107160afa000c6530d1e1a340689553042e17041f5803519061e0c41484c90a660004390415f8a6e592c390415b9ae205646ce838b1a1100460ac86e90dc61abc0238a2f13be26a420a933f0cfa4ae496140018ca61a3c34680d12aa6085c2e083e707d600d464187390b5a539c3c187810efe1e6c3c787bd077e1a441e281ed0002140c00881d5013a04348d2818b0ab6115a002c01310f606e432985f10d92229c90b85c107ce0facaa9803504ee229440686f3102e227c641873902b216b416887190e36458c15f853709ee180c65181d702be056c8cb868d01a2001422984c9082620a44ef8782800b554c0eb8603006a00143c087bd0d2207b2209c4c9082620a498e8a2f0f05114e38c85370e72114c2f3c5831405114e34680d1006a4aac3c0876f0f7a114c0f682512349104e26489a923e5057e13b88a5101a17c400986f302b235f46e68b9902bd)) (q (ReplayFast.packedGroup 6 0x148c55b8c4d0a621cb45614c4d835a395a5cfcd1d156d17ee2fb8ac08997036c67a41c99d7e17ec0e484cb290e39ca405c6530da646ca265ce43008202a435b86350c7a16d42dc86b11bca00c440580bf02fa3e647398e691ce2326c6c98be7210239bc2578e6d07fe536c73387330932118c73a813b0e2e132a0e4c5fb01523afc31a863d1a2e2e7c7cc8c9b1b2612bc6ce81c9289e4f3c626858f1a3a35f464f4c4d80d231326c6cedd179a3b420e4cebf01522e7c6c981c91b3a18f464d8635095e366c75f8c9b1f32367c0bc8df51b1a37ca6cfcebf19363e647118e251b1b12646c64d9d9b263e6435b86c10a45366e6f881791c3d364e2da843683933afc5cf8c9b1caa02a472984990392513a6c6c50d0b22327a0e4ce530c7a3afc64d8635095e3e6472b86b70d8201a403681c90a46143464f4d179a2e3afa6c3c06d289d345e06d9583289d33d60a681c68bf717ec67a82511d7e345c67dc1b31c7d33d675f8cf5173f2e7ca274cf581523afc31a863d0b6e326c25891791afa3afc7cc85b722f21b0435b852319ee347464f858f0b6a3afc2dc91bf07f9327e75f8f9919e6327c67d838319e9347668e850d0a1e38e268ecec30a2638f267bc13f269d33d62da85b719ea33dc67d86530da61d2c45392170b8217d42fb85f924ea16ca2fdc0a91d7e1adc31a863d0d8216dc2fd84b11cde45e424d8e6d1f3239c4a2685230a1a16a46794d178b6a16e403e84812616535a128c04b01e609422fdcc9b1ce5132e2da85b71a3a345c2fb85fb099535fe076944f00da04526bec49b093a3b026bcc6b70d82012c02785289ac301249894d5d8b6a16dca304d518c5e1ac45f387589a5b11f4a904c4f989e0742694d481014132860248ca084a316ec2dc803904a10a061128281234d348e14192b69a43036c8b64d1f81aa45b268dc07b251534668a591b09a2717e42fb85b29947328c0c881931bfd343e347919508a12df635b85b50b6e1ac45be872e9a0b01ac0e34cdd81aa4f8a651ce31034a380a650c03b0b7616e404180ed0059327e2da85b90d624b141ff4c91992239b2415c82b086a10cc765482b90563b5264dc5b50b72512a648ce630bc639d2642cedd1d26178c7634c67846255da5f3c2ed25ad2f8e76e8ebf0b7e3a1a19dc33b1ce9286e2248a1a97bb4f3c21e480b901605fc0ba8e14943708cc22949c3a8a638aa41fce2f1c020664721480ba492385a29fc80f081113162cf940e89671adc35887308887451ca028b48887b1adc36185b70b760c8413f93a68677202c73040e1943616d42db8be701c2163c19d860f0bda4abc39587110672524c2108447087a110c74089c31d0e3b5c7688ec71d7e011c08d8e2b026a13f429f8c25107620fc0f487b7238a131425949c386762f9c2da85b7255e110c30783390e5617b42da8d531dae3afc27e89c286772f9c5ee80e114361adc358833b0e5a321476e433b86761adc31a863d0d861af42da85b70d6228845128dbf1dba49d42a58543241a0f746bb8ec70bc6101c7498d1b234e135c05784ae97bb2f8c50d4bd385720dc416f40e197ce16d42db80e10c1e4abc3958c61088e319c5f385b70b6a03843078339143636bc6d98c3b2b1a2e0a070ca1b0b6a16dc0708daf289236ca070cbe714363b745e9833b17ba0a9475082b701c24932642cbd329263a1c2df8f991d7d319e8b3944c97cf1adc2da85b70d622f9c30785ed18c21cc42248c6718f3073c4634c6f9d0e3a8412c8dfa98db3a1c75882d91c55319e2db85b90b6a183c35b86b10e62150ca6c8c670c6a18f42558cfc98cf16d42db860f0d6e1ac439884490b3e231a630c5b50b6e29b60348a6c97ef199c5374be98b6a16e4a6d409d8b6e16e404e4be794361adc358872f17c73f345e9c5b717a52f762da85b72c992f66006936297a72f4c30085f71ba12f4e2da85b72b02371a5e6c68b1d412f0e06d93e2976b16d42dd953497333adc56eceb1078239da50dcadd143631442da8dc30b6e373419c8b9894370b4456e8a1b17692efe2cd81ca976b16d46e18b8f03d63a1a56ec5b50d6e16dc3588add0c1e17b45da873095bb16d46e185b71b9a1adc3588adc976b112430988c700ce071a5d2c2b90db608f40f5926f24a20b7a5cfc63d0b6a18bc2dc843f09160ffa5ccc5b30bf23f325bec731089246aa5b3c0f323352b7639785b30bf23b7253ec4490c2529b60338612948f52cc51bc44509c9265e4cb8276946359444754a2da67a357a511c54326ad280e5868b170bfa2c4a4cbc2791a9124ae22291ee924f4184786825920d1248e13c827691070e8c15090bc90f742342ca911c90ab30946ac8b691abe56346a9435d872e0d72423c62d2a2520de6fd8e2b02fe39da418c29d054a24ba3e0c36b0e9d1ef632c86cb0bfa50b491147b38d5e1acc30a477d9f4240840cc908c8ea33e7438dc49d22291b9e3658d928dc73cdc82b81791ff11ad636f929a8d574a1484746a38876111425541b9854206e4b3946259e263cb41848f228c471b7c97146158096013c29646038b16163467c45ff8ae215e46d345f386e6025c974837325f917c6a3a91668bcf528c3be95428b6714dc2c28d9e8ab70decb2f45379bae367c38487b28a67196c90344f7913e210cad844d188b2593a13bc2771b0d131e34b918a8953081c9ca447389da) (ReplayFast.packedGroup 6 0x1a148aa84592a1649c4318829905360e64375870f0a5a4b843d9804f009616142bc89e52a224b044fa89fb281227aa375c58b0b0a27422f1c583140910261e980530fb64ed42044529874a0e745d44511a25e4b7c20e4227a7020004a5b41ff92462b2a002c005153a07fc5508005176e2a72002c2271546001421cc5851535089e0008a810d5e1b7c3708391154a2a5c54f837d15424f14453886508722a9c89792df044e2a5463486f9153110e621c800115021b7c552837d0dc22a7c32986c9247a163463492e5152910e62c58a98844f000435986af0a86148c29390f522664564b41400580022a041958aa70d921abc5508005153e1b9455293c5114a2034b0f92dd18d1001655080010b7a1c4455386eb00022a0419586c90d5e4b7c3b28c690d061bc400284fa83ff07fc55342158caa50820ffc56f1535074e24e849b220901ee01c85bb0b723582039c0c700f601cc0ce8de080e7031c03d8073290607cc6fc80c11bba0a046f481d31be2178c10a804916ce07fa10ac00b0b6a16dc01e8a0f0b7e379a0ffc0c700f6065c6f1407b80e601ec68d8c4680f7030403d8e1083a7128c0ff407b80f65424128819d1c7d01ee03d807303a6475a0ffc5b70b7210e20e9c07303e6074c0cb8e5a83a716ec03985b52a6a01ec24884a3017a065c140800b0d6e18d431f86c30b6e39247238e53295a074c86485e3102a1db41b08e5118d21efc07083a903fd07ce2238c4c81530f4c2044073819a33d40ce8e3704a2065c725400b9d7e3e6475f85b50b72536c0058073042a089c0548511001601cc10d8227041a0c3c18480a903e639fc0cd8e3283e716d42dd81f28a2314447448e35032239240cc819b1c0a0ffc7454511861e3a241878bb51cf501ce005820d044e16d42dd81f300e50ffe06b8d2280e702a473d8309061e3aec0cd8e408017089c05480730016051c9d98e5703224f3c71e400b80e6328476182270f4602a475f8ed919363b2c0678ed5105616d42dc94911c4a00cc9e3877f0f1e1e5c1ff84630902002c6fa40739b3a01ca086c77f0f1a2762039cebf0b6a16e45e68ebf1db2326c05485291db23afc64d882b044e01cc65085110f4602a409c8329021a312444a8dfb0efe014c3c687dd13b2327c70f94851ca5327e64d8c9f028e513c6d293b300d201bc267868b056e392a64fc4911c46385426784990d1637f494c8e189893521c75f410d9db23afc64d882b044e32843d180a9027216d42dc80330efe1e343cb800b28e237ea005c22701523afc35b86b102fe026c005810d05a2513c39694728a231e8c054813906523afc64d803f0b6a16e4a2783ff00b601b42409483112a1dfc029878d0fba13247608df313b2369472a817f013653ac8b28e090a222d9c71d49d982ea532a44ac033006a00c46cd8dde8f47327c187945e8a5302f4623948300f6535a039cebf0b6a10dc0548ebf1db2326c76780cf28fe04e441585b50b723b1402385291bf200c444a877f00a61e343ee944f07fe01a4231809b29d6132403987a31c1d14a675f94871db1089e75f8ed90b6a16e46bf82270a5251c46fc459781d24e32294cebf1db235fc11386b70d621ccc0548c49193620ac2da85b907fe10dc23184811be237d46f98ded008e1c5c2cb80cf0a524f3c6ef80331b3114a66f880471bea1adc36085291bc214444ec94ee9aff16d42dd820d1afe088410d81f31cf935fe757821d04323a745da8e84844f089c0548ebf289e01a403782b723f522560548ebf02fe05d47148d7f1cb5089e0548ebf044e22540bf81751c3635fc72648959d7e3b6464d82271d52367405480c7006231244158d931d4a011c9e388290b6a16e4a2783ff00d201bc2318895099e0a9415b8e94844f367405480c700621adc358873318923afc76c8c9b105616d42dc8d9f1b5e3894a2783ff086e01b42318ec327664f1c72b878f02ea089a6d7c0a9018e00c475f85b50e2e4f840ba8437193616d42dc944f07fe01b42318da51b32011ca2f93cf1c3d36662da85b700a653bc3ee84cf099236bc2bd8d989b5f17dc2bd8d909b4b388c9d98e549b3f02a435b86b10e6605fc9f04d9d81523afc76c8c9b28f532866c98ebe844f026ca7580771c16328472b41138c6a18fc2db85bb044e082c089830901ca4b326cdcde705e237b26c3ce5902e6389a6aece5902ee3ad268bc431099247d429c4cf5819a031c6f54c9f808e0114746480b874a202a624c139026e3aaa623c0cf292917ee2db92250bf6344c3008c4697d30e7c6344bcd88c60ffa054c0a91cee3afc7088d8727e92e7e5e68edc8bf716dc62492248393357413b40a99d7e16d42db85b9039202a42489179289e536c7cc843f0bf649d49f045fb9d9e126476244af990a275a054c1c9173e3afca3185b50b723afca6d80a90c6a18f46c984af1d8a16d42db85fa973f07240548ebf0c6a18f42da85b708062e7c5f49463095e3b3c2fdcabf0bf62af2626c5b50b6e46aa5cfc403039202a431a863d096e12bc5cf8ebf1f32100c2da85b9193e536c6264c9f9ce2100c35b86c11c6214a42888ab6989b16dc55f85b5157a1adc3588e75192217e4561830f0e652e7e75f81c90c7a100c31a80a9096e12bc6268f990d6e1b042918cf7173d313675f84030c7a18d405484b7095e1adc36086b10b6a16e4a6d8f99156a))) (q (q (ReplayFast.packedGroup 6 0x28a20ebc60121a100be4fa81d713d60a841c3817100ba018415a802f007a00fc914823f13c223cc3258c8708ad08fe4fa81d704820d144f582a107521be433b865106ce129ca1587c910ea112cab4967308ca12dc23f823f130111fe01c803f0cc612220ebc38724521cec4fa89eb05420e8c1c3817100ba018415a83a90cee00bc01f89e111e623dc3b181d72a0223fc4e788fa83af241c0eb864b007600f401f90931fb242d416c85bf038611fa3b1c37b11791cee02e806100be018c39d837f06f2230239dc9eb13ea0a840b8805d00c20ad485c89f513d60a840b8805d00c20ad41d486f9005e00ec01c887d0e761ecc3b188dc90fb27d44f582a102e2017403082b5007600e449c88c30ec73f8c790888302f20d4c820473b93d627d4150817100ba018415a803d007e321c91843f79062321a1c3c3a90df227d44be86ef0ec622d445888b70f9a1fb440083a31126285439d838712da0fdc120891106c64bfcaa888e48e77224c4be83a913ea244443e873b12a5224e4be83a90df227d4017955711261ecc485887d0e76252a449c9f512fa555c1d186ef0ec622dc40088b10fda22d43e683a90df259d44a583f712160d8caa788dc8ec70b344fa473b871a0fda233c18511790e1e37789f512da254c1c3836f11c90ea61d4817100ba00f40308467056a426a233c02f14660a844fa43a9805e28cc4fa82a1005e1d8c9148957122e1d8c0178a3313ea19dc39d817100ba00e401f8061047219440f582b1143a43047908e9f0dc20ea44ee88771316119c4354763805e28f448b86ef005e28cc4fa86772aae21f41668a1d12ae22d400088170751192619590b0875300f401f96710bb61924aac43878572333211fc9f5047219dc49e896124de0ea43b187c884771b7c3ac41d7917a017c02e803b0072241c0e881c524824c8a017c17113d619a40eb88cf120624944ce891b02e223bc8a388a7102e1f3490b83871172017403082b10c9a1d1c01d8039005e00f41528a6f29be250c2fa823f0476266449681eb2276224c7878fcb07ce53340819658933b05c4477800124522774498892d0c0229ba4ccc03d007e5872481c1d7007e00e44f5864d0cd2240c14f88cf2442229c40b8693096e123c0b8805d002a15e42c680b30b0a2664adc89e292071614481494382e200f401f868f24de17d4b0e892c919f1b2436a86d313ba26d20ebc9f5074627ac0eb8943119e27042e688b10eea4882467c8cf03ae26c2467c1d7128627ac326866913121bbc2e692d111620d8c467899c936327acb21889f225617344bec58513f1250e36586d51381075e0eb858512f9233e53f89ea83af48a40eb88b10eea590c4a182ab119d075e8d881d70b0a16344d889ef13324cfc2fa8607190627a24fac1710b0a24a24f9c64d007600f43469001214a21dc16d877508a127ae2c289f293cb28544c286e113b9278648b86f91215277601e803f0cc217724ecc6690d1d274612483ad27ed273e1f690c0939743042348f20935719a434849a78cba47320ebc76103ae162c4e7499d87ee24f24c9c043253925d60f5966691134d8c16391bd04121c3444449738b5a47fa4b8c64d0e9d25a67b7900f034a40ca46bc1c3037e235a4b2c38502ae36ea4a4c03b007200f477b82591fa1248e1f680971e3122567788fbf02ea3ec2415c1c3206520561c983f68f6725a437c897082e3017c02e806100c605c23d1ca3f138e017c030895b068628c419588eb00be017401d81c72b65178e36c928689f300f401f86612ce217643708616830f0fb489d41718bc601c443894b92976061c27c81710b0a271c2c28871148a1b540b493632c8a25ca0b8c8710bc601c4a5d94b9030e13e42c2857102e228220ebc5850afe27720b8c5e300e21be4a5d94b903ae05c40c384f9007e21c42c28973138e28840b0839d209e0fb4828855f131d1be637295c089f321c450084f9068a0eac0b888d5038e4bda27cc96503af05a49b141878bc601c44388399075a1be43d189651402162c2c68579139e26644f191bd13de1bd4337818713fe0dac8c588b10eea4dac4fc9229129253cc4f941878e1e0e643a089b10f6627e427c91b1129222cc160932f03ae20340c389e88f67150c3d943f780020b041fb47a38df2178c03885850f451ece36f96390e611e8e438857f0ae2160c4ee8a09134e1c3c4e38871075a25cc0b08399007200fc3d1895b0f8a4d9c4c787f323c6134c3d788ab146a121c2ad93c50abe2c623d1c0e100020b041a783f706c6205237cc3ad0732178c03888710d661b1437c87a312e615c450489c70f66256c1fb8363102a4b1448c9677131d2056b248a448f6705843e29367131e478c96288ab148a4f1451a47a38bc601c42c286f98d660eb401e803f10e22594500858b0b1a273c4cc91bd136227bc37c89e90bb617742fa865f120627cc4ff86d517ed1be637a89b107321b643d183290df20ce49c589f88df31bd44d886d909d21be23d1c6c509d2075c37cc94906ca3192375c6eb035a06a47a746eb9eba06cc80245e390e2012c024804f039a1bac2f189ab22aa116431886f9140a264c1d689750afe15c40b089e114161c3c29687b32a224b849608a391482272cad28a248bc721c437585e28df3013402486450c720a62375c6eb0b0a16344ce46eb809e073402680490096) (ReplayFast.packedGroup 6 0x6e60b888310df2244205bc1690a6d00e67a18fd304e63f6a00dc16f0036262c48b88e9012e05c4499829d016e017c02e8039038e06fc78340b782e2487a00dc16f003200044ee8a3302de05c449982a102de28740b8805d00c2018c00d8a3d0c320ad40eb401ba45200660b7817100ba005401e806103a206e405b823f056a00642fa801b126628cc4d2898b13320a8450e891703d602ac7b8401b803217d411f8387007a00fc00d81cf1302176c2ec86af0c55073e11f801b130a05c448f82a10032017403082b5039d006e00c85f502e2017403082b5007a00fc4cc801b122223bc48582a1190d006e00c85f5133205c402e8061056a00f401f801b07ee24b200dc0190bea26640e8801b053e08e40dc93c5114e54143eb9637133d006e00c85f5133205c402e8061056a07440b7803d142a20c41cb94bc803305c402e8061056a08fc0e8805f003600644889231106227941a184068033006c00c817100ba018415a823f03a205bc02f8063054209ac4c589172462287427c86070686192451e426bad524f1200cc26b00320e640b8805d00c20ad400a81b9016e07440b7803b007a0a847c28fe121320b6491c922a84d708fc0e8898513320ac200dc171037207440b78933125e248436b866b14de23ba00cc387002a01740b881b9016e07440b7801b00c61d9c20c8019126624bc49086d70cd63e8c4f984992231006600c806102e20e1c3b3820b04d6017415a8015037202dc16e82a11f0a42ec13990a685bb0744158ca1524622442135c03d007e176ca9285d8847f05c402e8039007e0184135823f056a272a11fc1b9047e26840b882a1124109ae0dc823f134205c449082a100ba05c403082b503720174031846309c2431a11fc171047e24bc25d805d00c606e423184e1070e006c96f84190e3605c400a805d037202dc7ce423f84d6197411c844d070e07440b782b1097628cc39c9147114e19c411f42b180ba05c403082b100c606e423184e1002a02dc0e8803905ba119c12c849f1dc90b7632e823900ba05c403082b10cf2113403181b908c613840e8816f007600f474c8fdd212a3a5c16e82db10d6438c43b88a70d261d2c519426b82de24441358916893f00ec01c803d1dea3c4478d82d904e209bc312446780ba018c0dc846309c200540b880b7007a02ac7ba426b8c9e074439c86d70e9212ec3278679089a017403181b908c613841c3801502e202dc0e8801900c2229c44f8825102e1a4c34685f504d6127c7038403192e1c14134820b1ef509ae25d864f007600f4138826b04de325c7478eb91c423a0c18482d91d4d115e3228488837306e41c3c02f146a05bc5228171126a07449e288a7102e4e8c2fa805d00c20ad401e803f070e28842ed86e108ad0e1e0178171126a05bc52293c5114e205c9d182a1039f00f401f8c868373073c37c81b8839f05c40dc8831122106e60b78387146605c4499805d00c20ad434081d100be00ec01c8015007a00fc05983a1039e44e4adc8343147a262c195864f21223f5c8578f151efe0b6c23481a10371073e0b7817100ba018415a805f039e281a1c3d13903a205c402e8061056a017c1a18387080f19242d9438780c2017c1a181d102e2017415a83870c9224c21c3c1d1278a227c27194a32c321a040e8832b237625ba0e8c95302e2246c150805d00c20ad400a80b303a224fc0558f8683a300bc4ad81d1225d073e0e7928883a300bc384895a82df05c402e8061056a05c40e8883102de00e401e90b91e42096c84d41d1922205bc01c817111de00ec15090b91fc6119c790416f8cee0e1c02f805d080e07440b8921f071a005c00a891d12ce23dc46481c5053a05bc29b46f982e220c415088ee8cef0e1c2038017071a00540b7805d00be074446b903302c2054c46a4407880e0e3a315c62d0ec90bbe32582ee880f018402f862b0686101c0b880190e1246ec16383af0cf62922315c38f080e0ebc98a84068a6f00ec01c924488cb1b6c9954407805e24641c38171126a017c02e803b007200f490f829d1fc63c8447581d102fe249a0e9c1d31f2e125c7ca43878a6e0e1ca8086f9005e017400d806100c611944e38979137a1bf489792df132a13844dc84190c2612ec2fb8a232226101c4d644658a6e0e1ca80802f02e20174030862b126a263c51a88eb12320ac414f84648c570e1c37c80170036018403186fd25be184c51184f50dfa46b436f87410eca4c5431a830c8a6f0e1c37c802f00be0174030806323e21bf44f4912f0b06267a23fc00128510e1e37c8387005e018402f805d00c647c446e847f1302186450a8a1902e224b401c82b112164b7c14f8097141e17f478f447f870e1be450a806100ba23740b8892d0076157cb0389b512960ac4485810b053e3f7a1c3c6f902e2017c02e803b00c2018c1c38931117e186423f891f0abe581c492891b056223bc08589491fbd11fe0b8892f12522494300864b007600fcad2967f07da05e47fa4387870e239c01785371382018403186f90c3205c402e803d007e0ac448a829f08ca26242af90cd217e16fc84b4465807200fc491438782e2487c1c34457805e1e8a1d4c73d0c550e1e1c382a1053a24421c3c6f9070e157c1d4806100c618640eb89bd07da26121d4c03f21810e1e37c802f00c2018c30c81d7146a43342fc823fa5be)) (q (ReplayFast.packedGroup 6 0x49843308618824b4cfc8d78229040e1054386867d2c7e22e4291932d024a050c21188bd09690636326874f114e227c45587d709c620043824113814a029c010934080c300c401a803700663f4477784811f9d00fe030818d007e238c08989ba807f193401880350b8a0e04152803f04b9171647e86d511864b3c910450581be1382275c4bb10610636030818d0706234a0c6c8d300c226bc0188033031a06fc0c7418d8f6222ac9a841138daa230c40388a526a10186089860d00c226fc089860d00c206344894473806200dc227864f2bea230a0c6c9f7006200d401b85b3054a19440c689870f664d7c50b882322ba1f44464418d806200d401b855f0eba4aec1b18a1704ba48bc46a406180c213aca808031006a063432f88f912121ecc480418daa021b7c3ac836311f222ec480818d11ea0e3447886dd11ae193c487418d806200cc0ab889d08e60632275c8fd00c313ac03095010a0a260c15287770b8a25ea3bbd50106fe232a2e2d501006200d401b825d0f96201440388d512fe197c46188cb0dba227449d933512bd14160188035006e197428287b326be207441188070fa2230c36e85c506c6097413182a5047a25ac1c689508b8b00c401a915d1426236c152837f04b9141601a850522ba279c3bb88d28a0b14141b18035006e00cc469896322820e3440387e3128e1b743e782e28a0b0d14998838e80c30184275c9bb2a0225dc32e8031006a00dc15285c5136645741b189af04ba212c9af40618a8614bc01a80370066018436c86570b92216c416850509d613b44e64061aa020184b3e803714260a948608031006a00dc85094c11e6501862979501006200d401b803322ba0d8c0308833103e1f3412e82a5006200dc4c189f10cba4d7a306c8cf119917162e294150c19171632585c4919f28ec89c88ce91af00c401b935f258e230a46ac6d92815233646689a2919f290c2c289fc919b160c4fe48c986c609722e2c035006e17dc2e2411393da237c089837f121911ce3d584ed100e588a089c113145600c401a8033119226dc44e8c6908e61b743d587cb129e06341c682c302a20d7c51382370c3a2432239c8c9113a31a40898a2b136e1b64506865f0d3e1a6c34b8473266a253a44ec69f0d3a00c40198157031a22743d348c9806200cc0aa818d0f56201c4db88c389da588a45fc2e324a2098a089c9ed136e044c36a84ed2c46201cb1d41138706237a00ac015022522f600a892a917300545fa48a3802a47e2449c01523d5022e00a808a9113005498f4883802a4e4243ec01524fd215e00a927c87bf00541ef433d802a0cf2211c015236d00b600a802c80e3005403844098846102233dc743164d082e341867b0415213e8ea81b1033e403a1dfc389077d20c632c8bbc904b1c04b4a46e980021ba2239c73d08e5205636d8964892b0e9c24a415f806a057a0adc64b02b5095630f825490271d1497d47f786da2e92283c6d90a0d1fce32a967e8f6719545e047a38d96204a3c9c6d5181919c61b686708ef31954a1240178d9a005a3b1c0d929c102a621180a880c7118403144f1875a22221f0c4f107c11cee2af91c685970b2c451471b80024be217dc00105f50c06000830085fb000417e4705874e58f237cc73f20cd1ba616094888da700049cf4089811205a234cc6d518fd1a1e366913686eb1cf41ba46778db648ca338c6db1b75192636895f28c4b0da4b32461d8ca246822edc73d0d0d176636694108b2f1ba4aeb45378d9a552a284c6ef2739005e3779546801f336400540098c9e584a001c46900121e3c04d8003001e005a280c50120f206dc7b74501834606847c942b187060ac227cd33126e20e34a4f929e893f0e342a940b7838602da24cc6df0ebd119e81081a51f41110e0c98f52880f064481043f789a64a54256951b27b10c4e18986c6870f0524a4683870e0215421c3c14927910bfe00082fe85bb0054a63410d80620432158c37d0702292a139c42b006e033c09b877e84d700c405f8772849703cc427423f80d2019c30b4227802a1ae439694ff046a4bba10bc6cb0daa35020ebc42b0866441a0e8c03300623bb20e7c149044d06e619c8001058e41f417f41718ca208e414f825e82df354c0f586db0cae0ae411e836d02de4cec735885310ba138c3e8834d04c605e456b416f86da354c0f586570bea05bc0b887e50f9a54ec6af41718572354c36d885705be1a646b1416f9aa6195c6b283451392110c1b6823d057207ac36d8657114e229444f92170f9a1f8c271913b04be32041318bd305c60d34217821d02f204cc2cb40b786ce508c19593d2811b3fbc0bf8f2a80c7092c058808c80c3142434e850080bf1fcc8f187791156157430e874e80bb0d4c0798326807b005403891eb04661cba01dc01501ca022c8f5872e805f0054025920e8037085c24d826f015a1e4c3e194e880331b54952957a802f00dc234842b0fed005600a801902de205200ac01b0032000401d803d22a600bc00a89190cb623ac0b8893506c6005c4c79647007f1f34453874e802f00bc00c801502e224d4000803d12320a7490f801b00be017401f806100c627748f88a350da619b46438a6e802b073c0df805d00be071c0dc8171243e005c00a80b6839f1c241d794a5002a05c402e80b30372487c02f806100c622fc46683a11f01) (ReplayFast.packedGroup 6 0x44924ccc98b11e2064c7ce496992d226647b081992011267e22284e6933b16dc2da8a7d1b190116022826b1e4243048588fe32082084c4894999832606447aa40d781ae00f2203c407211925ce157918f0725253e4a79040880f101c82d4443a8f2388a08ec973023a110c92e471d8e3a42324cad3450721182e3058070931f3f8c0b99040931745ac834493baa72496c0b484231275262680681b11ed9115e3198456930f3e64242424f8586093a4c2c36907060dfc5a34983a7821c824c0c3972a7d25ae4b58f46890b18bc31e848492ff0ac4530837915210bf616082fc92f305fc42c4921808624821ecc44107b101be037897892fb01a4032855492f7112430b897980d615524b9c11d200d082ea8b93650aa907760ee820a906328dc244471da4ca3ed40ba8ef68bbb050c4b943f390620fcc2ee871d1f5525de6588d0b196212ec66449738e86049c38493fa92df53c4051496d9fd205cc823447f88fe51d24a4c96d12923f124b6d5c30306060477b4949ab7a3c2a47ac6010bfa3342096c12d1291216642c88f5097a2aa2390d467161d10ee21d841c8e3f1c7c34b872092d705fc773496785820bfa497c2a5125d259615282a11635258eb008601187925863c794ea92bf37146e78dbc92b7011c02280411ef1255e32f956284d700cc01b80311de5077e0f881df04d524860238920929325247d2812f1f79255621184aa883712b421d841a9277020c25841d7884a075a20dc681096212b422f841a8f23033449d427d84fa0aba061c0c3127504b6098812c81870344061426b8b761b1a056c26b0f2202b24a9c04d044a01c24a8d0691f0e0664808494fa0d20644808484f909e3e4c83c81992039252e3198247263124e649c8276929304cc098812b2015251e7518ea10d8d250e43893d726ed24d649a911f0852445249ac433084a446205fc9351ec602fc783493f9e8206b47d548d78e06235a49ecf9d0332407a096c137025a3e9a49dd065272e3e0a49cc5fd17fd08ae115823105fd24d606380c11dc524ce32686cb1a1d24c615282a1164924be1508b2a925b0a941508b1e92570a8458e49258536249493d4929a0ae42240c8901e924b0f0c9be4923a1b60f1484440c381863daa23cc47907f5096612c8494924301047a8491f81860324770491d81ce047a48dd02303323e8a401c0d9100509ce3cb82728bab1b842ea49198876146c0a18556922b0534a6749138856482244ac62f0c7a1222433d0ab042242c2419c2212ca920c61f9818310cd1bae9c28a8106ce292a2eec17b02fa3bb21f9d23b11290c4e28b831287bb3b8c7a181791ead0c16aed86c683a7072ca8091390dfa1b7c3a0862b0b3a166c94992910ed24b7c398872d0c5a18d4194916d05e61d6403480db01aa0c14536830b260e3bf436383dd0b7a4b842ee82eb11aa074c48a891912261bac419883108d20fcc79a49199232442a0e9c1d3092e246688d8ff9203e0fcc88a462b8dfa1b7c3158756922f447479d8469222124566048bab18ae54ac65949139e7211a488644978936125c7cd40038856000a45ec2ff071d200e21f84e68e770a9459046dd8a8616a2341c6dd26b90b760a580e305b90ba600082e88ba303b49b9440b809222f21d9c3d3100620241f8840a8533008405942918ba241f20a0c14d0aa101762a99363058e09241d987090d060c7c1938291053201740a080d70e764a5a488c0012601243e0f5926f245e4ca208ec11d24ba06440cc8f5e921b415c2ca90328ae724342b7857316d524365bd856b16dd226e486889b153924360a9816115c9242e4758d671aea15fc6c546f9812e194411e844f2bee055c424884d103e1f348f1846d2b8a1a2437c490982aa3ee2483d1bd18d1240e37f873091ff1b7c3ad92010ac523f626b84d500e123ee36c86dd188923e62c2858d157123de2be8581156d23d626184b91581216657b8aad09762aea232c46510b244ea12dc25b0b7e1252479cb3f02aa2932478d04120ae23be345905c87530dcc1d4416f984a2da40b78c7a91d715e42ba85711ae1239e38088e691d316542c9911a91cf470439648e58af22552471ca85012e2cc21d4c23d0cba0ea246fc0972be1234e14492770c8d20560858814892b12544698b8a91bb1b2c50f48dba7a64d9a3e0cbef0f81235e00083390e5d125624a871125be2e144388b29170e183c15785fd0542434246ac3af278512565c49293262a44e45c38b2916aa235424a83af16851256150849516e52356b148b4306d22962469c58516e5233e36f9200919b0b0419c82fe919717dc99d46958c9e130c34a48c989da113c1f693291186216c2c8882108d5230e1f69279265122ee68995eb281522e6334823d054a0e7c1b384a708c24e9443a95e0913b19fc12483ad04124d8c278957301060a62428c06d261120ce80f84691df520c677c84691ff1208e117823505fd207632e91888fb31f6442847cf857225ca3bbcc2318821b746a7474f85d607c239dd4c9024d1a76152829d176118662da86e10d8d183616082fa8b8b1bfc30385238dc21cba230c23d0cd20a9457c956885ab16b416d82d52b5617221fbc73b086e0fda0c6c36b0319017e1b5961123c6017c455869d0e99081e386867d2c7e46bc20a933f040e08a409286bf10fa118497384b5088e0364038808727ce))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1144be8149038d018694880450c6a1bf43a181ce808b4f5c43880f504164b7c022806f00c2125c07a897b2956214406940f580de01140308143092e049c01094ab10a21d0c948863527fa4a2c069c98b032e23c2037c06f00c2050c022812700424a2a067c91320ad01be0308143019e547c03780cf00c2050c38487650b62569a067c06f00c2050c02287430dfa44e494881270c5a18d401480f701ea4fecb4b86190e523ab4ad3829711aa2492037c04500de11149eb850480df22340308143008a1d0c89c9291024e18b431a969727fa137c2a5850513410186022806f01a60a24241847505d24b7c23e8e4f083610ec23180dd092e530415a8061041a08cc118812d27ba163c490893d126a033a144c0452b5201ba069c49701a60a243a8804500de125c291950f02390a26069804500de125c144830d2a42169a186c3db09190ba6946827b29f90a262b0830c828306840ce8f5481a7011403784972a1e44e4051d3a912d101be24b804505d201bc0a092df0e86247c9d4951b01a6393c897912705121adc9f893ad12f60642037c2e91236256ca57895b0d02246c222804505d2125c03792df27f2028a4adc045092e4ea44a88501023a4c1cadf891492370ba4446c49706191d46a57830c828311f40a040a3911a028a174d139008a1bf49d492910c6a125c3a182e910a21d4448d807d0e4a55fa428c47d0bb91d4689c80452752125c4b4454f931e41a2174c04522724ea4174449789960112246d2df10a2449a1a8c4970ea1033e24b9595019e03147b742e99f4206cc8104297888a167c9ef40b9818a03447c3406f852e037c2d340458172011403781430e121d94897855508821232037c0b900de0ba405c92df12f60d442a7897d0b32256c9eb92970321256e05c854f0b32247e96f897b12350d4605c804505d20d442d384d32606247c90192770ed64a3414494fd0cc624961c983c0923f25447a583c5122b403c0d98f6e919f3e1c0db90bc90a3106c418c283055d15862228a64808b02e403780448a4724949468f0089eb234c0434045a7ae01121edc44510a1011605c804506b311144be84e0808b4f5c02280b912fa26ba1a8c0b90a9d011617480b925be106c21d8351028652ac2d893c3061609ac18b895b12f6262c4d68131008a26621a8d2df017225ec174891a861b169c2a742e9817205344be81c6845f032406590c6811b023483a4141888a166442840bb93c6262a05cc0b9253e1bf49488635017244e43a18141091a0ce446682e907b602ea0eecefb02fe3ea20a0d293055e4c5498386fd252218d405c80010282153411788d50c5a0e4c0e991392d2e17744f681dc845f1d0ca6241dd8dfa00043979291119a0b04191822f03b905062b18978817302e494982ae81773ab49d88522817305049488359017244e424688310c6a4a4c98a874306a24a9c05d83f3004a00843758ead09ea49ec370830c86b30d440a09291227212342b0883102d625a21a8c1410172233c4c040b9a2724a440a0848d06b24a4c89c931506a202e48ab9501072102e689c929301710d4637e874306a202ec0128021137e3ab2246c6390c5a1234244859912290d662b0913925220504418835912d102fe48f80be922b455c51b45618dfa1d0c0a18127005203dc07a89e086b34a4431a93150dfa1d0c1a983910dbe0d64ae885611d5920c631c862d13e2455c48a883093e3166c2cf93d8828327c40a049f3889e00624f8c8d502d524b60c181811df117762cc84dc8ac303e430c95672b9d10a621784292211050689c85dd0dbe05042b0892d0a962994a1e4995826204dc7f3492d8ac24a4c9ee91570569158689c85dd0dbe1c9426f814125be10ec94985670e3a169c9019345072224b226fc4dd0ac105062ee8725029a561489c84df0282166c4d04913835a3e72022c045078a0a9c79289131fcd1776948862d0bba26544f7c7590acd27b6395819093d306748044995a68a0e3a2eec9e90a964b7c89c843b252626542ee83f30b4e138407280d9268a24b63758f8d21de42dc24e892c8bbb44e49499377252218d42ee8466932b4a443169697132927ae82d8fff02f23cea4f4d13922ae4a4431a929312f215a40e985dd017225a24f3d22d271d25e68ab913924ce25e21acc35902d525e626e897893cb3d9483a49e3936605fc4d6491b9316246c4a8868b1279278630c8eac93bb053c2a8493d927a42224e7c3af02d526ee8448f3702fe3fe24bcd08d1e7644744bc8ffe891726ec7ff445b890e198c95d848b08b60ff24e6d5df149a0e0455249cb8d163e8a4e3c173030241324e0c5651341244e86c89132089011602290a8937f13d430c49bd8d621b0c3608856907f328c41f491f819a247a4ddd08d02e6416a4dcc17902f63caa4dbd02320221a2c80f47918d16440a246c62d0919030e3c880c292534e141bf8b2e828305040e984490ac315844d0475b8dbe1d6a233c46720b524961418f008783249493d9069078242c201ec0dd007906464c588f1032224a44a7868b204526d60bb81731fd926c64d89033201e069c83c49b39e423cf43458f36936326c4829819b201126c60ca92be935f21c405c455780b6015c2ab49ad935a3f8a037c97d00de4f32428c8510aad26b6800868b1ff1269665b85831951268e00082ed0e5d268688e90cf0d16) (ReplayFast.packedGroup 6 0x776768800b07c61adc2da85b70d62151c2a480d723560c345f1897683630bfc1cb40c9805a022c5da84c503e6002c1f185b50b6e3b745f18e770192034e49c81c501a503260f985b50b6e1ac406481b1009e321450841d183ba403a045c02d034a1c040e88741039e07fc016943f0116091cad482890509091e35a81d083ff07fc0d2802c83ff07fc0e8802d287e1d4c38085490a8e035c28041ff805a15242a381d10ea61c0406b8741287e4c1c123896881af012406b41d184f6074413e802d287e022c141950f293e54343428297095614540ff429788b20f642b48285922e21ecad78aac8507159430c427d805a50fc13d83ff0aca14a213dc1d1005a50fc04584ad0aca146c3be424b9272130c03042478a3a0c4a0ffc02d072e0e4c0d287010e3507462b2802d287e022c0e8870712e5074643d8cfe834b1844a5991dd0ab1022e016844527ca174c22c808b0e82198c13e802d088a174c9f284590116184407281d1088a06940d8855883a3016402791550569069e13d82850c8d022e01684450ba6069c04581d10092128c20d81b10c2215620e8d40f109d06c638085490075069e262802d106215949838192834b1b7c2ac408b834a00b42228143009603944a9808b1126156428e9219052d069628d802d088a4f942e98459055e0a0c8aa4131835a3da2064c4450d6e1ac42a480150e5d00b6173802d0d6e03246c6844502623ddc2da85b7098a3b746fd8e2b1cee05fc7be4131922a5232069c5b50b6e1c847e640c9805a11242f68c6118f100b60e5802c81773fcc798817920a5027e04f80bb034e06ac7aa40bb9ec206c4804409f9f2640740d29052805b02ec016809f0892549c03586170286053c1ad40bb805a027ca93814301e9027e0168725013e145c05d82e6813f0504380802d0e4a03d4041809e8187116493940bb8aca0d3c2b0409f82da55fa016c2e70176111404f94b30ab2050c0a7805700d6291c9df948d005a030c983884e818702ec22282e7013e4efca4694b3148e15640358057029e050c4b4802d888a139c23b847b08b200b43f0816d256e1aec2508813129622f2016c4a508ee0eac23d84590aca1d042508087010a204c123887d005a0e3c16280fc817702ec2b182e6817703249e789ad01764f2c4c581310066027c0a1921b1232118c2858559084223dc4c5859527f2431c88f910b222a030c10f824a8177032428e809f1232050c90d848f0bde22849e794b324ce262c05d81ff0af21654501911e819b05e447840c9813e26dca599267033a262a04fc1cb013d02fe4e58f9c813f1524380854705ce142c48d85170a3603344c58311122a262c7bb846308ee027c05f907b03a23c347e4908f20d2421483f8f6f043e1274125848d0766041c4b0409f9316102c10683db092241ec0e88f0d1f92423c834908520fe123406483b301a61e3c099810720da027c11689268623267c26e80d9087615a436f83112359092e023877f00a61edc3ed83d281a7011c20440cd85ce034c48d851b0e0203344cf84dd01b210ec24191ad0ad103362a382e701a63ddc48d851b0e022454285846308f611dc27a824b0852033475181a103463e1c20690bc88533b7c0d081a31f46103488140cd8852087c066804704d64f1c3b9877f0f1e203c3db83d31e663fdc15293e889eb3b240d081a31f3643ec206c3db01b2129427a43f19e6605fc7fb43d387a60fc4206424b8a2e04c44ca8e2d0e520c42069c91b0a360b9c38089150a16034c0b68483235a15a4231868b27f2092c280468b936602ec48f868b218e2474861468b8d16248a48fd11f223224762ca94b492370b9c38080f5123624744c5491b81ea1c04173891b123b158c0a087e182da11ec1ed84a5010612843b183570a5a1acc3f0491b833a26da48ac9a3270105060a08914922703cc9b948f784ee09e40df8aca91eb0a242434795a7761e5445cc79d0f210b9e17381cb11ea23dc4e088b92a4d23de95d95f9134123d617384450396156445cc14f1ba922364468abb0b062b92446c5710aee2ae2442c85115f6161457248518ae215e457840038196000a412c64f11710fae1d183ea8f7b04ac9f94791825624723a8c72b297d1d3e116874e87c31c0451143ab88be0f8201dc44500750ace1d582b2821b031c08646318cce1ef230cd05b035e44022d8ce79032e397a294d08d032e416a0c9cfa1211a064c82d44df8f2243f2173c4df0e5614a417389c08a533b6476d854923ce137c241908d033a4082241c30710490b9e26f84830e02137c39486b52d2e18c431684750e82151c29486c705ce1586971838e8a5314549ff452383423d7a26fd0dd0396137c86742e985d205aa282ccff0af2221226fc3c52119125e1d08528869f1c0428b834e891b4214a53907e89071cac4d044758d6229ea21dc6370c8212d220dc6af20510f6e06c8a36861b18f431a84b085d31d1499242978e5e46b4000839085134aec220845b2cf9082e10588f71572161c56c420b95c62bc42bd8ac680c323d40304191a31a464c4ec412d8b7216dc31e86352d4d049e15082a5164503de3258651092903d607a90330352403a07ac19713d101be8468f3b02ea416a022d3d70089018666d8cd4808b0114037949f027a0184291896880c3018402281492a3e4b7c4bd806f293e04f40c8406f80c2)) (q (ReplayFast.packedGroup 6 0x1ac420992c50b3605ec39581b08827123435b86350eca03842a18599025a159cad4894b00ce267430141b18d8616d42dd84130361123635b86b10e6234842d4887b01be11f44a5856681433184050417b891a3874721817b1c2d252ea8080a690f71adc2da85b70d621cb42d58731088e4aba0becdef10f637940be8e42927b1adc358949f290a1cc2249c14b18c2071a1b9c373092524e600f8057022924d65f18c6f092920d6115883480b3016c02c845282ff39dc715817302fe3974a878dfa8e3b3ce438e8ffa881b0b048b9840d0639219e1c6816a881b1c34b1882fe8357002c1f1955f29ea12120cfc40d10cd06560d5819f032a3d82499c1791f511ab63569598839316d42db860f1dba39dc0e281c8925f3a446f28e69030a385a48dcdf71ce52456a3295ae8907120c48d89151f91206e40d8f66805b00b40224921924205d2496c70f0645239e70c8e6502e6392a113c7010a4a2284293804f11ce089a48fc391123d21be2af86632ba920c6437883087e30fc483f49298e02150c99949278e021b7c11d81dd0e61249686f900105b24292491d4651231248649092d5206524860bb81831e09247e26f8482923b542448c45fb9f9a31b42fd491b938e05ec8194919811a24b478681851f9124560bb8fb8825f04bc4c946bf86b634b4151423f847e138235cc6b30d7e1ae436080ee91ef150c93440658236046403294dc91d3149c45086c5111122f6380812090df21bc0c09026917724bc2d948838a4a013c44148a18d5e1acc29347cf9e521f3c82448959ffa448427e910e87b354cc1ec88349117198caaf45198a3248da3b1c7172cc1181e3b1888a840f16dc10345d58c0e1752305cb3d166a15bc59946098c12182a449c2b11675222e4b6906e90f737bc734486f9f5e05dc7de484ba5ae046c9c0920501dd1d8e3b1817703023eca3b1d02d02f63f0226fc37b0ec5128626f84a0862b10c418a4831a0863f940b9906a90373d140b98f588243046c08c938102411f864b28b9a8fb70da449447cf82f23faa3e3cfe7208a05e479247b79fb23c5c0bc9038828b0514a5844b9998a12e4681476386d20e0c6024733a62244a2313c3a30c4e44b48c0471d82f2416237cc81b134d1a6e34d8b7a8a2751ac4f5450d8a1a144c80a46bb82e63d1a35ad15f1989045e0528117014d1ab6acd817703063bfa353c69d169d1a8614e8b6c8a6f0dec1bf8b39166e14dc24a46738e3a0d4c7f845ed8cba16bc11c86730bd91a6e04b8cc689ef13dc155468b91fa2552313c3a32391186636a8c1c852b19fc14a460581965652249c23d2b8a1f2442184e311150ea622783a906e6124a2f7c651054a26acadd85f503cd17b6a1b96468b97172cae245e586e61be22e9d42b0d26023c22596168b97212c8cc45958b5a21ba249c69b092505d683a8f2b02ea413225fc001097d15de9e7923e8ad33cec87b81851ffd158618583c08ab3257c6e044f58d961c6225fc1ff0e61124e35386a10d5213d42ae44058bea235a121c5af0e72193436585fd0de2114449988a7114a219440b880d2c5e1794346961f0e32084420284bf092604ec3c088190f7e090412181fc8a9343b428790128a531c0c99881cf253d004e25d864f073659ccb2d801310e91476300933a8a2b43d4287901889eb1cfc31344e78bfa24ca26fc4df02ee05ec7e344df9f6e060481844a1a09626d4839449d886618143e384ce891f361c739448d9c3a39a2241cfef20ea05cc8264475821626b21a7c34f21ed02b602080ac88770b1ca0e425984b242ca214c4df217903364d680cd1365105e94993da881b084c10e90a88817002c1f18894881308b418e43db845a07c21ecc2330e650d6e1ec88e906b50f66474908a84b32f2c84e82591e4d0f4e21f92e0876712aca8c84ac87571c0c18943a78ec6009420b435b8b2242220d5d0331ede06ac83c419983322624940432581be54849788324869f42340c08ffe83df172c0f78cce8683300c5478b1106e22a8219fc0692c35022e069808a862700049dc43118cce22ea149c63305250b9eaa08a84858b1cfc3e741ff868207fa15ac98513990a8e8468593224502069fc80a52a420204258429792d63db205bc39d016d0a16377839f05721ab489a428381b213920cdc14f239d0666141819b03323e42141d01b033e3d4a0eec28303ba11d42a481dd0c5e18f42a3944f0ac6313c01693271ced0a0e0ee85b50b6e00b41b18285052e351c6da8db11b5a0a0c36a8653247a038214bc1dd03964932142c02d06c60a5c6a38db5050a326214bc1dd0aca072c0e18e728513035c4b44283805a36142c18bf31a19077614181dd005a47a468685831b090a16b248d848507077401691e904fb15c42bb8d0284f715e469c4247873655aa0ffc33f00e107760ee870103fe1d040e7802d0396091c1c6968703863f24a81827b021615c4617427b8ae22baa123c1cb0e021d040e7802d04f60d3cb43816b038640cc123924127f225a213dd50303965a1c0b581c31f9240cc123810b0497161461742479542058457541ff805a15940e582a303965a4c57b41dd805a0042069c39f07462e9a064d3791e75022e65283a717f100b6016808b287e03242da85b71f9a034c73b40c98192022c00583e3005a2ed40ee8b7d2a6622520eec5b50b6e3b440ee824b1f99) (ReplayFast.packedGroup 6 0x1b0c2db85bb26e20d8407e827f28fa59a40d541738d62492c0ef86b70d821b0c35e88570c5e1ac43ac817301fa0e3a0b9c2810d6e1b0c11582ad064d03f6361886d055d01f62af81132abe56a400a80a700ce01a4229820f013a4fe40bd858f001600dc2db85b900fa077c6c6844311ce07fc0208231061e3a249098785092210647368e1f02e6394a03dc07b0919035e00a85b50b6e01f430780d681c318d435b8765041501ee2d480db178651b406d807b2a1e45b403e407b8d821adc29386350eca038436185b70b7203f403d830d083e34742c6800b07c6270c673406180c2334a0bbce771d6e05dc72e4231a7f220fa0efc015001616d42db860f27c2363476a8e2909fa2b420bec0150b6a16dc6ad400380163b446fd817d000506c61189398829f4f3c21e807d802a16d42db860f1b1a516c2d94015802a01f4262807d03be053a03ec07d24e9053e0e5801480fb1adc358873109260052017c00b0b6a2a2c54283ed150500560178015173100be31f80150d8601f40a7949f06be0bc431786b10eb21cac017800b07c616d475b8be30361053e19c80150c5e01f41398231029e00bc00583e30c7a4e84144825b2886121422282db1181096e13993a1002a01f439595a9001616d475b8edd1bf6096c74342db9d6e38ac16d8e8685130a24139862f00160f8c31e82eb18ce1222175c27300fa4e8400a82310e5646142a9862f0d621d6400583e30b6a3adc7158e8717c6300416d8c428513005431786b113dd09ce00a812d9cee1ac435b86c10d863adc1e1894681af0a24175403ba7ba0ada00aced900fa077435b86b1002a05245f3803b00fa1adc31a85990eca04b406b41dd8a860772116cbe7129900ee2a884490e5d005600a8b7d007506ae0058e771da23a1c7158e5d1d620864139826481af00bc105403b929a005603e802f0d6e16dc2dc86b1029e1cac11680d70b32111400a81dd2d4a06ac01d88e111b2070c64841abaa121cac0d582eb80160f8c2da893481af08b403e872b035600bc00583e30c7a16d431785b70b7616e406b81dd05d65a9419d8afd15fe32146c695910502543c1f7848919623b4219dc00b244e3a1a06bc07d0e5618d40d5814f005e002c1f186b70b6a16dc2dc86b10a86152c3b296a5025a038419d8d8d01ae0d445f18abc86772b842c38ac0845b01f4116859903ba11144ee42eb8e5606ac017833a845b08b42db85b900fa0774b52872b035600bc00583e30b6a0baca9980df190a2f8c57e433b80160f8c2da8be315e50bae03e872b005e002c1f185b51b1a2bdc57f81c3067508b603e81df8c6a00bc35b85430eca04b4105407d80fa12ca0d8cb0306d62a7a03ed49900f906ae35b86c10d7a16d4358822d05d6077a03eced90c5e06ac03e823a835706c42b2407d835634b401786b70b761ac43a7872d03e601f2144c00b07c618bc2dd822d2631083e0398e6f01a239920d5d44d036200bc00583e313862b2a0bece87041e3a4a0afce8702be3a4a0bdc00b085610b476540df8d6e1af40268281061e26f204ed49128d101f600583e3138631bc529402f813a00bc0bd80df02fa037c0bd807d005e34b4a4f81aa81bf00bc0bd814900fa111406f823583ba15420bdc07d046a24bc0bd95091d6a39cc0c08e26846b00bc06f81dd0c6a4a44485417da93e05f2050c14901ba34a203ec0a100fa235c11a40a1805e037c35b86c10b6e16e405081dd0a8e24bc0bd82510a5a10649fc830c814300bc06f863525220a24070407d805e037c395844900fa05242a8802f01be18bc49381dd127a15940d5407d805e18d494880e101be01f449781dd051101f601786352522038406f828903ba05ec03e80a0851304b44724235a70200be04e802e828f15fcb30402f8d6e1ac4398802f028e0ce48b74147896600bc0a38be702f906ae6ae8e72828f1adc358872d005e051c08a8021014100be017809d81be072a017c0df00161adc360809d005e246c76982510a4e389c7398e3f09fa164c2878d30805f06ac35b86350d624a4439687311c2608d4144945d18c200ba144c0df121506ae0d580df00160f8c31e862f0912158a0d5c09d01be1adc36085b70b7234b412885270356536493a41ab8d821adc1288527289a002c1f186350c7a51442558d1d275233cc6be819d1bfd027600583e30d6e1ac4925848f1a5a4fe4396830d013a06aa0ffce011c0605cc6fe40df882607fca4f93cf01be166c30140df8d621adc20981ff293e4f3c2a5854d01be05f45f382891299180e71f81a91cb1104e76c86b70c6a07fc2a1859b0b321d9409680e110f6104c301487b83fe166c395817f1299123600583e30c7a18bc2448566882705fc6c641ff83621ac435b873109261cb20d8c5a90d6e16d42db86b10e5a1cc470992ae835706fca2840df80160f8c246854d0356045401081b101be036c2cf896e81bf06c4246854d03561ac435b949f12724e042a58413130e037c01d81ff1d35104e9e794c312d106c624681ab293e4f3c2a1859b0b3204b405141ab8362104c0d5848e882706c4246854300160f8c06d859f090a25bca6180211c1a562467d41b1891a150c2a5854d0d6e18d4358859b0b321d9409680e10362496c01e8603118e36320d8c6b7091a18d43b280e10a861664096859b0d62110c0d8872f2a662e7c30141b1891a))) (q (q (ReplayFast.packedGroup 6 0x113c0aa95b71092213440f87b103360e34090419baa920554adb884d0f6245742ad8849103e113c49086d301ca269c62241958abe54840df8f0d012e2da2090d36101cb156c59e40b58da64dc203ecd3f26da363a03dc91d0905017e1078217016a16a409080f501ca4f3c9eb887124060bdc38487650cca4b7c25b81950ace11dc23e826b00be2bbc2c18ac480bf01ec0cd807d15d62a840b0805e80fb19342fe942d00f9066e53c8a6714d60dac1214195962a16cc326819481cb4c5407293310616066a10bc20f02d5077e286854881cb039420b40b583be16a4090820f02d6159c26d847108f611f410b9203016a0214a7e42178aee25a2107c8d50241077e9eb812083a3111c11f412183a204840ef85a90ace134c11541d18242077c6d441c9a56e05020d5c30b00c1053e2c6814e83370e441e04131a4060a341c3412183be16a425b81ab0ace11dc23e819b02622bac5648af115da1934334807d114e227c40b912b0d2622442e685f50bfa18045748ae70e164c6c0908280826316a40ef81ab0ace11f40cd84db08ee04c4387812103a248fa098c21709a612dc0e481310b1a340a098c3830b1a04c410741c99b4634246d3864d0cd6488445388170d1a17d430081c88337136426d84b7045a096c5758af10c9a066c4538817112217d419e873484b7136c26c822d117a134c19e88730e6a23dc09186090832468c91f41ab83be16a42b384d303562b645788587157106ae0d58cfc83a354240e893cf01e6096c48c41d182d6050404192b702d20eb407681d1036a22b20efc1df0b52159c26988f90787160c56341df8b52159c26981df0b0a34aa001c0030a3105160018144877b000c29443ab80060eaa192c00306490c4e0018312876f000c31141a78006069a174c00305d10ea600194c480ff000c03f438b800611fa182c00306090e1e00188d286a3000c409433b800619ea193c003070d073e00181ce81df000c077430d800630d2179c00305e50c06001871a85ff000ca5840f9800603e2143c003050d0bee001917085e3000c28f42eb80064fea16dc00314e90b5600187228567000c8a840878006021a044c00301110a260018646850b000c36341df8b0a077a140c3bd2d1d077e2d4856709b2136c26981de84ff48fc139d3cf01e908b638084be83bf11dc1398383045a22a43d781df037e58cc07f968e84e711f467e8701097e22f491f8919252e4c1c280425b82d24c1c041850084a3579c639423187060e2ca0b422d8e9a25c4986422b8b1a341a107c3830c9a19a44b8889f115644ac40083a52c56462c8d8869705662e8c4838c628263340c674864d12e21b54455923d10023404b158130841734ec4058d3c83ff57fc63d41f39926595c81941df8b0633ba0e4d31b1b2906ae2c281ab0363162c6b541ab8cd21934644858b0daa505c1c188ab247a20046b4962b17ae0acc44e8c7c833748849e28618832b2bb4551817f86d61f0203dc07b160d05f69b1852a82f716145744177845655920afc157075101b608c811b005201b206fc0df02bd05d61bb82b30d2e1a7c657406d80da0fe20b9d2ed26a5057e6c0857f1b51053e2c58cf0822f120c08b817480f701ec63441398de20282098c89d177104b66d18155037e391207ec0e115c615fc57840e18b0a162c56c40df8b0a4dba06bc16b123d028633390d2813b56a491f407da4421b543658ad280c3018403e8131205501f60cb81a11eb501ee0c68a7680e7557454b40618732065202dc929124d01661b28284809f1f6c375404d86ce1182017c6db05a900562af83f6801f1b64464400b8db2230a001ced90006015c005805529c6003c001400b8006002c017400f9af2005402c804f009a012c2db800e805f005402c804f009a012c35b86c10b6a16dc30a85571a3a276c4e989d513ae17e4a4b8c90801700540018059009e013402586b70d8216dc30a800b0b32003e68e84ae8017000c36086b70c2a015c02d80150aaa16a2001c00f0006005400581c9002a51da007c0030395002e00a85b70b6a183a001c003005e07cc2cc800f0b3a018431786b10eb2005400585b50b6e16ec73b8ed71d6e3b74039842d02722b7403d855905e209fc1be838102bd0186007802f002a01f2017c003001e1674096859d0459003e0018599005d000e00a800b0b6a16dc00180a1081602740308a1b001e3b72030c59b045a04b2007ced11bf6003c2348060813b0284001859b106e0272050c6350006166c31e86c30b6a16ec05080df293e4e0406b953501ba0bec84185410d4605dc07040df8006028406f85b50b7654d43618301002a066c2fd40df8142000c06bc59b02590286001859b01ae2f9c050894c81af1b0c06b95a90abe20d41cb40d78b3616ec06b874f1299035e00a85b70b6a183c6c6809d0b364fe418680d701be09440a040df8886126c0ff40d7802a16dc2da860f00160f8c5f18d14805f005400583e3138600bc7e6407b876e3af2017c0150b6a16dc66f817c800701ec2af802f000501f60d88bdc805f4de4ac380d6800701ec0018d51029d000e03d862f0d621d642af807d0006035c5da817f10ce00ba04ec0150b6a16dc3079476805f00bc636801523a1000e0b9924b0c5e1ac43ac81df176a027436180fd071e0bfc06f800b07c6270c00140fda496077c5da80150c7e) (ReplayFast.packedGroup 6 0x15c2a18302860f0c1c29340578a8609aa02ac05700aa071a191cd3323d233aa18dc54300890c0e01385a484f309dc13c822a85d3498c1d442cf8b1a304a146c42508d20c0c054426b8096497a130c90b0dfa0ba2128c4b5100612aa123c39b13ce091a115cb5f04560abc5e4829d248e2b2a115cd3910e23522086c8250219080633384e6826f0a941508b1d026e21c45a84137854a16145a5410d8cd219441b3823d009a0a9497f861d078e1a4c1e58219086604dc08641c98402072465f4201997a4f5c2c18caa83df1b2c3778bf083af009c2d141bd874206f20e4c585197906e626e90c482ff16b43008868829304b4539852b14ce29c40e5816b02c220aa096ca710b8e299c53c864d02fd041e25c84c3097a32b2014c0290b2d035e0ab905a818b2bac2c28b12814724fc0d081971e7d022e051802727ae011404540a3804e166401e80a301ad030eb2b8aa702aa324a051c97d01fa053c06180c50145030e4be868509a24a5418d8149020e05ac8d180c2820f4fe491f40d78e8e159a062c97d0776562414c84ac8187030c95b9297113a09aa051c1c901e9022e1408d6b007f160c67c403d804e04b401e85430a9a235407e87030e8a073c3a3803f090624649a78e4f028100fe3818745039e00fc1cb40418362266a01fc745067206e201ec0270a8600f419c9381007e009c01e833927021d1c1c8872902d604b4381854d0a8606c4045874322720ea402080a307e500f63a38027025a150c0f79381007a00fe02280d6807b009c3a385990a86152c2a6812d0ace05ac0f7938107221c0c388858f068206c4045913925be144401f803d00830a04570403da62a0e64231871110620fcc30393a90902206c02080c5007a12840eb8221099e12744148653106604dc7df810704a100f6392803d078107be381828d0e860ed41c986e883730b1c381800111ae06e446683a90b8a07ba096c703004e15342a1812d075a154c9b1934f059e0982096c871025a0ce49c080d78e8e035a096c16b0e8e21c4191812d07224e04100864d09062a9c0bf8af084032c4c6d18a2d2b6904b64388747040205ac297828d025a193411586d52b9a1d2c45288070a0603fc1c9929e825b04b45894323991221c43a386d506464e0406bc0d701f90c8e3a388d70bea0a340d88669232e39e41e28eb2859f1ca421d428d87260ef2045cca50116357c5898bf906ee090434c8da2850315fc2c48d02845708ac6a241b18b0a06c2139d079033a4072135d6a5076506e6163870300020ce40dc83a9064509869ac82e8829f33f40a7858519f9096e2749634831b06345e34251979e308499c8c74848715fc2c18ce6847f19f49739317082a12a427984228033058436a82b906e21d2c00c889f0c522e02115c17f18f5085e4988be483e71a7449586a680bf0a8439d402780be009c0f9820f8abe083c10b8a9b15d62aac1ce93d710e22ae427d824105424c3c3bd88812d45085e107816b0abe085caf38c58842f05ac0df95dd041e32349eb887118c62e8c59f82a106fe08e42e5420f8abe59bc10793d70b062aa2107d66f042e083cb3b93d70b06294210bd3d70b062ad2107d3d70b062a520f9c8d5004d063e9988b7880db06fc0364117a34654e4ace40e582aa06fcadb884d0f6244a4072402780be009c08b818f00be157c2c28aab15d62a6c4128a54832b06fc1b48cca831f045c2af816b074a06fcb018251032a40cc0a9818f191e1bbcb4e8b3e831f1d0436f818e832b06fc6628c8d02a617cc5bb418f82d640cc0a993310e062ff442587fc822f157c08b8121954e2acc5788ad7023359dc531411782d606fcb3781f281df0ae4085834880db0e742f94027804e017c03680b5074a16145758a55150e19a4152837901de2bb41958113a3da1732077c2a50dbe0edc38194ff0e5a0ca42fa95fb078d01b602f855f016a009c5598af116262b5c5318a9306f201b43aa875301de2c5c3248583160a15fc5638ae32af20acc29285a907a6048ca2288fc81df017c01385a915e2160c56380fd09aa135c19e892880db2a4c5318af12a92457458281f703d6417c0cb8778804f017c013806c80fb1bbcb4e406d8abe1d0405a806d0ea601f40898cc5196e302c5a581bf02165a747e486ed01dd01f603e8cc680db157c05a954922ba01b40fb81131816330c5a5821721c9044e0ca80b522ba0e940df818f047614dc83a40b5871a552405a407d997633842768155037e01b43aa838d0ea630445a8810b0ab60a943d388430b0615fc2ae8cb5197e112c15983510d720abc7dd406d99c232ecaa4915d19ae2d4405a82a5182207dc8a694650226046c30886ac804f048402f820f0abe045c3a9838d0eaa01b46178d3f16ee01f40858097004e16a2036c1bf074a41e4983806d04e63f2404e810b0a9e0a94599406d837e2d74b4e8097054a1bb43778f0d20d20f646a040278abe548403680272a720464115406daac6567403691a304573bb40cb8eea822f552405a8217022e557c491421786f60dfc599420f8b0a04820cdd42708d906560aa83a5037e4c8a05ad15d0169063e31982cf0906222c48c412180be157c0908d451b4606fc327869b16f60dfc1528195071a30cc085915f031e36543d6881f0f9a098412e81e304aa0f8cb3c41959e1256a483141218abe16a4a908195096e)) (q (ReplayFast.packedGroup 6 0x2d92039c3a50b9a22dc40091610b9a22c43f6832b0da214242fe85f505a22b3c9e080730292217c54b40f78abe198c4888a850da20cac377866901ee50bc3008acc888b0dec1d281bf2836346469a8d57263a16346764443854a157c331891114a60a941d281bf0b9a22dc4008a8916610f7e5298b650dde506a1bec1d3211106560ca836ba7ae26920cac1951975091e2b8822a848316040c6401f8cd2007a0cac585031b02ac0c683eb072502ae69f81951a820904a808cb7015635141f5844318e509061158ac9038a0fac6398153269102ae4388bc7032a3504055822b0386074c1f58c73159205acaee40ab832a35040c6836307d631cca809139196e33a45ae844d015619e4120873f053a19743f782470faa1aa4435419595922d740ca887107d631cc5e3829d2469082e195839d037e4f4cae341959a8a2d740c686ef07d60d8c639839f159206fc3138bc7089222c43f6914e831b2d740ca8d43031a1d6c6a08d3f032a350c1058663196e0a941f58c73047a0d9c0c685cf1a761a1c324941903c630743ff860d06525822105c18d032a350c2e78d3b09321d7c6a080010c9230720cac3eb18e60dac87b818d87d631cc1be8d41031a35140ca820b1a86157c2228cb6841700f42cd9331041630720cac18d04f635120c6c37d1a820fac639818d1a86074c564816b032906361f58c732526063469f437d87be2f1c1be83df178e0fac639839f089222c43ba88dd1a86111c13d44498dde462c8d886751a7a33a48de8c88888f157c65b83eb18e6111669f8443904a2d721efc3eb18e634fc15083de87d70fac5e383471a7d10f610b83c487d70df4564889d1a7a1bd469f969d16b90f7e91a8ac886fb21c46a2420b86fa1b5c1d28b5d0cb6451c91e889f1a7a138c105858d1b5635046748c7307be13c461b420b96ba0e041058d3b29f22f1c1f581bf1591082e2de827b041616342c58ce91a5e10ee20a812502461492209c5f5025b4f040a4405980b22b5c4388ad1025a0d1e15083c480b3150c569852f0dde0e9421d8059068e223c895918b23622b3c33a812515690d1e377913509ea2a142098ad480b32b4c377852f152e1c3c02c8a85159210f456a8741039e110c45988b7101a1c6438f869f06520bf41b18a53047a0d1a221c2cd236216040a48acf237a2ad221ec6ef0d96186c27a443b874a150c56986ef0a5e17d421d918b087a22d445988b1116e2b543e68817101a1fb44009135150a104c54b8ad111a20434529441395a20ddc209443d8a862b4c36585f508761bbcb408a52887719bc33a8acf267e2ad2209c15d15990f7e36886ef0a65049620a8124810f18ec31980d9010d0f668de814886ef0e348ae41d7854202e200ec01d03ad0c0e00e8302811700740454027803a009a01ec01d007908b600e822c85bb007416e434f803a23a2134c01d0fe9076600e94a88277007444440a1803a21f203dc01d07bd01c600e807080ab1b2c3268749114a2034453881710ca16bc33385fd0f461b9c37895bb2c3e01541ec868d0276112ca9188190f6a09a40ec81fc80ab199c2fe80a128621a32025c07b069d007602a801c80931954209401f894e21d44d5401d803e0074024804b06ed09ae335952c847f1bbc53485cc845341e40cb9052824b4cfc8d782290e1619f4b1f9375024a081c27985450d15048e99f91af045209ac09188fd047d109615795750171108e14e8a5c883f1a845ed441985420522128c8af04a1105e45d83c481df06fc077441389da113c964440b98621614629858327ae3062026c6690ca20a9411e84a706ce013443a85d287ef11a430243f58dca4b1432f85d5255a1bfc9708d1087e71844ac2809c87df21c40a443d9843a088434743d3868a05ac0e595e707850f1615780b887870f0c56d857f15c90f0e44291e911190ef63409446814725a49e780a287770e642f943b39982025c5b8439b8c5a08ea086c669073e04343484207a37a081a1c3c65913e50dde0b4896886e310c49f54341886204ec3c0431591f206861e18af08173068405c9068845f1c04398913310e502e605c81ca81d703ac9f640b9a19e00de01b90cb0b360dda01bc0372022012c2978027045e142c9e78037202233dc8208fe301720d0479040b9806e404467b904102f200dc8088cf7208202e44a180fc845f00dc808804b0a5e009c2ce90c7027e0dc42908cf722ea244c790822f27ea3f8c09a8033086214bc01b90110b1e0bdc7c3849b119e0c2c18b819f29de0c54aca92832d22118ca194371806e4044025852f004e410401b9011027e06b49fa8f8686834fe405cc1ad1f0d00de1bb80370352410201bd0cf006e43041cd858f0b36432c1b885211fc6431c06a93f9288253dc7908685092208bc05c84632b0653b205cc4310a1e039c09593bd099100de1f18521006e5a442cd90ce806f14847f1812b0736431c1c3858f076600dc9fc8f21045e433c2cd8341219500de1cd90c70a423f8c09583b3070e10ac01b80430b1e02e426495951052209c106879910121ef41fa82d103d24f4484d43b3892253dc24d8f86870f118c23483868737167486743879e5e3c821bbd069034306840ce9010834306840cb81a31f0e410485e80f30616020c0dd916907810dc60d98f868683143c68b433d823a0d4cad042b186fe0de41588a9080af) (ReplayFast.packedGroup 6 0x3c04d4053847a0db415c81eb0cae1b6c33888bf02ca026a018c4ed086a10bc120400f86da01dc22a80aa801716f4017816f000e01e4007858f0122457c01888ed001500c610f82210fee2a9a005c18710b620b436d819b0caa113c1f6882108d613b40f5800b086a1ecc04a803100a61f742c184cd0c02051a048c02f0b7a05bc0728a62801f003c5c1856d16b215cc2fa933f171a17dc5c7400f8caa07ac0078c9d06da03c2017c079005e2b5c5598a6303d6061c3bc885d02a21f44aa1817c805f001c2fa8079005e03945b4807d012e35940aa81bf077d00be36d8cbb16a213b4085838503d6156c3d588070fc6140c172852f06520cac39a8ce2800f01e400381b91975001e2bf873d00f2024c04884ed0fe6178c36d844f042a032c89f8853108656dc42d882d0a0e066c1f6868300ee201443c885d100214bc25b8473005e0afc00e8101291e1e2c3c687e7035e001c35282d70131001e0dd84310c961b6c2d687890e2a568c1e68689054e46943bf80070489040604880790db6113c10a809309da1cf43f9913f10a6216c41683ed0d0612ec32585ad0202095c8d294fb0cda2b1c57183d91619040604884ed00f244fc42d882d0bc6024c01788530e7a141c08086db0b5a19dc38a8788820307ac352809985a61762017c73d09da1fcc2f186db089e085406584c3086244fc42988432b6e216c416850703360fb4341810300ee21743e884bb08e616b429e8841107220ec407878d013207ac0178171020a1e2415d8101081e0f543b789a913be28bc8de8936820344fc429864b0201041689f853d1082214c32586fb0203199ca7d82532b5900be3258257005e53ec37d4091812601e456b81011aca01f4048410195ae055427b84ef0b0634dc677864b0db60aac45392170b82205c1c493a3037e2f540b991bd065e3562049c15d1abd024663d836f02ae0ae432a89c513921b6c0ff81bf073a214c3d383490b82170c0c5810502020fa41f281e503d20244049415d80f205740dccab30ab61eb490b933b16a1057689f885b105a28b428340799822309403c913f10a6210c0ae40799822309403c884902bb56dc0aa8a9280f316f461288fb0caa0fb4227895912ba485c40f932908d64d7c10d80cb086606e403c825502ba1ee43dd877f0f1e066c04c95e9105d06e661285db18a1066e27683ed0a0e04d427f415d83aa09540f640498b4a169c29784b7009104ee3248da281e308f415c83ed030e243c232885307720b82055c4ed047a0ae4a97834c80fb00b403e95031abd01f601680ab048e01f4372873d258a0dac2278ad116c61dac5e792df0bda355203ecd4d16c616b432b887127ae2f3c1ba8cea805b0574016405f86fe0f3c3d49128805b02d402f802d00fa197c37280f100d70b1c9b183ad113a54e45a6806b2352526c18e9175063d01f66a784951aa601f4566405f816a00b402f84951aa6307c152837902762b3444e83a5037e34646a5413b80e6125202fc05f26c603c202fc05f0cbe1b7c05a819b027634e20cdc0ab0ade017e05a805f033608ac2b880aa8337197c36f813baa02045a02fcb6901561cf402f822b2a020fd465d8ad71ab2113c2f6936317a9017e2c780ab19162b5a016c0ab077a00b4115815d16d2017c000838d291632ec5b48ad7049e0dfc2eb405f854a30941bc81eb0c92358ca80819515ae025c12e81bf02aa1cca016c02d00be494c078405f877a2da403983bd0b7a127c44e8854805b0ef40168d6316d21924212849f184900b600b80ab02762d942c7864b0e7a118c261844f0ad62d6ca9b82af00be2c84336817f046e0ebca9894c9005a158c0e581b88277192c152813b0762325400b846304b6066c65c864911c5096e2de876719bd04ee152813b0cda08e400b864b0b5a1cf4227951d2a5104ee1528bd10c0219245ca8001071a0b0c00b844f0ad61a545e288770e0e0cec09d884504b50d4622c8350877b1614055437baa060dec6178c0f166e30fc276844f02aa1be4ad8437b86f616146c7437b8216360c198c58516ed0c4e21583f6861b1b3c36886cd183d0b9e9c0946b004d09ee2c285791b0909d65d182750afe2e8213ac27517522e8c383912f0b062e7213ac585174509ae33981b7052d090636c925709fd088e4b1840a8337113c261819b0d29082e2fb82148143028405b40f78446102205bc70f0625013609f91e6802f005c0ca804d016e03dc0aec87101e103de6b19393184a0cac1bd820b18f603dc6ac86670bfa587c44b88170d222da207bc70d113a2f54b1587ff16d21f5c1d082750fde19f467740f180be0f1205bcad315ae2a1405b822b0abe4aec566864914a502de56980b702921c2454282a114a60b9c3288649159a03c413595d32b762ad42fa83bd159d03c619588811002070c1e740b78cc602dc54b830d08b206342b68ab4816f2b4c54280b714a5013600b8195009a2b5c4388a5300e70a941e2404d8002198c9629335045606340e28bb716d231ec1528157017218440789346802f09ec33481952c0e005c2058b6515a60a942224017832a157c95d96070cc6005c152804d00fa03dc0398bfa802f06543ae83630cd2005c22183de802f06542af92bb2c0e163c0398bfb128a250460f839f2812005ca01815d05520a9c198843104825652039c1950abe198c0398c77009a)))) (q (q (q (ReplayFast.packedGroup 6 0x1b2402e8055089a01dc04d800516022b4c10a92df0e41001604d80370ea61b9400086b306c6017402a80e502b657b443b807d0fda001400983ee81cb01dc2318a8b0656437488e838b28e6138204dc03700aa039404d41038e7e1134335864f2bda05fc11e8a5281cb1b940728101960a57b456b40e58dca007c01888b5102e056c24a409b806e1b94364805d00aa19ac03b864f16022b4c58b83ed00620c4445a809b161100de02e8055006e024e2c18aec806f01ac3aa8463012600dc2ee946f004d00de035809300aa01dc18a80370b06063201bc037008a446c2988018806f4a3c0a482a1055e00da070c18d0b022b5a049d43900d70d8c02e80550cd601ac0498b170eae4aec576862d1602297c2d680e123762a8a070c23d21d21fc48ed4093803e297a035c0550cd601dc327809301c200c445a88170d1a17f401888b5102e007c0358a5a81c31134335864f25760384531849505de0fba070c73f00e608f40bf88711609024e02a807701c203945538093149903963ab862d25760e34072807302021dac58241018c9246ec54940e58eae18b48dd8a6281c319ac327801f006222d440b96a323861a340a4829b0bfa29344e88a5a80bb017436f80e10ead017618a807708c6074c02e80e481e3074c02e40e18c5a4a4407040e589ba0f0c0e1837c81c3015403b80e101ca160453140e58e7a197c335864f003e2c1456b800f0b2a08f411c8aa7093e0522070ca55003e2bc204ac7570c5a4a4202ec31b004d015602a8267068d015602a8ac3012a2b1c949814880ab017402a8ac680bb01dc07080e514a2207443c886300e6017444e81fb2c5e2afa072c0770c9e2a5443881492ce621dc43a88810fda1f4c400870506ce2942070c6690cda0fbc56340ab914e026e40b806a8133072c843407789762ae425d80770afe2ada03bc0770e8e118c42c84b7182a118c42c84bb01222b1c03b852f0a862b0c37392df157d01de25d846310b212dc56280771586026447c8ac68133074c18d801c812b007c5284077897601dc5638a51012721c403940778976015602a8a50806300c41d286690126462a018c3a5236200c40a4876100ee0c52018c095006223e204ac2cd01271bdc00c40318b0a0e8c0184091803e01e62c28a5480d71a34b398412806346c42e68ae915da081c09284150246544200fc0e1003e17d402a82a50cd20e9404885df0bee46c445a88b1116e1f3443288170fda20042f491d9021a12dc049803100f21c845518377230e197c372840b03c60de40b8806b029101e61528055003e17d41d280910bee46c445b88010cd222d440b91d9096e024c018870100f2070c1e68329235900c658a8b030dc200c419483cd03761b7492c4093874a02443ec91b081230e942c6801f0bea015415286690126025499f809901220e042bc8af501360f2c1e381bb06521b7401884b70d92537a04dc6690ff61fe43ba912b098e4b6a04cc01f0bea01542c680930af201e204ac58d157e007c2fa812d04ce01ca049cac3267e2c22048cac5267e2c2a03cc3e1078500c6380872e803f16341d280730ca20a944ec88752256007c0c891b10dee00c403b8a95113a2afa03bd1bd02f5015602a87110bea01dc03c836322ba260c039407980e617d4388898300ee17f42fa86ef0ca20a94334918703c6024403c918b116a1f3440b825f047a17ba048c0770bea17f4152837727822a3419583a5022501de03b80730bfa17d415a807903de4f045854079a7822fa203bc09100f20ac403b4091875a01ca03cc07322ee0d8c03bc0730bfa17d49e08b0b074a07ba02ac6ef0ca20a941d2819080a72c140078af08033006455b803127ae2b8a018c58515b100662c18ad8802b1674013400f884a0064018805526c651942de80530c1e0054017800700ee042ca9c855b0ae207dc3d58997100e157c0078fd10b7e3ff203bcb13162e19245314055800e00c400c95010cc60d442824053800e00c4331801906a209243a0867f0512117433f8249075a3c7200cc019194a001c01886630e8200545a4858318e211643428289046e07ac1bc861d0f962014465966b267500c600a8019187232946538b4912ea17d42fb81e6802b01dc0188019180e001c00a950118710056629803118a225644ae85bd000e1cf42c1857f183630a400a8685263a315402a8c4a806331440398b3c803300bc003816100622a4c5318b130572195c1b6823d0ae200641a68afb0fe2540490b851d162d00c61a2816b02c200bc0038887006201e440a857100a62e0a03cc031110e0d140b58161000e014c03bc5711875014e2af838f209100c6443834502d605841ca904c8033006458c402f8b7a05bc612807d1aca2da44ba85f50afe160c69b8cef267e35642fb8d5e801f13b4341400b89da5972003c00700f21b6c2de85ad0e7a00bc0b784ed001626444c68b5118be195c0f582b906da08f440a803100ee49bc6408263043e014c007809b02121e3c17186710f861f943ef8163242e138c3c485c928460f9c3b8878704da024203bc36d057207ac27685f50db61f2c3e687e3058a229c16f86ed06521c4c8a38ce3235a3392029c815047a0db415c81eb0cae13b436d87830ee61e3c3da8053020601dc13187cb0f92201416284e3069a05942f380910b92076c1f3876e812317841014077902a) (ReplayFast.packedGroup 6 0x1f2035c46301924232018d4d52c2a0e34018806b011a2d1462e8097037e01740b58f0326f240ba046c08d006253541c6816b01ad01b60ab806d19c102360358b7700d600c4a6a838d2c2a331402e806c80d700c4a6a838d2c2a05ac03582a5009a416a035c0b90c2256a4ac2806e8063585405680c50062293c00f8871156500c606380c529aa000403580ad06c60e3495d8095011a00c400f88b514be1254b168a52811b2c145318aa7162e023456b823d054a56b4a0c8667112e2c3437981cd082a006204ac0c52576032c04a8af0819700c400f88b5092a294c90b8405227d031e43880ac818b02b443880c4812b5354b0a80951566298c1c68aa72cee2b5a04ac001012903063a083b505821c0c19c88d72662073c95a82d51046515430940ad855e02e40a484190845024e0a580928157049c20f40a981960a32043c643010d02861868776802b166400a409b84660ada049c14d08dd0236ab68b1680eb435c87f8717220501469fc805080cf0784050405180a201ba02ec15502a6323202ac79d06e1014666e89ea809b054c479404b8e020774398404780ce341201bc1792c4900d6ae58703028900be01b802f008e41d2017c02f006a507a017d3f9006e3cac06590f3005e072a01bc04b006a27949ea8036809700dc2c7804d21ea1644879804b0842109c07082828097013487a80370b2243cc06c90f70b2641d401a85150b1e406402a8fef025600cc021804b2d0a10fc23b93af00a20a0ca6883d10ee6124429f90f08097013487a80370b2243cc93b90f70b2641d401a85150b1e017424884a3094a43c4292804b081e02a42ef90eb08ee0942025c04d006a145487a901900aa3fbc073812b0066010c408880f0f2e20e408781110a76012c86a832d0ee5017601a901929ee01d2028c43f041a01740a58070806f013401a8515006d012e025808c806f00dc0498035009602344f2404b806a347ca0f4037812600dc01a901900aa3fbc073803321aa04bc02690f5006a406402a8fef02560174b428539117220e201bc04d21ea00d480c80551fde039c0958051086210b421a803721e643ac87c804b05ba435408f87a50f3e1fa43cb809b249e1ef429a833281370fec23c84770ad1024e0268093013600d429280188127013487a8055013602ac87b9685006a4064a68846308ee12048798f2b0862024c0d4904d015a1e3c41494eb09923e3c24894f6815b00d480c80550f423fba049c04d012502ae01a901900aa1e547f7409b809a00d428a404d81360132046c05527f2023203bc1bf03860f0a02ac0352032015403ac1a920990156290804d806a40640ce9074808f031c03b8f2a806b00d483a968d0346065c873904d07fe158201ac0eb009a43cc01a8f8f0936011a01ac0351fde4fe407289b92099011e04d90f51fde04d402690f3086204fc0e3958501aa036c05c8f8f1e56011c8738271015a0874108805521a9011e05c830b062e42b40cf826f015900d603a904d006a3cac9fc80c0806b026c055850b21ea013487984310b223fbc03a904d01d2482cb4281350066032c08094cb08c653448788047035e439c18590d5045e00d402e8763213e4edc87c41018f1e026c87a804d21e610c4055850b0b223fbc09a883d0a7a01d482687992c4a06bc873830b0656435203ac09b009a43d47f78135006643cc21885910156142c09f80f322ea4dcc79580cb01ca0bdc7c78075036e1e3c873883d0f060c2c29c805d2d090396a20855302cd01d602690f30196026c87a8135006610c42c880ab0a160bdc7c78075036e53aca6690e708c643ac185805d29de50cc5a0404d805e0132070c4a321e102ae67b904d015603060d68f8e815704f47f78cf7209a250c07e93f91371026e0e5859b21ed026609f93f480bb435410c805d213d024e87b8027078501de06093f91f1d017686a8213044242b414890f8806b3fbc01a81e321aa493c17c821904ca23149824055861e42b201bc427085a43c41eb90ea805f167487b401384f2004c01781d3006e099c1e18bed055e01540df902480ab4c5498388fe806f00bc36f81d30026099c38387430786054444d815526e22fb41578c2b1096562c115402f8aca00bc6c480130786072c92c83a12b2e273c83b402f805e004c11883c2805f004c1e181bf074245f45bf401387a621c45ef82750b062fcc5dd4009805e354a002c0550b1a0014004807700aa19ac58c8ad70daa537c5314009800a4d5403b84630012137404c83c28013004c0028009162a1bf456a874300aa01dc18d866b0c9e118c88e959f05f64e6c1f188992a0e1b84410872d10fe4522004c01300aa19ac03b864f006e0174b2188a7103e205c004868d07c617d404987430dfa0c6c39a82f327350176564858300a900de02a807708c6137401b8099159500de39c844d0cd6193cb218ecd114e207c40b881908da1a4c129809914ad004e96f800500ee015400986cf006e18c4574857b09d62b7c9478148806f0014231871100ee2c2c88e85fd03a24492009cad50d9619ac3278631244602ac567400580aa01dc002801322ba00dc2c18ae6806f57b403e8103152d004e009800500ba0154226807722ba2c0456986d904164b7c584401380ba01540098b170b022bb2009c00500aa004c8ae80e10b0257b45734013a2ba0402002c0370dca)) (q (ReplayFast.packedGroup 6 0xd449440cd9566007c52740ab828e02ac06683a50b0a3234077818c819b4aec2af8aa115a22bac06587c51561028e0518fab26f23baa051c0cd01464fe477640aba57601f40a382e70abe02ac0a9824b0216161466285b306620cac04b8fe71df251d405340ab8156054e2c28aea815702ac0d84147971e4aec8ae83630abe0e3c03e8ce11b462c4c51688de802f0a9400b818d06e631ea072c58b0b0a039205bc3690591002e1cf85cd116e20043678267058222c43f688450cd21bbc05b84e9009a18841a582bd0c3e18a40058905120206fca0d83c905520a9c194814716ea07341789454828f173445a881710ca17f4b17823f112207f43df8340825700e40a6946b2b264aec9cd83fd004a468ca6989ea820f1b7c95d80312d2600d401c8093029a240a054c1cb00ee4232044c1bf269101be0958649191d0036ac395a9071a1d041578611049200343aa806f0112163c0a3801505ce009c91f89bb2cfa4c1c1f888ad0a02068c2c1857f25320a1c78680a9210902261c695a90c22158c006406f871a56a4308800d0eaa0abc3a08bd9247e4c1c456806f037e477c78690890766041c342808901e6053e0da900e80df0abc0a381130ed60e946ca400dab5e00340374113ab0e044c2af806482270e34ac382af02260fac2de95a92b5e48fc013876b260e59f445683f107da0e9466341478cbe4aec372933505ce157c08b83f2828b253c9538950827b2edc2ff412fab0e02e2096d593008e185a095c39d2a89049e0da81a3201d04962c781cb06b503be1b48345185e01740774123873a162c8a78d6b23c622dc08fd1b10b1a365c21d8d0282370144291902e82274e04173946b0b49043e28b80b6821b1afc91f41059a5a0d6a080c495001e2dea07ccaab000a2baa046c565011901c64968335066e01c2074c393056a00ba066c03926f201ea055c9290a864aec00a8377003a00d60a5803480f704fc0d48efa80eb0134152805c807300d4ac295930396011c0e381d901aa038c03d80ab023600e40878bbf0abe041408687530eaa01d430b89d1071d01d607480cd135a4c1c0b58357022e0a5403e8101021601d411181b71f4503a62d980f9145a03a462840f98b66540c07c824a8223368c0078dc2820b45740fc833f020a0dec9bf410f81c6564c22d92bb00d60cfc0ca89a10202303c19590dc821b02acac2810e821306b40d48f548157011cac981c701c6561403d92df0c2e076401a811b015603340829307278502ae2d980ab017603e608580e986563f9a05dc18d0afe160c19140ab985e15fc2c18c2723d2305a03dc1c701c603540e580350e0600e436f8731177e03a201cc397021100d6ac29593008e071c1a181d9007200d45df92d700f6564c4389315268a4f5c0e992df06160e4426f8737083a1edc0ef80aa80f70354071810d039602ec2af807a81770354071810d00f61c0c5df80d501c6044408f810d03961d0436f83e101f20c1408980ba823f1b1418340bb892e02ea089c6df051e0824102895714d903e636f80d506120ed407c862d0525043608881cb177e1c0c3a29363058e044c36f950107c201f4182810d07ba06b47d6903d09fa40ea089c111058e2efc381835d06160e5c1a74111808204449b1807301c1044602080cd0e4e053c423807b01f30e3c3ac407b8722044201ac039038e038c06a9593008e07641a1958500f600d445e86370c821d0c258814e80f7072c074807b268a16843a88543019a0102074c1d30eb65a5c2d0884703ba053a03dc39109be1f3a01cc04706861c0c07c80e9038e038c01c91a30396564c2d0807b07f100e607c81cb008e0d0c0b5968b2b0a071c07180d50376044c5df803900f7157c1cb403986a64c54a9c835706c605b40a887030ace1b7c1db807d12ae1d54396807b051229b433e867f0bd600e408f81230f4e210cadb85851765048e0c4810b163644a45c9411f964a2eb45cb915f17c100e608f8585042e00e408582ce823f55d401c810b188a003c61941138e061684074c1dd0e5203a207cc0f902d5044626f802e81f3561402383432b2607640e380e301f2154c1d7810f81720436aba8585042d0426449802e81f35a2cac980f902d609348a283db0c6618eca8a953d02121004082823b112609641d2937e8213115c8d183fc81f31c9c381816b02da03e49d59144820b26b44d98185005d040e121818c820316cc23a840a81d71c84a2b85b281d305ac9ac82da81cf245c2438a83155e293c0f5804703f2428a003c00719ad039607380e51add039e07e838301fa35c402086690c9a05d463e80e70d2e1bd42288d6911562274400962b17ad039e02080fd1ae25a7407040e58082039c48580e52a0207243818d71074a1d0407082a500e6209405c8c7d0c220eb417f80fd2b0e56a445640e792160394a8081c91ae213e4070882518f903966b88d6d0dde0384b4e80fc81c303842c2858b16d503865bd857f16dd0366145949c81af2bac00f8a54819703145498585150d03163b080c715250196062806f018a00c403240c9834e0aba062c0c529ea169a062c0311229025603e969b03190236151827880d7118c018806b0376023403581bb2b5e01ac0dd806f00625192046d55f00cb0194245406b80d6023c846808d0062144a046d08d00d605ac04b84632576564c20084952542) (ReplayFast.packedGroup 6 0x4fe43a085050c160124342832509a20202024c005084a01cc13d4023800e1dac0114029818e00a40028571078500ae002802a8083001413c403b800a072a01ad53902d203cc441402d8e821b7c38082848057455c01d402583961402011c2af0fc202e200bc1430081003e00285630151002e00288fe800f1c440028279000e1c4416880050656070c00785f12562008c005908b000a005a011c00500460afc0c64023801e0b4400287110be2070c002871105a24ac48454017857e01f454b4007838200140e5871105a2001c195906d28e651d49588709024a44bc2724007800a0b44388801703960714195906d0ae24ac496b80070319005e004857905a200140e5832b20da00140e58711000a2b5c95882bf2115003e0e1800503960cac836400b86ca05841ce88da8013001403b400782160afc7e14005800e0024002928f0159001600293d7000d001600280090abe03e4004857f003100160078007000a4b14357912f001600c4a3581d300124aec96f85a109b2136ca36860f01d63bf400b802b07fa225408140178016001c004803103a6001496292df008e572c95d80eb0c1e51ac06281f51249003e00292c50d5e001c00581d32576167c0a688f50eca036cad3946d086e110420d8554800b4aec004800b000a59f42cf80310996039a002c00b006251ac00392bb0012564c9eb84010009002e00b8023000e4b14357912f0012003ca8092bb25be4ea4307800a80474b14357875d000e4c1c3b4400fa576001c00780170cc64b143ae86af23464c1caec86390ed9003e00780178b4e005c2d24005a7362b440028194802f001c315800727ae00c495d80a10012001c1ac928f00b205245b080f903ae2ac40248afe801f003c47a85aa801f4b14357886f257654043318009000e1d0496f876901d6183c09886aa801703ac3554009800e0024438843c8013001c00492c50eba157c3578769260e4a8a004c00725be002c0078031002a005c004816b041e561c09680b900ea23c200bc00b000e160c0aa81bf27ae4f0c6598b57077631aa007c00b001b0e3c027802e80172354003400981e2001e0068585001a002c0118053001e06fc0aa8101002e371c622832b0012042c08893430abe001c152805e802f0094011800b002e014a012d5010046003400580250b0a001a012c023001600340358015004a0394007857f1aed009607786dc8047581c05a8017018604840118b49194a31ec62f837f0059008e0069607016a005c09081bf0186002c1b4839d2bfe1e9cb1980ff004a17cc0118b68804b581c05a801702422d4405b8ce0804759dc24a8b8f0ef256940f188cd1721005e2c2800d802e02d4006800b0046035c0128c8d02462dda012c3a5031a581c012849516f21fac5a54025816a035c0b59607054a02e4ac395a904fd008e5bd8af11b4602dc64940178016005c0c680231b2a00d4619402381ae00942af8022804b035c1d281bf004a17346c7824b0d6a2dda012c8b5116e485c4008a89185a30bca098c0a802f0034005840b16f2364457683850b6601bc152802f022602e2006c025001a00c42cd9330801b0094ac995010dbe002ca358401002e166c014800d0071005e00b8028804b1d0436f8025003a150c2a680410016013405a80c102d626c2026c025003a150c014818d2a02002c0728d951866331c8af8b7a80831c0c1d4403582762dea012c0250053035c5784025802a00c40c6802382560192006c14b0019005e0188095007205349cd400d9206024a005c01700464574006865f266a0d8c95d855f0016009401480c3005a02dc62f402d812e194415281bf2bca062c11e87a72c16324a014c0250016008c006865f266a4aec2af8ca500da368a012c00b0046003432f9335257600542af86e50e8200b40148035014e4de403f80a5008201a433f80250dba55ba01ac16b00ba3c1404b8585198900a6152915d0cbe4cd495d855f017218440b59587013a045417a8028805b002c00b8023001a197c99a92bb0abe0abc21e802d017207cc14f85e504e900b621e915d001a0abc00580170046197c99a83632576157c06980b903e60a740ac8274801700b421e802d16ee003495d8b7b22ba197c99a8b3f002e008c1b186e50e8205ac02681bf01ca40cc005859b031d00b600b802322ba003432f933506c64aec2af874109da16145a48b512c1e4d2c596884d0f6205ac1ce95e30c4a160cb198237011e2d6407f868500c60a2422f82690596038200bc18d002e16145b440178cbe003499a818d002e161463d4017a576008c2af8195031a0dcc0af8017005a0a946af402d8cde19a461b94f91aa9005e01192bb031a157c0ca815f0cbe003499a80170cde19a433a8d5519d610ec2be8d32802f005c6af4023801a197c99a92bb0abe008c56b8195152e294c4128ad08047003432f93352576157c0168aa700462aca016d2bb0abe003432f933502a603340a38023104a01e2011c11915e1003695d855f0dca457432f838f022e00349b180ac801b4aec2af865f0dca008c05280ab22ba0e3c016811705ce00542c780a3001a161413f86e30172166c01a80390b1603441528137054e1c743e381291666240448284c1065653ba051c2e70abe06fc0ab8c330d36042c0514157837e0554484810b167a3044894935b2b6d051e21c8aa681df))) (q (q (ReplayFast.packedGroup 6 0x150c087800c8047005c0078013000201740239593035206b400e80450b42228c7aa400d801a011cae58025000a3d349f78f89279e00e40f88f450136032a00ec0fd00f2055401d401b8006014a00bc01b011e005a00dc05d000203540e3814d0b42337404c93f90052149425189eb0629005e02880fc80270004ac98047002604fc0ec9585114602649e7805d0b1e3d8417b90571f7202e400b8f05036e126c019905306160c5c8229037033e04cc00d8313206a456c82a401380d6000402e80130b36005400e804727f2035466e8d1f055a071c094905901724024782904520ae3ee428780430f22087402a40138046007400080472b26017423380d51286014407e8315002610ec06c40238046009400280411eb1008e00682c726c6000406a80b3010a009a00ec01d0046003200ec001013e347c66e82fd01124d8c02c4017a0ae012405c40078e8a0022000c5b100ba0c0c0038193000e01844b48001001a235400b40018286000408783190751005e02e805f000e25a4087803e800f002407a8007002e007402e80150b490076003805d01ea007400bc10f058e146c012804f06bd001e00b8007001a01742d388d500bd005e003800d074e013c00b8027804a0d7a00bc2c70019001e02e80070b4a001c00b800912fa03d402d9588802f000400b8406800f03d402e80270002001c18c802c80bb0204004405ba6c60a62027c63b0c8a01a412480870955012e47881a9136d0126477800e807304fc01c4041835a06cc801403f800a0232018c01f00a5008e163805a80270b0403840118b3e0192002c05d0009003e00780110176357a008c585031a003e01880130b1e00f4007803f00ed003e01f80130ae2070c2c781cb0022003c5754011802600442b880231ad609f498394c8807f004c2c7804e8023004c2c78010804715d4009c013007e162c0114013807e004c01185851ad500fe0098041007e35aa020d3d7050100fe009857f27ae00fa011c99b0027004c04780410062368c01e9337113e160c6939641194a1d14011839907422fe412493630d0a05441c38ce106a256e433080b10222563c03340238e1e004c0478041006200f499b889f0b06349cb208ca5115620040178b13037e0554b139323070e0ca467084d3084a134404c8022808300c42c28013074a00f436a874d113e44ac08f40139b0a15fcb4480131ae500c60188075006201242c28040809347a4025808b00821c2489785890091022e2c5804a80bf022c02f409d8a86009a04dc2d91ee5025e0008703280e4cc408782e88113103407b8966802309ec008407f824e09ca037c0d5044d000e037808f00060222037ca550007023c03f8003074a16145b8818d26a2227c895858b0b1a46c45b58b5308762dd2001c06f007a05545b4838716a201fc5c18793005e002443080250e8a0004161858316b20384269931d084a2e3c5c6868509a24a5405784030006104409c822d172101fe0df803d0b1e072c02791e500b201fcb2983a50ae201ba04ac05906020092049c03d005d023e9e183af00110236012802e807b00f41c1838114aa02262c28a62807b58a4004400f80a200f400740818396013c040807f268a214203fc1cb00fd020602783c300ff014400781ad0235006600c858b009901f602780a880ef072c03b907080f31d8407240758b060122039c025000a00ba037c03b15e100f60d6902e807700f401d8b7a807b01bc5bd403b80e606fc01d8381005e0024012803d1b4e1b2c0de8beb075a41e48468e79004e022c087814e807b00ec0df803d211901ce6c581c5009e4232037cda300db0a94097406ba01206cc7b0406984924bca032c73105ba1cb2002c00512fd018e002808c80bf001406f405d800a224a02dc00506b90166002839280a70014530404f800a1592026c0051631012e0028d7a809300146924041800a376201dc0051b5100c60028da0805b08a40d181af206500ae00282b4805346e40044025800a0e5a007cf6d004a05ac0078199067a06040c18f470ba23b9a007d3cf001d00967b6811d1ebe4f3c35d4023858e0eb4190400f92260a5a005cf8d0366405a004c00501d1001e1759588800b003c0038baf007605ac0048005000e000401492012b522482002c00900160104abe80050c2208d499880068017002400280290016008c0d2810c8047002c0048029005648fa005c00705da0024abe80050e8200c4193875506b6477cabb8471044a032462d4009817200a400280750111001e00280290012001c0e5827e80130024005816b0ed6008c20b400ba62a4a44983839a801300a40b58007000a072c004800b28ca2464ad7835306aa1d4c016906d04f24ac4012402d800a242c0e5800906520acc38783210a2e09e4012c07d21160afc2ff400b82d6001447f835506a61b7c005808302d203ec0168260801700140124007800e002c015d5a901ba026c33195330e6a016c015400b8016001c024800527f2072c025814127f200140e589130355012e36f800503960f04025890a8093001436f81cb0e821bf4949913900262fb415782e90289002e00386df000a00a40e5800b262a4a4c94882af0c5a1d64b4b838f06a634b405c890d02aa085a005c007005200140e5800b11d607740828106800f001400385b3027a09da003c00700460032003c007000a) (ReplayFast.packedGroup 4 0x3ec0768095129100463be93cf0b4e00040b594f50021003e0078000802309ac4a4400f801e002446a816d001a00fc1d6889d0026011cb50812d002202e400a8429036a06dc4db8099017d004e181800700fd004600488d5001a0eb402396a101720044071916d22020ee486e401180122354006889d025a011cb5089a0801b10942c2843c800f043ca554003801e000c00488d500320024049800706a60002003c009058e000c004803f015a006c0038249054a0d8405c861127664d3c0bb884e80070024056800d0e0201f42a180030d0a015c0088001006a1674010893a8007004c46a8003034100462a1870100ae168402395930022228c450400d8122002446a8a63162e004c212803d054a08040064013811e00c4026400d913a2c32001c01f0005001e03680028003000400981a9035e003404c901d002606a40008047001e01740038015001a4fe404c8cdd01aa071c03d89330b36564c156808f0096007418a806f0876185a006c013035206b47aa800100ba001c2cd800d266200e4039400d800204fc0e380bd2b26011c0ec9585279e0174003859b002a004c0d781a9035a003417b8f93019e3e7c7a480b91dd20b441858431006604d401b8f8b0f3608748e240078002011cac98013035206b4003805d002e008c08488a30b42)) (q (ReplayFast.packedGroup 2 0x140e5802500b21d140058001260e01fc0038062801701643a2802500160202002c00100221484000800f02da0014012800ba60e025a002c00100260044007816b0aa64a7ca208039000a002a009c011001e2efc998803e8023003c000816d002202749ac83ab007d0046000800f0e06004404193f902d2) (ReplayFast.packedGroup 0 0xc00080052a7e0022002c001005e00ac2a9800c8003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28154 : (runProg 6 (evenMask 217) (s28154,get4 s28154 0) p28154).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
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
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z726 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4211 := (m.poolC true [22, 38] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4523 := (m.poolC true [38, 44] [2] 0 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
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
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h46 h47 h64 h78 h79 h86 h91 h96 h106 h109 h120 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s28154 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3619,(R (R Z7172 u64 64) u128 128),(R u1 Z4 1)⟩,⟨(R Z941 u27 27),(R Z4646 u109 109),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R Z1764 u106 106),Z5334,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2677,Z6038,Z2677,Z2677⟩⟩,⟨⟨(R u65 Z208 65),Z3832,Z7468,(R u65 Z208 65)⟩,⟨Z1161,(R Z4785 u78 78),Z1161,Z1161⟩,⟨Z1968,Z5553,Z1968,Z1968⟩,⟨(R u117 Z2846 117),Z6370,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z446,(R (R Z4157 u86 86) u109 109),(R (R (R Z7793 u46 46) u64 64) u128 128),Z446⟩,⟨Z1339,(R Z4891 u78 78),Z1339,Z1339⟩,⟨(R Z2158 u46 46),(R Z5727 u109 109),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u121 Z3028 121),Z6769,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z664,Z4490,Z664,Z664⟩,⟨(R u32 Z1515 32),(R Z5176 u86 86),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u47 Z2415 47),Z5816,(R u47 Z2415 47),(R u47 Z2415 47)⟩,⟨Z3352,Z6973,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3677,(R (R (R Z7289 u46 46) u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R u4 Z990 4),Z4690,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1818,(R (R Z5378 u106 106) u120 120),Z1818,Z1818⟩,⟨(R u53 Z2726 53),Z6145,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),Z3874,(R (R Z7545 u64 64) u128 128),(R (R Z275 u78 78) u86 86)⟩,⟨(R u32 Z1191 32),(R (R Z4822 u78 78) u120 120),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2007,Z5580,Z2007,Z2007⟩,⟨(R u57 Z2920 57),(R (R Z6490 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z523,Z4210,(R Z7844 u46 46),Z523⟩,⟨(R u91 Z1390 91),(R (R Z5063 u86 86) u106 106),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2235,Z5746,Z2235,Z2235⟩,⟨(R Z3078 u64 64),(R (R Z6828 u64 64) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u47 (R u15 Z714 15) 47),(R Z4538 u120 120),(R u47 (R u15 Z714 15) 47),(R u47 (R u15 Z714 15) 47)⟩,⟨(R u32 (R u15 Z1561 15) 32),Z5226,(R u32 (R u15 Z1561 15) 32),(R u32 (R u15 Z1561 15) 32)⟩,⟨(R (R Z2501 u111 111) u128 128),(R (R Z5833 u109 109) u120 120),(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩,⟨Z3425,(R (R (R Z7033 u46 46) u64 64) u128 128),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3730,(R (R Z7342 u64 64) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1038 53),Z4728,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1859 68),Z5405,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2749 117),Z6226,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z339 4),(R Z3984 u78 78),(R (R Z7666 u64 64) u128 128),(R u4 Z339 4)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R Z4855 u78 78) u120 120),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2042,(R Z5680 u109 109),Z2042,Z2042⟩,⟨(R u121 Z2942 121),Z6630,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4273 u106 106),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1436,(R Z5108 u86 86),Z1436,Z1436⟩,⟨Z2273,(R (R Z5765 u106 106) u109 109),Z2273,Z2273⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6886,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4578 u106 106),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u32 Z1618 32),Z5265,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2581,(R Z5858 u120 120),Z2581,Z2581⟩,⟨Z3500,Z7076,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3786,(R (R Z7410 u64 64) u128 128),(R u68 Z166 68)⟩,⟨Z1100,(R (R Z4766 u78 78) u86 86),Z1100,Z1100⟩,⟨(R u117 Z1913 117),(R Z5532 u106 106),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2785 117),Z6294,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4032 u78 78),Z7733,(R u68 Z377 68)⟩,⟨Z1311,(R (R Z4872 u78 78) u120 120),Z1311,Z1311⟩,⟨(R Z2079 u120 120),(R Z5704 u120 120),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 Z2974 121),Z6716,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u15 Z615 15),Z4374,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1499,(R (R Z5151 u86 86) u106 106),Z1499,Z1499⟩,⟨(R (R Z2395 u106 106) u109 109),(R Z5786 u106 106),(R (R Z2395 u106 106) u109 109),(R (R Z2395 u106 106) u109 109)⟩,⟨Z3211,(R (R Z6931 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨Z859,Z4620,Z859,Z859⟩,⟨Z1706,(R Z5286 u109 109),Z1706,Z1706⟩,⟨Z2622,Z5962,Z2622,Z2622⟩,⟨Z3564,Z7116,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3635,(R (R Z7187 u64 64) u128 128),(R u1 Z11 1)⟩,⟨(R u91 Z961 91),Z4670,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1787,Z5352,Z1787,Z1787⟩,⟨Z2700,Z6078,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z218 65),Z3841,(R (R Z7478 u64 64) u128 128),(R u65 Z218 65)⟩,⟨Z1169,(R Z4792 u78 78),Z1169,Z1169⟩,⟨Z1973,(R Z5560 u109 109),Z1973,Z1973⟩,⟨Z2869,Z6402,Z2869,Z2869⟩⟩,⟨⟨Z456,(R Z4165 u86 86),(R (R Z7802 u64 64) u128 128),Z456⟩,⟨(R u91 Z1372 91),(R Z4895 u78 78),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R Z2162 u46 46),(R Z5731 u109 109),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6783,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R Z675 u46 46),Z4502,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1519,(R Z5180 u86 86),Z1519,Z1519⟩,⟨(R u47 (R u15 Z2419 15) 47),(R Z5821 u109 109),(R u47 (R u15 Z2419 15) 47),(R u47 (R u15 Z2419 15) 47)⟩,⟨Z3359,Z6982,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3691,Z7297,(R u65 Z32 65)⟩,⟨(R u68 Z1006 68),(R Z4694 u120 120),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1828 4),Z5389,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2735 53),Z6162,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z281,Z3878,(R (R Z7577 u64 64) u128 128),Z281⟩,⟨(R u32 Z1202 32),(R Z4838 u78 78),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2022,(R Z5653 u106 106),Z2022,Z2022⟩,⟨(R u57 Z2927 57),Z6510,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z546,(R Z4222 u109 109),Z546,Z546⟩,⟨Z1394,(R Z5067 u86 86),Z1394,Z1394⟩,⟨Z2239,Z5750,Z2239,Z2239⟩,⟨Z3094,(R Z6844 u46 46),Z3094,Z3094⟩⟩,⟨⟨(R u47 (R u15 Z718 15) 47),Z4551,(R u47 (R u15 Z718 15) 47),(R u47 (R u15 Z718 15) 47)⟩,⟨Z1568,Z5234,Z1568,Z1568⟩,⟨(R (R Z2505 u111 111) u128 128),(R Z5837 u109 109),(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩,⟨Z3452,(R (R Z7052 u64 64) u128 128),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3738,(R Z7358 u46 46),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1064 117),(R (R Z4751 u78 78) u86 86),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1864 68),Z5409,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2753,Z6242,Z2753,Z2753⟩⟩,⟨⟨(R u4 Z346 4),(R Z3994 u78 78),(R Z7678 u46 46),(R u4 Z346 4)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R (R Z4860 u78 78) u106 106) u109 109),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2052,Z5687,Z2052,Z2052⟩,⟨Z2946,(R (R Z6652 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u68 Z587 68),(R Z4282 u109 109),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1470,(R Z5114 u86 86),Z1470,Z1470⟩,⟨Z2278,(R Z5773 u106 106),Z2278,Z2278⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z6900 u64 64) u128 128),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z4587 u106 106),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R (R u32 Z1629 32) u64 64),(R Z5270 u106 106),(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨Z2585,Z5862,Z2585,Z2585⟩,⟨Z3527,(R (R Z7081 u64 64) u128 128),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3801,(R (R Z7433 u64 64) u128 128),(R u68 Z170 68)⟩,⟨Z1130,(R Z4772 u78 78),Z1130,Z1130⟩,⟨Z1937,Z5537,Z1937,Z1937⟩,⟨(R u53 Z2808 53),Z6310,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4042 u78 78),(R Z7744 u46 46),(R u1 Z392 1)⟩,⟨Z1319,(R (R Z4878 u78 78) u109 109),Z1319,Z1319⟩,⟨Z2083,(R (R Z5709 u106 106) u109 109),Z2083,Z2083⟩,⟨(R u121 Z2981 121),(R (R Z6730 u64 64) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),Z4398,(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨(R u32 Z1503 32),(R (R Z5156 u86 86) u106 106),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R (R Z2400 u78 78) u106 106),(R Z5791 u109 109),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨(R (R Z3260 u111 111) u128 128),Z6937,(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩⟩,⟨⟨Z879,(R Z4626 u109 109),Z879,Z879⟩,⟨Z1724,(R Z5290 u109 109),Z1724,Z1724⟩,⟨Z2639,Z5978,Z2639,Z2639⟩,⟨Z3586,Z7131,Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3644,(R (R Z7237 u64 64) u128 128),(R u1 Z15 1)⟩,⟨(R u4 Z976 4),Z4676,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1796,Z5362,Z1796,Z1796⟩,⟨(R Z2714 u120 120),(R (R Z6098 u64 64) u128 128),(R Z2714 u120 120),(R Z2714 u120 120)⟩⟩,⟨⟨Z237,Z3859,Z7501,Z237⟩,⟨Z1177,(R Z4797 u78 78),Z1177,Z1177⟩,⟨Z1977,(R Z5564 u109 109),Z1977,Z1977⟩,⟨Z2882,Z6442,Z2882,Z2882⟩⟩,⟨⟨Z464,(R (R Z4174 u86 86) u120 120),(R (R (R Z7814 u46 46) u64 64) u128 128),Z464⟩,⟨(R u91 Z1377 91),(R (R Z4899 u78 78) u120 120),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2198,Z5737,Z2198,Z2198⟩,⟨Z3052,Z6800,Z3052,Z3052⟩⟩,⟨⟨(R u15 Z706 15),Z4511,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5191 u86 86),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u47 Z2459 47),(R Z5825 u109 109),(R u47 Z2459 47),(R u47 Z2459 47)⟩,⟨Z3382,(R Z7005 u46 46),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3710,Z7305,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1013 68),Z4708,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1836 4),(R Z5394 u109 109),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2740 117),Z6174,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z323,Z3882,(R (R Z7642 u64 64) u128 128),Z323⟩,⟨(R (R Z1231 u86 86) u120 120),(R (R Z4845 u78 78) u120 120),(R (R Z1231 u86 86) u120 120),(R (R Z1231 u86 86) u120 120)⟩,⟨(R Z2027 u111 111),Z5657,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u121 Z2932 121),(R (R Z6530 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z557 4),Z4242,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u32 Z1413 32),(R (R Z5078 u86 86) u106 106),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2245,(R Z5754 u106 106),Z2245,Z2245⟩,⟨(R Z3101 u128 128),(R (R Z6855 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u15 Z722 15),(R (R Z4558 u106 106) u109 109),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1594,(R Z5254 u120 120),Z1594,Z1594⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z5843 u120 120),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3458,Z7058,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3763,(R Z7366 u46 46),(R u4 Z157 4)⟩,⟨Z1077,(R (R Z4757 u78 78) u86 86),Z1077,Z1077⟩,⟨(R u53 Z1885 53),(R Z5414 u120 120),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2757 53),Z6258,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4011 u78 78) u106 106),(R (R Z7687 u64 64) u128 128),(R u4 Z353 4)⟩,⟨Z1288,(R (R (R Z4864 u78 78) u106 106) u120 120),Z1288,Z1288⟩,⟨Z2057,Z5693,Z2057,Z2057⟩,⟨(R u57 Z2950 57),(R (R Z6670 u64 64) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z599,(R Z4297 u120 120),Z599,Z599⟩,⟨Z1474,(R Z5137 u86 86),Z1474,Z1474⟩,⟨(R Z2290 u106 106),(R Z5777 u106 106),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R Z3183 u46 46),Z6910,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z4592 u109 109),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1659,(R Z5274 u106 106),Z1659,Z1659⟩,⟨Z2602,Z5867,Z2602,Z2602⟩,⟨Z3534,(R Z7091 u46 46),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3809,(R Z7449 u46 46),(R u68 Z174 68)⟩,⟨Z1137,(R (R Z4776 u78 78) u109 109),Z1137,Z1137⟩,⟨Z1952,Z5541,Z1952,Z1952⟩,⟨(R u53 Z2818 53),Z6330,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4125 u86 86),(R (R Z7753 u64 64) u128 128),(R u65 Z422 65)⟩,⟨Z1328,(R (R Z4882 u78 78) u109 109),Z1328,Z1328⟩,⟨(R u121 Z2123 121),(R Z5717 u109 109),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3001 57),Z6738,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),Z4414,(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨Z1507,(R (R Z5165 u86 86) u109 109),Z1507,Z1507⟩,⟨(R u47 (R u15 Z2405 15) 47),(R Z5795 u109 109),(R u47 (R u15 Z2405 15) 47),(R u47 (R u15 Z2405 15) 47)⟩,⟨Z3321,Z6947,Z3321,Z3321⟩⟩,⟨⟨(R Z911 u86 86),(R (R Z4633 u109 109) u120 120),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z1735,Z5297,Z1735,Z1735⟩,⟨Z2661,Z6002,Z2661,Z2661⟩,⟨Z3594,(R Z7141 u46 46),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3663,(R (R Z7256 u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R u4 Z984 4),Z4682,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1814,Z5370,Z1814,Z1814⟩,⟨(R Z2718 u120 120),Z6122,(R Z2718 u120 120),(R Z2718 u120 120)⟩⟩,⟨⟨Z249,Z3863,Z7510,Z249⟩,⟨Z1181,(R Z4817 u78 78),Z1181,Z1181⟩,⟨Z1984,(R Z5568 u120 120),Z1984,Z1984⟩,⟨(R u57 Z2915 57),Z6471,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4186 u86 86),(R (R Z7832 u64 64) u128 128),(R (R Z491 u78 78) u106 106)⟩,⟨(R u91 Z1386 91),(R Z4903 u78 78),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2223,Z5741,Z2223,Z2223⟩,⟨(R Z3073 u64 64),Z6821,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u15 Z710 15),(R Z4522 u109 109),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1553,Z5201,Z1553,Z1553⟩,⟨Z2491,(R Z5829 u109 109),Z2491,Z2491⟩,⟨Z3415,(R (R Z7015 u64 64) u128 128),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3725,Z7333,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1027 53),(R Z4720 u120 120),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1851 68),Z5401,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2744 117),Z6206,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z332 u79 79),Z3907,(R (R Z7651 u64 64) u128 128),(R Z332 u79 79)⟩,⟨(R u57 Z1242 57),(R (R Z4851 u78 78) u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2032,(R Z5669 u106 106),Z2032,Z2032⟩,⟨(R u121 Z2937 121),Z6577,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z564 4),Z4258,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u91 Z1424 91),(R Z5085 u86 86),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2264,(R (R Z5761 u106 106) u109 109),Z2264,Z2264⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z6877 u64 64) u128 128),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4570 u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u32 Z1611 32),(R Z5260 u109 109),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5851,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3489,(R (R Z7067 u64 64) u128 128),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3780,(R (R Z7391 u64 64) u128 128),(R u68 Z162 68)⟩,⟨Z1088,(R (R Z4762 u78 78) u86 86),Z1088,Z1088⟩,⟨(R u117 Z1900 117),(R Z5524 u109 109),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2761 53),(R Z6278 u46 46),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4024 u78 78),(R (R Z7711 u64 64) u128 128),(R u68 Z367 68)⟩,⟨Z1302,(R (R Z4868 u78 78) u109 109),Z1302,Z1302⟩,⟨Z2067,(R Z5698 u120 120),Z2067,Z2067⟩,⟨(R u57 Z2954 57),(R (R (R Z6698 u46 46) u64 64) u128 128),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u15 Z611 15),Z4309,(R u15 Z611 15),(R u15 Z611 15)⟩,⟨Z1485,(R Z5147 u86 86),Z1485,Z1485⟩,⟨(R Z2294 u106 106),(R Z5782 u106 106),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R Z3206 u128 128),Z6922,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u1 Z823 1),Z4609,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1692 65),Z5279,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2609,(R Z5871 u120 120),Z2609,Z2609⟩,⟨Z3543,Z7108,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z181 1),Z3828,(R (R Z7460 u64 64) u128 128),(R u1 Z181 1)⟩,⟨Z1156,(R (R Z4780 u78 78) u120 120),Z1156,Z1156⟩,⟨Z1963,(R Z5549 u106 106),Z1963,Z1963⟩,⟨(R u53 Z2822 53),(R (R Z6348 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4141 u86 86),(R (R Z7768 u64 64) u128 128),(R u65 Z430 65)⟩,⟨Z1335,(R Z4887 u78 78),Z1335,Z1335⟩,⟨Z2140,(R Z5721 u120 120),Z2140,Z2140⟩,⟨(R u57 Z3013 57),(R (R Z6747 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z657,(R Z4474 u106 106),Z657,Z657⟩,⟨(R u32 Z1511 32),(R (R Z5169 u86 86) u109 109),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u47 (R u15 Z2411 15) 47),Z5810,(R u47 (R u15 Z2411 15) 47),(R u47 (R u15 Z2411 15) 47)⟩,⟨Z3337,Z6964,Z3337,Z3337⟩⟩,⟨⟨(R Z916 u86 86),(R Z4638 u109 109),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R Z1760 u106 106),(R Z5309 u120 120),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2668,Z6022,Z2668,Z2668⟩,⟨Z3614,(R (R Z7162 u64 64) u128 128),Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3620,Z7178,(R u1 Z8 1)⟩,⟨(R Z942 u27 27),(R Z4647 u109 109),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1765,(R Z5336 u120 120),Z1765,Z1765⟩,⟨Z2681,Z6042,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z212 65),Z3833,Z7472,(R u65 Z212 65)⟩,⟨Z1163,(R Z4787 u78 78),Z1163,Z1163⟩,⟨Z1970,Z5554,Z1970,Z1970⟩,⟨(R u117 Z2847 117),Z6377,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z450,(R (R Z4158 u86 86) u109 109),(R (R Z7796 u64 64) u128 128),Z450⟩,⟨Z1340,(R Z4892 u78 78),Z1340,Z1340⟩,⟨(R Z2159 u46 46),(R (R Z5728 u109 109) u120 120),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z6775 u46 46),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z666,(R Z4497 u120 120),Z666,Z666⟩,⟨(R u32 Z1516 32),(R Z5177 u86 86),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u47 (R u15 Z2416 15) 47),(R Z5817 u109 109),(R u47 (R u15 Z2416 15) 47),(R u47 (R u15 Z2416 15) 47)⟩,⟨Z3353,Z6976,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3679,(R (R Z7292 u64 64) u128 128),(R u65 Z29 65)⟩,⟨(R u68 Z999 68),Z4691,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1822 4),(R Z5379 u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2728 53),Z6146,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z276 u78 78),Z3875,(R (R (R Z7563 u46 46) u64 64) u128 128),(R Z276 u78 78)⟩,⟨(R u32 Z1196 32),(R Z4823 u78 78),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2010,(R Z5582 u120 120),Z2010,Z2010⟩,⟨(R u57 Z2921 57),(R (R Z6492 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u91 Z529 91),Z4211,(R (R (R Z7845 u46 46) u64 64) u128 128),(R u91 Z529 91)⟩,⟨(R u91 Z1391 91),(R Z5064 u86 86),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2236 u111 111),(R Z5747 u120 120),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3086,Z6833,Z3086,Z3086⟩⟩,⟨⟨(R u47 (R u15 Z715 15) 47),Z4545,(R u47 (R u15 Z715 15) 47),(R u47 (R u15 Z715 15) 47)⟩,⟨(R u32 Z1562 32),(R Z5227 u109 109),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R Z2502 u111 111),(R (R Z5834 u109 109) u120 120),(R Z2502 u111 111),(R Z2502 u111 111)⟩,⟨Z3427,(R (R Z7036 u64 64) u128 128),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3733,Z7343,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1041 53),Z4729,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u68 Z1860 68),Z5406,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2750 117),Z6234,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z340 4),(R Z3986 u78 78),(R (R Z7672 u64 64) u128 128),(R u4 Z340 4)⟩,⟨(R u121 Z1268 121),(R Z4856 u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2044,(R Z5681 u109 109),Z2044,Z2044⟩,⟨(R u121 Z2943 121),Z6634,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4274 u106 106),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1446 u96 96),(R Z5109 u86 86),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2274,(R (R Z5766 u106 106) u109 109),Z2274,Z2274⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6889,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R Z4579 u106 106),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u32 Z1620 32),Z5267,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2582,(R Z5859 u120 120),Z2582,Z2582⟩,⟨Z3501,Z7077,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3787,Z7424,(R u68 Z167 68)⟩,⟨Z1101,(R (R Z4767 u78 78) u86 86),Z1101,Z1101⟩,⟨Z1924,(R Z5534 u109 109),Z1924,Z1924⟩,⟨(R u117 Z2787 117),Z6298,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4033 u78 78) u120 120),(R Z7737 u46 46),(R u68 Z378 68)⟩,⟨Z1313,(R Z4875 u78 78),Z1313,Z1313⟩,⟨(R Z2080 u120 120),Z5706,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u121 Z2976 121),Z6719,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z618,(R Z4389 u109 109),Z618,Z618⟩,⟨Z1500,(R (R (R Z5153 u86 86) u106 106) u120 120),Z1500,Z1500⟩,⟨(R (R (R Z2396 u78 78) u106 106) u109 109),(R Z5787 u106 106),(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R (R Z2396 u78 78) u106 106) u109 109)⟩,⟨(R Z3233 u64 64),Z6934,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z864,(R Z4622 u109 109),Z864,Z864⟩,⟨Z1712,(R Z5287 u109 109),Z1712,Z1712⟩,⟨Z2623,Z5966,Z2623,Z2623⟩,⟨Z3566,(R (R Z7117 u64 64) u128 128),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3637,Z7191,(R u1 Z12 1)⟩,⟨Z966,Z4672,Z966,Z966⟩,⟨Z1788,(R Z5355 u109 109),Z1788,Z1788⟩,⟨Z2701,Z6082,Z2701,Z2701⟩⟩,⟨⟨(R u65 Z219 65),Z3854,(R (R Z7482 u64 64) u128 128),(R u65 Z219 65)⟩,⟨Z1172,(R Z4793 u78 78),Z1172,Z1172⟩,⟨Z1974,(R Z5561 u109 109),Z1974,Z1974⟩,⟨Z2878,Z6414,Z2878,Z2878⟩⟩,⟨⟨Z459,(R Z4166 u86 86),(R (R Z7807 u64 64) u128 128),Z459⟩,⟨(R u91 Z1373 91),(R Z4896 u78 78),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2189,Z5732,Z2189,Z2189⟩,⟨(R u121 Z3039 121),(R Z6789 u46 46),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z676 u46 46),Z4506,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1520,(R Z5182 u86 86),Z1520,Z1520⟩,⟨(R u47 (R u15 Z2420 15) 47),(R Z5822 u109 109),(R u47 (R u15 Z2420 15) 47),(R u47 (R u15 Z2420 15) 47)⟩,⟨Z3372,(R (R Z6991 u64 64) u128 128),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3694,Z7298,(R u65 Z33 65)⟩,⟨(R u68 Z1008 68),Z4701,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1831 4),(R Z5390 u109 109),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2736 53),(R (R Z6166 u64 64) u128 128),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u15 Z301 15),Z3879,(R (R Z7587 u64 64) u128 128),(R u15 Z301 15)⟩,⟨Z1205,(R (R Z4841 u78 78) u109 109),Z1205,Z1205⟩,⟨(R Z2024 u111 111),Z5654,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u57 Z2928 57),Z6514,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4223 u109 109),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 Z1407 32),(R Z5070 u86 86),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R Z2240 u111 111),Z5751,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3098,(R (R Z6847 u64 64) u128 128),Z3098,Z3098⟩⟩,⟨⟨(R u15 Z719 15),Z4552,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u15 Z1569 15),Z5247,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R Z2506 u128 128),Z5838,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3454,Z7053,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3739,Z7360,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1065 117),(R (R Z4752 u78 78) u86 86),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1871,Z5411,Z1871,Z1871⟩,⟨(R u53 Z2754 53),Z6246,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4001 u78 78),(R (R Z7681 u64 64) u128 128),(R u4 Z347 4)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z4861 u78 78) u106 106),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2053,(R Z5689 u120 120),Z2053,Z2053⟩,⟨(R u57 Z2947 57),Z6654,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z589 68),Z4290,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1471,(R (R Z5130 u86 86) u109 109),Z1471,Z1471⟩,⟨Z2285,(R Z5774 u106 106),Z2285,Z2285⟩,⟨(R Z3180 u64 64),Z6906,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),(R Z4588 u106 106),(R (R (R Z807 u78 78) u79 79) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨(R (R u32 Z1630 32) u64 64),(R Z5271 u106 106),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2599,(R Z5864 u120 120),Z2599,Z2599⟩,⟨Z3530,Z7083,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3803,Z7434,(R u68 Z171 68)⟩,⟨Z1132,(R Z4773 u78 78),Z1132,Z1132⟩,⟨(R Z1945 u46 46),(R Z5538 u120 120),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2809 53),Z6318,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4046 u78 78),(R (R Z7747 u64 64) u128 128),(R u65 Z415 65)⟩,⟨Z1325,(R (R (R Z4879 u78 78) u109 109) u120 120),Z1325,Z1325⟩,⟨(R u57 Z2086 57),(R (R Z5713 u106 106) u120 120),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z2998 u106 106),Z6732,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),(R Z4405 u120 120),(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨(R u32 Z1504 32),(R (R Z5157 u86 86) u109 109),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u47 Z2402 47),(R (R Z5792 u109 109) u120 120),(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨(R (R Z3261 u111 111) u128 128),Z6940,(R (R Z3261 u111 111) u128 128),(R (R Z3261 u111 111) u128 128)⟩⟩,⟨⟨Z882,(R Z4628 u109 109),Z882,Z882⟩,⟨Z1726,(R Z5291 u109 109),Z1726,Z1726⟩,⟨Z2646,Z5982,Z2646,Z2646⟩,⟨Z3589,(R Z7133 u46 46),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3645,Z7250,(R u1 Z18 1)⟩,⟨(R u4 Z978 4),(R Z4677 u120 120),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1802,(R Z5365 u109 109),Z1802,Z1802⟩,⟨(R Z2715 u120 120),(R (R Z6100 u64 64) u128 128),(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨Z243,Z3860,Z7502,Z243⟩,⟨Z1178,(R Z4798 u78 78),Z1178,Z1178⟩,⟨Z1978,(R Z5565 u109 109),Z1978,Z1978⟩,⟨(R Z2883 u64 64),(R (R Z6446 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4177 u86 86),Z7821,(R Z487 u78 78)⟩,⟨(R u91 Z1379 91),(R (R Z4900 u78 78) u120 120),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u47 Z2207 47),Z5738,(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨Z3061,Z6812,Z3061,Z3061⟩⟩,⟨⟨(R u15 Z707 15),Z4512,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R (R (R Z1550 u78 78) u86 86) u96 96),Z5196,(R (R (R Z1550 u78 78) u86 86) u96 96),(R (R (R Z1550 u78 78) u86 86) u96 96)⟩,⟨(R u47 Z2461 47),(R Z5826 u109 109),(R u47 Z2461 47),(R u47 Z2461 47)⟩,⟨Z3385,(R (R Z7008 u64 64) u128 128),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3712,(R (R Z7306 u64 64) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1015 68),(R Z4714 u120 120),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1837 4),(R Z5396 u109 109),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2741 117),Z6178,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z328 u79 79),Z3883,Z7643,(R Z328 u79 79)⟩,⟨(R (R (R Z1232 u86 86) u96 96) u120 120),(R Z4848 u78 78),(R (R (R Z1232 u86 86) u96 96) u120 120),(R (R (R Z1232 u86 86) u96 96) u120 120)⟩,⟨(R Z2028 u111 111),(R Z5659 u120 120),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u121 Z2933 121),(R (R Z6532 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z560 4),Z4246,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1418 u27 27),(R (R Z5080 u86 86) u109 109),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2254,(R (R Z5757 u106 106) u120 120),Z2254,Z2254⟩,⟨Z3102,(R (R Z6862 u64 64) u128 128),Z3102,Z3102⟩⟩,⟨⟨(R u47 (R u15 Z723 15) 47),(R Z4565 u106 106),(R u47 (R u15 Z723 15) 47),(R u47 (R u15 Z723 15) 47)⟩,⟨(R u91 Z1597 91),Z5257,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z5846,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3460,Z7062,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3775,(R (R Z7369 u64 64) u128 128),(R u4 Z158 4)⟩,⟨Z1079,(R (R (R Z4758 u78 78) u86 86) u106 106),Z1079,Z1079⟩,⟨(R u53 Z1887 53),Z5416,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u53 Z2758 53),Z6266,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4017 u78 78) u109 109),(R Z7693 u46 46),(R u68 Z361 68)⟩,⟨Z1291,(R (R Z4865 u78 78) u106 106),Z1291,Z1291⟩,⟨Z2058,(R Z5694 u120 120),Z2058,Z2058⟩,⟨(R u57 Z2951 57),(R Z6674 u46 46),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u15 Z602 15),(R Z4298 u120 120),(R u15 Z602 15),(R u15 Z602 15)⟩,⟨Z1476,(R (R Z5140 u86 86) u109 109),Z1476,Z1476⟩,⟨(R Z2291 u106 106),(R Z5778 u106 106),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3203,(R Z6913 u46 46),Z3203,Z3203⟩⟩,⟨⟨(R u1 Z814 1),Z4596,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1663 1),(R Z5275 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2606,Z5868,Z2606,Z2606⟩,⟨Z3536,Z7095,Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z175,Z3823,Z7451,Z175⟩,⟨Z1146,(R Z4777 u78 78),Z1146,Z1146⟩,⟨Z1954,(R (R Z5543 u106 106) u109 109),Z1954,Z1954⟩,⟨(R u53 Z2819 53),(R Z6334 u46 46),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4126 u86 86),(R (R Z7758 u64 64) u128 128),(R u65 Z424 65)⟩,⟨Z1330,(R Z4883 u78 78),Z1330,Z1330⟩,⟨(R u121 Z2125 121),Z5718,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3002 57),Z6740,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z653,Z4418,Z653,Z653⟩,⟨Z1508,(R (R Z5166 u86 86) u109 109),Z1508,Z1508⟩,⟨(R u47 Z2407 47),(R Z5798 u120 120),(R u47 Z2407 47),(R u47 Z2407 47)⟩,⟨Z3325,Z6949,Z3325,Z3325⟩⟩,⟨⟨(R Z913 u86 86),(R (R Z4634 u109 109) u120 120),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1736,Z5300,Z1736,Z1736⟩,⟨Z2665,Z6006,Z2665,Z2665⟩,⟨Z3595,(R (R Z7144 u64 64) u128 128),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3671,(R Z7261 u46 46),(R u65 Z23 65)⟩,⟨(R u4 Z986 4),Z4683,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1815,Z5372,Z1815,Z1815⟩,⟨(R u53 Z2721 53),Z6126,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z250,Z3866,(R (R Z7511 u64 64) u128 128),Z250⟩,⟨Z1182,(R (R Z4818 u78 78) u109 109),Z1182,Z1182⟩,⟨(R u47 Z1986 47),Z5570,(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u57 Z2916 57),(R Z6478 u46 46),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4190,(R (R Z7836 u64 64) u128 128),(R (R Z492 u78 78) u106 106)⟩,⟨(R u91 Z1387 91),(R Z5057 u86 86),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2224,Z5742,Z2224,Z2224⟩,⟨(R Z3074 u64 64),Z6823,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u15 Z711 15),(R Z4523 u109 109),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u32 Z1555 32),(R Z5204 u120 120),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2493,(R Z5830 u109 109),Z2493,Z2493⟩,⟨Z3417,(R (R Z7021 u64 64) u128 128),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3726,Z7335,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1030 53),Z4721,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u68 Z1853 68),Z5402,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2745 117),Z6210,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z333 u79 79),(R (R Z3977 u78 78) u86 86),Z7658,(R Z333 u79 79)⟩,⟨(R u57 Z1244 57),(R Z4852 u78 78),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2033,(R Z5671 u106 106),Z2033,Z2033⟩,⟨(R u121 Z2938 121),Z6594,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4265,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u91 Z1429 91),(R Z5086 u86 86),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2266,(R (R Z5762 u106 106) u109 109),Z2266,Z2266⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R (R Z6880 u46 46) u64 64) u128 128),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z758,(R (R Z4573 u106 106) u120 120),Z758,Z758⟩,⟨(R u32 Z1612 32),Z5261,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5852,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3491,Z7070,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3782,(R (R (R Z7394 u46 46) u64 64) u128 128),(R u68 Z163 68)⟩,⟨Z1093,(R (R Z4763 u78 78) u86 86),Z1093,Z1093⟩,⟨(R u117 Z1903 117),Z5525,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2762 53),Z6286,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4025 u78 78),(R (R Z7722 u64 64) u128 128),(R u68 Z371 68)⟩,⟨Z1305,(R Z4869 u78 78),Z1305,Z1305⟩,⟨Z2071,Z5699,Z2071,Z2071⟩,⟨(R u57 Z2955 57),(R (R (R Z6700 u46 46) u64 64) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u15 Z612 15),Z4310,(R u15 Z612 15),(R u15 Z612 15)⟩,⟨Z1495,(R (R Z5148 u86 86) u106 106),Z1495,Z1495⟩,⟨(R u47 Z2310 47),(R (R Z5783 u106 106) u120 120),(R u47 Z2310 47),(R u47 Z2310 47)⟩,⟨(R Z3207 u128 128),Z6923,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z833,Z4612,Z833,Z833⟩,⟨(R u65 Z1694 65),(R Z5281 u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2610,Z5872,Z2610,Z2610⟩,⟨Z3550,Z7109,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3829,Z7461,(R u65 Z202 65)⟩,⟨Z1157,(R Z4781 u78 78),Z1157,Z1157⟩,⟨Z1964,(R Z5550 u106 106),Z1964,Z1964⟩,⟨(R u117 Z2843 117),Z6350,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4142 u86 86),(R (R Z7781 u64 64) u128 128),(R u65 Z431 65)⟩,⟨Z1336,(R Z4888 u78 78),Z1336,Z1336⟩,⟨Z2145,Z5723,Z2145,Z2145⟩,⟨(R Z3024 u27 27),(R (R Z6763 u64 64) u128 128),(R Z3024 u27 27),(R Z3024 u27 27)⟩⟩,⟨⟨Z658,(R Z4481 u109 109),Z658,Z658⟩,⟨(R u32 Z1512 32),(R (R Z5171 u86 86) u109 109),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R u47 Z2412 47),(R Z5812 u120 120),(R u47 Z2412 47),(R u47 Z2412 47)⟩,⟨Z3339,Z6965,Z3339,Z3339⟩⟩,⟨⟨Z917,(R Z4640 u109 109),Z917,Z917⟩,⟨Z1761,(R Z5330 u106 106),Z1761,Z1761⟩,⟨Z2670,(R (R Z6026 u64 64) u128 128),Z2670,Z2670⟩,⟨Z3615,(R (R Z7166 u64 64) u128 128),Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3629,Z7180,(R u1 Z9 1)⟩,⟨(R u91 Z954 91),(R Z4648 u109 109),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1771,Z5338,Z1771,Z1771⟩,⟨Z2692,Z6050,Z2692,Z2692⟩⟩,⟨⟨(R u65 Z213 65),Z3835,(R (R Z7473 u64 64) u128 128),(R u65 Z213 65)⟩,⟨Z1164,(R (R Z4789 u78 78) u106 106),Z1164,Z1164⟩,⟨Z1971,Z5558,Z1971,Z1971⟩,⟨(R u117 Z2848 117),Z6394,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z452,(R (R Z4159 u86 86) u109 109),Z7797,Z452⟩,⟨(R u91 Z1368 91),(R Z4893 u78 78),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2160,(R Z5729 u109 109),Z2160,Z2160⟩,⟨(R u121 Z3036 121),(R (R Z6778 u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z669,(R Z4498 u120 120),Z669,Z669⟩,⟨Z1517,(R Z5178 u86 86),Z1517,Z1517⟩,⟨(R u47 (R u15 Z2417 15) 47),(R (R Z5819 u109 109) u120 120),(R u47 (R u15 Z2417 15) 47),(R u47 (R u15 Z2417 15) 47)⟩,⟨Z3355,Z6980,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3684,Z7295,(R u65 Z30 65)⟩,⟨(R u68 Z1002 68),Z4692,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1825 4),(R Z5381 u106 106),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2729 53),Z6150,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),Z3876,(R (R Z7566 u64 64) u128 128),(R (R Z279 u78 78) u86 86)⟩,⟨(R u32 Z1197 32),(R Z4824 u78 78),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2013,(R Z5583 u120 120),Z2013,Z2013⟩,⟨(R u57 Z2922 57),Z6506,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u91 Z535 91),(R Z4214 u106 106),(R (R (R Z7851 u46 46) u64 64) u128 128),(R u91 Z535 91)⟩,⟨(R u91 Z1392 91),(R (R Z5065 u86 86) u109 109),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2237 u111 111),(R Z5748 u120 120),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3092,(R (R Z6838 u64 64) u128 128),Z3092,Z3092⟩⟩,⟨⟨(R u15 Z716 15),Z4546,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u32 (R u15 Z1563 15) 32),Z5228,(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,⟨(R (R Z2503 u111 111) u128 128),(R Z5835 u109 109),(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,⟨Z3428,Z7038,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3735,(R (R Z7352 u64 64) u128 128),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1044,Z4730,Z1044,Z1044⟩,⟨(R u68 Z1862 68),Z5407,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2751 117),Z6236,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z341 4),(R Z3987 u78 78),(R Z7674 u46 46),(R u4 Z341 4)⟩,⟨(R u121 Z1271 121),(R Z4857 u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2046,(R (R Z5683 u109 109) u120 120),Z2046,Z2046⟩,⟨(R u121 Z2944 121),Z6646,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4275 u106 106),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1447,(R (R Z5111 u86 86) u120 120),Z1447,Z1447⟩,⟨Z2275,(R (R Z5767 u106 106) u109 109),Z2275,Z2275⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6891,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u32 Z774 32),(R Z4585 u106 106),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u32 Z1623 32),(R Z5268 u106 106),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2583,Z5860,Z2583,Z2583⟩,⟨Z3505,(R Z7078 u46 46),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3789,Z7428,(R u68 Z168 68)⟩,⟨Z1102,(R Z4768 u78 78),Z1102,Z1102⟩,⟨Z1928,Z5535,Z1928,Z1928⟩,⟨Z2806,Z6302,Z2806,Z2806⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4034 u78 78) u120 120),Z7739,(R u68 Z379 68)⟩,⟨Z1314,(R (R Z4876 u78 78) u109 109),Z1314,Z1314⟩,⟨(R Z2081 u120 120),Z5707,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u121 Z2977 121),Z6725,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z619,(R Z4390 u109 109),Z619,Z619⟩,⟨(R u32 Z1501 32),(R (R Z5154 u86 86) u106 106),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R (R (R Z2397 u78 78) u106 106) u109 109),(R Z5788 u106 106),(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R (R Z2397 u78 78) u106 106) u109 109)⟩,⟨(R (R Z3258 u111 111) u128 128),Z6935,(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩⟩,⟨⟨Z873,(R Z4624 u109 109),Z873,Z873⟩,⟨Z1718,(R (R Z5288 u109 109) u120 120),Z1718,Z1718⟩,⟨Z2634,Z5970,Z2634,Z2634⟩,⟨Z3568,Z7118,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3641,(R Z7198 u46 46),(R u1 Z13 1)⟩,⟨Z970,Z4673,Z970,Z970⟩,⟨Z1789,Z5356,Z1789,Z1789⟩,⟨Z2706,(R Z6086 u46 46),Z2706,Z2706⟩⟩,⟨⟨Z225,Z3856,(R (R (R Z7485 u46 46) u64 64) u128 128),Z225⟩,⟨Z1175,(R Z4794 u78 78),Z1175,Z1175⟩,⟨Z1975,(R (R Z5562 u109 109) u120 120),Z1975,Z1975⟩,⟨(R Z2880 u64 64),Z6422,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z461,(R Z4169 u86 86),(R (R Z7811 u64 64) u128 128),Z461⟩,⟨(R u91 Z1374 91),(R Z4897 u78 78),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R u47 Z2194 47),(R Z5734 u120 120),(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z6792 u64 64) u128 128),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z677 u46 46),Z4509,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1533,(R Z5186 u86 86),Z1533,Z1533⟩,⟨(R u47 (R u15 Z2421 15) 47),(R Z5823 u109 109),(R u47 (R u15 Z2421 15) 47),(R u47 (R u15 Z2421 15) 47)⟩,⟨Z3373,(R Z6997 u46 46),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3696,Z7301,(R u65 Z34 65)⟩,⟨(R u68 Z1010 68),Z4706,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1833 4),(R Z5391 u109 109),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2737 117),(R (R Z6168 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z304,Z3880,(R (R Z7596 u64 64) u128 128),Z304⟩,⟨(R (R Z1229 u86 86) u96 96),(R Z4842 u78 78),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨(R Z2025 u111 111),(R Z5655 u109 109),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u57 Z2929 57),(R Z6518 u46 46),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4230,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1409,(R Z5072 u86 86),Z1409,Z1409⟩,⟨(R Z2241 u111 111),Z5752,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R Z3099 u128 128),Z6850,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u47 (R u15 Z720 15) 47),(R Z4554 u106 106),(R u47 (R u15 Z720 15) 47),(R u47 (R u15 Z720 15) 47)⟩,⟨(R u91 Z1590 91),(R Z5250 u109 109),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z5839 u120 120),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3455,Z7056,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3741,(R (R Z7361 u64 64) u128 128),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1067 117),(R (R Z4754 u78 78) u86 86),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u53 Z1874 53),(R Z5412 u120 120),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2755 53),Z6250,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4006 u78 78),(R Z7683 u46 46),(R u4 Z351 4)⟩,⟨(R u121 Z1279 121),(R (R Z4862 u78 78) u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2055,Z5691,Z2055,Z2055⟩,⟨(R u57 Z2948 57),(R Z6657 u46 46),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4291,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1472,(R Z5131 u86 86),Z1472,Z1472⟩,⟨Z2287,(R (R Z5775 u106 106) u120 120),Z2287,Z2287⟩,⟨(R (R Z3181 u46 46) u64 64),Z6907,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),(R Z4589 u109 109),(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨(R (R u32 Z1631 32) u64 64),(R Z5272 u106 106),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2600,(R Z5865 u120 120),Z2600,Z2600⟩,⟨Z3531,Z7085,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3806,(R (R Z7443 u64 64) u128 128),(R u68 Z172 68)⟩,⟨Z1134,(R (R Z4774 u78 78) u106 106),Z1134,Z1134⟩,⟨(R Z1948 u46 46),Z5539,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2810 53),Z6322,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4047 u78 78),Z7749,(R u65 Z418 65)⟩,⟨Z1326,(R (R Z4880 u78 78) u109 109),Z1326,Z1326⟩,⟨(R u57 Z2089 57),(R Z5714 u106 106),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2999,Z6733,Z2999,Z2999⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),(R Z4406 u120 120),(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨Z1505,(R (R Z5161 u86 86) u120 120),Z1505,Z1505⟩,⟨(R u47 Z2403 47),(R Z5793 u109 109),(R u47 Z2403 47),(R u47 Z2403 47)⟩,⟨(R Z3263 u111 111),(R Z6942 u46 46),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨Z885,(R Z4629 u109 109),Z885,Z885⟩,⟨Z1729,(R Z5294 u120 120),Z1729,Z1729⟩,⟨Z2649,Z5986,Z2649,Z2649⟩,⟨Z3591,Z7135,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3649,Z7252,(R u65 Z20 65)⟩,⟨(R u4 Z980 4),(R Z4678 u120 120),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1808,Z5366,Z1808,Z1808⟩,⟨Z2716,Z6106,Z2716,Z2716⟩⟩,⟨⟨Z244,Z3861,Z7506,Z244⟩,⟨Z1179,(R Z4815 u78 78),Z1179,Z1179⟩,⟨(R u47 Z1979 47),Z5566,(R u47 Z1979 47),(R u47 Z1979 47)⟩,⟨(R Z2885 u64 64),Z6450,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4178 u86 86),(R (R Z7822 u64 64) u128 128),(R (R Z488 u78 78) u106 106)⟩,⟨(R u91 Z1381 91),(R Z4901 u78 78),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2217,(R Z5739 u120 120),Z2217,Z2217⟩,⟨Z3062,Z6818,Z3062,Z3062⟩⟩,⟨⟨(R u15 Z708 15),(R Z4514 u106 106),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R (R Z1551 u78 78) u86 86),(R Z5198 u106 106),(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,⟨(R u47 Z2463 47),(R Z5827 u109 109),(R u47 Z2463 47),(R u47 Z2463 47)⟩,⟨Z3412,Z7009,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3713,(R (R Z7319 u64 64) u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1016 68),(R Z4718 u120 120),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1838 4),Z5398,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2742 117),Z6182,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z329 u79 79),Z3884,Z7644,(R Z329 u79 79)⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R Z4849 u78 78) u106 106),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R Z2029 u111 111),Z5662,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u121 Z2934 121),(R Z6554 u46 46),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4250,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u91 Z1422 91),(R Z5081 u86 86),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2256,(R Z5758 u106 106),Z2256,Z2256⟩,⟨(R Z3103 u128 128),(R (R Z6868 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u47 (R u15 Z724 15) 47),(R Z4566 u106 106),(R u47 (R u15 Z724 15) 47),(R u47 (R u15 Z724 15) 47)⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z5258 u106 106),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5848 u120 120),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3477,(R Z7064 u46 46),Z3477,Z3477⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3776,(R (R Z7376 u64 64) u128 128),(R u68 Z160 68)⟩,⟨Z1082,(R (R (R Z4760 u78 78) u86 86) u109 109),Z1082,Z1082⟩,⟨(R u53 Z1891 53),Z5417,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2759 53),Z6270,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4018 u78 78) u109 109),(R (R Z7696 u64 64) u128 128),(R u68 Z365 68)⟩,⟨Z1294,(R (R Z4866 u78 78) u106 106),Z1294,Z1294⟩,⟨Z2061,Z5695,Z2061,Z2061⟩,⟨(R u57 Z2952 57),Z6682,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u15 Z603 15),Z4303,(R u15 Z603 15),(R u15 Z603 15)⟩,⟨Z1479,(R Z5142 u86 86),Z1479,Z1479⟩,⟨(R Z2292 u106 106),(R (R Z5779 u106 106) u120 120),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3204,(R (R Z6916 u64 64) u128 128),Z3204,Z3204⟩⟩,⟨⟨(R u1 Z817 1),Z4600,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1680,(R Z5276 u106 106),Z1680,Z1680⟩,⟨Z2607,(R Z5869 u120 120),Z2607,Z2607⟩,⟨Z3538,(R (R Z7106 u64 64) u128 128),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3826,(R (R Z7452 u64 64) u128 128),(R u1 Z176 1)⟩,⟨Z1151,(R Z4778 u78 78),Z1151,Z1151⟩,⟨Z1959,(R (R Z5547 u106 106) u120 120),Z1959,Z1959⟩,⟨(R u53 Z2820 53),Z6342,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4133 u86 86),(R (R Z7762 u64 64) u128 128),(R u65 Z427 65)⟩,⟨Z1331,(R Z4884 u78 78),Z1331,Z1331⟩,⟨(R (R Z2131 u106 106) u109 109),Z5719,(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨(R u57 Z3010 57),Z6742,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z654,Z4420,Z654,Z654⟩,⟨Z1509,(R (R Z5167 u86 86) u109 109),Z1509,Z1509⟩,⟨(R u47 (R u15 Z2408 15) 47),Z5801,(R u47 (R u15 Z2408 15) 47),(R u47 (R u15 Z2408 15) 47)⟩,⟨Z3331,Z6953,Z3331,Z3331⟩⟩,⟨⟨Z914,(R (R Z4636 u109 109) u120 120),Z914,Z914⟩,⟨Z1738,Z5302,Z1738,Z1738⟩,⟨Z2666,Z6010,Z2666,Z2666⟩,⟨Z3596,Z7150,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3674,(R (R Z7264 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R u4 Z987 4),Z4686,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1816,(R (R Z5374 u106 106) u109 109),Z1816,Z1816⟩,⟨(R u53 Z2724 53),Z6130,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z251,Z3868,Z7522,Z251⟩,⟨(R u32 Z1184 32),(R Z4819 u78 78),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u47 Z1995 47),Z5571,(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u57 Z2917 57),Z6486,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z493,Z4198,(R (R (R Z7839 u46 46) u64 64) u128 128),Z493⟩,⟨(R u91 Z1388 91),(R Z5061 u86 86),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2225,Z5744,Z2225,Z2225⟩,⟨(R Z3075 u64 64),(R Z6825 u46 46),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u47 (R u15 Z712 15) 47),(R Z4524 u109 109),(R u47 (R u15 Z712 15) 47),(R u47 (R u15 Z712 15) 47)⟩,⟨(R u32 (R u15 Z1556 15) 32),Z5224,(R u32 (R u15 Z1556 15) 32),(R u32 (R u15 Z1556 15) 32)⟩,⟨Z2495,(R Z5831 u109 109),Z2495,Z2495⟩,⟨Z3422,(R (R Z7026 u64 64) u128 128),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3727,Z7338,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1032 53),Z4722,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1854 68),Z5403,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2747 117),Z6214,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z334,(R (R Z3978 u78 78) u86 86),(R (R Z7659 u64 64) u128 128),Z334⟩,⟨(R u57 Z1253 57),(R Z4853 u78 78),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2038,(R Z5672 u109 109),Z2038,Z2038⟩,⟨(R u121 Z2939 121),(R (R Z6598 u64 64) u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4266,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u91 Z1430 91),(R Z5087 u86 86),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2267,(R (R Z5763 u106 106) u109 109),Z2267,Z2267⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z6883 u64 64) u128 128),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4574 u106 106) u120 120),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u32 Z1614 32),Z5262,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2560,Z5855,Z2560,Z2560⟩,⟨Z3495,Z7071,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3783,(R (R Z7397 u64 64) u128 128),(R u68 Z164 68)⟩,⟨Z1097,(R (R (R Z4764 u78 78) u86 86) u120 120),Z1097,Z1097⟩,⟨(R u117 Z1907 117),(R Z5528 u120 120),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2763 53),(R (R Z6290 u64 64) u128 128),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4026 u78 78),(R (R (R Z7729 u46 46) u64 64) u128 128),(R u68 Z372 68)⟩,⟨Z1308,(R Z4870 u78 78),Z1308,Z1308⟩,⟨(R Z2077 u120 120),Z5701,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u57 Z2956 57),(R (R Z6710 u64 64) u128 128),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u15 Z613 15),Z4311,(R u15 Z613 15),(R u15 Z613 15)⟩,⟨Z1496,(R (R (R Z5149 u86 86) u106 106) u109 109),Z1496,Z1496⟩,⟨(R Z2320 u46 46),(R (R Z5784 u106 106) u120 120),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R Z3208 u128 128),Z6924,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u65 Z840 65),Z4618,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1700 65),Z5284,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2611,Z5954,Z2611,Z2611⟩,⟨Z3560,Z7112,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3830,Z7466,(R u65 Z206 65)⟩,⟨Z1158,(R Z4782 u78 78),Z1158,Z1158⟩,⟨Z1965,(R Z5551 u109 109),Z1965,Z1965⟩,⟨(R u117 Z2844 117),Z6358,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z436,(R (R Z4149 u86 86) u106 106),(R (R Z7786 u64 64) u128 128),Z436⟩,⟨Z1337,(R Z4889 u78 78),Z1337,Z1337⟩,⟨Z2151,Z5724,Z2151,Z2151⟩,⟨(R u121 Z3026 121),Z6764,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z660,(R Z4482 u109 109),Z660,Z660⟩,⟨(R u32 Z1513 32),(R Z5172 u86 86),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u47 Z2413 47),(R Z5813 u120 120),(R u47 Z2413 47),(R u47 Z2413 47)⟩,⟨Z3341,(R (R Z6970 u64 64) u128 128),Z3341,Z3341⟩⟩,⟨⟨(R Z938 u27 27),(R Z4641 u109 109),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R Z1762 u106 106),(R Z5332 u109 109),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2671,Z6030,Z2671,Z2671⟩,⟨Z3616,(R Z7168 u46 46),Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3633,(R Z7184 u46 46),(R u1 Z10 1)⟩,⟨(R u91 Z958 91),Z4666,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1782,Z5339,Z1782,Z1782⟩,⟨Z2694,Z6077,Z2694,Z2694⟩⟩,⟨⟨(R u65 Z214 65),Z3837,(R Z7475 u46 46),(R u65 Z214 65)⟩,⟨Z1165,(R (R Z4791 u78 78) u109 109),Z1165,Z1165⟩,⟨Z1972,(R Z5559 u109 109),Z1972,Z1972⟩,⟨Z2865,(R (R Z6398 u64 64) u128 128),Z2865,Z2865⟩⟩,⟨⟨Z453,(R Z4162 u86 86),Z7801,Z453⟩,⟨(R u91 Z1370 91),(R (R Z4894 u78 78) u120 120),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R Z2161 u46 46),(R Z5730 u109 109),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z3037 121),Z6781,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R Z674 u46 46),Z4501,(R Z674 u46 46),(R Z674 u46 46)⟩,⟨Z1518,(R (R Z5179 u86 86) u120 120),Z1518,Z1518⟩,⟨(R u47 Z2418 47),(R Z5820 u109 109),(R u47 Z2418 47),(R u47 Z2418 47)⟩,⟨Z3357,(R (R Z6981 u64 64) u128 128),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3690,Z7296,(R u65 Z31 65)⟩,⟨(R u68 Z1004 68),(R Z4693 u120 120),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1827 4),(R Z5386 u120 120),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2732 53),(R Z6154 u46 46),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),Z3877,Z7576,(R (R Z280 u78 78) u86 86)⟩,⟨(R u32 Z1200 32),(R Z4825 u78 78),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2016,Z5586,Z2016,Z2016⟩,⟨(R u57 Z2926 57),Z6509,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4221 u109 109),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u91 Z1393 91),(R Z5066 u86 86),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2238 u111 111),(R Z5749 u120 120),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3093,Z6839,Z3093,Z3093⟩⟩,⟨⟨(R u15 Z717 15),Z4550,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u15 Z1567 15),(R Z5231 u120 120),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R (R Z2504 u111 111) u128 128),(R Z5836 u109 109),(R (R Z2504 u111 111) u128 128),(R (R Z2504 u111 111) u128 128)⟩,⟨Z3451,Z7042,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3737,Z7356,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1062 117),Z4731,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1863 68),(R Z5408 u120 120),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2752 117),Z6238,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z345 4),(R Z3988 u78 78),(R (R Z7677 u64 64) u128 128),(R u4 Z345 4)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z4858 u78 78),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2050,(R Z5686 u109 109),Z2050,Z2050⟩,⟨(R u121 Z2945 121),(R (R Z6650 u64 64) u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4281 u109 109),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1469,(R Z5113 u86 86),Z1469,Z1469⟩,⟨Z2276,(R (R Z5770 u106 106) u120 120),Z2276,Z2276⟩,⟨Z3158,(R Z6897 u46 46),Z3158,Z3158⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R Z4586 u106 106),(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨(R (R u32 Z1628 32) u64 64),(R (R Z5269 u106 106) u109 109),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2584,Z5861,Z2584,Z2584⟩,⟨Z3517,Z7080,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3799,(R Z7430 u46 46),(R u68 Z169 68)⟩,⟨Z1129,(R Z4770 u78 78),Z1129,Z1129⟩,⟨Z1931,Z5536,Z1931,Z1931⟩,⟨(R u53 Z2807 53),Z6306,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4038 u78 78),(R (R Z7740 u64 64) u128 128),(R u1 Z389 1)⟩,⟨Z1315,(R (R Z4877 u78 78) u109 109),Z1315,Z1315⟩,⟨(R Z2082 u120 120),(R Z5708 u106 106),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u121 Z2979 121),(R Z6727 u46 46),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4394,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u32 Z1502 32),(R (R Z5155 u86 86) u106 106),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R (R (R Z2399 u78 78) u106 106) u109 109),(R Z5789 u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109)⟩,⟨(R Z3259 u128 128),Z6936,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z877,(R Z4625 u109 109),Z877,Z877⟩,⟨Z1720,(R Z5289 u109 109),Z1720,Z1720⟩,⟨Z2635,Z5974,Z2635,Z2635⟩,⟨Z3570,(R (R Z7127 u64 64) u128 128),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3642,(R (R Z7201 u64 64) u128 128),(R u1 Z14 1)⟩,⟨(R u4 Z973 4),Z4674,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1790,(R Z5359 u120 120),Z1790,Z1790⟩,⟨(R Z2713 u120 120),Z6094,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨Z228,Z3858,(R (R Z7488 u64 64) u128 128),Z228⟩,⟨Z1176,(R (R Z4795 u78 78) u120 120),Z1176,Z1176⟩,⟨Z1976,(R Z5563 u109 109),Z1976,Z1976⟩,⟨(R Z2881 u64 64),Z6425,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z462,(R (R Z4173 u86 86) u120 120),(R Z7813 u46 46),Z462⟩,⟨(R u91 Z1375 91),(R (R Z4898 u78 78) u120 120),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u47 Z2196 47),Z5735,(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6794,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R Z678 u46 46),Z4510,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R (R (R Z1547 u78 78) u86 86) u96 96),(R (R Z5189 u86 86) u120 120),(R (R (R Z1547 u78 78) u86 86) u96 96),(R (R (R Z1547 u78 78) u86 86) u96 96)⟩,⟨Z2454,(R (R Z5824 u109 109) u120 120),Z2454,Z2454⟩,⟨Z3375,(R (R Z7000 u64 64) u128 128),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z35,Z3707,(R Z7303 u46 46),Z35⟩,⟨(R u68 Z1012 68),Z4707,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1834 4),(R (R Z5393 u109 109) u120 120),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2738 117),Z6170,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z317,Z3881,Z7635,Z317⟩,⟨(R (R (R Z1230 u86 86) u96 96) u120 120),(R Z4843 u78 78),(R (R (R Z1230 u86 86) u96 96) u120 120),(R (R (R Z1230 u86 86) u96 96) u120 120)⟩,⟨Z2026,Z5656,Z2026,Z2026⟩,⟨(R u121 Z2930 121),Z6526,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4238 u120 120),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u32 Z1412 32),(R Z5074 u86 86),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2242,(R (R Z5753 u106 106) u109 109),Z2242,Z2242⟩,⟨(R Z3100 u128 128),(R Z6852 u46 46),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u47 (R u15 Z721 15) 47),(R (R Z4557 u106 106) u109 109),(R u47 (R u15 Z721 15) 47),(R u47 (R u15 Z721 15) 47)⟩,⟨(R u91 Z1592 91),Z5251,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5842,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3456,Z7057,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3756,Z7362,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1069 117),(R (R Z4756 u78 78) u86 86),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u53 Z1879 53),(R Z5413 u120 120),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2756 53),Z6254,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4010 u78 78) u106 106),(R (R (R Z7684 u46 46) u64 64) u128 128),(R u4 Z352 4)⟩,⟨(R u121 Z1280 121),(R (R Z4863 u78 78) u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2056,Z5692,Z2056,Z2056⟩,⟨(R u57 Z2949 57),Z6666,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4293,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1473,(R (R Z5134 u86 86) u120 120),Z1473,Z1473⟩,⟨(R Z2289 u106 106),(R Z5776 u106 106),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R (R Z3182 u46 46) u64 64),Z6909,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R Z4590 u109 109),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R (R u32 Z1632 32) u64 64),(R (R Z5273 u106 106) u120 120),(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨Z2601,Z5866,Z2601,Z2601⟩,⟨Z3533,Z7087,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3808,Z7447,(R u68 Z173 68)⟩,⟨Z1135,(R Z4775 u78 78),Z1135,Z1135⟩,⟨(R Z1949 u46 46),Z5540,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2817 53),Z6326,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4122 u86 86),(R Z7750 u46 46),(R u65 Z421 65)⟩,⟨Z1327,(R (R Z4881 u78 78) u109 109),Z1327,Z1327⟩,⟨(R u57 Z2095 57),(R Z5716 u106 106),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3000 57),Z6734,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4410,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1506,(R Z5164 u86 86),Z1506,Z1506⟩,⟨(R u47 Z2404 47),(R Z5794 u109 109),(R u47 Z2404 47),(R u47 Z2404 47)⟩,⟨Z3317,(R (R Z6945 u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨Z899,(R Z4630 u109 109),Z899,Z899⟩,⟨Z1734,Z5296,Z1734,Z1734⟩,⟨Z2660,Z5990,Z2660,Z2660⟩,⟨Z3593,(R (R Z7136 u64 64) u128 128),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3651,(R Z7253 u46 46),(R u65 Z21 65)⟩,⟨(R u4 Z982 4),Z4681,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1813,(R Z5369 u120 120),Z1813,Z1813⟩,⟨(R Z2717 u120 120),Z6110,(R Z2717 u120 120),(R Z2717 u120 120)⟩⟩,⟨⟨Z248,Z3862,(R Z7508 u46 46),Z248⟩,⟨Z1180,(R (R Z4816 u78 78) u106 106),Z1180,Z1180⟩,⟨(R u47 Z1982 47),Z5567,(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u57 Z2914 57),Z6469,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4182 u86 86),(R (R Z7826 u64 64) u128 128),(R Z490 u106 106)⟩,⟨(R u91 Z1384 91),(R Z4902 u78 78),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2219,Z5740,Z2219,Z2219⟩,⟨Z3072,Z6819,Z3072,Z3072⟩⟩,⟨⟨(R u47 (R u15 Z709 15) 47),(R Z4521 u109 109),(R u47 (R u15 Z709 15) 47),(R u47 (R u15 Z709 15) 47)⟩,⟨(R (R (R Z1552 u78 78) u86 86) u96 96),(R Z5200 u109 109),(R (R (R Z1552 u78 78) u86 86) u96 96),(R (R (R Z1552 u78 78) u86 86) u96 96)⟩,⟨Z2472,(R (R Z5828 u109 109) u120 120),Z2472,Z2472⟩,⟨Z3413,Z7010,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3715,(R (R Z7331 u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1023,(R Z4719 u120 120),Z1023,Z1023⟩,⟨(R u68 Z1848 68),(R Z5399 u120 120),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2743 117),Z6186,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z330,Z3886,(R Z7648 u46 46),Z330⟩,⟨(R (R (R Z1234 u86 86) u96 96) u120 120),(R Z4850 u78 78),(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R (R Z1234 u86 86) u96 96) u120 120)⟩,⟨Z2030,(R (R Z5664 u106 106) u109 109),Z2030,Z2030⟩,⟨(R u121 Z2936 121),(R (R Z6566 u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z563 4),Z4251,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u91 Z1423 91),(R (R Z5084 u86 86) u120 120),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2258,(R Z5760 u106 106),Z2258,Z2258⟩,⟨(R Z3104 u128 128),(R (R Z6873 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u47 (R u15 Z725 15) 47),(R Z4569 u106 106),(R u47 (R u15 Z725 15) 47),(R u47 (R u15 Z725 15) 47)⟩,⟨(R u32 Z1609 32),Z5259,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5849 u120 120),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3481,Z7066,Z3481,Z3481⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3778,(R (R Z7387 u64 64) u128 128),(R u68 Z161 68)⟩,⟨Z1084,(R (R Z4761 u78 78) u86 86),Z1084,Z1084⟩,⟨Z1893,Z5521,Z1893,Z1893⟩,⟨(R u53 Z2760 53),Z6274,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4022 u78 78),(R (R Z7704 u64 64) u128 128),(R u68 Z366 68)⟩,⟨Z1296,(R (R Z4867 u78 78) u106 106),Z1296,Z1296⟩,⟨Z2065,Z5697,Z2065,Z2065⟩,⟨(R u57 Z2953 57),(R (R Z6686 u64 64) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z609,Z4306,Z609,Z609⟩,⟨Z1481,(R (R Z5144 u86 86) u120 120),Z1481,Z1481⟩,⟨Z2293,(R Z5780 u106 106),Z2293,Z2293⟩,⟨(R Z3205 u128 128),Z6920,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u1 Z819 1),Z4604,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u65 Z1689 65),(R Z5277 u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2608,(R Z5870 u120 120),Z2608,Z2608⟩,⟨Z3540,Z7107,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3827,(R Z7457 u46 46),(R u1 Z180 1)⟩,⟨Z1153,(R Z4779 u78 78),Z1153,Z1153⟩,⟨Z1961,(R Z5548 u106 106),Z1961,Z1961⟩,⟨(R u53 Z2821 53),(R (R Z6346 u64 64) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4134 u86 86),(R (R (R Z7765 u46 46) u64 64) u128 128),(R u65 Z428 65)⟩,⟨Z1334,(R (R Z4885 u78 78) u120 120),Z1334,Z1334⟩,⟨Z2138,Z5720,Z2138,Z2138⟩,⟨(R u57 Z3011 57),(R Z6744 u46 46),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z655,(R Z4473 u106 106),Z655,Z655⟩,⟨Z1510,(R (R (R Z5168 u86 86) u109 109) u120 120),Z1510,Z1510⟩,⟨(R u47 (R u15 Z2410 15) 47),Z5806,(R u47 (R u15 Z2410 15) 47),(R u47 (R u15 Z2410 15) 47)⟩,⟨Z3333,(R (R Z6958 u64 64) u128 128),Z3333,Z3333⟩⟩,⟨⟨(R Z915 u86 86),(R Z4637 u109 109),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1741,Z5306,Z1741,Z1741⟩,⟨Z2667,(R Z6014 u46 46),Z2667,Z2667⟩,⟨Z3613,(R (R Z7151 u64 64) u128 128),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3675,(R (R Z7282 u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R u4 Z989 4),Z4689,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1817,(R Z5376 u106 106),Z1817,Z1817⟩,⟨(R u53 Z2725 53),Z6142,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z254,Z3873,(R (R Z7530 u64 64) u128 128),Z254⟩,⟨Z1186,(R Z4820 u78 78),Z1186,Z1186⟩,⟨Z2000,Z5576,Z2000,Z2000⟩,⟨(R u57 Z2918 57),(R (R Z6489 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z517 u27 27),Z4206,(R (R Z7842 u64 64) u128 128),(R Z517 u27 27)⟩,⟨(R u91 Z1389 91),(R Z5062 u86 86),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2230,Z5745,Z2230,Z2230⟩,⟨(R Z3077 u64 64),Z6827,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u15 Z713 15),Z4530,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u32 Z1557 32),(R Z5225 u106 106),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2498,(R (R Z5832 u109 109) u120 120),Z2498,Z2498⟩,⟨Z3424,(R (R Z7030 u64 64) u128 128),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3729,(R Z7339 u46 46),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1033 53),Z4726,(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u68 Z1857 68),(R Z5404 u120 120),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2748 117),(R Z6218 u46 46),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z3982 u78 78),(R Z7663 u46 46),(R u4 Z335 4)⟩,⟨(R Z1256 u27 27),(R Z4854 u78 78),(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨Z2040,Z5679,Z2040,Z2040⟩,⟨(R u121 Z2940 121),(R (R Z6626 u64 64) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4270,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1435,(R (R Z5107 u86 86) u109 109),Z1435,Z1435⟩,⟨Z2268,(R (R (R Z5764 u106 106) u109 109) u120 120),Z2268,Z2268⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6885,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R Z4577 u106 106),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨(R u32 Z1617 32),(R Z5264 u120 120),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2576,Z5856,Z2576,Z2576⟩,⟨Z3498,Z7072,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3784,Z7401,(R u68 Z165 68)⟩,⟨Z1098,(R (R Z4765 u78 78) u86 86),Z1098,Z1098⟩,⟨(R u117 Z1909 117),Z5531,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2784 117),(R (R Z6292 u64 64) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4029 u78 78),(R (R Z7732 u64 64) u128 128),(R u68 Z373 68)⟩,⟨Z1310,(R Z4871 u78 78),Z1310,Z1310⟩,⟨Z2078,(R Z5702 u120 120),Z2078,Z2078⟩,⟨(R u121 Z2973 121),(R (R Z6712 u64 64) u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u15 Z614 15),Z4373,(R u15 Z614 15),(R u15 Z614 15)⟩,⟨Z1498,(R (R Z5150 u86 86) u106 106),Z1498,Z1498⟩,⟨Z2388,(R (R Z5785 u106 106) u120 120),Z2388,Z2388⟩,⟨Z3209,(R Z6928 u46 46),Z3209,Z3209⟩⟩,⟨⟨(R u65 Z845 65),Z4619,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1703 65),(R Z5285 u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2613,Z5958,Z2613,Z2613⟩,⟨Z3563,(R Z7114 u46 46),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3831,(R (R Z7467 u64 64) u128 128),(R u65 Z207 65)⟩,⟨Z1160,(R Z4783 u78 78),Z1160,Z1160⟩,⟨Z1966,Z5552,Z1966,Z1966⟩,⟨(R u117 Z2845 117),Z6366,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z440,(R (R Z4150 u86 86) u106 106),(R (R Z7790 u64 64) u128 128),Z440⟩,⟨Z1338,(R (R Z4890 u78 78) u120 120),Z1338,Z1338⟩,⟨(R Z2157 u46 46),(R Z5725 u109 109),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z3027 121),Z6767,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z663,Z4489,Z663,Z663⟩,⟨(R u32 Z1514 32),(R (R Z5174 u86 86) u120 120),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u47 (R u15 Z2414 15) 47),Z5815,(R u47 (R u15 Z2414 15) 47),(R u47 (R u15 Z2414 15) 47)⟩,⟨Z3351,Z6971,Z3351,Z3351⟩⟩,⟨⟨Z940,(R Z4642 u109 109),Z940,Z940⟩,⟨(R Z1763 u106 106),Z5333,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2674,Z6034,Z2674,Z2674⟩,⟨Z3617,(R (R (R Z7169 u46 46) u64 64) u128 128),Z3617,Z3617⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28154 ok28154)
