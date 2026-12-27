import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s37873 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359079) (lf 17181573146) (lf 90117)) (node (lf 8486322024707295297670) (lf 126454441377894) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912724082885) (lf 1080981565829988430) (lf 114912724082885) (lf 114912724082885)) (node (lf 8523735119) (lf 138002669551686) (lf 8523735119) (lf 8523735119))) (node (node (lf 1253521) (lf 11543830572) (lf 7969786163542802956324) (lf 1253521)) (node (lf 26941189349391) (lf 819750794927980590) (lf 26941189349391) (lf 26941189349391)) (node (lf 1098999269854576788) (lf 1022413881831981068) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 8389566565) (lf 8117414146134136815628) (lf 8389566565) (lf 8389566565))) (node (node (lf 10134659219) (lf 1135009369605242938) (lf 140749300023344) (lf 10134659219)) (node (lf 1107986675685277846) (lf 13691191372) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1826911) (lf 1022435872735952918) (lf 1826911) (lf 1826911)) (node (lf 141304291885296) (lf 5903633724897170210836) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 14832607373) (lf 95668115456046) (lf 120960238452798) (lf 14832607373)) (node (lf 13356277955) (lf 1035927976699265078) (lf 13356277955) (lf 13356277955)) (node (lf 66528037642313) (lf 1044959919260631078) (lf 66528037642313) (lf 66528037642313)) (node (lf 3211569) (lf 6936696430122569564182) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1597573) (lf 3457393) (lf 6789194540624220913696) (lf 1597573)) (node (lf 11879653541) (lf 112161729380396) (lf 11879653541) (lf 11879653541)) (node (lf 8707800064226900869260) (lf 1135039055815114830) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507192074417) (lf 17181573219) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 13624270987) (lf 11678048302) (lf 8117450188125295378468) (lf 13624270987)) (node (lf 1071953480082866318) (lf 1080959575597367342) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 119311441649815) (lf 1022398488803180558) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577781975) (lf 6124994650483552600078) (lf 16577781975) (lf 16577781975))) (node (node (lf 100615985504407) (lf 126452763508814) (lf 1153043562209460272) (lf 100615985504407)) (node (lf 33539064422427) (lf 14630551642) (lf 33539064422427) (lf 33539064422427)) (node (lf 122610177982622) (lf 127558583386138) (lf 122610177982622) (lf 122610177982622)) (node (lf 3178765) (lf 7969714097152671875092) (lf 3178765) (lf 3178765))) (node (node (lf 122056462221454) (lf 16912728188) (lf 972891882009591878) (lf 122056462221454)) (node (lf 47834058006599) (lf 981886979388588090) (lf 47834058006599) (lf 47834058006599)) (node (lf 892971) (lf 1022420481854636088) (lf 892971) (lf 892971)) (node (lf 3162431) (lf 936845489583030294) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1220741) (lf 3391869) (lf 8117414157129253093408) (lf 1220741)) (node (lf 11745452195) (lf 9297996777246626889772) (lf 11745452195) (lf 11745452195)) (node (lf 1080978823225868432) (lf 9372081014206750490710) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 9445818464106941382832) (lf 140753059471464) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 81605370723237347941498886) (lf 819207) (lf 7231952430489609371686) (lf 81605370723237347941498886)) (node (lf 11879686313) (lf 9298194936729743179822) (lf 11879686313) (lf 11879686313)) (node (lf 12691900403601495359512) (lf 1044959917650018318) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 68727329366109) (lf 6936768483318561112078) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 5972893719) (lf 1035947769988956250) (lf 8560280143281303289912) (lf 5972893719)) (node (lf 16980091067) (lf 138554572243056) (lf 16980091067) (lf 16980091067)) (node (lf 811043) (lf 1022438072430329888) (lf 811043) (lf 811043)) (node (lf 3293461) (lf 828743699457835028) (lf 3293461) (lf 3293461))) (node (node (lf 12013887651) (lf 1080966175754420282) (lf 1153043565162250332) (lf 12013887651)) (node (lf 7047028807) (lf 1080966172667314234) (lf 7047028807) (lf 7047028807)) (node (lf 1958059) (lf 124808529936444) (lf 1958059) (lf 1958059)) (node (lf 3342663) (lf 1153030366324899862) (lf 3342663) (lf 3342663)))) (node (node (node (lf 335877) (lf 1294469) (lf 972891879459455008) (lf 335877)) (node (lf 97318390292645) (lf 1035922480349102124) (lf 97318390292645) (lf 97318390292645)) (node (lf 14832787605) (lf 139646433427556) (lf 14832787605) (lf 14832787605)) (node (lf 2007251) (lf 8560009903114404757516) (lf 2007251) (lf 2007251))) (node (node (lf 10805715087) (lf 1080963975053443126) (lf 140751448358950) (lf 10805715087)) (node (lf 31339772796951) (lf 139650191573046) (lf 31339772796951) (lf 31339772796951)) (node (lf 1126020867820241098) (lf 1022439171136667668) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 14093884496544902529086) (lf 990869989521604622) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14564139161) (lf 1135039056419192944) (lf 972891881338503228) (lf 14564139161)) (node (lf 12685025441) (lf 9371864823832450269238) (lf 12685025441) (lf 12685025441)) (node (lf 135805189808295) (lf 1022439172210409508) (lf 135805189808295) (lf 135805189808295)) (node (lf 3326241) (lf 936857584076898324) (lf 3326241) (lf 3326241))) (node (node (lf 88859811120682653817520134) (lf 117658348191830) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5302231115) (lf 9298122895628379537484) (lf 5302231115) (lf 5302231115)) (node (lf 7315497005) (lf 15235416126) (lf 7315497005) (lf 7315497005)) (node (lf 3342681) (lf 140748628738074) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 286727) (lf 3211625) (lf 140752387293210) (lf 286727)) (node (lf 3825541159) (lf 95669054717996) (lf 3825541159) (lf 3825541159)) (node (lf 121509793849485) (lf 119853479051342) (lf 121509793849485) (lf 121509793849485)) (node (lf 17114734831) (lf 1044959921408114758) (lf 17114734831) (lf 17114734831))) (node (node (lf 1646745) (lf 963864887183458348) (lf 936849888569131044) (lf 1646745)) (node (lf 34637770743823) (lf 8855256906177794457646) (lf 34637770743823) (lf 34637770743823)) (node (lf 52232775721031) (lf 124803965501452) (lf 52232775721031) (lf 52232775721031)) (node (lf 8121147495) (lf 990868890009976844) (lf 8121147495) (lf 8121147495))) (node (node (lf 945853788350218387) (lf 112159112151116) (lf 1153029268558086192) (lf 945853788350218387)) (node (lf 1515577) (lf 14630469710) (lf 1515577) (lf 1515577)) (node (lf 6376054863) (lf 140752723296278) (lf 6376054863) (lf 6376054863)) (node (lf 3260675) (lf 675621312126959636) (lf 3260675) (lf 3260675))) (node (node (lf 120958896832652) (lf 1080959578684653614) (lf 990910671452045374) (lf 120958896832652)) (node (lf 8338874188302428700867) (lf 1035927977907241014) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108807751488355205487591464) (lf 1022420481317765168) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3424567) (lf 7969714098252183502870) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1204363) (lf 3424627) (lf 8117360113933724549152) (lf 1204363)) (node (lf 15637815465) (lf 11543543852) (lf 15637815465) (lf 15637815465)) (node (lf 52232104501263) (lf 981902373222563926) (lf 52232104501263) (lf 52232104501263)) (node (lf 132507057856689) (lf 1022438076188426328) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 9887797105876965343236) (lf 95666437914670) (lf 8191327236412815376420) (lf 9887797105876965343236)) (node (lf 62125695688749) (lf 8043744282121173909550) (lf 62125695688749) (lf 62125695688749)) (node (lf 135804653068487) (lf 1022408384407977998) (lf 135804653068487) (lf 135804653068487)) (node (lf 13872496543863466164312) (lf 114358738960398) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 118208171532435) (lf 138547391594574) (lf 7969840217733447778360) (lf 118208171532435)) (node (lf 94905178124557991190806554) (lf 138553095848026) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 6376104025) (lf 1022408385615937568) (lf 6376104025) (lf 6376104025)) (node (lf 3293453) (lf 7231862348601457147924) (lf 3293453) (lf 3293453))) (node (node (lf 1319071) (lf 100066161967158) (lf 990910679236706392) (lf 1319071)) (node (lf 98531217821732469624815622) (lf 1135009369000886330) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 909355) (lf 138002669436984) (lf 909355) (lf 909355)) (node (lf 3350935) (lf 7969822184643240591382) (lf 3350935) (lf 3350935)))) (node (node (node (lf 122887) (lf 3506557) (lf 891800691847708704) (lf 122887)) (node (lf 12550758539) (lf 918828890037256236) (lf 12550758539) (lf 12550758539)) (node (lf 6107586579) (lf 1035947769116541018) (lf 6107586579) (lf 6107586579)) (node (lf 958547) (lf 1152999579327774732) (lf 958547) (lf 958547))) (node (node (lf 6420178585566483398790) (lf 16107044869) (lf 846767993571999782) (lf 6420178585566483398790)) (node (lf 16174686353) (lf 1144009971320422446) (lf 16174686353) (lf 16174686353)) (node (lf 1794139) (lf 1022407285298987028) (lf 1794139) (lf 1794139)) (node (lf 14020088513050138345532) (lf 8191147080333092323342) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 3825475609) (lf 1135026961791287386) (lf 114361826263100) (lf 3825475609)) (node (lf 16980091053) (lf 139654889193596) (lf 16980091053) (lf 16980091053)) (node (lf 57731139018789) (lf 140754333990944) (lf 57731139018789) (lf 57731139018789)) (node (lf 3227927) (lf 1153022669609173012) (lf 3227927) (lf 3227927))) (node (node (lf 10773096719422698307588) (lf 981896879556739148) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 13490512069) (lf 8855473085556978401338) (lf 13490512069) (lf 13490512069)) (node (lf 1663147) (lf 1022438074309378108) (lf 1663147) (lf 1663147)) (node (lf 3359055) (lf 140751448227862) (lf 3359055) (lf 3359055)))) (node (node (node (lf 335897) (lf 112160790323276) (lf 140751448309792) (lf 335897)) (node (lf 97318390243469) (lf 9372080991117006307372) (lf 97318390243469) (lf 97318390243469)) (node (lf 14832836757) (lf 1135033558257041510) (lf 14832836757) (lf 14832836757)) (node (lf 2023635) (lf 7969732107153134878732) (lf 2023635) (lf 2023635))) (node (node (lf 11879456909) (lf 102259816349701) (lf 936849889374437424) (lf 11879456909)) (node (lf 34638307581975) (lf 119859250413626) (lf 34638307581975) (lf 34638307581975)) (node (lf 8389369947) (lf 124804636295190) (lf 8389369947) (lf 8389369947)) (node (lf 141304358953199) (lf 8117459183229922230286) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1270064574753816586) (lf 819749700785061932) (lf 140751448539196) (lf 1270064574753816586)) (node (lf 17248493745) (lf 1080963973643878454) (lf 17248493745) (lf 17248493745)) (node (lf 9076870067985174806694) (lf 1022413883576811558) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3260709) (lf 999913476418420756) (lf 3260709) (lf 3260709))) (node (node (lf 100616656707747) (lf 1144031963700510806) (lf 100616656707747) (lf 100616656707747)) (node (lf 14698520779) (lf 1035940071327170636) (lf 14698520779) (lf 14698520779)) (node (lf 16980484301) (lf 127558583386174) (lf 16980484301) (lf 16980484301)) (node (lf 3473755) (lf 114361557778458) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 548875) (lf 3359083) (lf 936838893184253984) (lf 548875)) (node (lf 7046766629) (lf 783720898397323308) (lf 7046766629) (lf 7046766629)) (node (lf 130306960662733) (lf 1135026961187029070) (lf 130306960662733) (lf 130306960662733)) (node (lf 17114718383) (lf 124809335406684) (lf 17114718383) (lf 17114718383))) (node (node (lf 1006739467) (lf 1035922481221517356) (lf 936852087592419364) (lf 1006739467)) (node (lf 97318524510351) (lf 837765193437495342) (lf 97318524510351) (lf 97318524510351)) (node (lf 103367511432038939215151174) (lf 138002669076492) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8523800663) (lf 1044949472155336716) (lf 8523800663) (lf 8523800663))) (node (node (lf 1220755) (lf 1035940073541779532) (lf 972891880533196848) (lf 1220755)) (node (lf 11511308765289750265880) (lf 983118) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 69825364451415) (lf 124806381305882) (lf 69825364451415) (lf 69825364451415)) (node (lf 3514795) (lf 792714901499101204) (lf 3514795) (lf 3514795))) (node (node (lf 122606352326807) (lf 13691502668) (lf 140752253059134) (lf 122606352326807)) (node (lf 11953940559313576148996) (lf 1135007169977974838) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 131957033582760) (lf 138002669371440) (lf 131957033582760) (lf 131957033582760)) (node (lf 3277113) (lf 8560027923010472411158) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1597587) (lf 3375481) (lf 828750296527601696) (lf 1597587)) (node (lf 3154485291) (lf 138550008840236) (lf 3154485291) (lf 3154485291)) (node (lf 100949364644899552838074382) (lf 9371927891819419615318) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 141303419314385) (lf 1022439175968505948) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 13758472331) (lf 12483338298) (lf 1153043561404153892) (lf 13758472331)) (node (lf 11215841098488869093392) (lf 9371927869829187059758) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 9076798002144061571222) (lf 1022420479036063758) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1040507) (lf 6493992582353198022670) (lf 1040507) (lf 1040507))) (node (node (lf 7895918115861830975622) (lf 1080981567239487574) (lf 140749836894264) (lf 7895918115861830975622)) (node (lf 1126003273486450858) (lf 983140) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 193520355475544) (lf 846764697520144416) (lf 193520355475544) (lf 193520355475544)) (node (lf 3244303) (lf 747678906165018644) (lf 3244303) (lf 3244303))) (node (node (lf 1319057) (lf 1080963976731164726) (lf 999920077514719324) (lf 1319057)) (node (lf 963880284776317062) (lf 963872582892437562) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1958125) (lf 1044959920468590648) (lf 1958125) (lf 1958125)) (node (lf 3227973) (lf 936852086652895254) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1171591) (lf 3408255) (lf 999887084515213344) (lf 1171591)) (node (lf 33538124898341) (lf 94566053691436) (lf 33538124898341) (lf 33538124898341)) (node (lf 1728659) (lf 1135026961187274842) (lf 1728659) (lf 1728659)) (node (lf 974899) (lf 1153002877862707212) (lf 974899) (lf 974899))) (node (node (lf 1187857) (lf 1106040) (lf 990883183661137958) (lf 1187857)) (node (lf 12550856883) (lf 12214452278) (lf 12550856883) (lf 12550856883)) (node (lf 52232909905947) (lf 846758100450377748) (lf 52232909905947) (lf 52232909905947)) (node (lf 141304224522429) (lf 1153022669206519822) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10805780631) (lf 131950321729636) (lf 140750105329724) (lf 10805780631)) (node (lf 69823216672815) (lf 8486340043499488362550) (lf 69823216672815) (lf 69823216672815)) (node (lf 1892455) (lf 846766896543399972) (lf 1892455) (lf 1892455)) (node (lf 3162395) (lf 114359141908500) (lf 3162395) (lf 3162395))) (node (node (lf 92370051022980) (lf 1135019266887614540) (lf 92370051022980) (lf 92370051022980)) (node (lf 14027399365) (lf 9298239979323086733370) (lf 14027399365) (lf 14027399365)) (node (lf 8389533805) (lf 1130525564877914172) (lf 8389533805) (lf 8389533805)) (node (lf 3490127) (lf 1153043560464629782) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1187975) (lf 119857371734106) (lf 1153042461624074272) (lf 1187975)) (node (lf 6936768500368374268044) (lf 11677581358) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14832672917) (lf 138001326563388) (lf 14832672917) (lf 14832672917)) (node (lf 2056371) (lf 7969786150348663422988) (lf 2056371) (lf 2056371))) (node (node (lf 14027202705) (lf 981886982408585274) (lf 936852088397725744) (lf 14027202705)) (node (lf 101717107957927) (lf 138550948364346) (lf 101717107957927) (lf 101717107957927)) (node (lf 16980353243) (lf 1022413882503069718) (lf 16980353243) (lf 16980353243)) (node (lf 1153061709118619886) (lf 1044949472289554446) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 12684894357) (lf 981879287370694700) (lf 8191345264005464424508) (lf 12684894357)) (node (lf 140750106329264) (lf 8855401025763917086774) (lf 140750106329264) (lf 140750106329264)) (node (lf 66528037642343) (lf 124805710331942) (lf 66528037642343) (lf 66528037642343)) (node (lf 3227943) (lf 1153043560330412052) (lf 3227943) (lf 3227943))) (node (node (lf 100617059360931) (lf 119857371611226) (lf 100617059360931) (lf 100617059360931)) (node (lf 981896882577490058) (lf 8855473095452583051340) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1957999) (lf 138002669535300) (lf 1957999) (lf 1957999)) (node (lf 3408225) (lf 108856349278234) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3285391) (lf 6789149504627947126816) (lf 77978150488493595035746308)) (node (lf 11342766245) (lf 9297942734051098345516) (lf 11342766245) (lf 11342766245)) (node (lf 130305886822541) (lf 138546787418190) (lf 130305886822541) (lf 130305886822541)) (node (lf 1657386792662171696) (lf 138003609157726) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 9597722763) (lf 1135001672419213319) (lf 114360215650340) (lf 9597722763)) (node (lf 131403384938639) (lf 9297996778346138517550) (lf 131403384938639) (lf 131403384938639)) (node (lf 119311441748119) (lf 1130525561656688652) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986667575) (lf 1153043559793541132) (lf 7986667575) (lf 7986667575))) (node (node (lf 10256777027746147745798) (lf 1135019265344110668) (lf 140751448440880) (lf 10256777027746147745798)) (node (lf 12416639129) (lf 131955757547606) (lf 12416639129) (lf 12416639129)) (node (lf 122610245099679) (lf 124807723647002) (lf 122610245099679) (lf 122610245099679)) (node (lf 3227913) (lf 6493974571253223391252) (lf 3227913) (lf 3227913))) (node (node (lf 999887088878010510) (lf 1294436) (lf 999913479639646276) (lf 999887088878010510)) (node (lf 13758931139) (lf 918836585276473402) (lf 13758931139) (lf 13758931139)) (node (lf 131957033337000) (lf 1044959919931719728) (lf 131957033337000) (lf 131957033337000)) (node (lf 3473723) (lf 936839992024809494) (lf 3473723) (lf 3473723)))) (node (node (node (lf 172037) (lf 3473785) (lf 1153022670414479392) (lf 172037)) (node (lf 11745468587) (lf 837764093925867564) (lf 11745468587) (lf 11745468587)) (node (lf 114912656949392) (lf 9298194958719975735382) (lf 114912656949392) (lf 114912656949392)) (node (lf 9445818464107210014928) (lf 1044959923018727518) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 7527046280383705464964) (lf 14362386518) (lf 8117360117232259432486) (lf 7527046280383705464964)) (node (lf 132503030849709) (lf 1135002771931299886) (lf 132503030849709) (lf 132503030849709)) (node (lf 5973401673) (lf 124808529559566) (lf 5973401673) (lf 5973401673)) (node (lf 2089211) (lf 7305658328797149446158) (lf 2089211) (lf 2089211))) (node (node (lf 1253401) (lf 1144031962157006934) (lf 999913478834339896) (lf 1253401)) (node (lf 173726931304492) (lf 15436021862) (lf 173726931304492) (lf 173726931304492)) (node (lf 193520221224992) (lf 1022425977802244128) (lf 193520221224992) (lf 193520221224992)) (node (lf 3178773) (lf 792714902438805524) (lf 3178773) (lf 3178773))) (node (node (lf 11476967587) (lf 102265185222714) (lf 140752388227166) (lf 11476967587)) (node (lf 1035945575395639430) (lf 8855419042361449857082) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1941675) (lf 882808887701962812) (lf 1941675) (lf 1941675)) (node (lf 3162439) (lf 114359276126230) (lf 3162439) (lf 3162439)))) (node (node (node (lf 57349) (lf 3539327) (lf 936856485370560544) (lf 57349)) (node (lf 33538124849165) (lf 8855419034664868462636) (lf 33538124849165) (lf 33538124849165)) (node (lf 14698569875) (lf 126451891093604) (lf 14698569875) (lf 14698569875)) (node (lf 111830139851395718072385586) (lf 1044912086343434252) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 2214731789) (lf 17046741118) (lf 1153030367398641702) (lf 2214731789)) (node (lf 12550824083) (lf 126456051843126) (lf 12550824083) (lf 12550824083)) (node (lf 104576584825608357357895706) (lf 1022425976996937748) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9445872513899808129212) (lf 8117414147233648443406) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 12416393365) (lf 138547391594596) (lf 1153029269363392572) (lf 12416393365)) (node (lf 1432213954964668462) (lf 918834386253217846) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 108203214755541699262988326) (lf 1022425978070679588) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3178785) (lf 140747420975124) (lf 3178785) (lf 3178785))) (node (node (lf 30239724216359) (lf 131951999451214) (lf 30239724216359) (lf 30239724216359)) (node (lf 15638077641) (lf 981896874993238092) (lf 15638077641) (lf 15638077641)) (node (lf 7315693645) (lf 140752723607612) (lf 7315693645) (lf 7315693645)) (node (lf 3211609) (lf 140748226035738) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1187973) (lf 138549069389948) (lf 936839992964333604) (lf 1187973)) (node (lf 8707709974640019669132) (lf 126455514972206) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 990910679371776148) (lf 124803965206540) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 9224480056518695862450) (lf 1153022669072302092) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1812111379) (lf 1035930175722176519) (lf 1153024870511509552) (lf 1812111379)) (node (lf 100617327796375) (lf 119860458373196) (lf 100617327796375) (lf 100617327796375)) (node (lf 16980353229) (lf 1022424877619511318) (lf 16980353229) (lf 16980353229)) (node (lf 141304359002353) (lf 1153042460416114702) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 14832607393) (lf 11678236718) (lf 1153049060572987452) (lf 14832607393)) (node (lf 1153024871049330848) (lf 8486484158687564480566) (lf 1153024871049330848) (lf 1153024871049330848)) (node (lf 62129454227529) (lf 138002669289510) (lf 62129454227529) (lf 62129454227529)) (node (lf 3457325) (lf 1044917583901573142) (lf 3457325) (lf 3457325))) (node (node (lf 6715398561535624495238) (lf 131951999451236) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12249124504285601153092) (lf 9372026965513663807564) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 7584210991) (lf 1130525565414785092) (lf 7584210991) (lf 7584210991)) (node (lf 3375461) (lf 17180377114) (lf 3375461) (lf 3375461)))))) (node (node (node (node (node (lf 155653) (lf 3424615) (lf 140751984590874) (lf 155653)) (node (lf 1384489) (lf 1135039058096914544) (lf 1384489) (lf 1384489)) (node (lf 121510062301387) (lf 117655797940302) (lf 121510062301387) (lf 121510062301387)) (node (lf 8523735087) (lf 1022435875957178438) (lf 8523735087) (lf 8523735087))) (node (node (lf 1384593) (lf 819749699107340332) (lf 8560081973902582349860) (lf 1384593)) (node (lf 34637904994343) (lf 7896026214343152943150) (lf 34637904994343) (lf 34637904994343)) (node (lf 1761367) (lf 1022418279878557708) (lf 1761367) (lf 1761367)) (node (lf 2072821) (lf 8191201122429109239820) (lf 2072821) (lf 2072821))) (node (node (lf 12013707411) (lf 1135009369000722439) (lf 7305793455477668479024) (lf 12013707411)) (node (lf 9076626847213796245654) (lf 138552156323916) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6376087639) (lf 1022438071759241238) (lf 6376087639) (lf 6376087639)) (node (lf 3162371) (lf 6124994653782087483412) (lf 3162371) (lf 3162371))) (node (node (lf 103364831641740) (lf 963865988372807726) (lf 122059750096958) (lf 103364831641740)) (node (lf 13624713411) (lf 100063612010550) (lf 13624713411) (lf 13624713411)) (node (lf 66528037642281) (lf 140752723427366) (lf 66528037642281) (lf 66528037642281)) (node (lf 3244337) (lf 720658407912374294) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1138823) (lf 3482023) (lf 6936768493214165762080) (lf 1138823)) (node (lf 12416524453) (lf 11543363628) (lf 12416524453) (lf 12416524453)) (node (lf 8707854109071898132620) (lf 138546787582030) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 141303419363537) (lf 17181728976) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 909820592747806859) (lf 837765197262700590) (lf 1153030367264423972) (lf 909820592747806859)) (node (lf 1071953480082833550) (lf 95665565319214) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 135804250415255) (lf 1022399588314824718) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577781943) (lf 7305586271203111387150) (lf 16577781943) (lf 16577781943))) (node (node (lf 118208171548823) (lf 131950321729614) (lf 1153049059767681072) (lf 118208171548823)) (node (lf 34638576050203) (lf 126458467762266) (lf 34638576050203) (lf 34638576050203)) (node (lf 1144036915530088606) (lf 17181728794) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3195149) (lf 8560009907512451268628) (lf 3195149) (lf 3195149))) (node (node (lf 1318945) (lf 17046945918) (lf 999913479773864006) (lf 1318945)) (node (lf 56630687948871) (lf 1035930175722340410) (lf 56630687948871) (lf 56630687948871)) (node (lf 909411) (lf 124806918291512) (lf 909411) (lf 909411)) (node (lf 3211583) (lf 1153018271696814102) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1351813) (lf 3416479) (lf 8191201133424225517600) (lf 1351813)) (node (lf 12550791339) (lf 9371783753541599313964) (lf 12550791339) (lf 12550791339)) (node (lf 1728595) (lf 1035947767908565082) (lf 1728595) (lf 1728595)) (node (lf 9445818463007429755056) (lf 5903597691702104670220) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 87420906365067) (lf 1106020) (lf 936849888703348774) (lf 87420906365067)) (node (lf 11879686289) (lf 9371981913024715604014) (lf 11879686289) (lf 11879686289)) (node (lf 14564384969) (lf 140752723230734) (lf 14564384969) (lf 14564384969)) (node (lf 14020088513050675347548) (lf 7231916388498450808846) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 2214797333) (lf 1035947770123173978) (lf 1153042463234687032) (lf 2214797333)) (node (lf 1548461) (lf 139654083887216) (lf 1548461) (lf 1548461)) (node (lf 1892579) (lf 1022439171941974048) (lf 1892579) (lf 1892579)) (node (lf 3326229) (lf 936849887495389204) (lf 3326229) (lf 3326229))) (node (node (lf 8338730055520019054755) (lf 102265185566778) (lf 1153049062854688862) (lf 8338730055520019054755)) (node (lf 5973286981) (lf 102262635266106) (lf 5973286981) (lf 5973286981)) (node (lf 1859787) (lf 972880880249536572) (lf 1859787) (lf 1859787)) (node (lf 3375437) (lf 990906277297881110) (lf 3375437) (lf 3375437)))) (node (node (node (lf 204817) (lf 1294471) (lf 990906277968969760) (lf 204817)) (node (lf 97318390292621) (lf 9371981911925203976236) (lf 97318390292621) (lf 97318390292621)) (node (lf 14161584277) (lf 1144052852273938532) (lf 14161584277) (lf 14161584277)) (node (lf 2007219) (lf 1153009474932572172) (lf 2007219) (lf 2007219))) (node (node (lf 11879456911) (lf 1135007170581987382) (lf 1153042462026727462) (lf 11879456911)) (node (lf 34638441930791) (lf 112162668904506) (lf 34638441930791) (lf 34638441930791)) (node (lf 1126021967331868874) (lf 1044959918052671508) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 14093884496544902398014) (lf 936856484162600974) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 7969822190145161576596) (lf 1135039056553410672) (lf 990906279848017980) (lf 7969822190145161576596)) (node (lf 17248526513) (lf 963870381587415094) (lf 17248526513) (lf 17248526513)) (node (lf 9076870068535266394310) (lf 1130525563267301412) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3178789) (lf 8560181044298291658772) (lf 3178789) (lf 3178789))) (node (node (lf 88859811120685952419553286) (lf 1035945572643422294) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 6107537483) (lf 8486484170782192386124) (lf 6107537483) (lf 6107537483)) (node (lf 16980517101) (lf 16846028862) (lf 16980517101) (lf 16980517101)) (node (lf 3359067) (lf 882802288551657498) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 548871) (lf 3228009) (lf 6789140497428692369440) (lf 548871)) (node (lf 7046766631) (lf 6715398563727063498796) (lf 7046766631) (lf 7046766631)) (node (lf 121510062301381) (lf 1035947767908483150) (lf 121510062301381) (lf 121510062301381)) (node (lf 16175194287) (lf 140752723689542) (lf 16175194287) (lf 16175194287))) (node (node (lf 1646761) (lf 94564711235589) (lf 8117396144929766834212) (lf 1646761)) (node (lf 34637770711055) (lf 819750797746552878) (lf 34637770711055) (lf 34637770711055)) (node (lf 52232775720983) (lf 1022424876948422668) (lf 52232775720983) (lf 52232775720983)) (node (lf 8121147479) (lf 140746884104204) (lf 8121147479) (lf 8121147479))) (node (node (lf 1243006692703223812) (lf 981896878013235276) (lf 936857585955946544) (lf 1243006692703223812)) (node (lf 66524279136297) (lf 819278) (lf 66524279136297) (lf 66524279136297)) (node (lf 8523604055) (lf 124805307432986) (lf 8523604055) (lf 8523604055)) (node (lf 3293443) (lf 936831195797438484) (lf 3293443) (lf 3293443))) (node (node (lf 120958896734348) (lf 1144009973467955246) (lf 999917870841004094) (lf 120958896734348)) (node (lf 1613893) (lf 9298194941127789690934) (lf 1613893) (lf 1613893)) (node (lf 132506789404873) (lf 124806381420592) (lf 132506789404873) (lf 132506789404873)) (node (lf 3178809) (lf 8560009908611962896406) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1335435) (lf 3473779) (lf 8191147090228696973344) (lf 1335435)) (node (lf 15637881001) (lf 126455380754476) (lf 15637881001) (lf 15637881001)) (node (lf 12322920488879339946054) (lf 8855419057754612645974) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 141303419347153) (lf 1022439175700070488) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 9887797121270128132100) (lf 1144009971924451374) (lf 1153040262869221412) (lf 9887797121270128132100)) (node (lf 62125695688745) (lf 9298122879135705120814) (lf 62125695688745) (lf 62125695688745)) (node (lf 122609976533143) (lf 1022413881966198798) (lf 122609976533143) (lf 122609976533143)) (node (lf 13872496543863466164280) (lf 6493974567954688507918) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 118209782145171) (lf 117656670470230) (lf 1153024871048380472) (lf 118209782145171)) (node (lf 1126003273486450858) (lf 139652607492186) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 6376103969) (lf 1022413883174158368) (lf 6376103969) (lf 6376103969)) (node (lf 3326221) (lf 936838892378947604) (lf 3326221) (lf 3326221))) (node (node (lf 10805829785) (lf 963870386419318838) (lf 999917878491463768) (lf 10805829785)) (node (lf 98531217821735768226848774) (lf 8043744288718243676218) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 811083) (lf 1022435875017654328) (lf 811083) (lf 811083)) (node (lf 3547567) (lf 8560117995003019984918) (lf 3547567) (lf 3547567)))) (node (node (node (lf 188423) (lf 3539325) (lf 114359947214880) (lf 188423)) (node (lf 6862972516324592599178) (lf 9298077842039919706156) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1761491) (lf 9371981937213971415130) (lf 1761491) (lf 1761491)) (node (lf 958515) (lf 6936642381429482881036) (lf 958515) (lf 958515))) (node (node (lf 711647915559436422) (lf 16107217008) (lf 936852087726637094) (lf 711647915559436422)) (node (lf 8855234388183685070992) (lf 9372080992216517935150) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 52233044189211) (lf 1022408384810631188) (lf 52233044189211) (lf 52233044189211)) (node (lf 114852565098911132447113276) (lf 8560081961807954444302) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 5972959257) (lf 1135026961925505114) (lf 972880879511126076) (lf 5972959257)) (node (lf 34638576148527) (lf 837769591484006454) (lf 34638576148527) (lf 34638576148527)) (node (lf 107598678076773038304280644) (lf 1022408385884373028) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3277079) (lf 936852086518677524) (lf 3277079) (lf 3277079))) (node (node (lf 88255274378863047984037892) (lf 112160790052940) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14027399367) (lf 1035930176930496570) (lf 14027399367) (lf 14027399367)) (node (lf 9224444023323630321834) (lf 1130524465366270012) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3408207) (lf 1153040261929697302) (lf 3408207) (lf 3408207)))) (node (node (node (lf 598041) (lf 10603839493) (lf 1153040262600785952) (lf 598041)) (node (lf 103915728511117) (lf 100067235512366) (lf 103915728511117) (lf 103915728511117)) (node (lf 16443449541) (lf 1144040757646000230) (lf 16443449541) (lf 16443449541)) (node (lf 2023603) (lf 1153011673955860492) (lf 2023603) (lf 2023603))) (node (node (lf 14026940557) (lf 102259816349703) (lf 8560118009296671146032) (lf 14026940557)) (node (lf 93696104730989123407855654) (lf 12483067962) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 68725718605901) (lf 1022405086409916438) (lf 68725718605901) (lf 68725718605901)) (node (lf 141304358953183) (lf 1153030365788028942) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 1270064576834265106) (lf 837764099294576684) (lf 8117540273311982485564) (lf 1270064576834265106)) (node (lf 17248493729) (lf 100063611830326) (lf 17248493729) (lf 17248493729)) (node (lf 1908841) (lf 1022418281623388198) (lf 1908841) (lf 1908841)) (node (lf 3309861) (lf 1044949472692207636) (lf 3309861) (lf 3309861))) (node (node (lf 100617059377319) (lf 119857371447386) (lf 100617059377319) (lf 100617059377319)) (node (lf 13758980235) (lf 1080976068271964236) (lf 13758980235) (lf 13758980235)) (node (lf 16980484269) (lf 17181728830) (lf 16980484269) (lf 16980484269)) (node (lf 3490139) (lf 140749836845082) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 286739) (lf 3391851) (lf 8191093047033168429088) (lf 286739)) (node (lf 3825606697) (lf 8486285994806401679404) (lf 3825606697) (lf 3825606697)) (node (lf 121510062301325) (lf 1144034160575987790) (lf 121510062301325) (lf 121510062301325)) (node (lf 1974385) (lf 138003474939996) (lf 1974385) (lf 1974385))) (node (node (lf 1812045835) (lf 1035922479140667399) (lf 7969840206738331500580) (lf 1812045835)) (node (lf 97318524477583) (lf 837765194913890350) (lf 97318524477583) (lf 97318524477583)) (node (lf 103367511432038939215151126) (lf 1022435872064864268) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8523800631) (lf 140751448145932) (lf 8523800631) (lf 8523800631))) (node (node (lf 1253525) (lf 1080976069815566412) (lf 990906279042711600) (lf 1253525)) (node (lf 11511308765289750265880) (lf 16912449614) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 69825364451407) (lf 103360737280026) (lf 69825364451407) (lf 69825364451407)) (node (lf 3383707) (lf 114359141613588) (lf 3383707) (lf 3383707))) (node (node (lf 122606352326799) (lf 1294414) (lf 140752387293246) (lf 122606352326799)) (node (lf 11953940561512599404548) (lf 1144014369366933558) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1080992019110232232) (lf 1022435874480783408) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3309881) (lf 1153011674626949142) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1597603) (lf 3408249) (lf 936849888300695584) (lf 1597603)) (node (lf 3959791659) (lf 139649520484396) (lf 3959791659) (lf 3959791659)) (node (lf 132505178579145) (lf 1035945568885309526) (lf 132505178579145) (lf 132505178579145)) (node (lf 141303419314353) (lf 1044959922884509788) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 11611021453) (lf 13691297868) (lf 1153049058962374692) (lf 11611021453)) (node (lf 11216124826914795094032) (lf 1035923578652753966) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 9076770979996205891734) (lf 124804099719182) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1007707) (lf 936838891976294414) (lf 1007707) (lf 1007707))) (node (node (lf 7896026202252887867526) (lf 117656670634070) (lf 936856486981173304) (lf 7896026202252887867526)) (node (lf 137451504287914) (lf 16912449636) (lf 137451504287914) (lf 137451504287914)) (node (lf 1585318752055656480) (lf 1022420480244023328) (lf 1585318752055656480) (lf 1585318752055656480)) (node (lf 3260687) (lf 936839991890591764) (lf 3260687) (lf 3260687))) (node (node (lf 1335331) (lf 1135007172259708982) (lf 1044956073788506204) (lf 1335331)) (node (lf 1035937878814244998) (lf 9298122885732774887482) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1941731) (lf 140752723574840) (lf 1941731) (lf 1941731)) (node (lf 3260741) (lf 7969840199041750106134) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1237127) (lf 3441023) (lf 1044923081460006944) (lf 1237127)) (node (lf 33538393350181) (lf 1135001672419491884) (lf 33538393350181) (lf 33538393350181)) (node (lf 14698602707) (lf 1144034160576233562) (lf 14698602707) (lf 14698602707)) (node (lf 811091) (lf 936831195260567564) (lf 811091) (lf 811091))) (node (node (lf 1140973581) (lf 16912523388) (lf 1044926379994890278) (lf 1140973581)) (node (lf 12282388643) (lf 117659958689846) (lf 12282388643) (lf 12282388643)) (node (lf 50033349713947) (lf 1022420479438716948) (lf 50033349713947) (lf 50033349713947)) (node (lf 9445872513900345131228) (lf 846754799432466446) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12416393367) (lf 131950455947364) (lf 936856487249608764) (lf 12416393367)) (node (lf 1432179320012849198) (lf 837769594302578742) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 57731273252903) (lf 1022420480512458788) (lf 57731273252903) (lf 57731273252903)) (node (lf 3195163) (lf 990873288056487956) (lf 3195163) (lf 3195163))) (node (node (lf 94569074278532) (lf 117658348077134) (lf 94569074278532) (lf 94569074278532)) (node (lf 14564270277) (lf 1135009369001230394) (lf 14564270277) (lf 14564270277)) (node (lf 7584194637) (lf 1044938474623098940) (lf 7584194637) (lf 7584194637)) (node (lf 3424599) (lf 1153049058022850582) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1253511) (lf 10604290148) (lf 1153043561135718432) (lf 1253511)) (node (lf 8707709976289488486564) (lf 117659421818926) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16443482261) (lf 1022395190134030348) (lf 16443482261) (lf 16443482261)) (node (lf 1859795) (lf 8560081960708442816524) (lf 1859795) (lf 1859795))) (node (node (lf 7674638256168252850316) (lf 102263507681338) (lf 7969840213335401267248) (lf 7674638256168252850316)) (node (lf 101717107957911) (lf 139650460008506) (lf 101717107957911) (lf 101717107957911)) (node (lf 1810651) (lf 1022418280549646358) (lf 1810651) (lf 1810651)) (node (lf 1153061709118619870) (lf 140751448162318) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 14832378005) (lf 1035922482899238956) (lf 8560280145480326545468) (lf 14832378005)) (node (lf 140750106329248) (lf 963870383869182006) (lf 140750106329248) (lf 140750106329248)) (node (lf 62129454243913) (lf 1022424878693253158) (lf 62129454243913) (lf 62129454243913)) (node (lf 3260711) (lf 1153049057888632852) (lf 3260711) (lf 3260711))) (node (node (lf 127005338427555) (lf 1135026963469008986) (lf 127005338427555) (lf 127005338427555)) (node (lf 1679437) (lf 1035940072535146572) (lf 1679437) (lf 1679437)) (node (lf 7584211047) (lf 1022435875822960708) (lf 7584211047) (lf 7584211047)) (node (lf 3473761) (lf 13959151642) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1138821) (lf 3375473) (lf 747685503234785312) (lf 1138821)) (node (lf 11879653543) (lf 9371729710346070769708) (lf 11879653543) (lf 11879653543)) (node (lf 130306960629901) (lf 126451891093582) (lf 130306960629901) (lf 130306960629901)) (node (lf 1657386792662138928) (lf 127558584238184) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 11476770955) (lf 1144008871808172037) (lf 990882084149510180) (lf 11476770955)) (node (lf 792729753094504590) (lf 9371783754641110941742) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 122610110881991) (lf 1044959917515800588) (lf 122610110881991) (lf 122610110881991)) (node (lf 17114783975) (lf 1153049057351761932) (lf 17114783975) (lf 17114783975))) (node (node (lf 84023517546404981246148614) (lf 117656670355534) (lf 8191327243009885143088) (lf 84023517546404981246148614)) (node (lf 101717040758936) (lf 14362280022) (lf 101717040758936) (lf 101717040758936)) (node (lf 140202699612319) (lf 15235416090) (lf 140202699612319) (lf 140202699612319)) (node (lf 3260681) (lf 6789122476433113088020) (lf 3260681) (lf 3260681))) (node (node (lf 122056529404054) (lf 15436333158) (lf 1044949475913433156) (lf 122056529404054)) (node (lf 13758963909) (lf 8486421110491804434490) (lf 13758963909) (lf 13758963909)) (node (lf 909421) (lf 140752723509296) (lf 909421) (lf 909421)) (node (lf 3506491) (lf 8560036930209727168534) (lf 3506491) (lf 3506491)))) (node (node (node (lf 303109) (lf 3187075) (lf 846764695037116448) (lf 303109)) (node (lf 11611234467) (lf 8043618180232095678508) (lf 11611234467) (lf 11611234467)) (node (lf 1080978823225868432) (lf 9298239994716249522262) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 9445818464107210014896) (lf 1130531064717836382) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1171471) (lf 14362402902) (lf 8560081975002093977638) (lf 1171471)) (node (lf 11879702697) (lf 1144009971320258606) (lf 11879702697) (lf 11879702697)) (node (lf 8120901719) (lf 138002669092878) (lf 8120901719) (lf 8120901719)) (node (lf 2056411) (lf 936839991487938574) (lf 2056411) (lf 2056411))) (node (node (lf 1677910037) (lf 119853479051269) (lf 1044949475108126776) (lf 1677910037)) (node (lf 12685107373) (lf 138553901154406) (lf 12685107373) (lf 12685107373)) (node (lf 827491) (lf 124808529707040) (lf 827491) (lf 827491)) (node (lf 3195157) (lf 936845489448812564) (lf 3195157) (lf 3195157))) (node (node (lf 12013838499) (lf 963872585442574394) (lf 140753059315816) (lf 12013838499)) (node (lf 1646665) (lf 981886981401952314) (lf 1646665) (lf 1646665)) (node (lf 1958115) (lf 1022424880169648188) (lf 1958115) (lf 1958115)) (node (lf 3211591) (lf 140747555192854) (lf 3211591) (lf 3211591)))) (node (node (node (lf 139271) (lf 126452897726469) (lf 8560172043696106668064) (lf 139271)) (node (lf 59927477723149) (lf 981879284820557868) (lf 59927477723149) (lf 59927477723149)) (node (lf 14832836819) (lf 1135033558256894052) (lf 14832836819) (lf 14832836819)) (node (lf 2023669) (lf 6493974566855176880140) (lf 2023669) (lf 2023669))) (node (node (lf 3288473613) (lf 17046683655) (lf 972891879862108198) (lf 3288473613)) (node (lf 837769598262853778) (lf 131953610063926) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 9224371956933029675210) (lf 124808529608724) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9335178535360133824700) (lf 8191201123528620867598) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 14563877013) (lf 1135033558861054054) (lf 7969885255928744820796) (lf 14563877013)) (node (lf 12685090993) (lf 8855355989767643299894) (lf 12685090993) (lf 12685090993)) (node (lf 108203214782563297027211302) (lf 124808529739812) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3211553) (lf 936856484565254164) (lf 3211553) (lf 3211553))) (node (node (lf 56628540203047) (lf 138549069316174) (lf 56628540203047) (lf 56628540203047)) (node (lf 15638143177) (lf 1035940071326990412) (lf 15638143177) (lf 15638143177)) (node (lf 7315693613) (lf 140754334220348) (lf 7315693613) (lf 7315693613)) (node (lf 3227993) (lf 114360215437338) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1253509) (lf 138549069406332) (lf 1153012775078117412) (lf 1253509)) (node (lf 8707709976289488437388) (lf 11677925422) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1098999269854691476) (lf 1022405085738827788) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 2007157) (lf 846753699920838668) (lf 2007157) (lf 2007157))) (node (node (lf 1812127763) (lf 1080966174210916410) (lf 114361020956720) (lf 1812127763)) (node (lf 135801968320663) (lf 13691027532) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810637) (lf 1022425977131155478) (lf 1810637) (lf 1810637)) (node (lf 17249067261) (lf 1153043559927758862) (lf 17249067261) (lf 17249067261))) (node (node (lf 12684796045) (lf 819750800296689710) (lf 114362363183166) (lf 12684796045)) (node (lf 1597507) (lf 8855419040162426601526) (lf 1597507) (lf 1597507)) (node (lf 62129454227497) (lf 1022435873809694758) (lf 62129454227497) (lf 62129454227497)) (node (lf 3522861) (lf 6125039690877872898070) (lf 3522861) (lf 3522861))) (node (node (lf 8486285992611741450374) (lf 10604183652) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12249124496039062568972) (lf 1135019264605880396) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8523735143) (lf 1044959921273897028) (lf 8523735143) (lf 8523735143)) (node (lf 3391845) (lf 120960238452762) (lf 3391845) (lf 3391845)))))) (node (node (node (node (node (lf 90119) (lf 3457383) (lf 999920069864292378) (lf 90119)) (node (lf 2751782949) (lf 1144046257351671920) (lf 2751782949) (lf 2751782949)) (node (lf 114912724082829) (lf 1135024762163740750) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449731119) (lf 1022438074980466758) (lf 7449731119) (lf 7449731119))) (node (node (lf 1646737) (lf 837764097616855084) (lf 1153018272636338212) (lf 1646737)) (node (lf 26941189316623) (lf 8043600166933097791534) (lf 26941189316623) (lf 26941189316623)) (node (lf 48934106587207) (lf 846753702403866636) (lf 48934106587207) (lf 48934106587207)) (node (lf 2023543) (lf 1153024868095590412) (lf 2023543) (lf 2023543))) (node (node (lf 12013723795) (lf 1135009369739460666) (lf 936856486444302384) (lf 12013723795)) (node (lf 1107986675685179542) (lf 139651667968076) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 6376087631) (lf 1022439171270885398) (lf 6376087631) (lf 6376087631)) (node (lf 3195139) (lf 6493929535256949604372) (lf 3195139) (lf 3195139))) (node (node (lf 120957017686156) (lf 981880386882322478) (lf 127557308317758) (lf 120957017686156)) (node (lf 13624729795) (lf 1135007169977810998) (lf 13624729795) (lf 13624729795)) (node (lf 108807456308923179341512744) (lf 1022418282294476848) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3260721) (lf 7305631311597431685142) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1204359) (lf 3506545) (lf 7231916398394055458848) (lf 1204359)) (node (lf 15637749925) (lf 117659287601196) (lf 15637749925) (lf 15637749925)) (node (lf 8707854107422429315212) (lf 139646433427534) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 141303419363505) (lf 17181573243) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1155085) (lf 95666437734446) (lf 1044949473765949476) (lf 1155085)) (node (lf 1071952929991475342) (lf 1135002771931119662) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 122609976631495) (lf 1022405085873045518) (lf 122609976631495) (lf 122609976631495)) (node (lf 16577650871) (lf 936831195394785294) (lf 16577650871) (lf 16577650871))) (node (node (lf 118209782161559) (lf 131950455947342) (lf 846777889176649784) (lf 118209782161559)) (node (lf 94905178124558541550665770) (lf 131956025983066) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 139652943790238) (lf 17181925402) (lf 139652943790238) (lf 139652943790238)) (node (lf 3244301) (lf 1153009475469443092) (lf 3244301) (lf 3244301))) (node (node (lf 158331889188880) (lf 837769596852715574) (lf 1044949476047650886) (lf 158331889188880)) (node (lf 98530627489893313900199942) (lf 1080966172667134010) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1007727) (lf 1022424879901212728) (lf 1007727) (lf 1007727)) (node (lf 3244351) (lf 6936804516513626652694) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1613957) (lf 3441021) (lf 1153024869437767712) (lf 1613957)) (node (lf 11745452171) (lf 8043699245025388494892) (lf 11745452171) (lf 11745452171)) (node (lf 6107619411) (lf 119854821310554) (lf 6107619411) (lf 6107619411)) (node (lf 974965) (lf 6493893502061884063756) (lf 974965) (lf 974965))) (node (node (lf 96217938927759) (lf 15436128358) (lf 8560118003799113007142) (lf 96217938927759)) (node (lf 16174686381) (lf 9298239972726016966702) (lf 16174686381) (lf 16174686381)) (node (lf 14564384921) (lf 140754333843470) (lf 14564384921) (lf 14564384921)) (node (lf 14020088513050675347516) (lf 936845489046159374) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 3825410069) (lf 1080983766262743130) (lf 1153043562746331192) (lf 3825410069)) (node (lf 16980091053) (lf 16912449656) (lf 16980091053) (lf 16980091053)) (node (lf 1859779) (lf 1044959918857977888) (lf 1859779) (lf 1859779)) (node (lf 3162391) (lf 7969822183543728963604) (lf 3162391) (lf 3162391))) (node (node (lf 1351717) (lf 1135009371282964538) (lf 1351717) (lf 1351717)) (node (lf 7047028805) (lf 1135009369001066554) (lf 7047028805) (lf 7047028805)) (node (lf 1859755) (lf 1022435875286089788) (lf 1859755) (lf 1859755)) (node (lf 3391821) (lf 999913476552638486) (lf 3391821) (lf 3391821)))) (node (node (node (lf 335889) (lf 102265185689658) (lf 999913477223727136) (lf 335889)) (node (lf 95119232770189) (lf 9298239971626505338924) (lf 95119232770189) (lf 95119232770189)) (node (lf 14832836805) (lf 1080990362460094566) (lf 14832836805) (lf 14832836805)) (node (lf 2056439) (lf 7231862344203410636812) (lf 2056439) (lf 2056439))) (node (node (lf 14026940559) (lf 1144014369970962486) (lf 1153043561538371622) (lf 14026940559)) (node (lf 34638441930775) (lf 12482887738) (lf 34638441930775) (lf 34638441930775)) (node (lf 1810525) (lf 140752723279892) (lf 1810525) (lf 1810525)) (node (lf 14093884496544365527102) (lf 1153029266276384782) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 50031738707979) (lf 138547391594616) (lf 999913479102775356) (lf 50031738707979)) (node (lf 17248526497) (lf 981884780365332534) (lf 17248526497) (lf 17248526497)) (node (lf 9076870068535266394278) (lf 1044959919126413348) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3195173) (lf 1153030366190682132) (lf 3195173) (lf 3195173))) (node (node (lf 88859811120685952352403462) (lf 1080981568917209174) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6107553867) (lf 981896877006602316) (lf 6107553867) (lf 6107553867)) (node (lf 16175177933) (lf 124809065988158) (lf 16175177933) (lf 16175177933)) (node (lf 3391835) (lf 114361020842010) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 155659) (lf 3309929) (lf 6936714450018637217824) (lf 155659)) (node (lf 3288670245) (lf 6862972516317008347180) (lf 3288670245) (lf 3288670245)) (node (lf 130306155323589) (lf 1080983764853276750) (lf 130306155323589) (lf 130306155323589)) (node (lf 17114718439) (lf 124809066971224) (lf 17114718439) (lf 17114718439))) (node (node (lf 7379454317793767374980) (lf 94566926286892) (lf 8560118002699601379364) (lf 7379454317793767374980)) (node (lf 91277957943850287122169894) (lf 9297978763947629002798) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 48934106488855) (lf 1022425976460066828) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121147447) (lf 936856484028383244) (lf 8121147447) (lf 8121147447))) (node (node (lf 151734215417860) (lf 112159112331340) (lf 8560181059691454447664) (lf 151734215417860)) (node (lf 66524279136281) (lf 15435874382) (lf 66524279136281) (lf 66524279136281)) (node (lf 8523604047) (lf 124805575901210) (lf 8523604047) (lf 8523604047)) (node (lf 3326211) (lf 7969669061156398088212) (lf 3326211) (lf 3326211))) (node (node (lf 990895282853150860) (lf 12215107638) (lf 140751984590910) (lf 990895282853150860)) (node (lf 11953832472922519257092) (lf 9371981917422762115126) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 132506789404841) (lf 1022424879364341808) (lf 132506789404841) (lf 132506789404841)) (node (lf 3211577) (lf 1153009475603660822) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1597579) (lf 3506547) (lf 8560081971703559094304) (lf 1597579)) (node (lf 8560118009301034123428) (lf 131952938975276) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 12322848423038629232654) (lf 981902374564741206) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 141303419347121) (lf 1044959922616074328) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 9887797121270329483268) (lf 12214902838) (lf 8560280132286187012132) (lf 9887797121270329483268)) (node (lf 62125695672361) (lf 9371909855430677545006) (lf 62125695672361) (lf 62125695672361)) (node (lf 135804653068439) (lf 1022418280012775438) (lf 135804653068439) (lf 135804653068439)) (node (lf 13872496543863466033208) (lf 936836692953006094) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 118209782210711) (lf 117656804687958) (lf 114361557827640) (lf 118209782210711)) (node (lf 137451571470514) (lf 15435874404) (lf 137451571470514) (lf 137451571470514)) (node (lf 6376071201) (lf 1130500274231050272) (lf 6376071201) (lf 6376071201)) (node (lf 3162383) (lf 8560027921910960783380) (lf 3162383) (lf 3162383))) (node (node (lf 10805829777) (lf 981884784928833590) (lf 1044953874765250648) (lf 10805829777)) (node (lf 127008023060679) (lf 8486466146488078221370) (lf 127008023060679) (lf 127008023060679)) (node (lf 614443) (lf 1022438074040942648) (lf 614443) (lf 614443)) (node (lf 3178821) (lf 1153022669743390742) (lf 3178821) (lf 3178821)))) (node (node (node (lf 319495) (lf 3359103) (lf 972865486348337184) (lf 319495)) (node (lf 1417261) (lf 9371864818334892130348) (lf 1417261) (lf 1417261)) (node (lf 1794259) (lf 9298239996915272777818) (lf 1794259) (lf 1794259)) (node (lf 974947) (lf 7231790286609372577804) (lf 974947) (lf 974947))) (node (node (lf 783705509597364358) (lf 1089656) (lf 1153024869840420902) (lf 783705509597364358)) (node (lf 1466419) (lf 102266795671606) (lf 1466419) (lf 1466419)) (node (lf 51133398278171) (lf 1022413882368851988) (lf 51133398278171) (lf 51133398278171)) (node (lf 141304224653533) (lf 1153018271159943182) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 5973155865) (lf 126452763508836) (lf 990895278289043516) (lf 5973155865)) (node (lf 69823216705591) (lf 8043618185729653817398) (lf 69823216705591) (lf 69823216705591)) (node (lf 107598678076773038304280612) (lf 1022413883442593828) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3293463) (lf 8191201126827155750932) (lf 3293463) (lf 3293463))) (node (node (lf 10773348921001831055364) (lf 1035940075085283404) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 14564270279) (lf 9298194943326812946490) (lf 14564270279) (lf 14564270279)) (node (lf 1941613) (lf 999902478013808700) (lf 1941613) (lf 1941613)) (node (lf 3440975) (lf 8191345243114743496726) (lf 3440975) (lf 3440975)))) (node (node (node (lf 598057) (lf 10604290126) (lf 8191345248612301635616) (lf 598057)) (node (lf 130304007577741) (lf 102266258800686) (lf 130304007577741) (lf 130304007577741)) (node (lf 14564237461) (lf 9372081023002843512934) (lf 14564237461) (lf 14564237461)) (node (lf 2056419) (lf 7231916387398939181068) (lf 2056419) (lf 2056419))) (node (node (lf 11879587985) (lf 102263641718842) (lf 1153022671488221232) (lf 11879587985)) (node (lf 93696104730989123407855638) (lf 131953878499386) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8389369933) (lf 1022407285433204758) (lf 8389369933) (lf 8389369933)) (node (lf 141304358887647) (lf 990906276761010190) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1270064576834265098) (lf 94568603828268) (lf 8191327249606954909756) (lf 1270064576834265098)) (node (lf 17248428193) (lf 1135007169977630774) (lf 17248428193) (lf 17248428193)) (node (lf 62129454243941) (lf 846767996055027750) (lf 62129454243941) (lf 62129454243941)) (node (lf 3162407) (lf 140751448211476) (lf 3162407) (lf 3162407))) (node (node (lf 127005338443943) (lf 1035947771666677850) (lf 127005338443943) (lf 127005338443943)) (node (lf 14698504387) (lf 112158239916108) (lf 14698504387) (lf 14698504387)) (node (lf 15906480301) (lf 1022425980218163268) (lf 15906480301) (lf 15906480301)) (node (lf 3318163) (lf 999902477677985818) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548883) (lf 3457387) (lf 8560027928508030550048) (lf 548883)) (node (lf 7046832169) (lf 8855220876281263800364) (lf 7046832169) (lf 7046832169)) (node (lf 130306155323533) (lf 126450683117646) (lf 130306155323533) (lf 130306155323533)) (node (lf 1657386792662171752) (lf 122059750137950) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1812062219) (lf 1080958476085460999) (lf 8117414159328276348964) (lf 1812062219)) (node (lf 131403519221903) (lf 8486340039101441851438) (lf 131403519221903) (lf 131403519221903)) (node (lf 103367511432038939215052822) (lf 1022438071088152588) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7986798679) (lf 1153040261258608652) (lf 7986798679) (lf 7986798679))) (node (node (lf 1237015) (lf 112159112495180) (lf 999913478297468976) (lf 1237015)) (node (lf 1405189058262794264) (lf 17046683726) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 69825364418639) (lf 124807186710554) (lf 69825364418639) (lf 69825364418639)) (node (lf 3178761) (lf 1044916484389945364) (lf 3178761) (lf 3178761))) (node (node (lf 122606218043535) (lf 14362591318) (lf 140753058463806) (lf 122606218043535)) (node (lf 11953940561512800755716) (lf 9372080996614564446262) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 128108541313192) (lf 1022438073504071728) (lf 128108541313192) (lf 128108541313192)) (node (lf 3359035) (lf 6936723451720333836310) (lf 3359035) (lf 3359035)))) (node (node (node (lf 7158066364012550996100) (lf 3424633) (lf 7969822190140798730272) (lf 7158066364012550996100)) (node (lf 3154468899) (lf 6863008545114027376684) (lf 3154468899) (lf 3154468899)) (node (lf 132505178579089) (lf 117655798054998) (lf 132505178579089) (lf 132505178579089)) (node (lf 132506789224625) (lf 140752723869788) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 13758505101) (lf 1089614) (lf 6789194543922755797030) (lf 13758505101)) (node (lf 11216124826914660876304) (lf 1080959575597547566) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 9076798001593970114710) (lf 1022424877082640398) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1007675) (lf 1153011674090078222) (lf 1007675) (lf 1007675))) (node (node (lf 7896026205551489900678) (lf 117656804851798) (lf 972891881070067768) (lf 7896026205551489900678)) (node (lf 1548349) (lf 17046683748) (lf 1548349) (lf 1548349)) (node (lf 193520355475488) (lf 124805307678752) (lf 193520355475488) (lf 193520355475488)) (node (lf 3293455) (lf 1153012774004375572) (lf 3293455) (lf 3293455))) (node (node (lf 2617548835) (lf 1144014371514466358) (lf 140752254009436) (lf 2617548835)) (node (lf 8486466154191170060422) (lf 981886980059775034) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2056429) (lf 103360737296444) (lf 2056429) (lf 2056429)) (node (lf 3293509) (lf 8191201127926667378710) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1368199) (lf 3473791) (lf 140748226281504) (lf 1368199)) (node (lf 26941055082509) (lf 9298122878036193493036) (lf 26941055082509) (lf 26941055082509)) (node (lf 14430134419) (lf 9372081016405773746266) (lf 14430134419) (lf 14430134419)) (node (lf 811059) (lf 8559964867118130970636) (lf 811059) (lf 811059))) (node (node (lf 2214731791) (lf 16912539772) (lf 140748628934694) (lf 2214731791)) (node (lf 12282388627) (lf 119858981978166) (lf 12282388627) (lf 12282388627)) (node (lf 104576584825608357357961290) (lf 124804502372372) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 9445872513900345131196) (lf 936852086116024334) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 14563877015) (lf 8926462052) (lf 7969876248729490063420) (lf 14563877015)) (node (lf 1432213954964701238) (lf 9297996782744185028662) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 108203214782563847118798918) (lf 124805576114212) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3244315) (lf 999880487445446676) (lf 3244315) (lf 3244315))) (node (node (lf 94569275629700) (lf 119857371365454) (lf 94569275629700) (lf 94569275629700)) (node (lf 15638012101) (lf 1144016568390189114) (lf 15638012101) (lf 15638012101)) (node (lf 7584194605) (lf 1044959920737026108) (lf 7584194605) (lf 7584194605)) (node (lf 3473751) (lf 114359946969114) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1384583) (lf 131951999623280) (lf 1153049058693939232) (lf 1384583)) (node (lf 8707655931444491223180) (lf 119858445107246) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16443285653) (lf 1022398488668962828) (lf 16443285653) (lf 16443285653)) (node (lf 1859763) (lf 1153018271025725452) (lf 1859763) (lf 1859763))) (node (node (lf 1204243) (lf 102263641899066) (lf 8117414165925346115632) (lf 1204243)) (node (lf 101717107859607) (lf 13690847308) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832853197) (lf 846759199962005526) (lf 14832853197) (lf 14832853197)) (node (lf 1153061709118554334) (lf 1153040261392826382) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 12684894349) (lf 1135001674701570092) (lf 1153042463503122492) (lf 12684894349)) (node (lf 140750106263712) (lf 9298122883533751631926) (lf 140750106263712) (lf 140750106263712)) (node (lf 62129454243881) (lf 1022425978204897318) (lf 62129454243881) (lf 62129454243881)) (node (lf 3309863) (lf 792716001010728982) (lf 3309863) (lf 3309863))) (node (node (lf 127005875298467) (lf 1144034162723766362) (lf 127005875298467) (lf 127005875298467)) (node (lf 42336231399437) (lf 9298194953222417596492) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523751535) (lf 1022438074846249028) (lf 8523751535) (lf 8523751535)) (node (lf 3490145) (lf 122052099424282) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1204357) (lf 3408241) (lf 936839992695898144) (lf 1204357)) (node (lf 12416524455) (lf 100067101294636) (lf 12416524455) (lf 12416524455)) (node (lf 8707854109071898132676) (lf 1135033558256894030) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1657386792527921200) (lf 127557308473448) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 13624254603) (lf 1144008871808172039) (lf 140748494716964) (lf 13624254603)) (node (lf 1071953480082866342) (lf 981880382318821422) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 135804653084887) (lf 140752723214348) (lf 135804653084887) (lf 135804653084887)) (node (lf 17114783959) (lf 936830095883141134) (lf 17114783959) (lf 17114783959))) (node (node (lf 10256777044238889312262) (lf 119855693643854) (lf 1153040263674527792) (lf 10256777044238889312262)) (node (lf 1531963) (lf 138552827412566) (lf 1531963) (lf 1531963)) (node (lf 140202699579551) (lf 124809065988122) (lf 140202699579551) (lf 140202699579551)) (node (lf 3293449) (lf 6936696429023057936404) (lf 3293449) (lf 3293449))) (node (node (lf 122056529404046) (lf 16107421808) (lf 140751448604740) (lf 122056529404046)) (node (lf 918844288368394372) (lf 8855355991966666555450) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 893027) (lf 140754334122032) (lf 893027) (lf 893027)) (node (lf 3522875) (lf 1153012774138593302) (lf 3522875) (lf 3522875)))) (node (node (node (lf 565253) (lf 3219847) (lf 936852087323983904) (lf 565253)) (node (lf 12550774955) (lf 8855274919476792344620) (lf 12550774955) (lf 12550774955)) (node (lf 131955422757008) (lf 9372026971011221946454) (lf 131955422757008) (lf 131955422757008)) (node (lf 8892402629997261095088) (lf 140752723886174) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 9961448974183116652550) (lf 14630821978) (lf 1153018272770555942) (lf 9961448974183116652550)) (node (lf 11879702673) (lf 8855473078959908634670) (lf 11879702673) (lf 11879702673)) (node (lf 8120901705) (lf 1022435872199081998) (lf 8120901705) (lf 8120901705)) (node (lf 2056379) (lf 8117315068041846112270) (lf 2056379) (lf 2056379))) (node (node (lf 2214797335) (lf 119855693725786) (lf 140751448506424) (lf 2214797335)) (node (lf 1548475) (lf 139653412798566) (lf 1548475) (lf 1548475)) (node (lf 843875) (lf 138002669240352) (lf 843875) (lf 843875)) (node (lf 3227925) (lf 8560081965106489327636) (lf 3227925) (lf 3227925))) (node (node (lf 11476983971) (lf 981886983952089146) (lf 1153042465382170712) (lf 11476983971)) (node (lf 4899528773) (lf 9298140900131284402234) (lf 4899528773) (lf 4899528773)) (node (lf 2056431) (lf 891816086956720188) (lf 2056431) (lf 2056431)) (node (lf 3227975) (lf 936856484699471894) (lf 3227975) (lf 3227975)))) (node (node (node (lf 204807) (lf 94568603549701) (lf 936857584882204704) (lf 204807)) (node (lf 90673421238059478307651620) (lf 9298140892434703007788) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14564352197) (lf 1144040757645852772) (lf 14564352197) (lf 14564352197)) (node (lf 2056437) (lf 6936696424625011425292) (lf 2056437) (lf 2056437))) (node (node (lf 3288604689) (lf 837769595309211702) (lf 999913477626380326) (lf 3288604689)) (node (lf 1499191) (lf 12214796342) (lf 1499191) (lf 1499191)) (node (lf 1126021967399051474) (lf 138002669142036) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 2089087) (lf 1153024868229808142) (lf 2089087) (lf 2089087))) (node (node (lf 12416458905) (lf 1135033558995271782) (lf 8117459208518689669180) (lf 12416458905)) (node (lf 12685090977) (lf 918834387595395126) (lf 12685090977) (lf 12685090977)) (node (lf 131407277777095) (lf 1022435873675477028) (lf 131407277777095) (lf 131407277777095)) (node (lf 3244321) (lf 8560172037099036901396) (lf 3244321) (lf 3244321))) (node (node (lf 88858040197222780681601030) (lf 139648580960334) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8560262142083443769540) (lf 1080976068271784012) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 8389501005) (lf 124807723647038) (lf 8389501005) (lf 8389501005)) (node (lf 3277145) (lf 140748494503962) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1384581) (lf 11543814188) (lf 6789194542823244169252) (lf 1384581)) (node (lf 1433647) (lf 138550143057966) (lf 1433647) (lf 1433647)) (node (lf 1098997070428668052) (lf 1022407284762116108) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 8389599349) (lf 936852085981806604) (lf 8389599349) (lf 8389599349))) (node (node (lf 3422740499) (lf 102263642062906) (lf 990888681219276848) (lf 3422740499)) (node (lf 828762948696850582) (lf 126457528238156) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 2072797) (lf 124808529625110) (lf 2072797) (lf 2072797)) (node (lf 17249067249) (lf 1153049057485979662) (lf 17249067249) (lf 17249067249))) (node (node (lf 14832279693) (lf 837765198806204462) (lf 1044943972181000254) (lf 14832279693)) (node (lf 4765294659) (lf 981884782378696758) (lf 4765294659) (lf 4765294659)) (node (lf 66527500738633) (lf 1022438072832983078) (lf 66527500738633) (lf 66527500738633)) (node (lf 3457327) (lf 6493974572352735019030) (lf 3457327) (lf 3457327))) (node (node (lf 8486322021408760414342) (lf 138549069316196) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12249124504285601153036) (lf 981902372551442510) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7449927759) (lf 140752723673156) (lf 7449927759) (lf 7449927759)) (node (lf 3424613) (lf 122059750096922) (lf 3424613) (lf 3424613)))))) (node (node (node (node (node (lf 155655) (lf 3178857) (lf 140752253059098) (lf 155655)) (node (lf 3288670247) (lf 138549069316216) (lf 3288670247) (lf 3288670247)) (node (lf 112713566560397) (lf 1144031961552699470) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175194343) (lf 1022439174492110918) (lf 16175194343) (lf 16175194343))) (node (node (lf 1384601) (lf 94566926106668) (lf 6936804524210208047140) (lf 1384601)) (node (lf 34637904994319) (lf 8486322024702932336686) (lf 34637904994319) (lf 34637904994319)) (node (lf 48934106587159) (lf 1022420478901846028) (lf 48934106587159) (lf 48934106587159)) (node (lf 8523817079) (lf 114358605037580) (lf 8523817079) (lf 8523817079))) (node (node (lf 14161207443) (lf 1144016568994218042) (lf 8560172052492199690288) (lf 14161207443)) (node (lf 1107986125593821334) (lf 14362001486) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 8523604059) (lf 1044959918186889238) (lf 8523604059) (lf 8523604059)) (node (lf 3227907) (lf 6789077440436839301140) (lf 3227907) (lf 3227907))) (node (node (lf 120958896832660) (lf 1035923582410866734) (lf 17181573182) (lf 120958896832660)) (node (lf 14161600707) (lf 1144014369366769718) (lf 14161600707) (lf 14161600707)) (node (lf 108807751456828358694338600) (lf 846773493613166640) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3309873) (lf 936836693489877014) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1335431) (lf 3391859) (lf 936845490254118944) (lf 1335431)) (node (lf 12416589993) (lf 119858310889516) (lf 12416589993) (lf 12416589993)) (node (lf 8707854109071898083468) (lf 1144052852273938510) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507191877809) (lf 17181925584) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 9887652990688889487364) (lf 981880385204600878) (lf 140751448342564) (lf 9887652990688889487364)) (node (lf 1450033) (lf 1144009971320078382) (lf 1450033) (lf 1450033)) (node (lf 122609976631447) (lf 1022407284896333838) (lf 122609976631447) (lf 122609976631447)) (node (lf 66527500640313) (lf 1153003977508569102) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 100615985488019) (lf 8926462030) (lf 936852088934596664) (lf 100615985488019)) (node (lf 94905178115550791936065562) (lf 14630715482) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 139652943757470) (lf 1022407286104293408) (lf 139652943757470) (lf 139652943757470)) (node (lf 3260685) (lf 6789140490831622602772) (lf 3260685) (lf 3260685))) (node (node (lf 10805829777) (lf 918834390145531958) (lf 140751448621126) (lf 10805829777)) (node (lf 98531217785703672605851654) (lf 102262635085882) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 909387) (lf 124808529903672) (lf 909387) (lf 909387)) (node (lf 3309887) (lf 936849887629606934) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1105927) (lf 3473789) (lf 882793492458749984) (lf 1105927)) (node (lf 12550758563) (lf 918828888695078956) (lf 12550758563) (lf 12550758563)) (node (lf 6107586627) (lf 1135026961187111002) (lf 6107586627) (lf 6107586627)) (node (lf 958563) (lf 936826797213990924) (lf 958563) (lf 958563))) (node (node (lf 96217938911371) (lf 15436144742) (lf 1153022670817132582) (lf 96217938911371)) (node (lf 16174686377) (lf 1135002771931463726) (lf 16174686377) (lf 16174686377)) (node (lf 119311374549144) (lf 1022405086275698708) (lf 119311374549144) (lf 119311374549144)) (node (lf 14020088513050675216444) (lf 8117360104038119899150) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 5972893717) (lf 119855693889626) (lf 882808885621538876) (lf 5972893717)) (node (lf 2072765) (lf 17046683768) (lf 2072765) (lf 2072765)) (node (lf 1859747) (lf 140752723378208) (lf 1859747) (lf 1859747)) (node (lf 3211543) (lf 8560117993903508357140) (lf 3211543) (lf 3211543))) (node (node (lf 55528357437477) (lf 1144016570537721914) (lf 55528357437477) (lf 55528357437477)) (node (lf 7047159881) (lf 1144016568390025274) (lf 7047159881) (lf 7047159881)) (node (lf 2056395) (lf 990895278759051324) (lf 2056395) (lf 2056395)) (node (lf 3457357) (lf 1044949472826425366) (lf 3457357) (lf 3457357)))) (node (node (node (lf 598033) (lf 112160789856261) (lf 1044949473497514016) (lf 598033)) (node (lf 103915728511141) (lf 1135001672419835948) (lf 103915728511141) (lf 103915728511141)) (node (lf 16443482329) (lf 9298240003512342544486) (lf 16443482329) (lf 16443482329)) (node (lf 2023651) (lf 936838891842076684) (lf 2023651) (lf 2023651))) (node (node (lf 10805715085) (lf 918836587625283642) (lf 1153049059096592422) (lf 10805715085)) (node (lf 31339772698647) (lf 117660227125306) (lf 31339772698647) (lf 31339772698647)) (node (lf 6241869901) (lf 140754333892628) (lf 6241869901) (lf 6241869901)) (node (lf 115457101795695841518534718) (lf 936857583674245134) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1270046982567772170) (lf 11544018988) (lf 1044949475376562236) (lf 1270046982567772170)) (node (lf 12416589985) (lf 1035927976699084854) (lf 12416589985) (lf 12416589985)) (node (lf 9076843046387410583718) (lf 140752723410980) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3227941) (lf 990906277163663380) (lf 3227941) (lf 3227941))) (node (node (lf 96218610196643) (lf 1135024764445753430) (lf 96218610196643) (lf 96218610196643)) (node (lf 13758980291) (lf 9298140910026889052236) (lf 13758980291) (lf 13758980291)) (node (lf 16175177901) (lf 124809334456382) (lf 16175177901) (lf 16175177901)) (node (lf 3440987) (lf 140749299908634) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 286731) (lf 3342697) (lf 738678303980027936) (lf 286731)) (node (lf 3825541157) (lf 7527055302971760164908) (lf 3825541157) (lf 3825541157)) (node (lf 114912724033677) (lf 119854821228622) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040911023) (lf 138003206504536) (lf 16040911023) (lf 16040911023))) (node (node (lf 1138699) (lf 94564711235591) (lf 846766894060372004) (lf 1138699)) (node (lf 97318524510375) (lf 9371765740242601426990) (lf 97318524510375) (lf 97318524510375)) (node (lf 52232641372183) (lf 124808529543180) (lf 52232641372183) (lf 52232641372183)) (node (lf 8523800679) (lf 999913475881549836) (lf 8523800679) (lf 8523800679))) (node (node (lf 10268876947) (lf 112159246549068) (lf 1153030368069730352) (lf 10268876947)) (node (lf 1405154423445192728) (lf 16107044942) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 52232909938767) (lf 124805710135322) (lf 52232909938767) (lf 52232909938767)) (node (lf 3416479) (lf 8559964871516177481748) (lf 3416479) (lf 3416479))) (node (node (lf 88521357582479) (lf 12483543098) (lf 999920069864292414) (lf 88521357582479)) (node (lf 97926681079912863791333380) (lf 9298239977124063477814) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131957033582792) (lf 124808529838128) (lf 131957033582792) (lf 131957033582792)) (node (lf 3227961) (lf 936838892513165334) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1335443) (lf 3252619) (lf 1153018272367902752) (lf 1335443)) (node (lf 1400875) (lf 11543707692) (lf 1400875) (lf 1400875)) (node (lf 12322920488879339945998) (lf 9298140915524447191126) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 132507057660081) (lf 140752723837016) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 11610988683) (lf 12214919222) (lf 1153042461892509732) (lf 11610988683)) (node (lf 62125695672337) (lf 9298140893534214635566) (lf 62125695672337) (lf 62125695672337)) (node (lf 9076798002144061571270) (lf 846754801915494414) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1024123) (lf 8560009904213916385294) (lf 1024123) (lf 1024123))) (node (node (lf 6715326495144419672198) (lf 1035945571099918422) (lf 990893079265787960) (lf 6715326495144419672198)) (node (lf 137451571470506) (lf 16107044964) (lf 137451571470506) (lf 137451571470506)) (node (lf 6241853473) (lf 1022418281220735008) (lf 6241853473) (lf 6241853473)) (node (lf 3211535) (lf 6789149498030877360148) (lf 3211535) (lf 3211535))) (node (node (lf 1319065) (lf 1035927980457377846) (lf 140751985573976) (lf 1319065)) (node (lf 127008023044291) (lf 8855401027962940342330) (lf 127008023044291) (lf 127008023044291)) (node (lf 109412288176133264657432618) (lf 1130524465097834552) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3195205) (lf 846759197478977558) (lf 3195205) (lf 3195205)))) (node (node (node (lf 581639) (lf 3383707) (lf 990879885126254624) (lf 581639)) (node (lf 26941055131661) (lf 1080958476085739564) (lf 26941055131661) (lf 26941055131661)) (node (lf 1728707) (lf 9372026973210245202010) (lf 1728707) (lf 1728707)) (node (lf 974931) (lf 936830095748923404) (lf 974931) (lf 974931))) (node (node (lf 783713206245908614) (lf 983047) (lf 114360349868070) (lf 783713206245908614)) (node (lf 3959873587) (lf 112162400469046) (lf 3959873587) (lf 3959873587)) (node (lf 51133398212635) (lf 1022418280415428628) (lf 51133398212635) (lf 51133398212635)) (node (lf 141304224653501) (lf 936849887092736014) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10268893333) (lf 126452897726564) (lf 1044938474622795836) (lf 10268893333)) (node (lf 69823216705583) (lf 837769592960401462) (lf 69823216705583) (lf 69823216705583)) (node (lf 107598678076771388835266596) (lf 1022418281489170468) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3326231) (lf 1153024868632461332) (lf 3326231) (lf 3326231))) (node (node (lf 774711505958748292) (lf 112160790216780) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 15638012103) (lf 9371981919621785370682) (lf 15638012103) (lf 15638012103)) (node (lf 7584194661) (lf 1022439173821022268) (lf 7584194661) (lf 7584194661)) (node (lf 3457359) (lf 1153042460952985622) (lf 3457359) (lf 3457359)))) (node (node (node (lf 79791760605869320014184452) (lf 119857371717722) (lf 8560280130087163756576) (lf 79791760605869320014184452)) (node (lf 130303739076749) (lf 112161863598126) (lf 130303739076749) (lf 130303739076749)) (node (lf 16443449493) (lf 1144052852273938552) (lf 16443449493) (lf 16443449493)) (node (lf 2056403) (lf 936845488911941644) (lf 2056403) (lf 2056403))) (node (node (lf 14027071633) (lf 963872583899070522) (lf 846773491130138672) (lf 14027071633)) (node (lf 93696104703966975552176150) (lf 12483231802) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14832853197) (lf 1022408384944848918) (lf 14832853197) (lf 14832853197)) (node (lf 9445881521099734106334) (lf 999913476015767566) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10805747853) (lf 963864888861179948) (lf 1153040264479834172) (lf 10805747853)) (node (lf 103366442483872) (lf 8486466144289054965814) (lf 103366442483872) (lf 103366442483872)) (node (lf 66527500755045) (lf 1022420480646676518) (lf 66527500755045) (lf 66527500755045)) (node (lf 3211559) (lf 1153042460818767892) (lf 3211559) (lf 3211559))) (node (node (lf 127005875314855) (lf 1080983767940464730) (lf 127005875314855) (lf 127005875314855)) (node (lf 14698504331) (lf 1135019264605716556) (lf 14698504331) (lf 14698504331)) (node (lf 1135039063399170220) (lf 124808530001988) (lf 1135039063399170220) (lf 1135039063399170220)) (node (lf 3375457) (lf 140750105313306) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 548899) (lf 3506539) (lf 6494001599448057430048) (lf 548899)) (node (lf 7046897705) (lf 783720901215895596) (lf 7046897705) (lf 7046897705)) (node (lf 121509793800333) (lf 8053882958) (lf 121509793800333) (lf 121509793800333)) (node (lf 13577312605488510992432) (lf 124809469624414) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 2885902347) (lf 94566053412871) (lf 1153024869706203172) (lf 2885902347)) (node (lf 96218744414351) (lf 837765196256067630) (lf 96218744414351) (lf 96218744414351)) (node (lf 122610110882003) (lf 1022439170599796748) (lf 122610110882003) (lf 122610110882003)) (node (lf 7986798647) (lf 1153042460281896972) (lf 7986798647) (lf 7986798647))) (node (node (lf 10256632912558071889926) (lf 112159246712908) (lf 1044949474571255856) (lf 10256632912558071889926)) (node (lf 12416639145) (lf 119861129461846) (lf 12416639145) (lf 12416639145)) (node (lf 140202699612375) (lf 15234220058) (lf 140202699612375) (lf 140202699612375)) (node (lf 3211529) (lf 140747420680212) (lf 3211529) (lf 3211529))) (node (node (lf 87971601760398) (lf 14631026778) (lf 972891881875374148) (lf 87971601760398)) (node (lf 13490495683) (lf 8043699252721969889338) (lf 13490495683) (lf 13490495683)) (node (lf 1080992019110232232) (lf 1022439173015715888) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3391803) (lf 7305658333195195957270) (lf 3391803) (lf 3391803)))) (node (node (node (lf 106501) (lf 3449251) (lf 8560118000500578123808) (lf 106501)) (node (lf 3959808043) (lf 9371765739143089799212) (lf 3959808043) (lf 3959808043)) (node (lf 131955422757064) (lf 1135024762163855446) (lf 131955422757064) (lf 131955422757064)) (node (lf 141303419117745) (lf 140754334482524) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 13758734477) (lf 1105998) (lf 6936768496512700645414) (lf 13758734477)) (node (lf 11879702701) (lf 95665565499438) (lf 11879702701) (lf 11879702701)) (node (lf 1777753) (lf 1022425976594284558) (lf 1777753) (lf 1777753)) (node (lf 2072827) (lf 6936723447322287325198) (lf 2072827) (lf 2072827))) (node (node (lf 7896026205551422750854) (lf 1135024762768031830) (lf 990906279579582520) (lf 7896026205551422750854)) (node (lf 68723570860077) (lf 131956831289446) (lf 68723570860077) (lf 68723570860077)) (node (lf 193520355442720) (lf 1022424878290599968) (lf 193520355442720) (lf 193520355442720)) (node (lf 3326223) (lf 6789194534027151147028) (lf 3326223) (lf 3326223))) (node (node (lf 11208532131) (lf 918836589168787514) (lf 1044957173300133982) (lf 11208532131)) (node (lf 1035945575462789254) (lf 8486484160886587736122) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1941707) (lf 124807186726972) (lf 1941707) (lf 1941707)) (node (lf 3342661) (lf 1153024868766679062) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1630343) (lf 3506559) (lf 7305793446681575456800) (lf 1630343)) (node (lf 33538393350157) (lf 8486484153190006341676) (lf 33538393350157) (lf 33538393350157)) (node (lf 14698569923) (lf 1080990361923141732) (lf 14698569923) (lf 14698569923)) (node (lf 679987) (lf 1153003977374351372) (lf 679987) (lf 679987))) (node (node (lf 3288473615) (lf 17046683653) (lf 936856485773213734) (lf 3288473615)) (node (lf 12550824099) (lf 12214632502) (lf 12550824099) (lf 12550824099)) (node (lf 104576584825608357357961242) (lf 1022424877485293588) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9445872513900345000124) (lf 7969840194643703595022) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10805780629) (lf 138546787418117) (lf 8117450201319434911804) (lf 10805780629)) (node (lf 1432213954964701230) (lf 8043699250522946633782) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 108203214782563847118798886) (lf 1022424878559035428) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3277083) (lf 1044916484390240276) (lf 3277083) (lf 3277083))) (node (node (lf 1368103) (lf 126454441230414) (lf 1368103) (lf 1368103)) (node (lf 14564335817) (lf 9372080998813587701818) (lf 14564335817) (lf 14564335817)) (node (lf 8389501029) (lf 140750105632828) (lf 8389501029) (lf 8389501029)) (node (lf 3490135) (lf 1044923081459761178) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1646727) (lf 10604290168) (lf 6789149506826970382372) (lf 1646727)) (node (lf 8707709976289488486540) (lf 11677761582) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1098999269854691524) (lf 1022399588180606988) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 1728691) (lf 936849886958518284) (lf 1728691) (lf 1728691))) (node (node (lf 1543675923) (lf 1035930175722176517) (lf 8560136023695180660784) (lf 1543675923)) (node (lf 135802102669463) (lf 117661435084876) (lf 135802102669463) (lf 135802102669463)) (node (lf 16980353243) (lf 1022420479572934678) (lf 16980353243) (lf 16980353243)) (node (lf 1148555360443678942) (lf 8191345238716696985614) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 14832377997) (lf 1144008873956327468) (lf 1153043563014766652) (lf 14832377997)) (node (lf 140749837828256) (lf 981884781036519478) (lf 140749837828256) (lf 140749837828256)) (node (lf 66528037642341) (lf 124808529756198) (lf 66528037642341) (lf 66528037642341)) (node (lf 3326247) (lf 114359275831318) (lf 3326247) (lf 3326247))) (node (node (lf 127005875364007) (lf 126454441230436) (lf 127005875364007) (lf 127005875364007)) (node (lf 51132458639373) (lf 9298239989218691383372) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584211023) (lf 1022439174357893188) (lf 7584211023) (lf 7584211023)) (node (lf 3514795) (lf 127550328651802) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335429) (lf 3441009) (lf 8560036935707285307424) (lf 1335429)) (node (lf 15637749927) (lf 102266124582956) (lf 15637749927) (lf 15637749927)) (node (lf 8117504253868195217548) (lf 1144040757645852750) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 141303419363561) (lf 138004280246376) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 11476787339) (lf 11678031918) (lf 936856485638996004) (lf 11476787339)) (node (lf 8781442908838841073806) (lf 1035923578652573742) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 122610110881943) (lf 140754333827084) (lf 122610110881943) (lf 122610110881943)) (node (lf 17114783927) (lf 5903633721598635327502) (lf 17114783927) (lf 17114783927))) (node (node (lf 10256777044238822162438) (lf 8926298190) (lf 1153042462697816112) (lf 10256777044238822162438)) (node (lf 34638710399003) (lf 139652339056726) (lf 34638710399003) (lf 34638710399003)) (node (lf 139652943790294) (lf 124809334456346) (lf 139652943790294) (lf 139652943790294)) (node (lf 3326217) (lf 936836693355659284) (lf 3326217) (lf 3326217))) (node (node (lf 999887088878010510) (lf 1294456) (lf 1153043563551637572) (lf 999887088878010510)) (node (lf 1630279) (lf 963872580610670650) (lf 1630279) (lf 1630279)) (node (lf 893003) (lf 846777891659677752) (lf 893003) (lf 893003)) (node (lf 3309885) (lf 6789194535126662774806) (lf 3309885) (lf 3309885)))) (node (node (node (lf 1155205) (lf 3375485) (lf 7969840204539308245024) (lf 1155205)) (node (lf 11611234443) (lf 837764096744439852) (lf 11611234443) (lf 11611234443)) (node (lf 131955422724240) (lf 1135024762164019286) (lf 131955422724240) (lf 131955422724240)) (node (lf 9445818464107209818288) (lf 140754334498910) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 9961593089371192508422) (lf 1089636) (lf 6936804525309719674918) (lf 9961593089371192508422)) (node (lf 16174686383) (lf 1035923579860729902) (lf 16174686383) (lf 16174686383)) (node (lf 8120901657) (lf 1022438071222370318) (lf 8120901657) (lf 8120901657)) (node (lf 2072701) (lf 1153012773601722382) (lf 2072701) (lf 2072701))) (node (node (lf 3825410071) (lf 119853479051271) (lf 1153040264211398712) (lf 3825410071)) (node (lf 16980091067) (lf 16107110512) (lf 16980091067) (lf 16980091067)) (node (lf 811075) (lf 1022435873407041568) (lf 811075) (lf 811075)) (node (lf 3277077) (lf 1153018271562596372) (lf 3277077) (lf 3277077))) (node (node (lf 12013854883) (lf 1035930179480633402) (lf 1153043564893814872) (lf 12013854883)) (node (lf 5973286983) (lf 1035930175722520634) (lf 5973286983) (lf 5973286983)) (node (lf 1958091) (lf 114361826566204) (lf 1958091) (lf 1958091)) (node (lf 3293511) (lf 936857584211116054) (lf 3293511) (lf 3293511)))) (node (node (node (lf 204805) (lf 94568604278828) (lf 8560181050895361425440) (lf 204805)) (node (lf 90673421238059478307651596) (lf 8855473077860397006892) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14564352149) (lf 138546787582052) (lf 14564352149) (lf 14564352149)) (node (lf 2007267) (lf 936836692818788364) (lf 2007267) (lf 2007267))) (node (node (lf 9731956877) (lf 100064484425782) (lf 1044949473900167206) (lf 9731956877)) (node (lf 31339772796967) (lf 138550679928886) (lf 31339772796967) (lf 31339772796967)) (node (lf 1126021967399051466) (lf 1022435872601735188) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 14093884496544902529118) (lf 114358739255310) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 14563942553) (lf 1144040758250029158) (lf 1153030368875036732) (lf 14563942553)) (node (lf 17248526521) (lf 9298077847537477845046) (lf 17248526521) (lf 17248526521)) (node (lf 128108608413863) (lf 1022438072698765348) (lf 128108608413863) (lf 128108608413863)) (node (lf 3277089) (lf 1153029266679037972) (lf 3277089) (lf 3277089))) (node (node (lf 88859811084653856798556166) (lf 981902377114878038) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1663051) (lf 963882478497087564) (lf 1663051) (lf 1663051)) (node (lf 8389500973) (lf 124807857881150) (lf 8389500973) (lf 8389500973)) (node (lf 3293529) (lf 114360349671450) (lf 3293529) (lf 3293529)))) (node (node (node (lf 1646725) (lf 11543085063) (lf 936845490522554404) (lf 1646725)) (node (lf 34637904994347) (lf 139649654702126) (lf 34637904994347) (lf 34637904994347)) (node (lf 1098999269451923604) (lf 1022408384273760268) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 8121131109) (lf 7969840193544191967244) (lf 8121131109) (lf 8121131109))) (node (node (lf 5570224147) (lf 1135009369000722437) (lf 999895880608235568) (lf 5570224147)) (node (lf 1107986675685277862) (lf 131955086458956) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 16980353229) (lf 138002669158422) (lf 16980353229) (lf 16980353229)) (node (lf 17249050865) (lf 675621309711040532) (lf 17249050865) (lf 17249050865))) (node (node (lf 14832607381) (lf 918829992099020846) (lf 118761215164478) (lf 14832607381)) (node (lf 5033746499) (lf 9298140897932261146678) (lf 5033746499) (lf 5033746499)) (node (lf 66527500738601) (lf 1022439172344627238) (lf 66527500738601) (lf 66527500738601)) (node (lf 3178801) (lf 6789122477532624715798) (lf 3178801) (lf 3178801))) (node (node (lf 8486322024707362447494) (lf 1080990365010231398) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 100344827939107644646129676) (lf 117654455763022) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7449927727) (lf 124808530018374) (lf 7449927727) (lf 7449927727)) (node (lf 3457381) (lf 127557308317722) (lf 3457381) (lf 3457381)))))))
set_option maxRecDepth 524288 in
private def p37873 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b242ee8b01239f0fa422684ef09c11f9646888cd09e60cc635e91cf0662474416b82d925611c3e8ef92e70c061ac49838add0d261b9c8fb884d0e2620fc35e870f0c921f945a286c70d860cd42ef91e3145d1f968ef92e7260e2b7434991f7068247fc8fe8a2f09f24772387d1df25ce180c358930715ba1a4c37388510e1e1f948fb928509a94c2e0b387590ea320ec3a852d58ebe493e927806ea3ef139435e91f1164e47dc27286bd0b6e4b545a2834123a5473e35e85c9048e09248e751f189ca1af427484e7168a2c041a091f0a6131d743c7c82f0f1d4c1e19e92a6a60b08942cb527385a249ca981c33d065d204e40988430f954b9e19e92e68fbf1f7c3c9c7ed0f254c062228492a5ff157c2ca432b8cd60caa97ec5f50dbd4bee305863ea5f320542d752f78c121bba97ac60b05394bce34e86eea55f1af433b82d705b24abc27152f18e1e2102977c2d125114a3635983e30bba4a32197c6bd04860cba976c60116214bae12185caa5d30f9c2e552d18d7a090c30892d0a5cf0d449538adca5934b243e952e58bda02dc13b52e3909e1f8a970c6b10dc94b7e3f88534a5bb0d0435e92db8d0613f436b52d98c021b928fec6bd23f94b5e30486f4a3bb477458047f58d261b8a388c7110fe94b5627484ed164e0fa458052d396024b1695c8b10a55b177c51752938d7a4a4a953c6bd255911462ef92c50dbd113e22784510069480635e86f6a3bf48049538b470b92477a953d2010b821af49538b270a021bdc34e850316354a9e9008249048e172428086bd11a223348e65201a4024a9c5a385010d7a4b4637b866b066548069688b1b0a021af42df8b110a1e2c9c9008332a5a3267c9538b470d3a140435e86f70b7e2c449688505164d4b4635e92a0a59f1a940968306a54f1af49538332a59b180c358869306a21b82953c2d723be4a9c965d279164d477e35e91df16214b2641b8852a58f1ac436192870d621a3c2fd86e0a58b4a1c36452a787da0fbc2e486bd11a2233495352c38a86151c0fd51dba3b61b7a960c713102216ba95fc5af107e213c40847eb8e221faa95ec4e9256d4aee35e832aa4fb1af493e52b98bba13ac95bc5130d624ad4361883f0e261f8c42691f2a56b144c1f286010d62191432486df087a1352959c8430fc94ac61f792af87da00d21f3c3eb07ce00d221ec43d0fc94ab6168832ca557206c30c52a990821c3c40e8618a54f00d416c8332a54b15142a38034a53317a45a2929916614a8e19e832ea543114c28c84e2a53f1a4428a86dea53b211c3e3c8230f8d4a6e35e832ea5331a0436252978c2e4a56420884310394a4e168832aa523475440d528f87c61ac4946c8510e1e1f944268713107e13ac361864909a94a2e35886e0a5131a940968300a3bf14042898515164e477c58d5287a4aa2132942c3e516214a0e40092818e26206c30a527f8cee12d293ec33f065d49ee41b8802a3b347642d7455b8746156a93cc513162149de19e8aeea4a71b9c929828ca4eb16bc3f48823102949ce2e085bd065549c61628272a4df0d0c139526d816e09e2935c2cf064949a62d085ad0c320a0421752678d022cc2932c4530d4a146409684b4a4c72d1c36fc6b10dbd498634186d2a4bf13541fe87e3109e1f0a92ec2d10665496e0d48196a4b317042de8332a4af1f8c92ac84f107d1df6411877ca4a71df44118854a4a307e430781fca49f206438d524d85aa19e40838300a4970e041d95249808a027420380b8a48f010c10c81b703a1491639d9243907a1d6a0b6c45309b905ae0b6800d02d5490606c81a480c301940308093014d48fe09786a50261472e35191caa47b19ac33b84aea477125c24e8678a47348e48108217205948e61098215206d48de0208159011912a62af83cf095148c602b9230a46b015411c823b03f548ce10d821904e548b69169066a0af415c82f83bd20b5415e1e083c520ad48c61c283b0a45f06f4125522d878a4162915d1c9076e0f241e5841ca4530044000838ca44f081c10a901e89530154254522580aa0874046522384260c3a910c2390bda487e1f485caa43b20f43c044a983fa00cc1da44a58952129433c521b879610fa90cc057079e023290bc3d90c62165a90ac36706d644023b2c83d0ec9484e10c8055036e07f2908c055043607fa3dcc83b0f71483e30886f0a41b0f64046520b88a61aec27183ed07654826427879483d30b4c18b81e905fd481e35882cf0d260ca48f686e0a40b47bc298443d8e1e214221bc437010a10f2901c3e107f9480633b84e2a39b473427151ff8d7a08f419d832ea3d31adc8f451fd865a0cbc33185b90db547ee3a4882f0e6147e63528678a3ef113427051e18d6e16dc34191e0a3eb1aec1f484e0a3e71ac430083e50dbe193c26a51f18bd2474a8f7d1d50fdd47b6428879790861e5a8f5c4fd0da547a627e86daa3cf1af419e832aa3cb1ac43f187e50e261c3c41f88510d86166c36f51e3847a0cba8f0c3470db5477635886e310a21c3c3f283e30bc2477432984d4a3bf114c27151dd8d62180c11886e123b716bc42891d99086204a8ebc67d0bba1b128eac84f1099474e34186daa3a3138433b8330a39f13848e6c45708b200d28e5c5430c1e07dc2b451c9870a0ee28e3c69f0ded471627884da8b2314241f083a30855163e2c7808b0b21) (ReplayFast.packedGroup 6 0x1d440b346c78d5e1b1a8a7c6070c751e5636292550f29451e8a3914e8f9f208c3e751478a92451a9a7c5110dbd4d3616d8678a6971ad411b834b06494d2601f8043057208e413a477d8efa1e62414c837088620a299dc2051b010cce1488332a18301bc99d80aca0ef010c0229077218a152486053478c0e15929a2c6090de11f8e3f1884f26871fbc29853418c160afc31d4803900620dc3e647ff90461ffa38cc82f0e3201ba99fc7fd106e211299ec15301191d1641d8744a65320143f4532182ba4c82413c843104e196238dc71b00dd487699487488e7720f439d47238e46487415a533ba64a1c5a99cc0f702314cde71f93358d724cd4603c5030a0a141c60353358d761ae4618d333182730c42848c12a667142c2868bfca6630554097532f8f1e1e0a996c1a52487490c391531986a22a625cacb5526322e523c4c8370f114cae41b8829905219623edc82f0fb51cb641d872ca65320bc3ae532786962e52992c83d0e454c8e0af932181da023298ec34d26330d3c5465317866e21f2988c0ef01194b9e391883d0e8d4a8e025874702312ffe288851317fd1c6e38d810b10321cfa3b3c82f0ecd4a3e072808ca50b05840465263857e0dda930c2c9058e02328f5c60b0541213635b84fd23a512062298387076111e623c86610901205635d84df09ba16fc98b48138d721a6c30686f090231ad41a687f48e271aec27892608d9f1adc34191ea8d9b1b3436792768d9b1b3c5778713168e1b342dc85b50b620cae19586f08fa720dc3e946cf8d9e2d142f48b01264a213459386cf168a16dc2da88110a024712408c6cf168a178c59f8b31162217dc2e6853b0bd628bc11986b50b5e2044427881b0c2a15b459c856b102a208c42a85b30b62204c1cf85630d0a1a6c93151c5889a4712426cb11109a2c6c94285010d9e2d142f48b0107c617ac5178233166214ec2f18b3f0d6a17342d985b10bee204c2d7839f1022213c40d86150ad615b459c86a10ac521363678b450bd22c041f185eb145e08cc598853b0bc62cfc35a85cd109a2d1c9478b110bee4a02947d2850a021b3c5a285e916020f8c2f58a2f04662cc429d85e3167e1ad42e685b30b6215ac2b68b390d36158c1cf8b11102717dc2d7881308551f463fb87d0a50b1b3c5a285e916020f8c2f58a2f04662cc429d85e3167e1ad436685cd0b6a16c4942856d16724a3c58d884d168e1a6c377528f8d9e2d142f18b3f16624a142b68b390ad617a436685b50b6616c446692f30d422d1c2b28563248e0ebc1d68b11073a144c8cf854921614a163678b450bd22c041f185eb145e08cc598853b0bc62cfc35a86cd0b9a16d42d8928516364bcc5a385f5250316bc9408810a50b1b3c5a285e916020f8c2f58a2f04662cc429d85e3167e1ad42e6884d251e2d1a426c5f50a221a448ed479d81e20232372c7ab0f391b3e95186cf145e17b458086b50dca2d1c2769311107e213c3f192e7164e4a144cf46e5a54614043678a2f0bda2c042f38b3f0bea1b9442686de8dcb1b3c51785e7167e17d495185010bda2c0435a93190dca2136426884f107e13b498853198d1e2ce43498add0b7216c499052a38d9e28bc9478b4725464c6498e8b26a6430d3c53d81f7263f0adc14e53198bda4b4a951c6cf145e4a3c5a385ed160211349628b26a5330adc150528f8d9a16d42d886f4900b208c40246cf8d9e213c41f83370d6a1734988929909da2c02367c99f0d9e2c9c98c8b47109a4a3c28c92ed26422c6a947c6cf164e16dc2da844d09c549ae35a834d24d51b3e4cf87e30d6a1b342da85b10d9e2d1c37a92858a3a2c6c58884e907ca4c52367c2330d6a4bb440885cd166214ec94285ae8d9b4a8c5a386cd164e1b3c59f85e50bc62c049628b448d9f4a8c5a386cf0d9a4b2a367d2a3168e17d43898aef0d6216e42d886cf0dbe1b9492e86850d261a441a78b3915ba2c6c53d899f03ee04b414e836906091b3e9518b470e262bbc35885cd109a213c41f86cf160217b42f49299145e0cdc5a246cf90aa208c40a92a3168e17d43668b270e262bbc35885cd07c64a3c5a285eb166228bc29d82330b5d1b369518b470e262bbc2e6931f2646178c2f485eb0d9a1b3c5988b3f160228bc29d85f504664c9c42787c310362c0459f8b1107c20ff430c8257086e458a993c6b1102216bc992c3e116214c8e5a292a3168e1c4c577931f262216dc2da932526462c6c950899e8f2b21343ca86e18d621b843288324a64b4a8c9768b46a64720fc427884d25462d1c990d29f16214c7e22685b509ca16dc27052a3a5462c9c98cd319133d4c762db85b509c54c6e904883ea633146c2db85b50b62138c98bc6690ded4c4e2da85b1238d4a8e9518aef26261bec5a29311107e213c3f19285262d4c4635a85cd26214c5e35a85b50b62267c98a8b1b0a3a1a7437b5315888a140c26a531389d2139c5a285e916014c4693386c2a54716e42da92a2a61f2d1c96ec6fb25b94c3642187f0a5cf146c4cf52b1907e1f2642787c88ab714f42ad525d8d1e17ec36f4713867a1c4a8fec5c30ce613828fbc3a30aa9478e07180ca8e271c4c1978a7aa3bf178c37f86d4a3bb1af492e47e587aa0232389d2e70c061ac48ef88d1119a4c1c56e86930dce2134389883f23ee1c3c59387e5168a0d0427883308fcb1ac435e87e5066a)) (q (ReplayFast.packedGroup 6 0x8f495d53ef87d213d427053ed868e474a9f5c85125e21b0a9f4c5d70d021b0a9f3c4ff0db54f9634d860d0ddd4f8e2f680b7084547968f284d50b3e169c36192870dbd4b269648492a7c31fc43f792f123aa4f7e361859b0dbd4f768ea84d50b4e1b7a9edc56b073e158a9ecc44d08ed4f5e94386c4a7ab06ec0e74331867a0cc29e9c38107614f4629d91d8a79f13b49ca87d7a70a212232cc7d70cb14f36306869b079a0f6c2b153cb8c1a1a6c2b48563043e16629e4c44b08ed4f1e10f81f8a78b4acc26a53c3871a1ea403753c1907a1aa49dfc7f710614ef69788832a777054c09753b98cfe15bc35553b78456165a9dac4c90a414ece2e0929aa76313ec0c453af85420a8c12081fca75b1e1c38b53ab84864aea9d1d3a309b14ea683a906b0d4e40e29d3c7170f0e0aca915d22b23854e963d0838ca747495c36553a1868e4b6a9cfc7050e5d4e763a2870ca7370af415d808ca733139c1f1881689bf13bc26f537389ce4dca9cbc6110de94e5627693938bba1b0a9c8c69d241d4e3e33e93818bba13ac9c0938da4ae1b0a9c5c0e5019d4e263e787e8a70f126c26353858e2214c29c1c5e909fe1b4a9c0c44509d64dce1f184d4a6ab08840ea533987ca1352990c2c30582023298ac7170f0e0ad2963c5dd09da4b1a97cc3470da949b625d86a8a4d308a42cb47cd8f9a1f4c248525f81c6033a929c231101d48ae8a286a7237d482e1c083b4a40f15bc35451f78e061c32860c037218147ce3029268a3a31ac492951cd8d66497a228c6af08a1213e028938090871aec8e6483d8d2a47da195c6b9065520ee02b922a906f015c90548358d7a4742417c51323e520b61a692068b2317f42c8482b8a7a4dca199c6bd0665208e02593389043179c9aa4819844e4c8240bc6b32629202e2f6926c8feb1ac43fa480187ae10e22acc53d0ab1152e29d854a8aab14f42aa41cb8076072a0e6c03b0399072601d81c8872700f41c9438f807a0e3a1c6c03d07190e4601e8390815700dc05540a7806e029a054c037015102b601b80ac8237012c08d41198096046208fc04b023d0476025811c822f012c08b40bd809202f2060c049018102fe02480be83bf01340ef41e1809a07820eec04d03b9079602681e4821b00e40864395807a0e520f1c04d03c5042e01c810a874f013c1d343a9809e0ea21d2c04f07490eae02783aa8dc71ac437145578a7a155a3e2c8430f891fee42187fa8fef213c400470990321c223d9c8190f651dce40c87728ed320643b4472790321c9a3c2c8190f091cce40c87328e0f20bc38347bd905e202a3d8c82f0f611dc641787708e9320bc3a4473d905e1cf23d5c82f0f791dee3d5877a8faf1fdc3eb480f90464be2406c82310411ff641b88348f6f20dc3fe47a98f521eda3f6c7a9101d1f863d487e08f831ea43e047af8fda20323d3c7ed0f4d1e7e3f6879e8f0f1fb43c347758fda1dd23b5c7ed0ed51c1641e87048f4320f43d74753907a1d4a381c83b0e051db641d87a08e3f20ec3b64659905a196238ec82b0cb116be40b85ae80df1c7c03747178e3a01ba38ac71700dd1c3638a806e80331c3400c47098e120062385c70b00311c1e38380188e0b1c1400c454f838a153a96cc6b125b10c9635a832486531ad419443278d6a0c9a361c6af0d851b2e35786ca8d931abc36451d78d5e475a373c6b10dcd136635984d889ab1acc26a44d78d66135a2a6c53b0a99153e29d854ea6df015c9b7536d80a24db2998c05326614d1635c9344a3c701448f153478a864d1a240c05709014b5e35c92d6a3bf1adc8ef52f78d724bda979c6b925e548fe029923ea4a3015492851d38d6e474a96dc6b725b5492e02b924aa53f180494f52a18d764a820b6c6bb02d912a610f84a8a42f08ac90b520f8d72483a0fcc05503f107ee02a81fa83fb01540fe420180aa08021dac05707690ee602b83b88767015c1d943b180ae0ec21dbc057076d472602b91c88de71ae437946f18d721bc237ac6b90de91bbe35c86ee8def1ae437b51c78d72471a0ffc05503fd137e35d84de89bb1aec26e44e38d76138a26dc6bb09b5138635d84e0a38b1aec8e246d78d6e1b5a0e1c54703850e262a28388819b014406645698a8615a2098c053026104ce0298132826f014c09b413580a604d2067c051019d032602880c88197014406540b9807e02e2097c053025d159e2a185668acb150c2b245638a86158a0e7c043039d075602181d483a3010c0e841d38086074a1cec04507390cb635e832c8db71adc36d46d98d6e1b6236ac6b70da91b4e35b86d2a6e301449b8536b8d5e4daa9b3c6af26cd473e35d91ce804f010c01353498bce4d228fec6bb23f94b0e02a92c29cd7095c1298e6a8e071c0c00c53818192027c9bfc0a10b954df6891911d0d4e43b29bdc3b50a8a0e1c33c53798cf204249bbc5c50b86028c9525375806200a41f853738bf6155a9b8c0e526d94dbe1c283b2a6db0284065429f80a2015414f536b8d661ad45de53698a0e27ca9b3c6b30d6231529b2c5470b8a074413a53638a7614f462d536187c210ba9afc68f0d2230e29aec50d0a1630129adc50d0a0e3042013c075004e07429acc68126af08dc9a9c34f26a54c360d4837690834c344205355858a09ea9a9c6030f2b1abc3ca53518d02175c362c6af0d891de64118778a4ab) (q (ReplayFast.packedGroup 6 0x233c77a4cc5837e0b6a2b0c04d1d7e491c75a8cc3198a013c775956b0ac2559ca7d855f1dfa55bc17c8ee4aacf013c775804d1d7e55ac2af8efd0ac23314661866329ca491c7688eb5119e3bd4772d4a92ace3b92ab5c04d1d7e013c775956d05ea3b44ab984a11dea55c4ab55573809a3afc0278eeb24163b949238eb52ae2559c77e5571843e55c2ab6c04f1dd6013475f956d03fa00bcab78ef529ca3b444678efd2ae30f3c2ca556f82aa1284099556d809e3bac04580872ada3bd425083b5006204caab6c04d1d7e0874768821f2ad73bf4467c6a7119d55a60778438a5ff087c97f55678a922302ab2c21d03f9525e91f9497025d558e0db81cea7071a0c9c150b7851642daab0c21b0452159aa34c44528d1557e16886a3060155763408a76a78f15a49e38562aab717b413c55118cfe5442aacc3730c6e0dbaaabc62f0c4e172aaaac6fd25ad16262c487af0e814abe33b92aeaaa71724123824910855546162863aaa9f1a4c9455507aa0e20c2aa6c3e909b5552e11181d4aa931a442228642aa8f4f5c36f5543888a550a321c4e923c9190632185b10c8120f629e883caa8b0544098554389d2495e361925726714ef636193bd0d5155062aa86a9073e12dc257553f8a2e1bda9e0c5f70a7a15c49e047f78fee20faa9ec847101a1852957c4e307de4aba9a7c691269d54ee97886c4aa7315dc354553789f2474aa9ac4f123a5509635e9424aa671b9442c928aaa630fa4950552f83f60bfaa96c0db0562029c9928780aa571aa49df8554aa534a2c2d48324aa4f1ff440f55258d42158a38ec80f0e39548e11281d4aa430f541ce551f87464a7c28a88550f9e10aa176c11505d9547627493390fd62124364551b8bea174c30a5519854e185aa8bc1b703f1540e2fa86870aee540c9455509aa1221523fdc7fb10395456a358852aa27112c26355118aee152aa87d1d52515543605b950b83520622a84c80d0c2d541e8ea86deaa0b4a4436f454f8716153aa81d2910c29540614581dca9ff03540d254fd826653ee08381050cf11cde1d287c10e6d53e612081f3084f183c14e441f82aa1284098441b884e16dc20f4409883610242e554f785ae091c95d54f5821653ce18794f18f261d02a77c3bd06fa53b608594bd071953ae2a981dea9d300cc1ce54e7800a02a2a72c153043a0bd418d43ab8aa6077c1d587c10eed538e3a28116881b10341ce455d8aba0ecaa70c0d9006e012c07b871aa9bf16e42e48422a9bb057407087e4a9b70f6c2ca54d98e7601a408654d78f821d3aa6ac60d0ded5296a5287628e570e343d4872aa9a7165c04384c6a9a303c422054cf8102131aa66c4130881532e075843ea99352c422054c7822e004c0ee54c5a97a042aa61c44d09e613729fac4f527e9137e1f484dea983196c334847aa97f16c42df8422a97b1ea43a154bb82be131aa5cc08b010610fa94bc5d1252d52de1e08718a4ff1a94096927f259d52d6351860f03ee1592a59c5b70b9209caa58c405082a172aa57c055029e040404681eb025d0c16107803b009604fc92742fd860a19ac17e54ad84565082a55c14701ee123408d4311836a018c03287750f261dac0f083110ade0732a54c45d08d619e2a53c40b087126b626589aca94b1c7c0ef546d81be51b2a51c0f7021552860dd81d0a93f01ac033806d03921dac3a08729293b042c00680a6a92301ac033800f00265242a4dc4a127a5526617b82f30cf1525e17c8678a92b1dac39454938e4a029aa48c0a7286a042aa47c0f90215523625583b0a9171cec0855489801a02a2a43c0f7288552163b58740a9070b9c0da81e0a8f70244a3d5481a64a1cbaa21c10b28860462a3fc69d0de151ee05f947b0e5d51f607d816902321d243aa547ba64a02a2a3cc09901be032a370d1d524121b82181c6750cce0c0aa3bc6b528ee203c3cc88550dc151de326865528eb4a2ca39d1ed064951c611081d0a52f4a5c361546f8446073a3f2c0450fc951b604c80b8a8d71ff43554aa98a0e2aa2a34c68b0976140c24854678b364a2aa32d33f0a9519463288324a8c703ec08b546181ae0354813545f812a02fa794c039007a00ec794545d9c0635ec2a98e2ca8b719aca2cc6770961482e1e4920aa8af1ff44295455836a0722a29c269039d514627d847aa89f011401f8420a89b177c364544b8d7a0b448fc544982a204d2a23c0e1019d511608594438e761d1aa20c6030dcd50fe108924ea87b0cfc953543b8cfa1b1aa1cc33d286f0cb494d866b0b821bc2a1ac7270e7d50ce12191e68fbb493c3ee54318d0e1b8a3eec7dd098150be0fb8306a85b1774364542b8c9e169c26a542990ae212497086e30b36191436154278d3e1bc2a12c2d10cf1508e3439416a3a3180c8e8542187b616629f8c60325c10cee19d93f0a83f1a7c907541d8d124caaa0dc2d303f5506621e84d8a82f1b0c94386e28b5716ac26a5415813200d2a09c6110ded31962ef86c28d2f1a5c3468c64a8230adc1ba540f829e04baa06c6a10ac9494e3029252a817092494d540981760a82a03c7fd0d59501605b85ed04720adc13b5403826e041419652d5a5aa0692a00c67d27294ffe2e48276a7fb055409a51c5a38a478627891e0a7f70e6423b53b3a7661bda9fcc151025d4fde39d8714a7eb0fa49f153f388fe057c1e984c6a7e3) (ReplayFast.packedGroup 6 0x20f62fe883ca91b0f2ca4654538442514aa02c343280920ae347882a904704ec411477f81ae0accad4877eaa2f0864a8b55fb81c657ea2b0c0490ac1570606f95c0a9ab1a6ca6a55378bd254dab87c3cb26dd492e1e4924aaa670d34a99926aaa9f08cc1a68324a7d74facaa7570d8a261362b85c4d9087a1b9ab84c34723bd51d62cd85a128e95c1e3518568ae0b1474a6a5285844e4a12b81c39d005a02e2b80c221039d5bfe2518132adfb1e8440456fb87960edab7cd2610b2d5bde1ea8594adeb118c23a867886271a9c18956f38d42159ab78c19527155bbe045808903f200bc09956ed8096050438c56eb841615240e5c1b503954dfe07180cd2bf64dfab74c01101815b9e07c814702155b960a68718adc7179c31e56e1807a1ec438c800b07195b7e9219240a9235244a4f56dd8c260ad2b6dc3f728f55b6614295f6adaf104c21c56d5a796163ab69c5b10b8209ca3c2c7850ebd5b4607280ccad3703acb4d520d84524832b67c0f1045218d416556cd881e0e72b65c1b903a15b261c0839cad8f039421c56c58bca172ab61c5dd07c613ac1fc531182a24c42b60c69d2689213e14880e3109d5afe1f083f8ad7b15142a186730cce12bcb5dc3cb0765533e4f489dd0a1e27d2151c085299d0a6e15185c105355ae629e85f325815ade42c92e08657184412182a106da0d8419556b585a24eaab59c4530a2e136ab58c66306015abe1b6863cad5b19f4aa356ab846e20b2b54c6070ac55a9e3f791d5253d579607b95e4ad4b04eca5156a3a47e582c33c56a1895604c2b4fc6fd26895a769929668ad37103c05c56998ade0c52b4bc24d03a55a56048969483c70a2c0f1569581a602a2b49c1b503b90096012801d02b60f5c0465691879a0232b21c13d2c855a3e0ca9478ad1b064ca3c568b878a4b52b44c613086d5a0e0189682ad0f039406541e38aa6078ab42c3cd02be4e1a13dc793062909c613885b904f55a0e25083b0ad0300bc0e8567f823659f6a6b83a8ac53057cb1447d98982522c3ec567b82c20c6ab3cc3a92c3e0e42928c1fd24a2158ab3bc55f03f959d62af83cf076559ce1e583b0ace30f3c1d855a7ab4e0692b37c025003a0f44988566d81c2032ab35c40f087159a604980a8accf08ac046566589e6598e22684e0acc31e4c3a655e582765114af2565f8122034c05f565d89e61482b2dd4fb0261596607b96578216595639d875b0349594e1eb9572aca30f341d8564f8d3e1bcab26c44d09b9592e1eb84c6ac93526409954b7809e52dab23c1bb05b5008e00d802301195276992949ca9e30514911872ba9e2043200ac015001a0fdc39580a8ac8b0fdc054564380964b52b20d4fb2c2555a61eb9568ac7f0f5c24d83b0ac7b013c1be93c2ac7708ac2ca56398286523ab1bc09b013a172ab1ac28b0179558e10c9562ac671d740d25631810e58be04584c68e3700e438d562d86fa154c1d3562b889612d2b14c03f01ce0232b13c3d708815896a3e816900c61d5c39380a8ac470ef41be83a52c430e34b0fc7a10f75587633e86c485230a4414a85caac3703e4a775619863e0d4ab0bc48d023158560758405013a02e2a4ac0ab292a5152af1c2092bc5584e0aa849f026158463c9830eac1f1dd40f0560d8076050402583c7287d582e25381070261582610782e5061d581e1db83b9010a581601680ccac0708140da81ccac0304eca4355ff887e10e4afec5e5084957ee04f829101994f4e1e493d2a41b03c490655f9852607ec01580ccabef025405e55f5891a341aaf9ce2d0a5a38e2af6c5c52bd90c0e0298055060557c606a8cb8abdf0eeca6695caabdb09e4ae98276abd7331c0a38d3ea3d317ac32f834923d157a60a2810aabcf04ecaf2c0f7022d578e171830e97e715b45f955e18a8657365968b310ae22cbaae5d5cb1c354ceeae6933b1ac9577e00981c8abbb18cc2c74cdf8296050c66f55db81be026406455d9808600fc13c55d781b2575604980a6aba7151ca3855d181ae32e2ad9c5430d4e56caae7d5b116715736108820b1a95572e1e28deeab8b571438a55c981b2323aae3c7190e2a1c94a4ec73b2939571639d810cab8700e401e8cd6ab83026406655bfab7e36641038d80ab7f08541058d68ab1b0f34ac655bd9a7656ee706852d1c2d56e631a93b6ab6f562c3ad4799901e1e6419355b58f8e0ff2a81c5cf2a0556ce59c8b312b6315b459f55af965e56b62b78b36ab57034c92755a98e5a02f2ad3d4e30eb156962a3956cab47152469b55a1827a0462acfc7b30e955676027804b19f5566e06e9314ab33199c33985430a8a0ecc25955979c8238bc3538db2ab2b199c33a85430a8e0c040fe55939c2214bc70655918a8e563e11281d089af140c22284d6a6cb01e404180eb01e24d92ac6c5430a8a126c1da558ba64a029aac4c40b2b0f0f441ce558585ce33aaac1c6670cea0c02ac0c51d07ae533c21f557f80de1ea41ca557d87a203ac2078440aaf7150c03b80750b2555e60fe829ca99b03aca665577a75a0ac2abad247053955ce0758438aae31c7c386556d84460742715ce071c561234682556b857218eaab3c6f925ed4bfe1ec86351deb03c421f4eeb8bea1a1c9454ee5879e4bfa2b0c04b0ac23a9a3efc3130fbe1302467c5b10b720a822b0c04d1d7e5394768804f1dd655ac2af8efd0ac2)))) (q (q (ReplayFast.packedGroup 6 0x9ca42cc859066a609c1a3982aaa6712ec2984859866a609c1a382332a9e54cc372860110b220442838c1130634d744ed982f89e65e92c16c3c70e3160ae1a18a30b05308e430582b90539609e346867d24d560962839372b047120ca3e54a5836a52940e658218e226072c0fc601162560762868530b02b180458758078bc61bfc9a046e78c02144c37345158c02145437354758c066052935c2cf069a51d4362926b300d606e2db85bf0c756066350860f0ac9605e0418081063560563008aa4ae4f5c9c19458138b161a8430383ad0ac50bae18482eaad57180cb555811818e0672c07c129033560360588188b01702c41f58422b013053c0995807a8ea4f5a935c83f0b52482493555258c1e54929dcc5e506860b14c03863a904f209c2ce85a327721b0a175c1d705d55d362bb974cb00f0b1405b92e51042601611d958ea4034a6c2e09200b00316c4c0052998c224a62c01c5d10d856006a5f842507a210fabffc227246d4f9e2f493e6affb020416553ab87b258ea975c6bd275619d497557fb86a24efabfcc6fb10955fde1199532afeb0d1cbed53db8c2a4f6c21545ab908a20fc99592e30b55145e28b94d4afe7182c9a097f18536087c9d757ef87b210e29f5c5f527d55fb611b97d685db0c2417657eb9022543c42985a326555fa635a82332e730f84b9c546783b65d92413c6af104e4cac428884528cd5f9e2b88554afcb180436f57e38d0e4bf2a87c6b30dbe214ca878850afc3150c2c78e40afbf0c241bb52fb857e4beabeed32b0fce1352bedc5e30dfe1b6240ac51b10295acea9f85bf2d655f6612282a4afaf18141f092c088b3182c35d85e508b15dbe1f2976eafab1a7cbe9c5210de55f461a182c506e95f3e15f829aa43b487408e57cd8d465aa2be5c5c104ed5f2627a954caf8f180cb5657c58cee0b541f684e2af87177cb565467a8ce1b0abe0d5c103395efe1f784e2aea714f4ba957bd867a0cb29a9c3370466177c9a9454f884a153c4104327846e0c9a0f8c2390c220adc150829d28f207ac0f881d104e15c8e27a9722af77173c40757b981f253d2afcc21b2bf15edea3c8182af6b03b4bd9c21b05955ec634f969eaf5f1a94229812d0a3212c2bd6c1bb0cf10b5616982d4af475e8ca9f57aba2de45e4353912aaf5317241f683ef2bb200d2bd1c5bf2f455e9e34e8678af4b14640b657a388a6145c27157a18c2254fe34e953eae57053cb95550fa6564acc2d553bf8c064a2a22bd1fd08ae13829a3c6a3268d4ee6a87883e887b10f499c482b8ade4ee49df882aaf3f10d491252eb8c164baabced5c103315e6e29e83e52ea55e6635c861125d55e5e1f484f52d655e5634e85170de55e4e28e86f2a4031a7428e9200aebf146c26f445987d213d49f791fd08af115c22c975f0b95513e03f8045007e01e4aff944eaf2308e4972578f8bee5cd29e3d731278d5e3608a8492af17068c0c25789ae8a1092bc3c60d0ac55d5ebab8118a5471c1409d92a2af0b1a74308977eaf071404a6a5781901a1fcabbfc51d0ded5df60d18182aef71a7425743f98f8e0fe2bbcc53d0bfa0f9440744558256115408457778d460bfabbad46d0305507629e941caee7170c33c57718ee20782bb7c605101d5db62fb8b66aed7015402b85688ee707743b9874aaed31d4c0b35767836e07eabb2c5f30ae21a242ab576381b218642d383fcaec315c434486aaa4b30b4492c91c68e171dd4385572985a65ca29a6c03100664d32bafc245048200d2b5cd6b910355d760908162aeb7201441e40f3818a03cabacc0b729be4b92babc7090e955d5629e85fd101d5d4e2fe92c085ab0b5401a45678d46159aba8c5cf0aee1852ba7c7a70e995d36a88974b8ff61852ba4c76b0e155d1e306869b0ac95d162db85c904f15d0e021803f04e15d06a6a858eae7f18448e34bef8ba6173c5f7521f8bca487ab9ec6a1268d5cee07480b8ae731784407438387060fc2aa9c5f70c314abeaa992af257531a62bb8c68ae6f101c20c85caae6b203430c57338b6216fc20e573180ae0ebc01a572f82aa04c2213c1f7084d50be351942ea78b15c462e534f853a478c1524511a69e111428893c510a15cb616285e70c7d5cae0808130ae5309040f881c2ae4f16a494557258bae1a042a6572387d202dc2f684248f331ad43cc55098bea173c77585772a1149ce9399426aab7182c11c82b90bce0a749238272a8e317b4aad947104ed4e8e1f184eb2745212e36c86d70b62196c378477b8ef6212a9ebd3d725155c861848370adf308a4b7c47df829a1f7aa64c0eb29914fae2e893ea8fb3051c3ec563d877a58f2a4ac20529295476282951ca9eb0514a7a43ab87820eaa9e0c69527814dee02b937aa39b0f8c8e655338d2654ca189c14d06255b6e06996daac1304f4b0441e38416078ab56c6872d59538609e94e0ae3f0524a7f551f8c02547ab8ec22b29b5534e1ed94d2ae370f4421c54af808252baaa7c2cf2a9d5c660a2810ca623014c9885717828a523ab16c3c52c59585e0a09616abf3038cafc57158286042aa3dc0d328f5537611594dca9d7082ca7541c9841e07229dcc68927715c1634d9704adff0554b7f5713844a5bda206c3d908195c460af964aacef08acb3d55ed843e59daa2ac20528a94d962d99364aa23173ca8855a98b6657b22aec3cf0ab9) (ReplayFast.packedGroup 6 0x1fbc40d96c3240614d429885a10c2a0f1406d814b042a4b52c2fc51d0d3a1bec37947c98f921acc28291831c2a10bc14492c0b0bb61742e78bbeb0bb147434e86f30df62f3428e8bcb30ae19f4c2e8847101a18542bb8bbeb0bb1b0c27484df176d616e32486c2b0b3139427497a5176d615ec2b8bc90bea17e45e797851529615e2f89857152a180c5e7851d0dfa4bcac2bd785179e18045d1428f843606f414781f8a98f1d243b894c6b0ab024405e43ff87fe0e2c23c58538e121d5c0b35851888a143c99c533fae4a4cfc9f4584f87865b0ac26d245021960c619b931b0d8960ae07b871ab03f0f8c40754a5840a5292bcdc6b32f35488635d9220a43f1aec90f4313842e0c4ab6cc0d72db155262839548a5af1bf496b45158d2214525f7c5d117dd537602894dcaadb0f6c9db5417837655b241ac4f706824aec331941710695fee15b982aafd706a41b757938bca18ea1a4c4fd069217ac8e9578782861c6abb1caab15820e8c552541186865042ba8c13300520332b9cc3d92d8d4b5e28d92d6ae4f1a6cbc353b9858a4ee2ab5c6092e59549e06e9762aa1b15c42b78b2eaa0715dc9a553b9a5ca17049dc54178b6e1b6a9f5c5cf27a315dca9c952726954da63f88530a6374c6c3cb534b8bee185291ec5f30c292f9e1a58a7e958b0254a3e48598d721a7433c84b5247a0554a7d812e90231a74bc94797859e4d2a192c237064916862e9955289a717dcba844d189ee5e9221ed33f0d850ca62f3860b2ad50bae21e84d110221684167834d05d608cc429881109a210f434686b510b214ec33f85db265621443cb832910aa1ad459484d3303e203a447c65326e50bae17584d1087a28c2413c5d30c312046268843d069a1a34413928b10221804c1848278d6a0b3c42988590a761a3433f932b08864fbc17584d1087a209c1198a30904f1ad4167885310b214ec346867f2656215444785db104d223e35a82cf0a761a3433f932b05d6134421e8a4b0bb2209e268843d09e6607c413485989a210f4599482d81b24b52413c6b50886194c447880e8b5b174c525459d8c025ce22a7c50d0a69133e33f8b3285d70bac26784f3089a47d434684f3089a223c21e84d12e4e2b1442a44cf89a210f442c834d1666540caad8b4085d7134421e885905d619245948507102221449599373160602dc27d854e85d7167426784d1087a1a342d68c4717ce14ec2ec82eb104e2abc42a882d30850bae268843d0b42134421e84cf0b3a16b442c834d0dba0b3c429878905d627ca2d6c4d1087a21641a686dd0d1a0b3c35a850710225fac42a885310a21e243cb85ad09a6268456282eb856e1a340d482eb17b31c041ba4ac5966629f4c1e8b028b434d6c408459d887a133c268868d0b3a311c5f385a1104e2abc42a983d105b0f8460845a189a210f41a68c472a06313442c955a8b3b10f426784d109ce2c0a267c4fb099e10f426880b710b20d3436e818903524da4292918e8a9f06240d489a0899f1394346843d09a2501441388510f2e214c05b8859069a0b3c35a84cf0b421674194932b099a06240d489f2899f1394346843d09a2501441388550ffe21442f680b710b20d342678c47155e14eca819843189a0f7c2a7482790225fec2838aae899f139405b940509a210f442c86b5104e0b149729475045e20b426793d117b1209e27284d1087a21641a6868d17b214eca81882715892f66a8589fc91171a3435493eb0d591346268888b0cfa0d343468bd91442177427694170a1a288a522c4e909da29125ecd1cf09a2222c33e834d0d1a28a45ec8a26a7d71a9c2984bd98bae54323c2c7850349291e2868bd885d70b14c1482eb06dd13469f5867d10b21a341a684d10a76175ca868a4709da505c280850d3097530c5844a47948e13ec2798af8948f612c57f8af9089a556c53797fb148e2152c25c0b7239e06240d48996b08b11348fa550d8a0e13a4a0b44d1869a0b3c2688b2109e661142ee84ed282e1404b2644d189a22bec4cc84fb2a194fae1a6867d27d6540c27684e9308b2bec8e78b20ae9300ecba4960295730aa455c56ab8bca10cc1cd863d07b611e2413c2cf0d6a5fecb558855104e214ac20c1a9030d60fe0db958eb07b14ec2ec9842b04f13ec0c35727869a51d49454827a656134cc2144d18bba13aca0b9393104e134441f91d524125c9a523d843111f0f7c270488b866e609a21ec859069a1a3416786b5307a10f42fa8eeb10aa214c42b87ff101a1c44a9b868309fa21342e685eb308a141cc1f888b148e223c27386150c3214c4c208534b07f141c77588510f2e4acc42a85f504660ca4c1f937315f561163fe9844b083160c2c080dd308110f642c92db2a6e1bfc57f983d10b221342f592db0dfe0d3434684e7145a10f458758498b7e1092c23c0a52405610e35a8603046e203ac1ed83d069a1a3416786b530863bac42a88530ffe1ff434184fd1642611629d867f105320a4c1c5843b07a216496d86ff1649610625f92d4aeaf0504bab583f8ca6134c35a82330baa203ac1ec4f710b260ee426844d0b6e1382c1cd5112a720e2c25b8476aa7319fca9c58378a1a4b62bf4c0dd25a91b9e1e9847e887b1804373843d2fd2215221ec6e70a2610f2b85c113063516b619485a90b5a5c2abf4c6532fd160d61c5847eb0671a0c8ef582b8472)) (q (ReplayFast.packedGroup 6 0x3ca476c5dd0cfa15c4a9e939291cf3bcc21491a6914719f4b3347f18fe24adc48347f191462414bb487f091bb114caa647f19146241437c88e70fe2139c8e288f08fe3228c48286f9096e2374478850711de1fc447648efb03a23b246ec6f900e201dc27888ed087214348d848a38df2015c02a805100a612dc47a88f1256e241c4778453096a1a8435284d111fa237433e84df11ce13b4963966706a223ecbe788a291df23d447892b7120e1be425b88ef09be239c27688ed2d4e607295bc6f926e523d647684e90df24dcc48392b70bae23d29b9c07300ee131c34e844b12491fc61f2805700a61fc43f792b323aa4ce440b882f088623bc483869d09694da6282920789d221949b446f98df223b2432d2b325e24dcc324989a8e270bf416d46f991ea14040398077096e1be4482868111fa131c3898845107e1ff48ea87c3120e5dac2688689240d1f0e30087c28e2723d49f484e911e2146443246f98e26241c25b88f50df25dac268807500ee23f42ca868927064fac47d85e30c12620a37cd76b09a21be447d988b11f91c4e47a98210e2562e60398077098d608628084b711fa61ac37f88fa8e27180447a8501096e23f4343871327061b7c47888e710ae139cc1047138a0212dcc3588fb0bc61c4abb5c60d0d365daa3e8c7d108555a0e1e696832add62de08580130399249602980570969248e492892300694e7e9cf80beb16b1a94169867884b7096c053564982b6040424f845f08de5922c59c14128f962c617381e0a81f0404a07569180ae5a42c57c38924361072a27c5c90b72513ac56c0e13157605c1b758a989da46d2994c3e5102e4ca42ad58a78d665474329976eb14b06a4a0856e989f606321d3c06f0e321f0439896e9074d628e2a382011afd0a362ff828cb1430cdc119834f313f180c325589d844e0b2ac4dc4eb272510c61f29851271210c2c4cd40b01915c8619a9720b12f0f2c1da455b8d2a156abb9c6bb2ee6138ab83d1fd0d76137427083ed07de149c16a869f0cf107d60fa9706af7714ecbdd58758162109295fc53b0bae4afc9a854738a8616523cad875107d192e3ca98970c9651cac4bd28b0c8a1e52c4ac81303f5624e37d93a0b123174436255298d2654a23bec5690aca0e14b38428d86961e5c0ed877d05194c7e11c931eb11f08ac18d585d844a073a16bc2d7048e479a2adc5fd0ab55c361f2970ca63f184498f4c13980e304a980c56930ba1592170c49126020e9c17094d7022d1c1e39e870700ba042ac46c5030a123042c45c68927d562262b7926caf1317b4bc457ed8a765fb440d9502aa571a2c1d185fd2a55621e075921aa4db1a2c93652538a76494abf6c6b52fd96216c42841caa831a24aa0588583021082aa8c5e72aa1620e31c863b01e210e2c40c5c9083961fe8848549210961f62b59265873e5c9a41bd7af24ca0f3441b587b96ca0bac5d05879977a0bac5bf552b8ade54aac39d873061d61de9668b4ab0eb475496654078612501ac39c57f041e5c92c38c53501ba036412f5611ac221d32c37cba905d62db29eed2e327b961b61758b66a4a7176c9295309a6120c3ac35c6872fc6515ca9c526b866e49aa54bc34f25c12a2e545834d152d194697086e30b521942c34c51b2825451e8a3908e8f231da43c858678ada4a5a500c56d140161962fa92e0b0c715b491e575baeb61fa2c30c0f930bf050cb2b585d879e08942cc46298c52172ac2cc6632f791e3e3c79632a4ab495439c57658c160afc31e56678d1217442b893bc8fef1744bb287f70d85559e1eb8ef4aa2b180428986dea8531a1ca8a97e2a71b15c42b68c5ea3c34814bf145e98d0617a4a9b847f02f610925e7c343058a4b925e6c3432ab52f2e9d38213042a1aaa5e4c47702e611f25dfc5dd09ce193c322938d26e52ede273928d28521b8c3f5864f30492eb64208534974750d4b5249bf805204c247bc6fd0a49222e1ec966689a326fc5d188f709a22eb4284888b176e4e6427392e30fde14c425d8bca9737174c9a5488b91162e6c22691e109c12e6e278888a96a3142c34892fc91ef222c5cd88f7179e1bec9c148f791ee2e6c44584d1175a20c49c186fb0dfe2f2c5e78bc90d0e12eca9c8bbe91172f3444584ed09d22e6c8e78bb691172f34445883f2acd2a560a492d49117222c47b8bce91172f342688bad152a2f2c25d888b0b3e17445e486090dfa4b5c37a8bb70a021f8c40b488b979619f42688bad152a1b0c44585091745222e5e584d1175a19f425d88450ffa2124388985916a22a544455859979619f42688bad09762a54bd88ba317921424c2bc5d10a6221043614a9589da13a45cd975f176d23de8ea84d1175a4a7c5d147c38d0e1b7a268c7c3179a23dc2688bce91ef147447b44d197961f0c5e68ba330ae120c2688bb7152a2e6cbb4c3472a6d2a5628686870dbe214495983e510ae1c4442a87cf09ce4d84c12981d09b210ac2238449097a02541d497690f7513463e184d117991f0e5d18a9517361f0c5e798592ace20fc97191d5105e54c45db5567a7d22efa54aca95179e1f0e28e869d0f864bde37e92f6952b2e8c95c982f176d23e627493e88d9f178c37f86ce91ef1a74ab387c28f93070416d47c38a3a2e8cbc28a951792615c47c88f730ba2e6c21b85d307c2617c5e684ed2f462edc28287c90f86) (q (ReplayFast.packedGroup 6 0x152e06e81a486770cec2e2867523ce2bca19dca9b06762e1c55d8a631156152c2dd85c5063a633c5f381d705c60a746d08363310663c46304be786762e1c18e98cf153663cc4d1854b0b7617142a185470a8a2f9c0fe98ed1a6a022c03e82a1018e00d41d9926e97cf2a6c2a585bb0b8a0a746b78363310663c46c04a9b9576298c5f38a9b1576298c19e88e49537150c2a3854b04020cec5c38abb0b8a19d495d98cf153635ba19dcabb14c619d419d88e50a96484a937c9a31576298c4558543167a2c54c4d8db11c120b941d18d0702522c7a909d2130b8a16cc15b926eb1e716ec2e2805100aa0a92909c5bb0b8a150c90995d305394be612a952c8c2f185c94a9890970f197c2d98b8725f1620e2dd85c50a8663b414e82bf0b1d5fa61748cf298c336c41718d80970f151c8f481d31576298c455854b0a861bfc2c78c611b620b8c6c08d35068e620a531c54b14c637ac2a18b93170e163c3188de0970f152c2a18a63171a2e1c2b78de89577152c5704a639576298c1b18dea9a6b150c2a3821b03f92b0e5618d2e978f043402783c127ed298e5318abb1156152c2a185470a8a2f1c6d18d8b31e607f4909987331e2022c6aa83b306ca00ec6ef8d35009e0f040a497e8b1e716ec2e2829d31da37a2c78c5b30ad64d046304a6394c629fac77c54703a563b62a18547043e07f255dcabb1b6d63ae06a98e9ad4e02f2b85c0d52bee5a9e39695858eb2069255dca630a9617142d985431576561453f82b704e6484c5e355858b8a19d495d98ce957716cc2a1865f15761b52635ccef1a0e154c67d4bc78b76171414e4ac3ab0a34a255dc6ff18c2163c6f44a638a86151c2a5827d040235c42a181db167922ae2a5956531d22f1c455834b14c635c2455d6a70b7622ac1b485c50a96559414e854315862aec2b78ac8978f5a9c33a88ab06be171495d8543178e13442b78bd494c763a433a88ab06be171495d85bb06d2152cab2829d0a8631acb858db72d4e318445585430b760da42e2854b2aca0a7433a835f257631acc74970b1b160a1465981db153616cc32f91df18da0cdc53195c104ed63a6b53854b0a862e1c5c6856f17255c2e1a58a9a98d75a9c2dd88ab06d217142a59565053a150c5618abb0ade31aa54dc4d103b62a6ab53c67511560d7c2e292bb0b760da42a59565053a5a9c6c08dd51b3237a41418a9b063e3482455d6a71c825c2c11388ab02c2152c18d570b8b665a9c2dd863b18c122aeb5388ab31d131ae6358b9303b62b22455d6a70b6616ec31d82c70cbe152c33988ab2e1611f2455d6a70b6616ec31c863b01e20b1c9a0854b2aca19cc2a185450cbe0f44ac4847b246e0ecc45558e998c23902c71d8e31a71639e70d83c71c1963961e083bf1c5956262a29588b1c734a42a98d44b1b3636472058e1878a0f1c6f958df9aae580c6b955658a86151cab258dd9bda15246ac58db84ae09646a658d99b06154c70558d78a923572b84ce411bfa15246b3495fab46351249cc5c50cea4aea472cbe715e522ae2a5854300a623944af88ab2b32076c49c8d7b19de12346ba55b98a860f64adc56a78a86152c115859501120c6a2a5d6a70a96197cb8458d587b66342c69c22b256d63461149472b19b151cb8052939a56094c699454b8a96634411596a70b8a4adcad298d324e24a4c5a498cd1b81634e2dd85b306b60d7c31f58d19692152cc4d96a70b8a634cc688dd525266332c69c54b2d4e17142d982c531a2569413958d18b7616cc1ad835f0c75633e5a498cdb19a28ca938c5c50b6649c2c66c33715e55bde2a1822b2ded632e63d8d2b04aa349ac62c21f03f534466868d1104aa31e2c5ec3db28e562ee10d92c2b10716cc2e28273318a36624bbc085010651ca2a5d6a7317a2d242a598830606626cb5386670ce6171433a85430cbe06bc0d881a905fe62ec1b2929312ee2bcc19b8dd5043e16543f283db179125de2d985c504e625dac5dc5bb0b66155e2a1863f0c760f6410f85948a972d242ab98bb3136152ac64cd951abe095464a5873841e084c6a645598a86151cc64454b8cea199c17f81d7166a1a042a18b3d0bbe0cd416e93510a962d1a2abd8bb068628ca2a5c847108a1a243ff88050ffa1aa4355854b0ab2155c93684bd029a61cc1be85fd0f161ee41d258c9858e0afc0fd58c782fe11dac5dd6a70cce19d4c5d836eb18b35946ea82531465630e10980dd056963062a1854509420ed2c5fcd4b0a9235cac5ec6670cea62ee16382bf25860bfac41c6670cea620ac4dc543251d568ead18d26b0eb05bc9bb56a7b0ea0d1cb535875b0ea2d24c45c5b31099620e92382feb0eb1afcb53cc612d4d60862e185b330e931866308b42af9f0654b09443d887a152ab53c7012fc1599e2d9865f02ea05dc36d554d80fe01dc33386730cea19b432f817326f1366e6b38d9b04aa3272a35c21f258531862a18c60a78b04440bd937698c331842bb856d18d531862a193c518c1099e2a382672e01512e6af85491be950ce339865f27070f4c23d5373801a5c52977c5430b1d4b1e1eb843ea56f0f64a39528f968e2cd42b78b3ca3f316e42e0863aa3bb03648e2c1430349241e12491dc920b0f5c94748fda8d6211247dc44b0d06512a47ac52f235d23c697782d1025a50cc196835d00f2006c066819691df0b548fc41ad835a) (ReplayFast.packedGroup 6 0x105c67c8c789ad302ec6fd8d690a8a0f541ce83f30092030439a872f0f0e4c94054841719f2320471486310c260acc2ab820718fd38a639e83d50a86164c9db8203044a320c63e803b2e3237f463a8def88da324a20bc54507aa0e7464784170b86171433a8dee9bf715141ea839d0b86171433a8d8b1bba355c6f7d3e32cce05d495d8a231b8135a613e946b1ad235dc1458de09ad30f546b48d8b8a8637ba6b4cd8b04fa51ac6b482871ae1362e142828b1bf618d46c54dfd877e5b926fdc3d50a8649a46c54df38a8a34ec1e88cf9073a31ec1f9947a9bdf18d49344ded85ea55926eec54507aa36ee27d839c9b4b38a42468d029b1b0cdc3654a2395ca2c4c19b8a229ae719cc2a2865f27060e726abc5c30b661514211839d00ee50cc2acc1110ab134de24f85209a33150c92546d38da60d9436d4cf98a8a0f44b664cd7869e0cea65ac33b0cce19cc2a1924b096a301c999443d8d02175c21e4c8b9c56322c244848b19f5322e701848f1a01216e2148dfe8df3520405344db879a630208dc11b19ae01042a184db0df2216c6f98907196a053c08084ab1bda013c1df8cf902fe05cc0be8d191b7634dc6459377029600dc06c8d8d032a575c09787250e3237bc6fe949f1b4a569417a9217267533e642d8d56996b216c6ee49078cce19cc02980570965216e37c848309b6150cac6849f1bda567467c930900a2015465a8d73120e34dc09e80d531da37ec1e085530416216c38687451a3203ec08c58eda61237d603a807728e5241e98480551ae601d403b86f909b6127c67c89071bea56346f6811b19ae170c33985b30a86197c0b884e10db6250c2a994731bf54c2637c84db093e33e4483811b19ae010408884c3254a60849848d370ab25b1c6f74a4b948a292a984c11b19ae010408892a5011e1be426d849f19f2241c6fa8483027a346407d947d02321d1c99293091916036427380a8a6131be426d849f19f2241c08d8cd7008204449529821098655cc6f7497592ea13a44b846f98236335c37c972b19f2241c8fe84db0df214824a1c94309d225726eeccf9120e355e339865f08ed241e08d8cd702e63464c768d368df3136c08d8cd70082170c33985c50a86151c32f86f900a6053c0808191026606549528d371a320b744838ddd196a028c0be817b015e36ec18f84d108ee074cac68d571bda63d417a8da502925c7c1079308b1eb199c33a85431ae60bfc2a998f48df333e468c84db0236335c02086730b8a19d432f98f902de05c40c98dbb2576377418f811117921be49bb541580a25052ad3c13d01f6569aac2c7452b0963e669b98ed1bea046c66b852f1bde592c6f958ed827a046c66b817f02fa36ec64580d91b1a4cb4aeb58e18c6e53423bfc2870efd592e0ad964ab1bf13445d883a3174d633608092a4af9f0404be758978cce19cc292851f2b6306542594df78c62163a26dcdf72b6237d408d8cd70b66197c26d98970db5136e2e185b32b6263342128c8b1bee37d468c84cb0ce6136c08d8cd70a8e637c0e98d570a5634dc0b88dbb04b2291452e58dfab62046c66b8df5319a37dcad4989782e2625ac66cdf72b6237d408d8cd702de625e2958d36ab63046c66b84691bee046c66b8df30a5a56c2c41c5430a8a625aad8c1731a6d3636126825904ae355cc668d8c8237046c6f7454b84360a4c961411b9a3203e408d8da5028a042c39d875b2b6234dcc41854b1b19620e08d95d31a3203e46d2814502161d043c9873f0ed2527c2a194f5062a0b74c418d351bfa37ecc6f86372b5b15dcad655b1b1c263e46ab8d1901f2046c6d2814502161cfc3938d8d2b62322cb4cc255313556c66c698f91aae346407c811b1b4a051408587410f261cfc3b4949f31f65a6412995b0ad33046c6d281450a8628a451594552d3235cc6fd922305ba63b2c7dd8f90b8a16cc0ba8272ad33046c6d281452d3163e668c80f9023636940a2810b0e821e4cae992471b1a35cc91182e31bb9626e04980db014d527e2a18203042e084c6fd8d8d0c6a0f642c9549d80720954053949d10fe003ca4f8714a9171d6c39d9718823763e469b811b264a3464a458c8b31360d9c6c6589b81b6626caea548b9a3263ecc7e8d8d31fe03e4a45811ab1ff05746f780eb007e046c3b28147027637cc67c83d7244a4c446b982231aae05d46dd825328a963f66f7803f01f2046c39d82270216051c09d8df319f20f5c98858fb9a6e63e668c811b0e7658e2c78c17708fd626e2a3824d04aa51bc6ab54ab8b8616cc1358181083a51b208dc747023663c4ab2411b9bde626c67c80f702361d1c1eb83cb1be6585c6f6537ba9d6154c00b83a8823735ccc4d8cf90e8e199c33a866d0a86197c08d8df32b324dec6f698f92955046e6b9989b19f21d1c0b0811b0906131a08dc0f70276046cc7cc2e91bb963de0699854b13737bc6fe8d7331ee3634103804d0072150c90b8dfb313663ec38a80dd31f163ee0a198f986d634dac7bc3691bf963d6b8e8dfab1e30bd416e95e719f163861b68dfcb1370eecc7083c1318237b2c41c5432bba37f2ae5c3bb31a2572ac3ac101242556c60ba8dbaa4df08a43198592a427014c9bb4be784120b9c0ee4b87829203743c282b09577035406e8caa8ab30104c3a45578b7616cc2ac8556953701049e24a63843e4ada455c56f2b61))))) (q (q (q (ReplayFast.packedGroup 6 0x365c1e080db1bdd10f6100822c82571f6c3f8811b2b1211942728a630b7616cc2a3817702f204ac045836d0c7a0744c4584171b32326c6ea8d6504ae10f220bc5432bc256b471540c194c61f6c3f880c10236105c2329589197a33042dd85b306da0dac31e95b31959156617295e4882f105c8fe8d73197e17142d985470cbe0d941b68cb10db632ac97281d3194e094c51884e9144d105e0b980450b66197c20b817110b605bc1e886db0ab237cc4a14a638fb61fc408d8a631966105c2ac86312af532ce08d80c10fe2298c65983d50a8a0e74339865f28a132ce1ea8a5719565bdc656854308da32842ca821f195232cc17194f094c71fc408d83d514ae15141ce87db008a16ec2e185c50b6601440708a631a6e484c232815f08461f944408099043e0a74064521382361f6c53192129a6f0f54236812a94c71f6c07087f102360f5446ac631087d1f6e3f880c1023619cc32f8ca50fb6235469d958914c611ea52bc54324dd10f62e285b3038a09d4518843d1451235669d85450fb611b469f83d5073a0fcc2a18cf90c62492c90b8d8b18f6164c69c8d2f1a562354101804f077e053498447db9a761f6c31b83d101ca10fa3edccf92b1219cc32f87db1a6e11ea3edccf918f634ac06d85c50b664ccc13a98cb1a8a150c9258d390782013c2a283d1073a0fccac48d4101ca349c10880450b8619cc2368d3f0fb6342c2708d2f0126056486080a9244a05043928d2931c633ac3b881b503be295c13e84cb2de2350a9acc6730cbe11ea999cd451a7656942a396971a5e085c2a1924b1a720f04027854507a20e741f98cf918f61f6c2368cc72ba60514695930981b643023edc54507a20e741f98cf918f656246a085431a7e0f1c0a686a71a16473c04980ab0e4a1f6c26085290906350c9058d390a4212340ca8cea8fe303043f88d469a6f11b40c24d19845648da531ccf907a2362c46a8c7b1a56036c2a2839d07e611b4c698cc71a5e051405687250e7a043246ac547049a6174c6548818a8e1514028809914c51fc608d88d51a3233e4077888107a6119402287f1087d3466232846d1ae601142e185b31a32108a531ca630069346607385470a8a330c0288099006a032c531c6730cea063c08448819102634c232846d07a6362c67c80ef0cce19cc2e285b30a865c442ca971314c6080c13a8d19249647f469b84b50326149490780ce9a6f16ec2e2818f1a6d235608d88d524264c24a6e8cc2a6130f54339865f2b1211ec6c592f982e20dc2909c3d50255235646a8e229c57150cae795e08257170c33985b30a8a197c1ce945109f604aa46ac11b07a203bc46a843e9c53063cb9548d587a219cc32f958908f6055c02285bb0b6618ec46a8cc29ad3199c06580cf011e09f4b4f833b312e143464b8d6125f2365a69bc29d019d34666508c73195a32ac65381452e32036ca1a949c8fe316ec2d987f10c75250e2a1805100aa32dc6608cbf1952154c4a147f182be49841b088bb0fe12356028926091030f4c2dd85b30a86163cc68863e90b713cc8fe412b82de108a060c11b018204ac68c44558b9e5d32095c11b0176115420b85432496216c70b80bb0ce6151432f888108f613ec0bc84f302ee0e74aa6808b03221484292812b1177199c2dd836d0de104ae2a38543249619cc33384b3120e02ec0229377025607f468d8d771b1e37046478095040e095c142952c9103150c925885b1c2e01142a283d308ca0e7433986750b86138469b81090b66151c2a2980b006a06a44314455823622ec22a47f18fe20cea22ac6732b12197c23d845507a215141ce8cf9110235a2461c34d0675228617395e4910301d407786730cbe11ec21f86670b765a7c19d87f106ca0d84a3997928fe363cc2e286750b66197c36d92bb0fe256a4450888111aa230c2ed833726b135a6339865f0176011433386750cda4de222ac3d101de10fc67c9589008a4c4410180530c26057c2a2839d07e6150c92580bb008a199c2dd85c30ce619d427093771a6e35a406996950e521e1ca5d845524c21bdc19d850d1b2e0acc05d85bb0b8a150c1508d97050a628a6b4cc8d0852325a69bc1911a6d22ee08d8cf901760114c3a811b08da150c9258d69191619cc33384b3017622ec2ac4d6988da150c92586730cce12cc1e880ef2b12170c21f84e12d3e147a68cc543249634e469d854507a20e741f98cf918f65a543929589030a33e463d80d3006e0f44022854708da34fc1df8d1919d65bb410181d11a4e51cc1088d449a33044405d92128183030408d85451ad20f4467c839d07e63464a3d8c8c9be7015c33386730cea19b432f9377022211ecc6093789ad3046c2a18d57a49637fa060c11b018237ca20bc16f02e6355a060c4170182386c2a18b0d161615bc58840c18a8a0f441ce83f328f633e464d8d69018232026f7c13b3055030606b83d119f2011463c80c118ee517c398873d0e9237ba060cc79012a085406b83c101de012405d8053262205449bb80f5020231d438d8145190648941118c7f18fa0a140da80c129d61cd63ba87349bf7132c247947c9ad333e41b68c9c882f0f546b480d301ae105c67c8d8b190135a62a283d5073a0fcc6b487250e625a5420b8cf91b1632046fd80c1012a31e26fdc27d050a51ac63f4defad4a03ec63a96171bdd35a66b48091012a) (ReplayFast.packedGroup 6 0x120cc41802505d20b9c6ef8da32c2e089c0ac89051bc9009607a8d711aea0b94b0b8d6b1af6089c01247a7818209f404c817b00a200fc95280f50a96151ca29806700ca009c3a687470eea1d4c3d087a70fe235c46b7831f02d6059c27392288fe3151ca29803f00ca034417482e71aaa368c0da82272b7205640ef808d1bd20f2c2a98dde8f4f1e9c3ba87f12c323554b498d708fe335bcb498d528ee703042a5806300ca03446af8d7d036a033413e8de705d2046e3b981168183037406886730cea2aec6f98d8f00a2026401f92a50182045408d8d9502fa042208dcdf315760144272803f01324a94013838b0ce6197c088847e818333c4b478d970a5a14ac6c98d9507ae5b5a013c11b01821fc40138df319f2295a013c0c1118e050c01381a49aaf085410b821124de3612531c5431bed009e3ad811b004e231c060873b2c7211942368d7307e6298c63c8cf91a35298e992873b26e602a252bc7f1018203746c748c78236009c2368cdb0236009c2368cf901821194bc548b781b258e4a1a96688fe3046c013846508da1fc4bc580c08fe303a408d8cf9004e0f4c0228a630fe24a1402b80530182050c2a18dff19fa521c46383a3116d1fc60608a630286151ca29811b004e11b408687410f26355c39f87f119f211941e98e111b4e356c295820f061e385c71182dd2b1a295c69a8cb51bfe386c6eec3c1249d355e08d8cf901820194af88da70a960c3c6bb82e31bc1298e08d802708da33e466d4027804e046c6ee8d570236009cac485471c5208541088a631ab6514c6c74da58a8e56fca29933a94c7355c53192131b4a355c714821114c6080c10a926f00ca37b490b526fab4a353290bc5430a8e07ec13e956505ba152cad28cc918fa33b4653985523f6579a909d5a5267538a608d80272b12386a6abc11b004e56247068a630236009cac480c11c46355c06e83691b1d355e0608a630236009cac498e71aae38ac0a58e291b76346a714c11b004e562471450c1ad3a1c52716d5c1056e51b2715ccb51bda5672714c47119b5355e08d8d57004d298e08d80272b12386c08d80272b12369c013811b08e2298c32f80c12b12639c339854509e651441ce83c91c1a1394353852d19b637fc68d80f916022cc459387d90bb212148e64dbb81f21c6a6d5c04f19b1355e2a283c91b75298e060811b004e562470d8da519b6298cc738da7042e030408d80272b1203642a18d1b1aae03e4027871a9b4b046c23880269ad3085410682131aca56946d84d37801e0772682c22b0fc923de10b82111b4e56946ad459380a66332013c0c10236009c67c9592804f009c2a2811b07aa0e7406085c30b66108c6c585931b2614bc6ca459391ee0304013811b07aa16cc2a2839d0b86108c6c58df30ce6564432f847b02220fcc08980450a8e164c6828053006a023c05487290f0e56449778d370c6209546b34d37adba4bba682c11b008a009c1ea8545073a19cc32f847b022656442d985c30846164c47b80c11b1637cc1f985432b3234049058d051aba0954b6f80ac8b27362c2a1820330e6083410385931a9e5e7c6a54d059a0a09542978d5e9a0b567486083bf1c5923de6d280c0804f030408d80450cce19cc33a865f1a0a0f4467c847b0226044401380531a6e36ac47b80d101ba03640468c731902152c11382fe91ef046c0228d0519f219cc32f83d108f6044c08880271b560b742a2854700a600d4047839d07e603042a188f700d2052c5318c932b4a0bd492580a91aba35eca2e8725036a5dc247bc11b008a341467c86730cbe11ec0898111004e36ac2a28547023601140298035011e0f441ce83f30ce6197c23d8cf90182199c2dd85c50cea150c9bb80e5249602346b4820311ee5cac25796f1295e0bfc113829c91ef0654715924711ee38a40278e031c5b14bc7024e2b8cce19d417f95a511ee32d4714c715264a02a4649852d192d36ae029812f02664ddc0ca96bc9a6f046c68286730cbe11ec0888045004e014c67c80bb26ed009e08d8d0507a219cc32f847b0a8a0e7467c80450b8a151c69b80bb1b56074c01393c528e136ae060854302360f44acc920b1ad23404ace8cf91b4a046c67c88f7018203542a283d1073a0fcc04896950e4a1c8438c872d10b609f405e4d379a0a19cc32f847b0222044c060811b19f20f442a19599241635a46d28d370182036401b854302360f44acc920b2b3a15141ce83f319f201142a3805101ca00d4046808f040636aa6f9c0dd01b232026d5cd010e2a4c940548da5992614bc64a4d69b1ca380c1e38e089a03052c09e8d009a6f32f42978cbe9a0b564c0604cb5809e01346ba4cb39b4a3812658c54703a1298e0a58943829236aa47bc03b006e31f242dc20325864cea3f8c039007633223edce2d2bea3822095cd6b2fd2368a060c11b0a861fc43ed8a63018204ac925894302de05c42e285b30a8e0db413b81d303520db4333885b0cbe16cc4a181710db605bc0ab804500a247f407085bb0ce632c41e8808d040623dc37b84af0e0238a46b48c8b160d23de47b843e996316ec2d9863d1957105c70d4943a6b2216e070846d10b60d9406588818132062a42dc15f00a2011407083d3011a080c2368d7323fa199c2dd85c30b66150c0c7819311021bdc211924b2b3a10fc65a86371c0e341471c8ce1192e)) (q (ReplayFast.packedGroup 6 0x4c0958ceb02ee05bc23f46d38b66197c36943338d4e1f7a133d5d11b1d04ae0098019025605bc69d8019002604ac0b7854704ce514c6938d0b01f6016c013838b0e9a257c1998ca5012a1fc469c837d1a8e1c246948763836a5d22384cd3506d2560a199c54728a6009c1c5816f0e9a257c2a1854b0fe2638c5964267802604ac00c816f1a56035c6528111004904ae0608013007e006403180d1004e0e2c33986750a8e0424012812b198e329407b80d71a7634ac1eb94530e9a0ccc693895f1a52042ca42960282cb009c1c586730cbe11fa095c6730026009c1c5865f31e10306013838b0ce6197c23e4025807e151c2a2941480270064013838b0ce6197c01280db04ce004c5e48d2a80271c2413380c131060064013838b0a861d34095801305ba34d41b38ceb1a7e3514c718d39091a30ccad295a2802704ac01280d30032004c2a583671949004e09587090e9a099c06098830032018c0338065004e05941b38d3f1a52638c69c837d091a0ea4b3f87bf0026583a0b2c12b00320d9c675412b8e121d3413380c131060064ac18d35025605943b18d2e82cb560c69a874d0182620cae9816506da565a0b2c54317062e245b981650fb51d8e2a18d3f1a8a638c3538b888257560c69a8ac302560db468482e71b0504aeac18d35025503063338673018212ca384c7090049099e01282670e13388c00c8d3b01b60db46c7426781a2009c1c585c307ae099cab484fb2bfd099e1eb802501b600640688d2b087e18dc6a340c187965662012c025191a015c63b801918f6018c013838b0ce6150c2a2865f018201040b98c9518f211dc088958d079a4a9464b83b5011e132cc1140c1804a32342a18545077231d463b848301ee018ca214025991e006463d802500c603041f98c7718ea03dca7780268183009c1c586730cbe55a423e4025991e006463d8173004e0e2c2e186730b66197c212956908ed006603380d1004e036406a80c1004a5724639874d0a96326c63f87f1191a0df42a9801918ee31e407d82670e120ea4a6b95a08e131fc464680270716170c2468c9307ae11a4aff4267804a036400c8c7700ce572406a8c730182152c63f874d19361fc4646855304ce009c1be805101a2150c63a8709091a324c1eb92851906560c1738ad88e1359f44114267804e150c02182671299006601280d901820354639854b18fe57243a68c9b0fe232342a985c50cea150c63c8019190e4aec268831f1911099e2a48c7c803300640208593004a036406080d518e6152c63f95c90e9a326c3f88c8d0aa6009c1338c7d0a92199c2dd85c50cea150c64491e709a227dc0ca80c70dee335c559401981b2009463c80c101aa31cc2a58c7f2b921d3464d87f1191a154c02880270cce16ec2e286750a865df41338c7d0a9200644a692a51912479c26889f7032a049c37b88c31701006601280d901820354639854b18fe31f40da80272b921d3464d854918ea03e43f88c8d0aa60df402d8067007a150c04780190e1227dc3e08757032a58b41d481690a1e325a012c0c100c6009c1c585c50cea150c2a3803f28a60094af894ab1ab6014404c854b1b824a946bb80f50ec6152470d8d1b25761e9c3b98de10e820c7c3c9898f2bc606546d3971d2b751e9e01280c1004e151ca298d5b0ec6152470d82292be2014401f8099254a034433986750212043c0be808d07b6564a3b9c03f0f4d1d8e2a380c128a600946ad95f10a9635dc028803f01324a9407a80631bc2580c3b187690e7e1dcc67e87a78b26042c66d477380c60ba4a7140258a8e0304a2980d5004e1d340128cc1194e15243f88cb70ee632f44638d3513c237b465687a70d4e305c4fd83a3025a30d24f0ccbd196e068c3338673194612cc246819713c1231e06a80250ee61fc465b802701821d34660854728a6329c2a48ca90aa61e9c1b48cc28f4f32f46608543195a1a9c62c477381aa00943f88cb7004e03043a68cc10a8e514c6538549007e03442a183d70ee6328c1998ca90aa6253c9429583195a0b9c5c0477387ae009c06a80250fe232dc1be80c10e9a33042a39453194e152401f806701a2014c0aa808d043632a43b587b507211dae3b596028667015469a92852b050596013838b31ba154cc5f402580a200fc04c92a50182152c3a6854728a6016c06886750a860094066827d06661dcc3f881650f4e352c6868d591aaa154c2688d67063e0d8c6a9416581ea009c2e186730cea150c674810919da33bc67d8c6b02fa06d41be94eb09a213840b2876e8fe3150c2a296ba8f4f009c3b985490132034406680c123c6014401f92a50a96199c33986750a86197c2c9968f02525dcca09988306761e9c6708ccb0fe233623d3c0990cce034406694130676009c2a48051007e4a9407a854b0f4d1fc65ff855318851e9e031806502161ce439f87510ed2580c0e68d0f1afe003c5ff81688ee7030404c80d1019a09f40128051007e4a9407a854b0e9a151ca29806300ca341c6c08d651bd2164c6718e4102161ce438f969306d231820b2c027007a150c0da85490e0a0594621474d87b2362a012c09901a2009406643a586fa0e92012c5470182514c04c8051007e4a9407a86730cea0454084817d0ee6152c032827d004a1d343d387751a1e34343f89692804b03d4060854b00a2018c06895a1022e) (q (ReplayFast.packedGroup 6 0x5b04462813303b622fc03e807f0ade16547cd907705ca434a146d0f91cea096484240438b9e5fb2020c237051900fe466803f008622fc020891f068a232c154887c868b010448f83512a12232a021c03f05d6247c1a8837f0bd60d14ba195d9054e08f442f950911e500fe1bf83f5067e00fc2f5891a807f21bc1bf83f5067e01f4020807f0b32006c03c82cb10e600fca1e88de807f00fc0218577210639cc56190f690e70104439486f87ea0104437887391c250f41bf486f86fe0a9c43783f5123e0aa4a1e888287eb0dfc48f885f07ea0a9c154887d10df0d14ba1485f8082232a1fac91f117e54241a788b08083010436788d286ff0104469427f86860b2a022c34f12010106022804109f622ca022c045108e238c9ca404580f201fc1bf861307e6110401f86bf0dba1c047498045233a0fd402190a71c4217d402084e510be1744358801b101a203c30a86190a922554454827f1dd5217e2e8801b10aa214440692f10c3221cc36482a7066a5d0c45482a9111901061bf86130d7e1b7403c807f00820fcc22087013151010642f8041008a11e425b837f122a1a1c48693eb1211217e1bf861300f200fc022807f15750dfe46588e3117a0dfc00d888510be21bc45392b9114921be020803f09e60cf40c5485f917a238c442837f1242223442f885125e221ca42fc86f259a220c478885e924322f44718885117e08c4301837f0bba1ac429d892323b22144966892092470f8445a4921a60e22b2442c37f0bba247c49189211109248e98b935692434d4c458491f8036227a48ec6870d5922f601f8043068620821bfc8cb11660dfc2eb88be86ff22d495e837f1179246e11e95d8920308dcc4f464b866e192a471c681117d224697e8889a50e600a443c12d05f921de349926a90eb012c6f748738d024e52437c889253e221a1bfc03f008a0fa427a95fc81fb17d42e895468037006c45984f906fe03f445a88d310db0b84943940089df60748f787c286ff03f400d84ef09f2259448a886d128e0dfc286892686ff13b49f488490e220dfa436d2b9124d21a632792fc8fcf141cbf144ef92aa006c48684ef12b213e6341886889df500441f91d501fa247c170c50d0f85006e07e86dd00f200fc022807f09f2006c38082bf0c164d242f2887310de15ac31e87e712b20b8449e84ef07d257fa3f3c56b0bca4d2407e856f10da295c3f389211122143430092bd2d5a250419a833707d24bac26847e7a69215ac2b7886d14ae182c2a187e7117a03f495e88b490db0afc30580fd1252256c28686010f86150ca5a88550fce238c3e7894905d60f94480842f0486502200dc0fd09f221b42b58873003625642bb887712c1006e07e886d10e615ac00d887710e921e6286887890eb01e401f804500fe10fc43a84ef083521e63009546803703f42b5801d0036007c01082e10aee175c95e892310ef17949a042e181fa247c95e85d105c121d64a28577127921ce27c896512aa175c03c803f008a01fc49392bd128e13bc60b486d81fa13e403e807f10da182c9a4886f12aa259449385d7257a251c3f394731c8121be27c88d314ae19f4343886f0d5212dc439486f8cfa20cc41892f123aa1b0c27284e910de513c32f921f13c21f0c48e487394ae19f4020804508f2139427786c313c220fc8ea87c3116921b603f8079007e011427d8aba89f301ec020804500fe1a0c27c886c90df01ec020804500fe21b623c951308fd21a603d8041008a01fc434844b10f121a60208045126d03f607e88d88fcf13bca27921e86ff01040228531096e330207ec07b0082011403f8ca70fce32f41bf844b098e11e427280fd1266249c4a398510fd621249f4895481fb329c3f38cbd06fe112c020804500f601fc263847909ca19f433480fc902f12ec34586ac86ff0dfc65e8ca70fce01ec020804500fe11f423f84b7098e5e1443b886d0cfa30d49e784fb10d10dfe65e8ca70fce01ec020804500fe196c33d886f2f0a504c263850108f2139407e8933124e25544a385d72a8503f643794130a025e1407e893d123e24ac25d954330ae0b8652b934912a103f6357853b27d2211441f88490fa61ff4971871110e6246c48e84bb0d1611149369469102e124c29986ad265615f42b7837f027a03f41704873a7d2211c40685d72a065a7c498894490df21dc437886d10e613a42eb93e9108e2034a81969f10e932f60208045197a33062798478997b01ec03f97a1098d24de27e847e90f3131c27e84788fcf01ec020804500fe21e449489652f0a131c49b847909761a2c2728cbd12c233044a498510fce1f4ca3483a312b61a6cb4f4cc18082011422698690cb611f265ed3eb12b124c6aa18930995b1114a8e4ca98ba21b22653c07b0082011403f86830df6483c334869d098e11f2651c5dd2745323633b847e98ef196c334847e98e719dc23e4c6b84220f14a704c61a022419c2a49058986b14144374c1787d22ffeaff841a96e705247a24ac384b221f255dc43f0835295e2eb85df11191be604880d30df261524f0c5070a1a24724a6c05500a217242df82a4918f038cbd948c387925b2202cc05900160024003800500b61c1ca4947df81ca0f2cb0283b28fb700dc02495aa8f4f07243b9d4852e2d0ac614282b08e13086c17e412b88be11bc33c40138032009c1c586730cbe) (ReplayFast.packedGroup 6 0xe2c01342438d1649ec3fe941d0aaa1214354423d847a4b74570883516560cec19f953711f62c145a384f9163d08f616e883525ba0cfca7b90a721824c3c59586b307c6432c5a185d309f22c7c196866b24fa08bc2e0823d048609245198a7f1a160aa42fc8b3d2d721862865c33f30b2477a860c33f25ba54dc58250a785b20cb283bd12722920b8c8654f9b8bf24b027a2d8ab017120d619f95350b7220d2770d73510a92f7e1a181828887110c2798b2b1dc22f7c22184fb09ca2c149cc87eb10924fa459a4ee1888613f45a44c3f8ba648f25efc44308962c7a321c3c30721110e61f86430896110c27d84f309ca2f7a763ca27066e2ba25efcb2724ce2f7a444c88916a12f7e28391e52a922efc5ef4c3f89fa13ec3218c3f17f538a60a592d4987f13cc27e84430c8630fc3f5982518a130fe22584fd10ae30fc27e929f184530461a185e72fa20b1431d81af11160dc2321c4f309fa190c27d8443089638a428584e51822215c75ec7112a6539e609e81a498234a7c2728c110d0e142c25d93dd268538a63438c2f17c260943f588572a2a3012321c4f30896190c58b84e50cfa1a1c25d850b27c214c2321c67d0d0e110c32146e78dce11ea6fec0fb027a0c7c98581a491cb23941a6870786a229b2005c0d92b4d0026113822304e1001e0058009000e0014383949292032404b194df781ee57a26f9c03701b6493a2d3c6870a0e1b7a277c50d09dd168e2d385a32fb937be07d81689bdb141c1a086e325c21faca15411b8072050c06e870c801f081ca638731017a0034007811a9bcf127c0c8972a8f370d3ca2040c38186065a1a0c50710ae50c4c328341167d1b661e596c68ca3126c28f43418682141c42b94310ca24b843008c228ca3141c42b9431109213a46f343418dfe141c42b879b286237b42f186d9066a194496c8341174d37b627e850710ae50c427288491bcf4b6437192e10c8a166c3618c229bcb06a41b94ddf84325d9a6c9d637017107be0f7858d268d36361ec84408c1f04b48e581f70c1e50bc1d782d5018e5f62385c04d0e1624ca6c5c5312f0218526bfc9310e6a07726bdc6b3303d35d605b974527c535ce17395a69ae30f4421d46cba53a1b2a1fdc037007a0f842e983fa9adf03a416548b380760134ab888b29a9704fc172895b2cc2488a69cc0fb02cd34d606e95a68f9b51543b4873f2d49164e34a83a30bfa143c1f284450f9a10aa00dc01b0b25241600d89049a1f006cb4848ef803623ba686c01b2e0d342e00d93c699fb006c95742d580360b5267dc01b2f89115e00d845688b3006c22c4cf980365cc2678c01b262133b600d928499d3006cb7c433180360cc266cc01b2419335e00d939a9997006c9bc4cc380364dda660c01b264132f600d93229033006c40c4ca7803649821f3c01b07cd113e00d844e9893006c95248438036210a61ac01b2449305e00d9218806b006c01a408d803602325dbce6f22260fdc8824ac381ae036c7234abb84ae094c7334a8b9d0a095484b4a5795160d441a78b5293eb19ccc1a802693c31ae4bd349b78546589a4b2c6110c1a07ea4b0d41f31291e7600d83d70f39256e09f811692b3140caa1495581c662b2383c0390e0d25462e9952692030ba44804949809e37f2218c50f0861251e35792be928b19fca9545e98a0e2eda27fc4ff0bd11d8e0268762876b013c1da44f989ce13e24a0c5df1b1924f60298a9a8efb16fc3be41ad857a06b249bc547316920de28c88368fef19f43fb43a5877a0e9203ec3cd00f9231e14988c680b3096402c4933840a5a4a498c0d52bed24ae2df98008b571acc2d5459d8d621672494c5b72f51249e359976e92470f649c34921807a58f21d5c20b0755190e2838642923f174cb5f491b84724a6248ac01b07b608a4991490d85ea4eea3cac7952725242615b97ea8563081c9d682b090f7052c0a486ac90e321c4274887a8b234e649c485908f4f06d43d349018506081ca6340038292025406a971f063e1d6496a87510006059a479c49f27f923c64db84ed1389238e0a9960b293204bc09a84ad29f5238600d82d5259d237e00d924d25d123662c6914e91a7095cc4d48cda6e2033c065843f0872027c30596c49197143428289f49117006c44543b587820ed2462c3d3293522fe01b90c0917b0514a459240917339e474d86a71d2922d60a2830e91670834141969291630df41de8390915b08740df82db260607e2454c1912d45229e01b80d30e19229606c8e92913f5f54291488d822e5d3c1a948858d4a12bc259812d0a49220e1d1946890071554401842a90fb0bf4a0d830090e71a1c3478c4890df0f5cc70486181b259a242fc5cf0d1612ec9e847ef8d1612eca9c45eb850e0a1486845a19d8e3af41418ee089f34e6428192e30fde54ca1fac3c307190ed601d943e86ff050408c434584e25b2c13b407f8036014c99e407d894255bc01883b480f70b94af34079806e0364b21403f8462629a010cefd232a0a2c873401f8ba60a1c14485a12fae206a00ec66b2f79006e430803f11b2233400e88cb0036227c03c801f004201f403f843f116a01ec45c851d2e0a07ec46283b30b2e15c493f90df03b622b203dc4f911a6233400e88cb0ba21a2c25d93d1117d007603e807b007e2364bd8831b119a22b400d801f03f21bf444f801d1026)))) (q (q (ReplayFast.packedGroup 6 0x3fc67fb8ddd1fe1522e0d8843e951f262c54751a7a3760f048d3548583624b1a762c0d31d8951ee81380d91cdd39167228eab01a6396a723ce471cbe034c7564e4781b203547235471889e11fc0849372a8d7579487dd0e905ca43ea984c3c1261151960a4813d1e0d518688994558a564452a27c05101be0232a22c6b9026a04c434f924ca887504cae0544181aa3bca9e3d4611d894cd61e893c6876b04341da873e9c8b036406a8e449e7b40b479e93351ce518761ed84c68c3718742cd861a8c2f174433e8616a78f03ac9e3543f89d24702a1ec4e90909108e2da85c708452e8e9a8868128c9285e7a18e771d9e2e8c7d34a1380a203140464a0f9432285c50988ed141d50260a194088e57051439583149a973d0c6a58f0aa86b035c75652bf90ea3e1c7bb8143257d165e2cb976b01193e4620795209cab17bc6c94cdd99ba395412a8f90a82b015c1e4808c870f126c1c34f5b9e163d6c025813d2829393e7278f0b1eb600dc025813d2d1550bea178f6aa86746cc29591b69ec30ed47b0542fa66a3a425e3c039042a03740a18bc69ec7054c7b1542b81ba419a7b1c2f5026502b612a80ac920304f44804f5d81ba3c3c7968f5d1ec604f41068920a83b09545144ea380923a8a8f7c25523dd506e73080db2835390e06b80db1c85506e80a8f8b1cc2083412a949110e950661e08874870f4f4c1d8838708fd505601e968a974702445d15409828e04ec7c453ddad4e02fa786c13d02963c32549ceaf01ae2a4a9e8cf731b223f4a9e3c0232d354cd60a1984d23b937760278ddca5d3122cb004df1878a21d2220c1b1088235c46f84d4b9e26352c7a84f678c2610fa13dc10d10ea1d042c0827a814f13ec21b4005a64a00140534e1f9ece14ac7b4478f82921e3caf14e138286383eb2a810c9c035334abe8df187ae11f26d4c2e31921352e07d8d4a99bb3954c4d8f7899230514a79810c95273c8c43a8f8a8d6f2a4c35b8e190a5a324466e8e0e8d6f1adc99a4cff81f2595a35bca930d6e386424181430a5a383c2508cff25d234f607b944495272a4c69e4d91898e120cb004d79879a128465dc155098d1ade5498e190d6e34f4648c52b1c251ade70c93c70cca19bc35d86b9186212d40aa892527a22a4c7138d3d1c0237c4a0494191922505435b8da906d2364410394e51af11ade35c86b70426085c6c893dd1c3d324606880dd01b203540468d91192232ec15d95c0a833050c66ec46919b9505602792d4a81300e401b8cdd02fa32426f8c3bd08ca37c29eec6330e014f469e384c326694f1e3378665095e4cd699a8e18a78b00f49e153bb891a24ba9dbc5070a1a4eb6c3d8c0e950b0d341a78a84952706a470c86bb0d72277654988cb13b943162d985c3084142ee134973aa16b42ec85a8215040e431285ad0bb216a082c87550bb8412085c10990baa747082c10b9018a737407c1049036a73352c405c5389a97a22c29c1c29303f3086c0fc478b841e0b94b04878b0f1a1d143b295df022d1e7e5738b1f069e29ca19cd48f063e1d043cf8338a6f704ec172961100f54de6a058034934f269c1a8897ea6ef1a84259519d8a0e50642d3400f850a003a5d1cba3014d0ac67b08f5b05623cca7decfbf1f4e3c2c7de804f077a39ae0a2871a8daf05cc0b886d69517467474983f723690a361468e6b15151f8e28284bb0fc661427cdc2371f354dce1cc80348c93177c11886af07ca18149b9880f0fd2211c99c864918c94dce329864724ad4d66091926ea6af0b849438c64a56317dc1f284e908564ac4c015353903e4d2a2cec0d51da9114628686010bba0cdc11984510d9219342ce8846a6930144a36809907ce0e2401a534781d262722a7c54f05c105760ae80ef1115192e119864aa68748248ea82cf069a54a24a3c3e50bee251a99ec4e72d294cce2ef98a0a3b3112c261847c911f1acc1f18619103a4acc44791d8920b0144482532384ca4c860dc81cea62f198c33b8476a623051c0a5814d1e354c3e0a298b6a61700e4ae353098e3e1ee49bd52fd81d60f44b3548d587b22352977c3f3116d363607886351b194bae149937ea5d303dcad052dda9f65512912c0872ff9290e01592249417282c52152cf9d5a40741429026a57f3e847df8fbd1e16037402783bd1b754abe7e882e921c94a967e882e522894a761678ae0a533461484c854922f54a1612a87a6a4ff147c0cd4a43941a290a937c1ab02c549ae071808ca4cf393c06c8f1ea4c317d4c0a523d81c2038c1bb522980a6015417e522580520b6a90cc055043e023290bc12d10f947960dd81d295772aec8f252138bf217dc2f98a9ea41b09648f7c5491451479e042808b0595479684882551cf946be12a8e7ea29f533c285850713bd43de77998f71d2528d629691ae943726341a88978941b28341a88a349417282c50d4e65807a00ec01b8e6493170d344c550d3869e0d2c4da50d1850e1be2865d56303aa0aec14e50478b7621624f4d04713ba14244f450478a1a142c4e94c31980e30c25a7d0530a92411a549c50d0a0e2752158c3bd056128de5a781db1525286e51b834b1435282e1a7834d141543061f184e709b123ee1f1983c8d83167c32486c109a9153e42b87110a9d21061a087eb304920d6ae081968d5312ec2c945558a36530a242c53510821b2219dc67908ee) (q (ReplayFast.packedGroup 6 0x15149a643398556061c27d98931fee09347c39033027e3f5481e8f1f0672412a7fbc6131f3f0dbc7c2d73b29aa00b47c284c30d3a0eccb154f8581d217bc7c28f97a3ce48942634f858d721844a0986671b250aae0e0861302f6060463b94d50dee16c42df82ab1efb0f5ca6542ab833651e40c0817b06c66214207920b1e7251840d2875b0e760aac2418f9f1e323c2a155c181033651e40bd8f390686184c15194d3017200b41dc82aa881f184c846858f081d3de634f94429ebb15e47ae8f2ba38a1d6c39d96a52c723de278cd6392d4a3dda77fc3db07ae423420748a1a0423df480b88a11e31103e2078f1e9d43012c7504597a2663d0a207d239299d0c460258f96838311b423285971dfe02dc058838b004e1ae47c286ed2e6e11ac22e86eb0cf2070423684650e26092c13e91e506220e642078f392052473c9e38051052e00d407a8f39278606943ac875b0e3e1cec0858f0b1e563d0c7fb8f32a78f0a6c9058055032e00d40d280f50eb21d6c3a2873b02163c2c08c84830a413d867b08f2aa787037479d946b1f414c2606e9116a41703749e34f8587a611747c28161096a131a7c2c46d06223bfc1e9845d08ca12dc30984b5098e021c2cc8f851fe3066ca3c4f85a9aa482c79c840f016a02dc309819f05560dbc16594130d0a3c12155c19f06c6518406e81a50eb61cec15596a51c3d3deea6a86112e7e4eba188c46508da0c442cbc35f030d0c4677f80b701621ae41c5802708d611747f886eb0cf21bb4b9b81c108da1194389824b23ca1064203840f016a0f4c2cb83d308ca11b43098087098a16640c38363247209ec8468297062109ee91c827a8e270cf40c345978c26131c2cb851d093651e4b6a93c304fa3cb438980f51e3e131c2418e8d1b22042c7c58f851ef64c2439c53c3a11a50627f8c45d096a3bfc1e9846d096e184c263808702c216647f8521d85c63dea7f8c0b7010e1064203840f016a0e2c7f89239033651e413d908da86a4f1a7f8c0270d72184c165941305221a140cf8f059332267c9f589929dff11942368eff0686061a77fc45d27860a8c241908d1e0a51b4309957d07a611942368187032e0d7c25a849b2daa217679c8f9f05573a9406e81a50eb61cec77f885d055663a277fc00d012a042c77f44b58d3a535425a4f9f9f3e03dc07d8f129f3f3ce406e8f75ab0a568279cc14328c9217606e81a531d21d6c3af82a9050e1cec42e8ff12c723c2279bc13d243a069225ad24b09693c4679d8d911f413c16232846d030e184c8468f0501d20344040957d07a611b41af8fa11b223c4479c82e51e6d3c16a36957d0716009c23583d308ba119423680b9030e4924a7480292cc60d7c1b1833d278e52f426289e1293a0b6c10182dd1e223e7c78297b91ee93c466c895a71e2152f60cb852128c14cb67bf8f011f0636a47bd52279f0e579478f508da11a0a9c3099893244e4cb41a180b306de0584115939aa65b184c91398930716009c1e986b90bde4cb46c980830b314cb6306858ea44f423415383d3265a08541069227247240540b09563016630d2996c6132afa423415383d308da4cb41a180b3015e0dbc0b08c35263e5d1c066924b286a506682e8f871e3e5064833532d8c2655f49e183d308da4cb29e1c3d32e0509ee7c38f1f20ce40cc09f827aa65b02047c38d911e3d4436b2386788b2f080c2cb94bca20f08a42cb508d8c2655f4813846508da40a61b181868f9b3e1c78f90110f9a40721cad32d2d2902b61e28549072a02b2812d6e1220e00427f1c215041a084ca77908c9d57024492098e90eb60aa4ac54e9fa472184c74f813f086e40ca74fc8750096184c00884371e3e11a48314011807a1c6439283f72c8a00449e14e6f81a2037406d843f1cbd396e72d90251efa40b48148e9f1d5600dc09f83c529b939b60258fa0976f05245db8e6d007a5b849e18725002202a47374e6d9cda22fc7f151078e4a539a881d103220e0ef48865103878a0f048815083a9de420aa81d1e503a653ce2a38678a9df491c85a5083841e085c84154eb84a628a2a71cc490cf13d6e7ad8f6aa9c300f496a5133a2663e9c89d83c5042a21d284fc20f0e55422691c872b1e3d39de7d3913b2266422473b91371fd2012c09e83c5042203641fb88be98d73e9c7a1913b226642246358e769ccf05247334f8f807615241e2957e9ccf3e3c7958e67213e429402580f701b20f1410b871aa1af152486b54dd8e3202443929644a99f48b443a8f868e271ae433c97990b96070438951418aa62b62188d3d32afa41747c38f1f2066419c808901d07825a9443a82e706221d027cbc04f009a3e5a750c04d00923a82805d4cf206e0844805508ba11608448a054cf841e085c80a500faba60884bd681d09d3f012c74f4b4f969e403a796c05504360232793cf2d1e8e08447934f2d841e085c79654bd8406526c6f84395872a1c92762cec51cdd52be9e38e131e7528d651a91b8872b1ec41ca4e9f80923a7aa55c211041641e2a4fc0392b892dce9888b72a7474c7cae05047a08e1bda9cdc3db0b2e1c02882c0951bf93a360a2814302763dfa6f8d3a3273515ee79d9117220a43a46f88fa08aeb160c2bd857518b1394e7488e8d1be2394a935c05124d5527601180b8a93701540465493a22e0f148824df1842e37c27fbc1b517cd) (ReplayFast.packedGroup 6 0xa8c24d93cb2a7e52b41af827a881f51b405c8d9301360a8496142c1821a0d7c1b482ab0dda1bacc4981c10d72184c12597470bde0b04a9f827ba8da184c7be86ed096e065c13d920b0ec628047ff8ef12532459c8828fc68583058415184c71b26022c33a8307063509ee3098f7d0d7212dc69d8e55054654fc630876284970584ab6861d093615a20f3c5790b0215cc62c41dda116083c10b90ac821b0aac37686eb03821ae430981dd06de05ec0c08343067a0c14180810d2b82065c0f38089010e020409c816504f6589c90d94c907e602c41259323037a3ca475085691332166485a82c1081e4b547ae9102881f037406a8eb11d96152476142c1a16a228482b8b4f15264cb42bb856d0f162e2213dc36f02f604e404380890686184c0ea859904f6482c0d2875b0e7615ec78c859704263d6a0f3c61305563df408686eb038207741b7817b03020c14180834303ce022c1dd83db279a3bfc0ea81ff24163ce47948ea1216a4b520f3c1c1055607741b7817b0686184c7be8197098e126cb6a93cb098e120c788885d081d043615581dd06de0d0c0c0817b0dda070435c86130582037c0f38089010e04e421f836f068651b40bd81810dda184c9a7829d2ac6166413d93c3021909ee13d8c61204e0abc51441e7855607741b783430c261ae40e086ed02f60604160946d01be0c14c498f7d269e0a744fa86610212079c687944f07764e6c1b7834328da0fcc0bd8b81170603742cb82131709079e04581e7098e126c9a449f583ba0aac37681c106de06041a186130d7205ec160946d1efa4d3c14e83f301be0264028830513ea51c491d81e703e6131c30e8d0f077628dc2ba8b81170603745c2d2bf1eb52e0e78f90591faa4174746961a9703409c9e1857a946f445c8d28f6b1ffe419c06e8fe3009e3a346dd42c1860a0a6c46782a100aa17142e4809b0482113c08480350712126c15198af1b25077630980e9258e0aacc4981c1191a11bc22f815b02220b04ae086b90dd6009433c80e90dba12dc309827d056e0aec149946d1a1e4e6c9ea9747239e4d240d988a30f8a4a64630835922661e943b687710eb2069403281dd20f2435c86f48a385fa21ac3e2c7c5225a3ee417390ce90d72ddc5c28b8106722e0a3e2c7c51f4e0b8c7cc47c585ca0ba4861478b85ca0ba480c476393fa27ec4f589f7067313a445142c1991a04440ad845f08de05f41b180e905561bb437581c10d72184c0cb82c1016e02c48e7934f25360ce48f382cb1f2e441c79680750442120c24d82fd1fee00d40d9876322661e2c6b981a50eb21c7c4c69077131e0c7c1a58fe91eee2f9c7ef478ba2660bf403380d50b3a3b3c7548edf1d663b8c7528ebb1de23b9c18f82e501f6152451b837d2cfd1d8e82c8ead1f0e3f54833901120ba407404a80fb0a920df43b14339854a3cb4261852085830aac0cb8c8d02b60d8c37698930382184c19c82c087f70b94ad342c197de03a415385010d7212dc3098de1049a09a416094211a1e5c9c90990290c3207fc40e88251d421f1438883fb0a6e14c43c58f0b2f46131c1dd913310d64b52785c52110e2130c6604de181d2479c1658e551e5a080cae58de11a76369c68d8cb91b823a840014c8d86c6061c27d8e2d05561bb41b186eb032e061c27d84f309ca03a4c49861306723232500c577140132361538501096e148426284c309363cb42b4921317de1f3630c938510490ce607486b9056e0aecb9d809b054a565472a43058cc63232155d8930382184c155836906be066c7be9479060a13ec19c91ff254e4a6cc0b809b01710ce622d846708d21ae419c82dd0d3e471c2dd867905e2505c3e6920b295e385c69a8e131e15385e78995e51eed27ce7a895e51f711f363e690272022094c81e433988b6119c4f94305830e0c149a7929b1c2e5ccc8e34305830e1ae418291ff254e4a6cc0b85b90b8217146c9430588be11bcb26830503361ae470b82dd0d3e471c2dd8679202e0bc4a3083391ff634d47e14e1788be11bc4f9d4d502c21ae418d808b098e1a749e34305853608747bd42ab85560c141b743398a5625fc777833921b925fe27384ed13e5219e708852b1c2d0ce6142897e860b0ce40ad845f08de05f415598930382184c074819b1f0a02dc05892c728f2066c074964d0c263fcc9a6934f2536219c8f391330609219ea6a86b927b90c1613e973f0576343c43389ad01aa63a40d280950ebe3fa47bb83051fb526b67678edf1d523bb47528eef05ca26b29eec4c71e5a1a7417e93c7ac563fdc1d9534f8b7262029a6c19b2c9a418c8328fd50996265a7f9c0e90442558c99182cb0c224d3a7c2c19b29aa03a4153861310de3e14126826905820adc8ff8d0f2736576c5f79213202e186440e87c50f160fec81481ff1fe644ce09e81491f4d3fce0d28ff30eb940a634f887c9fe70bf475088670e3221aea55913b041e4292433c3bb2b96216426343fb90ce0fec4354d73a25a3fcc7dc8d73219d1e2e03180d51d9e3b7c759878b1d49405e0cd90631faa40f482588f1863e23c27cfc09527b90ce6155833906dd3c9e0848c488673184ca6a81c11f3e0aac0c3846704d2163c0cd82b72bb6116c70083391e72405c086c1a50eb61cec0868f271eb5405e03280d51d9e3b7c752937b1d393e7e15581870c26624c27d8f9e9fef))) (q (ReplayFast.packedGroup 6 0x10f44df84fd09f62fbc0038d7908b6119c27984e529aa055402986b9096e1bdca0985bf0be216ec1c4867929f618542618c8d076a0dbc1538619103a206c9788bdf26c631a45188b1314fa2c0c8b390a51c3a0944beb4bdfb0064fa433e8b30876b06041b18cdd055633141da902702863cea30ad4d500a63164a22813305aa067404c818317be0cd43648847101a1854662861899034914b1c49bf887a184c63b86f70b6216fc4df83d718d610da4dfc43d18ee1bdc30885bf0b625354003815500a610744df84c3191a061c1b18c811a9b510c0ce8306990332046628cdda2763a4483388bd1ed526fe0aa82a3030e0d0c4df4c8d868633041b749bf830a510c05c819d137d09ae0c2826b030d10f6c49843c91433c7c80e90331b52412a21ec61329aa163c646800729aa0f4c232846d02aa22840c28187033a496416b92d106c610f4a2748a1991a184c003838b004e11ac1e9845d08ca11b40aa80530d72362425084a3025a278409486f71fee0b6c2e081bf073a33741b7818d10163bd4a218d4d1446362c45080d51c26387a6c5d0651d5a10a482e4d4da0ee353266ec363045a33740464d89800e35ce1e98cba9a9b449c7a59167042e3242646c613000e0e2c013846b07a61174232846d02aa014ca2284a113c2216417c96d5191916b62e885d50b5932360c38363045a02346468cdd816a061255ccab9145131a69c68c6918b5331666282a9145215dc5174cc594ee15dc53d4c8da9aa0c1e3098437060d32068899455204d31ae27d8425083a02d421f4c5996262cec594859316392f9e02789cb828636ea385c4d117662ea42c98bbc84f7013c02680491d71001e003870b02c2088c18d869f04f51c2e00386b90e161bac4e5846f08be2f9c63549cb8d72001c38586eb1396119c22d8c5918d7403c1b74c598e16272c22d84670d72001c3758be78686540a5dbcdf120661f148258f87203a0d6409f94c70f492e0e1a1836e93eb1f1491348f187b64c12451c039007a00dc726410d83a25284a794007800e0434451846906be060a451c10d03120d7c00342ab93ea228a003c007021a0aac234818883cf079c8d283bd23350aae003810d0305001e5c1810d0c260d8c00383d7086e0fcc27d8b8511e25c9c1558be708da4b1cb258a371cde03942418bb718b231ac0d2813d02923eaa635c7590eb61d149928cdd2b42003407d80a91cb1316682d906f1cc23e2c81b9057027e40925f3c613000e10dc27d89cb821a06121cac04f1d450aae3098b83000e560421b8b8511e25c9c27d83f307ae0d8c08689cb17ce11b49638a3701ca0aac5db90eb1ce63b2c0a4839497cf0b0479e49cb81a210fa478c49b0546486a003cb830c262e1400343879d1a3c0409f8f1a83830b7466287c4800f0d8c08681c1070e13ec2348006870f07040868e6506c62e0c20d88f113ea44cc1c3815b0af25c9c51b89cb17ce39dc7ff91851f8e0b9469a4be783ce4b54027804b1f7d2ede0cb82c0939727d47369493176e43a21c3c363021a070420d800791e244cc4fa8387285e08546358e4f1cce394c84f8255000e1604a4f438793ea15ea0e0c363021a11b44e58b83021a11b41c3836303810e1e23583d308ca11b41c349cba85e272a0e0c9cb226627d40e083b59e76442c1da907e970b0f6c2cc96d5010e15e25c1c10d0e160d7c0c48469030529862bb8a609703184c21b88a3204e418c8338e5f20224164549c3f7015928de309858f1fc615d48758a019fc6420a4fdc3f7204927d606e947a9147228ca3d49cba04e48e478f89cb1cbe40cc7c380db2112160443a49cba05a506c79148f1a45a409c82c8e5f1f0e036c74f48a381b6397a183c85d060d15b617e88a30f8a15b42bb8b8891433bb42958eee8e17043430988a109f611a4232818306c610dc0cd861329aa163c38586130b1e0b049848f2b1eae3c547a383fb1e1d2286a6a810d0c26061423688a107ae592c34e962b0dee4dbc21b85b1084922860cd94d5021a0614236841b0312184c2c783630e16184c2c7885d858250ca3aed4131ef61a74b17470b858248b4816905b1cc23e2ca158e9e8b2f257cc658a28881f009c1388c811b1236649068d4c860f0b0483342ab9cb640820e0c1a50ebe08547b0875b0e761d7401c96a5296e3efa086c2ab0dd604340b081c104460c6c13dd417248e0c1a0e0c2ab021a05841af86eb0d7209ec27d80b10382015410e831b05e2061c237845f0222538a160ca0113f615c44fb41c18c26043413d94ad055605842bc9727038213ec7be934f06be0da43769893096e0a74ae08197239e1d8c160840e8af30f349c3440f881e482c7ff8fc71de2459c8829184881f3f5c80f8eaf169e40547c5905b20be03ec04a828b036a0ba401d837d0e150b06500876284f70aac086816106be0da437586b904f602cc05782c100aa087461a831b09864f34178923504e616cc20795c12e52113c33c846708de061a207d4b3081d15ce2b98a011f8e57947b5457393964f3c4fe440f832e599429042c1821a0d7c1b4827b296602bc30982ab02c23df437686eb0a02624c0e084b7263e092cba382c1098e54fc28e921317de47fc3b18a012532459c6c588f11ffd0b060b0807701160f3418d83070cee0e2416a427b8d720aac376810d06d20b0410e8613312607042f7840f010a) (q (ReplayFast.packedGroup 6 0x119c27d845b088205dc2798349104a079c00384b729760db448d808b279a09c481495170ada115c3e2845529e23daa2b9c00302be187441281e7000e12dca5d971106da246c9e69759011640a40ff90b506921f14183844d09ba15cc3734307887a0c1a2b9c67b0a0215ca412c36500051f3658184e915f11e3e2738b288e175c9c24d94d48dd343ec7d0457b9f4a449417490be8aeb40a417e821b043209c222bcec50af50ac656183111146285c7de813f0e560ac474e43a7831609c4ad4845f02224432125ce7d22ce42448a9916321e2036c549404395ba2b5c5678acd15a2010c53540078006057c003849f0c3a079cb0981050d725a14b9386eb11e60bfc014802f0dda0a8ca5d808b06da07ec065824a8503184ca8685771659092e24f80530542233c2e285c92c82119c22b8520800f079c02980030d7206c46bc824b0896128ca0986f7019e17042df85bb0502119c003885885031ae400181e71af2092c0d884a32826033c37b85c10b7e16ec2ba94d500a6057c261808d0c2610fcc49836d06ca163c1d3427b850209ea2bac44b00a611bc236940f02de0e2405188ee874f092cb5984a30dee16fc2e085b10406130ca6a815f096e184c1d3866308d631ac2ba9233076a0b74097802f04010ed61338cc5076915d610184b705fe0c1c21e868d1e091156160913a887b099c4358577076b3daca78913a874f5acc37b85bb0b7e112ca6a86b929f611fc4f09497071608b48f2921327c60c1c22a8762860f0b044e7897f23650a06154896684f7484c5078a451431099e79d8c9121d1092ea5d94492a8a022c34f91c7005e04144b282fe83cf06a4001400788b611940bb86790712028c16a40038c26001c001836929ca0c1c37586ed093e092c1af81e702aa127c263808b06360bcc16e83d307ae0eec6bc94e50d72065413d82672c92569469d933b1ab6363c68d8d77050232e2133c18708ce116c33c95a52b8634ec99d826725aa050c66d43078006001c1838d7902aa0e9c1af940f026a061c22584a308ce411a1d3c6b905e61a7c8e385bb02560d7c0c3846708b65262183c003000e055435c835f033a0c1cc0b831b0116131c251978524021bdca2180cd0b76060c521812a860f1ae4179869f238e3de42dd812b0305094601c81bf82864b520ddc035089e0e22001c007037e127c0dd800702aa06fc24f800306de0d0c15182512e56584cb058521005213cc9f780b9030909460df800702aa127c30e800306de131c1eb83bb0af25c9cc4986eb1ae61ae40ca851b04a211bc22f8469022205ec49e8a370cf260247328e4708360b7417c827b17024b540a486e9226e31a41da843c84a306fc28d8007032a055424f861d00060dbc1a184c707ae0eec2bc972731261bac3768d730d723ca418384fb269e0a841d382dd02665bbc07a90b504f6094490588a0874f5c9c1d383b5214a3dac89d91171ffe0834bdc43b598d215dc2b885d10cfa30cc621895918290e9eb9383a7214a3dac84f913a874f15d41da920b198a0e9a1dacf1f1faa5ee4819430786de0d0c0aa84c707ae022c151861d0c260c1c233845b03020ed438593af2ddd1c2e029812705f2330c33c43b586de0d0c14d83b4860f059472a81848007001c0df849f06c6000c0f3d72b0a4213cc0c34003800e05540df849f0c3a0d8c26383d70af25c9cc4986eb0dda35cc35c8613032a146c183846902220624c049307000602dc9a7980d23ce006c15282f90255000e0ca849f02aa131c1eb83bb054615e425b861300060be4655812a80072fbc15385010c260bfc13d86751caa0adc9098619103a209497887110a6e079c385867d0d8a1e3c8c290a51de244ec7ff820f00051e3e2bb857128022fa2385c43d0f99079e63481e70e1510f627484ed17c90c1e0df851b000e055424f861d06c615e4b9398930a0212dc0c384e518b21f5c5ef41e7a30a3ffc18f9166837f001c0aa8053037e06ec22584c30946079c23786b90879079e3c78007037e06ec2519413098635e40aa80530c26535464686f711e2558c2d885bf18d6074c0ea84370056020c101822103ce02e40668e47114609ec18388a1a5aa050c0a48f42860f184c21b83068f1f001c0df81bb0946130c225815500a61ae4235843d991a540a0ddc155098e022c92381d1005e06ec099869f05fd0e9ea498f3b22162f9c7f2430784f63c7c83392cf206641747568d8b211a407401c81450782154c1d34281836a0a146bf424f849e0a0437c42519e3e48b48198c61211a230473541bf8c2653542c7843d000e055402984b70c260944237845f08d2228426184a30dee16c42df8c6b086e624c64681bf236e46cc2959066837f535437b86110d7216ec33c81bf1a9a535430984372d660c1c459878f06c60622459d01d2066412c63082e310d50c1ea6a812d060d06fe17c81bf040122860038251022211a422f846f087a53540aa86b9098e04c4099964b07760b7434f973f238e4c4c2df85bb083a19e417c819d1ef206241b18343146e0aac5c086e90f1f3314a3046e9a276461485290df222e052445942518c2626fc27d8437137e184c27e800708ce13ec27994d502aa1ae412886670dd21a7434f96ff098e0a8ca22802f005203d49ba808b033a07f4066931f0bde364c1488a370556228430ad85f1ea23d0c3c78f3284a3) (ReplayFast.packedGroup 6 0x59eca0f934683fb07f4a0f81fa88cf119c33c496581aa3bb24a5c3430319251e9218860916726844b38337131d1066459912284d709ac8e784190a4124f6b25891988da106a478c65f0cea19cc665470b81ba390a20cc26b09f6184cac096310006106423697330836509c0bd816f2cf60dca20cc4fb0d72059438583d32976131c0c2815502c2101c20c81972b820a441bb470bae661c2a477c5ed04ed22ce85e8553221d22be05a81a70311228e236817b083522862d89848801f4464870913d1f923bcc06b813f001d185617482e72261116e7dd8f9d05c63eb2135c26b00061854234846708b613ccb1885210d7206a40c1837302c20c6ca0f94272b8216eca4c819690d741a48008f6d2882618230ac26b10d6061c0ad8613136e000c263861d279a2094b18826b10d6061c0ad818900061ae41b9831b283e509cae085bb0c2921ae30989b70006057ca5d861d279a06a441247999232139c4a546e989ce2972135c26b0dd21e6242cc56d2369209616091ba8dd309ac374815b0c2626dc00186dd054658c4263861d0af20eec9e6836106b605ec088827f04fa483ca0f96ff032e57e41888bb70f8a44cc749803701b2209496a8fdf04163ffa412c03701b2002c96a8fc704163e62374c26b0dd21e660018613136e056c30e8469098e4f34236817b1516273c4e6857123751ba60018613136e09ac0ad90012c6205c40bd906905561ba4be7837706360b74ad38fc88ebb507c81446e984d6000c30989b702e2388c35c83770c2b59240cb426b8c2a597413546158dd209ac30989b700061b740bc81810c2a065440995f906b60d0c13289f51f2e09f43e289f31c2e0d643d2876d0e7a1d64b1c92670349185672396310006184c1ad83431026065c7cb920f283e5bfc01780f503fa185483446e984d605e430989b703020aac00190010bd641a2135c61300061ba41b09631030a09acb9d946d1f2e00ac04d941f0c220a9440981fc8e1731dc37846e98dd2196c33486e72976000c263816106ed1ba637480030de25f4c2df96628dd3000c309920f086e06a40c295c1200241a490585ebb0c23db22d0c13d1d2e3aac77c457584264b522b9d87f224515b64bf89d109d2272221ec681279d0cae19585a1087a43f21d3c13f074d12d6a7d9425026510762d985c30839115e2d985c3084911561f3937303751106a7b90a726f110f614590b8879b19d43398f26876b0404c0443b38d161a343448b6e874f0b9c007439580960e521ccca011fc641f410890ea870f415c6978e6b198d0ce6114926a865717ac2d0426d8b66171413c426384c609b42e543078b66171413b4305a38e04ca158c5b727fd09ee2d897ca84cf15dc2b88be884cb3ce41c3424b879a0eda116c2d311bd07c6119879883cf14ec29e8c5c808708b414e80078372074a001c00306d6000c0af8613000e079c4128043089607c427e84f309f611a4233846502ee11041b681b1060a092c385869d0986112c35c84b72a06099a125c70b0d3a130c22586b9096e0934ad491ff04e228dc4f0924705fa4c7cb238ff7019e03d41d98f110f8a10f415841f18c260c14021800304ca05bc088846d08de1a7441281e7000e184c38581f106da624c0d892c70d3a112c35c950308361c2cb59869d0d72184c2f7824b04f61844a09849b0542032c9b6809f0b96115c01342a185360a8402a85c9048209140dd427b860e2aec13d43078582445a0f8c6b923fe0db41d381f10ae909963098265060b2e14ba042658c26000c02184c302be001c0f38825036210fcb59836d04ca1c2c0c594791e220c14ab182fd0f8a0a6c2b643058c2606c421f9893076a352c02a808d040611542b98c69198a0a045178b1116622c9c182832b15dd0c161198337128d099e1da8055011a080c1338abb146228ac5138339145d099e374826684df0c0416a839906090996001800703ce209402184c306da1d7430981b1087e5accc4981650d3a112c25b818b015e02dc1378265060e1ae425a83830dda172a183c305248e0c0485a97470f8a0c1a3aec613098606c421f869d02be5b4c13886f728f2126c788891b2e4e352c1da8055011a080c22a82dd040208ec13986cd050215ce2b9918488ab3244af28fa6876b0bf411687c5115e0232021c00303ce001c15194bb00ee022c9e6836d00860ed40b9846f08be11543ae8611019600ac04f95788ebb079c15180cf0085115e70d8d5b241a323a22ac69f1a1a40a42909412876b010c00181e705460db4a5d93cd0116209406780cb28f218440c5802b013e13cc14e85212e7e07f2021c00302be079c1b694bb279a0f4c1e6808b00ee5c4422a861d104a001c1da817308de117c088816f08ae010c308875d275e34342904043a05207fc3e2841b0085115ea0594f7253617240dd43b5a9764f34045971108ae13cc2908f7b20520ed22b6ca6b055225a222bd4bb279a0f4c0459711060a31dc18084570c224eba22bcc77060a0c041dac1ff216a1f141da44558006057c30e845502de117c23781730692093441281e7000e1ae425b82a329765c441b6808b279a09c492381d1021a4c7c17e802b0dd60324b26856d135a461474890d1222d1156001882503ce1154a5d808b279a038422b4573a2760b947e34457819e032c98f81f1005607f222ac00302be18742b984650c26)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c1b0819c93e7184cab3800e936f1bdc38048ad915a0d444be4971a3f663da4a3cc9f1a4a352467388dd81b2618245bd2a107de033242cc37d077a0ea23b1c1a50eb21d6c3a2932510b25a543b18ea690b339444118e568b331ee41d444039e4a398c7ec85991f19003e007885907ae184c21b84110806102c6354859801e06044fa800f08d23db40bc89f28ec71d643ad8745264a522408c470b827a168607d8f748b33208c9739668872b03ecad041d5af7e33ea056c9472481003e00789f5136e150c30982c12fc1003e30989b7015a0e545f989f507b60d1c0af817506ba003c0b6834302e206c490c81d52a4615b488f8e971ede401c8579143250a438a0eac3db02da163c350859909420752007c613136e27d405683db072a057c225835d093e12740d8921917e6168429284e126da003a2d0d20f288e003a0eac4c507b607549f2858e872b184c4fa8395015907564ee81d48b3352fc2cc858f043e15a21cad4ad06ed02b60568175015a130c4fa8395093e29745c94395815a131422584c313ea26dc0bd839509ba16821cac0ad02f6131426189f517aa02b42618a5c815b02b424f84a3089627d44db870b0de613741ca89dd23711c2e056849f089627d44db8185281e11bc1bb94991c7e38dc2958d48815b131426189f5015a1c2c0b88b6e8e1702b41cac613290902b64fa80ad136e120c1a38fc91d2641a480088b710b102b64fa89b706860d1c1ca80ac8b43075460a93e513b907567b88d911fa102b630989710c26237405696270ada03942d040ad8c260fcc45092f3141e184c46e80ad29720752056c70b13ba42c48e191211d3202b48cf43958c26283c24d849d13ea26dc25b8971030a11bc2258613086e0d1c1a191f517022284a8185630e161d8c16085731fa63a6c1ca907490b321642649069027a4004049947c872b0e5477e4c1585824f425f9d4b928412fbe33e929696e7050c5b94bed8d665de25d1c5d71745262e94e8af2915b0d2c4c54103820622b2484c34312112fa62e8934a914f012445348b5841e22d2384c3170e112f9e10294829303027c4c04b8582863c320e5c2050395237e91488de900717f440148bf81b222fa476c5f311d92b0e1a193b895171a8468540219dfa3a6c01086f8936f2b0c4db97a502e205ec1af834708da2e14545841b0f9a46d25c2cbe7159126de561835d15862e141af8be7098605848da906917aa26da5f3c613141d2f562808bd497bf1a94b154b8595860d7456448dd91ba10da2d0c70b0b412b0e561817517092f567b691b91b22127c7e44b85970a0dda5dbc04f00923ba25c2cac30c260d1c0ba8b850e0218445bbd5c115912b0e5bb817115852e4e8da91b90a5641a25c2cb2d0e012e062da85c708492dde0d4818496df3db46c88fc8965b1a74bbf4ac9832e127c0ce4ac393ea0dda079c0f324320a7255dcf6d227a461c9bd8fc8952719f4c4845a1a0e2168488f4a57a2023e8c17290ec941f03949634a0185ca3cda4fac613000627d21ccd4ef073127d61a38700939f1d648e249b78a5646e24d6c0951bdd22de1f98e93083622dc2368f6c8ab33db48c3913d0ab23f224c2d74b0a9925be4b791b093030a5c917426b94ae09ac5ea834b172509ae52b8ac884cf099c135497385d62dda4b8c46d2afa06124b7ce8f07ee46624b6c5b10b720a724b4d56327aa0bfa49ec2d52eed21d683280dd222921ae06a8eee90bb037406a8ec8904b03bcb134619aa0a186236bc5cf0baa28a221dc9a312ce26844c7933312f109ae5f98bec8343184c001843b03421b5c435826b02f602dc4b4837284d71b5c001826b0342209421d886b135a2172435c96d0daf0684001826b0dae2096b2783b48daf1b5c0d08613000609ac9f2843b10d6592c0cd88248daf000c13581a9034211a4b26846f0dae11b4b88841b10b110ee001826b27ca068425b861308d224f44b7964d0876163c05b939710e925be49e81a104d6000c9cb964f2b820ed40cc893d12db05bc0d0493d834211a449e843a90eb0b044b691228877624c001826b0c2625bc1eb97110876020c43a496f800609ac0d089cf08d2593442c496d92da0aa44b74395827a3aaa0d0c3950342000c1358a0f2c9e4e5cbe093fc90d70f6c934485da7ca184c50089f4834321741ca8a0f0342000ca3c861309f626dc435485d941e0a8c0d08613258e21724b7c985130125b64b7897312da164c4b8485d8c26000c13593e50b1e21748344a5d81d63d9a51bc413086d283e1ca826b00061bcc32d866902ee4fca473c8e7237126b69cb979c8343000c1358395141e0682007c9ad001d285e06e9860941f4e5cae04395872a13ec00183950c2609ac151892b0de926164c289870b26260a1cac26b0006273c1ca964f27f90e564e783950c262804001826b27ca27d6a698824872b0e540018613136e27d243ad64f2cf60dda1cac00304d64f941259397139e184c0af9711288e131cb1894d3072a0f4c7b68a0f09e65f5480081ff2cf603e485a8874941f31dc3794a0187ae53424facf6d13e741a41559861200121d67498f6d234e21d44e8c0db223121d643a8e6b1f59273e0d4800304d6593c9cb819b033a05540998029054603324e6c40b03191c2e3858e448b4316847e749c9828605247a449bf87ae106a4d6cfc921c20b9c89e4969844e) (ReplayFast.packedGroup 6 0x35ce1df83c722f93566b43802d2ce5353614182072aed102620986b70811352e13d96e284d342ec134802b2e0131e63138c789a4b3f2c0058e9484c703a41318d9292b70b944ad4cc38a3e067264fc44f27f600d24a3c94715d131b633f85770bea5f8ca14885506122034a8c836e98c70cac1b74c19a44a0dba547c36f0c5a0dca040c081087d07d66318c8d1a4a07d2525c26926a929160a0814d1efd25d60a4813d1f51217660c9093235e43ca0fac1f518c631fc646897506d2061c42e972a92eb318c63f8c8d03ea061c0c483b5029e5cac0ce836f062e1c046a495c12ab651b242ed5590e0237920facc6318fe3234636818918c63fc46318c8303ea06648a78a8f06de25d4802906d1dee3f3404a885d1bf925d66418189149615b405b954b12ea2914129852f202519c63328671060131e631782c5198531be31b8ef498db18dc3804a4ba23614bc8154a45a236094c854478fab6e06923bec77d0f1e2c0a374ca450dd2292a631c1f50a3d08fe3348476847717b415892e5084a08fc11d937290430b142f3882104ee002411d81d098b7020c21c4bfba482490caeb4a8f951e352a1f4c3e9086d07d6c1d8bfb11ea07d43804c27984e28124c4c989140931068bf91810a5e412a61bc3c123412feec228bfa984f31e459f4c19983239c412c90809833095c1298e6897f707d421b4a8f951e14b4294904e951f4624295904c92fb2a3c4be4bf5943623945704be1827e3e2257ed1e729a107d619881f49233177c48c4a9f8c6218d41bc49298dbe49743008603153d0cae18c8317011907d68e781f506560b24b31818907de02e20fac32b2cc6061c0c485b70b7e0fbc1f681110172585431e8035010a48c41b78085302e07d4b1d47f98cfa508a3bec4ed15c619ee19b8a2087bf1a1ca8386aa8657473c162964d0a02179cbed87f90a4e6104b31818902220f7c2df83ef07da24a4a5980a5016607140db955b17ea03349ec865b0efa0cac57e8bfb16690cae32d877d0cf60f7c5f08bfb15f617749ca8847107e1f1c8ea832b2406497454f4bfb8bae4cfc9f48c9f2b6a211a3fcc501058a179cbed85273082598c08885bf07da24a4a5981c5036e556c5fa93d90cb61df43fc8d4d15fb31bc6208c6318da309c25d89448ff3196c3be8be109da2bec64f97250ff2475457e4bf5aa42561c31e4be187be196c33d877d17ea4d7ca3a86df10aa214c3fe8be117661344c448bd297eb306461b951f18b52f866ac8be117f662245fa4d598ffe1764c1e854d158e15bc5604d4d89da2c1257ed25d15f9327e580856f15f932366468c9e9a4b474c2f19537086d339e69291629907320c6734d4ba0a2462c297918e9a17095480648f591ea46d263fcc7f1a15339e8b590410a5a45c264fd063236214b48d44c8d99ce327a641cc8d1905352621a84330119349681e852f22c125964b292d49a1741c48de852d238133ee29384dc99bb4634297905491eb23d48344c9f99ba419263fcc7f193d339e294852b20c1337629791aa998f03547cf4cc381d6364a655d2b52a91327e839852f237d3236294852b207d320e821852f22d931fe294852b20d518ae311862a98f3270417589b098ef16dc2df863e98eb009c7c789211ab12f5e565932717ad2e5e34391d096af2e5c1758b5698d7204c3ae82fd04360dda630c6232e65317601383f7191d3166013838b016e115a466c0e5119918ae31585ca98ab03ac9cc4c5187b60f5c31e4c1598a261e462a4bf387ae5b1a5eac3db07ae19024dfc3d3137d2e0601383c5077a38225b7c12d03d707ac17e4abb862e0dda372c6e52d6d26264e0834f1311283e2ee84ed09091b0636486c10d8d280627489f293eb52fc31e49f3a56a1b1c41f92e323aa20ba4a3c2cf15a924662eb8a288f4f141c4f74763990631e463a8c7d0f4e31fa0cfd8d9129d003e007819f06c6184c24ec4172fc1125e9b6829088cf3a4c8348f6d117a44f20cfc347033d114eb4a948131ed0fae1f580cc88070a5492f42db8be65db20cfc00f06c60d6c201923d033e478c92f82bb0047130c2628022833f003c4f9835b06c60cf420183430c26231c91e8051033e127c17e84c3098a335c93580cd0ec6290c2378e272475067e00789f306b60d8c1b0819f067a100c1a1946d247a0144c0784c30896131466b80cd033600ac251812d05b6114c0bf8b9288a706144a3846688070d0c0cf800f06c20d8c1ad89f30906100c24b849f14ba114a24bd13d20d2461c7e494411401114e89e9069230e46e47108ef31c4a0524a2081a513ba1d643ad84532f7e1cb4992973b21ee3a4c00fd695003e597a201c00f06c22b220cfc4c3033e003c028840324be131466b4403801e27cc1ad836306c2067c19e80510806127c26284fb19ae49acae089190ec5100e91e80510336128c0aa812d19ae57040668a4309f6108c0958184833f003c0cf849d06c6125c378920f093e0fcc1b0835b13e6120c1a1840302fe05eca5f44038c26099420180e905961d8e1018aba8807391c3b18402892f067c24b89f527de14924fac19f093e003c1b08196833f003c1b18a5d13e627d4507819e94bb1a743794a0f88a65f220cfc00f06c20d8c1ad8483033e277483991931fa245144358a0093eb003c1b189f30932128c25097c90de627d427d88e713ba2754a1f89da93eb)) (q (ReplayFast.packedGroup 6 0x56fc65a8d1a99df0304ac68027007a199c33986750cda150c32f83db0b1e51ccb1d8e890406089410f801319e633bc0c084fb19962fcc6708715264a1d8c96a98ca99bf337c013803d1dfd242e2a1858f1a5216ec2d98a9f0c7d1d8e6e28762893b18e424e47998f3213a4276890a992f325c6e74e07835222ca6b0c6730cbe009c1c58bc8992f009c71c8c97241a3582478c6670cda23c2697c5c50b6609d4c648a2891e3064c0c888f09a4f36546be8285197d32de65b8d3a97cf2e046b58cf31a5e2f9c6934d81804e354c2a48dd49ad7360410b820b1ad536066d882091b01376605883cc833f009c1c585432e12067a6b3d5a502fa09b613680271bb2390464e920d1acd37fe65b87f12b39357e2e285b304e6009c1c58dc91b2a38cc6af944b29d5365e013803d0032333cbc393151999350e013803d1dc5095e129825718f9338601383bd1bfd2a6e1eb80270716170caff8bf300e22a6a65bc01919e632da5e3ce391a86365c7038bc719c13b8e96a8ccf828605246674d238b8a16cc13a802707163b8a68dcd4719ca272c6914cb7a9c2009a3c7c0190f1d152e65b854b19691e3e68d8d5b012609643c7495f9a4e257c9498a289cab09b472a8026990f009c6438d5323de375263dc0191a56036c63d4eff80324b5277bc4ab02693716aea8d1a9b0b006469d4be197c2009a6a7c197116534fe699814b1b8934066c29873041a353a675cd0119d5250e77b89431a7d32de0278049196d3be601383c31c19337e66f95ea9cab349c6998c7b241a35125cacb951caa4c6277bc14d029634ba6c2d8731b0933ae69f814119d533be026804b19dd3bce2a9892e9de30f1cb764ee3ae12366c5144e898b7616cc7714d298b7616cc744863a97cf34a46758013004e00f4ace87170eea638c5f34cf399e634bc09f8cea99e704f40a48cf2994b1dfc6524e89b1a618fa739c8cf2fe518a633e8e728c431884314445b88b60b9474444ad895a0ed2187c21305664cbc1874ee3893e3b8a776c44f08f53ba607682ca9dcf286c4d14ee398a232ea76fc0ef24353b4e17e955f03f53b3e81882e72035185686a86151f753b2e044808b06353b2620995729c0716543204be1877a0f0c7014a45898a058a4baca4512ea2f8481a4ec5842608348434ec3801e0682760c5212d82149275dd6312cf53ae6a3f8520988b196c6224e9d84e2601413b4c27826204d401781052a5d0b061608c269d0f3a747434ddd841637725c6c68d17193ade107821721653ace01c803d1ebd3a2617490c68af73acc2bd8faf05ce432263bc44b07960f44257865b23b12a465408a9098a7426c87e82551d1130966298505184912cea9892a118ee5fbcc0d44778966230c23b4eb38af60b941718f949d6300f401d90a0880f157cc624383880e0e0a565c37d077a58841d44a99898a49ba546cacb151a2a625c4c6870d262e22757cf071e5e0ba47a04ead889612ca755c0390e312e363448b8c9d3b0a0c74e4ea9a19243bc1428ed290fb1a9443e4e91818211f432e96369c4f0564c474d2da2c23a448b2462b8c26415c98a8d2d1a5618aa5c2cb851c4d2e263478b889d4b56c42574ea381ca486a713d4091c4e05047804b739d4646b41e2919688432dcc9888ea487d7492c1f58421010a4dba100c20103fe00ac04180cc9d4f012c7ca4a45829629121f5c3eb08413a9681a814502923c82751c3c3078e466a750ca330a0e289a74fd21d1efd39761b58ac89a17397468590229d3b0a1c75b4e9b8a0a4ac2559c5710aee2aca74bc5050c913a46296903c9d1b113423d4e87a16e3b0262bd5af167d002600483458bda0d125a7d053169e412480d855318ad39f64f98b9e8573182c11c82b9081138fe28f8e3e9cf749ec2cf93529cef08cc35a97529ce715c4c01929517d139c6c3e926c9cdf15ac1cf972709a139b61f2919c8dcb15aca5a8b68864b0d3c37283249cd715ac9364e69888a140c2d54e678ae230fa730c6b10c0608c48ed49858b9e2612204c5ed081209da72fc5df14b1143e33e9802854b143c35985fd05492926a26943b285a292272dc67d168d396616198aa9caf08dc1a794769cab4c745eb4c458cd211f22adc15329f910c6343869117610a961d1853d088a4ce4218894d0fd202ec11788050ab60a924b9c97318892b1e56f82eb16892a3654682eb158d394ec378c2298371f0c553d28728752a8e34393be95032a9c55182eb15010b7ec368c1a84875d8416f824291db23b4268494d87ca49d4c2843ef87de0fb44a68034891745bc7db848b22ed39461d188029c9f5fbc1944e4d857e4bec8e581f70db20a6a19dc6670675156e0eb855a9c9720cc724d2f11c8f4d4436285df145139162b886168af3056c2bc4e43a9ca0a6a71fcc3122ed0e9e06b83a69c6f16dc2df86389bdf37bc87744f189e260ea4b0c69f06e20bfc10d89609a4b3f2c8359003231a44fc1728d249c4f2e14a048f209c4b00e49fb97169c3f084c06b8e6a9c3b009c1c590c49c2f00e401b8e4a8677197c33a86730675020604480809ae318dc6b84df1847255d251aca3520d137be8a3908f283a39ea6f2c0db04261c8a6f0c093012a3922427d3710c5e189c4274dbb9fb214b4804472384ae1c8c4694da9a9ee4a6c124845493eb17944fa4d8ba30a42648a48e87241a45ea6c4c3d52431) (q (ReplayFast.packedGroup 6 0x36da060c637136d008e00281730046001405385c50b66151c0bf827708d203a40e985c50b6609dc4af840f192e321c12b80c1145103a60868a6301d10436053800508d256f2074c00502fe242a060c0272be614b4c6b402382fa00160118005018203a40bc836d04d903a60118005004e0e2c339865f31aa2f22011c4fd004600142e285b3018209dc07498ef081e043464340e9804617142d980c104ee00140748a631b82043649c8e0681d3008c33a85c50b66030413b854730ba029c33386730cbe5dcc24e40c182ee0012011c179000b008c0c180050182008c1b1878e81830d6c00240599c7a351c2968e2e8047001407486d1000a0604086865f23be029c002854728a6060444a8059021a009c1c595cb037e24e407480c109f651b4b9d802904e60b1c011819d2e5e353a139cd331aa6334c68a8d811b42006410788c1139506fe00281bf0efe03020dfc005021a22542dd85b306d218e2086c895082e35146718d210032618202cc005058a197c33980a723d2380433385bb136e388a002c027007a17142d983070a96043413b8c7b31de257c2078c8704ae28a402c83c51aae224c2a4861318fa332415a81430f020014acd405984ae35946718c9b041a01640a194912615043618381bf0cce19cc33685430cbe155c1cc827331de0434923824d23d2022c0578c49079a030407a84db2c622e0465a8129070e184c6cb98e313350e1e5c080c1004e0e2c38094cd000636146cb838684e70c1c2ab854b0b7616cc139863d01d61b462098801018109ce2e285b304e6009c1c595ef082e36646ea8d6514be094c43f4557ab4a029c2a58939060e06fc2dd85c50b6609cc2ab863d01d6104c05c946d00521bfc0ce80c107ae058419593311a9e334c6c88cf68aaf06fc05386670b761bdc27e87008a970c1c0df80a7004e0e2c33385bb0b8619cc2d986d10a9618f4271818118f6155c37787290b2e340497b87f117022f1c7508d291a211ca62d985bb060e029c0df86d10a9618f4658808b010618fa377c181014e19cc2d985bb060e06fc368854b0c7a199c2e2866d0cbe09d40869365011618fe27d84388aaf0d7c0df454b8cce16ec4db4307860e0dbc2a1971d01810c1e0df8a631b0a150c2c786130302564406083db2e3a51cc10f830731963444c308cda860f36143b187290f0e34ec6c798c31b4d06fe2dd86730b66197c71181bf0a9618ec46998ef1c020c1a2a5c543187e163a0dfc54b030231ec013803d1a8e39046728d23078a355c9238d83009a06fa2a5c0a71c46170c33992b7044a138c0c0849d8b8a16cc13a85bb0cce1bbc71e8d9b1d41029e31f849d014e05e40bb836d0aad029e31f849d0a9605f40bf85570c6e029a2abc74d04db574c136454b8aae18fc24e874d0fe22e042a595d3112e18dc20b8a5e912f155c1b9855703021e3e6a38db319ca22f464e45578c7e12743a6835b06d2359c31f8369093a0d6c3bf874d0fe22e042a581830e9a151ca2988d30aae4cec66f8d46893b18fc2dd85b30f1e05cc0bc817711e224e41b3836d1176127433a86670a86163c2ab82bf05fe2fd46f5478f8c7e574c31f88971456216c0be889908d239546e089430f1e323a42dc8990306574c013838b2b96199c33a80c12b1a152c52f841724e20afcc5d885b05fe29840aa849f09f604cc5a7c0292e7529860098d4317cd297e6a28db11aca338c6908019199e083c7124a2b8c7e22641b485bb0b6618e4ae988d39c82009c1c585432e12573244cc5432bba388a44bc63f02fe16ec2d9889506c6127244ad8d501811dfe07883d719d918fe27e863f02e61dfa449c543145222ac5308a5e8eff18fc234877f06de139431f877f02fa24e45a788930fe22f8463d85c50b6609dc013803d2b4a38ac4af840f1ad2321c12b80a70c260ad498a878102964c9468e88d31925224e1b785b30b7618f42e282772b4a257c2078dc11ad2095c4498a2b02963832449c543009a225444c88930fee225a5a7c5430b1e2d3c61fd8d3153d2d3e1b785430b6617140be82770a8e61742e1963b079e38ac5a78a2b19d634fc00d80a3032a22ca5a7c54730ba356c1068d8e94573be463d8027007a1c549928dc1191e636c6e2495f8b8a16cc13980270716257a3bfc17f0c7f13f4060958d0cce16ec33985c50cea19b42d985430cbe1dfc0af8b4f127205dc478853318a23a24009959d199613ec0708bf3011a18fc31e8ce12e3a080c10f86fd2b060a745fa8cd51a2e368c0a28e248a6717142d9817704ee068c25b850109ca150c2c798ef081e321c12b85330fe6029c4068e1d082e28b45108c3f14552d3e0bc877f81821dfc2d985bb1a3618f46288cef1d92060a3bfccef06de56946778183018236ac2e285b319de09cc060958d1b9e0dbc71587011a362e04013803d0716150c6c28dd9093e539427d8003054656fca3680b9011e1dfc0df8d2b194a2d3a3bfcccd19aa1dfc6504dd992723764a368d4f1b81373e67783749b570f5ca664d1b99de0304ac6854307b6163ca39963b1d12080c0098cf32b3a0de45318ce1293e336a677c54719de0d0c0e94cef99de030468d835f030256345c08501004e0e2c2dd85c50b66340413a85971b5618f47448dfe9b571c0427d8ec3096e13cc57f8b25240e2d02694cd4330c236aa68dc18118f656345c08d23248e) (ReplayFast.packedGroup 6 0x14b204387800a555a1c1c00529f50cee00294a8864b0014a584307800a4932181c00509490bc600285ca856b001433c429f8bbe1774526427f86fa0ea213bc02d00660fb44214275aeb66142139c5fb0ade5502136c68115f5099e5ad82eb1739095e6278b7b05d62ee2121c67d300621143fe86af0be615c412187f683a71a240e94253800a038c24b41d38be65f9a0dfc00504ee0adc9bf419f8d0e1aaa0b2c68711f904360918a988207180c72b40e98c060c92060c4e9195502be1eb8c76814f03c46b840278116009a04ec0dd120102163438b8c80ef02741c1407585e2040a039c5d3111d01c6608972c80b30164a874007800e432a02cc5a50b45015e1098b8680ab48a449e404790261d72013c08504fd008e27684508037177c3254019841e4c3a009c20f2f710016002801300b2009c1c585c3003203bc1eb816502de57fa00cc0190036004c2dd85b32d5e18e200cc0050026008c36980188047004ca428058803300148fe80190026009c1c5841d02ca05bc62e87cc8037004c00c8005004e05940b7801b07ee31745318c9c80370014013838b0b8616cc009816502de10940b8865f0db647f43e680198026001402c80471c6601543098023003605c40b780191a3d01560028013004e0e2c2e185b3003605bc21288251c21011e00980050a86163cc6a83db0c263654b1d81651b5a05c40b78dc91a3e379464a401986da001464a8dc91b2a355c06d872280270014013838b0a86151c00c807500aa015c6fa80131a82638c6a2894f2b46073c8f4895d09da316448840138032014c0098df500ae0154023805100ea0014013838b0b8619cc2a380af014e14bc03883f308ae31646d281cf033e01ccc5c84ff18ea33cc8fe8e5d10e101ce6fa805700aa009c2a18d5d28ba15244a74071814e0064057807100ee0014013838b0b8603a403995ff18b901ce0028019014e01cc038807500ee52748f491fd0f31029e00c810d014e120cc5c40af803237d402b8053002601c402a8077000a009c1c585c31a0e3824060813d087257fc1f98da51241029e6fa80571702014c0098055008e0014013803d1a0635f47028e33027a082c1be8553004b16643864019800a009c1c5801930423124088801b800a059200cc01b0032001402c8189000a2a6c0b2401b80b2594c00cc01b037e15ac2dd85b3004a317405386390c7a0da4ae9801906c6395200ccc5d004e0f1400c88f7191e369c0a49024804b151c2a28005003606fc0b28111006a47f42d9865f02f6009405786db0dd234ec2a381d3004e0f1401e80191c4623dc6e08cb91ab601241298d8f25aa0da40a48da6837f006c02c8005004e151c2a28165037e0f5cb2582571a8a00640888035011e55cc64d83f701521c943d882670a56390471c886f2b1a127c6cc8b812b3a35a40084267804e01ac09e838d1a0e0df426d8e0884af06fc4bb97ee837f016400d8d3b1c360064002816502b6009c2a198d512ee0f6cc5e92192c76080c112811104ae219c6bb8da7191e56340268149037d095e2a38545006a00148fe85b30cbe05ec05786db0dd2363c6ad82531b8106fe6708010803701640028027007a0e2c6a0801902ca056c0df8e33078a095c1f9841d08ae0f5cb2580eb0906023468f82030036340c025813d273a0e5200dc483000a009c24f84db003638c470280992c4610a465f4257800a01640b2815b037e151c2a2825704da099c088817b006a357c05781d284db00144378e3484cf001412b802700b205940ad81bf1c660f146a08019007a151c6ca8d5704ce56946d681491962020c10c96271afa184c02696972629099e00280270716512c6974257800a38420dfc0051a820064013803d0a8663542c7897707b662f46ca86132c76486410182251b5a35f40a4804d037e4c549d398c904fa570469341bf800a009c1de8e050fe23842086c9071bea015c02a8053000a150c7198d7d1c0a32cc77940e98a86245c488856f121d03066fa8e1a814f150c1338beb11562fc202cc66d000a0cea011ce35000b001401186730cce016403b94bb124a37d403a85bb0b8a19d42d98547018205e495d817706da06a41b5829f04ee14cc181969f039e2fd407440599ac2008e27e800500e201dc27d84390b6616ec0028df50046140402c84fb08d2029c086863d06d20d8c42d410d896e1c04001895312c610f44894059800a01dc02c81bf18de0434002805319d637d402b8b81002601540238075004e00f42e285b30a8e56fc12b817d04ee073c96a8e5484af00140df805904ae1bf40388077087d095e08681bf000a01640298ceb0e02001402a8df52b7e015c5c08053002601cc038804700ea01dc013803d0716170c2e2818308264b54a4e824d0c5506fe00289071bea015c02a80530a8638bc68498d92776382a086c00500ea060465880c106c601546fa933b00a633ac02b8b810026011c013803d071617142d9827525aa165a060c005014f01546fa80751962015c0cf4059800a388c6fa805717020154023805300b20da46b58cb680b3014c6758df500ae2e040098055008e009c01e95bf25aa34ea011cdf500ae015402986670ce6150c49298b9191624d4496892f0ade57ccc71400589fa029c333800502e6008c2dd810d08d2030402c410d800a05cc08640e9804e37a46448d55241a)))) (q (q (ReplayFast.packedGroup 6 0x5aec41d837b071e14bc3d0911d0e2a128409e8fa2836b448c887841906fa1614b7e838e80fb448c1e2911925fa442200ad0ed035240bc73a80d90446421401d80830116021c61a90bd036a08ac8918203220201f476687b31f4606548908fe7012614b488e884f0fee050c79f846d22121cac39287210ece1d44b75828d02fe447c00a88c0909f0f141e09109118a443a3fbc0d9217a013496a47b38106022c0438c350456088c84290bd035240bc73a910101b2448c09e87f7223a58343d947f7827a440473a80d90456448c041808b010e30d485e822304061fdcb2c8f3e8fef421401d804d08da44241e2924f0f671d2c3a68fe68e5739d404980d92bae5914146817f223d01f606c90bd009a448c048828b2c6a1cc43b8950103be0b74174855108323e8c03e911d0933052cc164205840a39d41848203010e022c1898fa302de3cfc3958c9105ce42f410f8d9126f908167f380ef093206a49d0820507060c4c7d1813f0f663cfca4787390e8a01ec88047b38126448c7d1813f0612080c0458d9d08da11c488e937d223e0f1c22b8ecd0fb6281c3ab84e902d10816052808701160c4c7d182252432421485e82e71fce024c0098f3f08e205c4102911f04e252542768a308933442424c81a92212448c1e283131f4604fc3fb87b3223d1fde04580ef0c7d1ece101808b1b3a27ec069884e89330294043808b01de0c4c7d182252432421485e82e71fce024c0098f3f02e605c488f828d07ee52521c1c3131f4603ec7f34313835244643fb8f3f0626051c0a2911d21da0f5c24c43138fee3cfc7f380f9035244640a88053062643b40ae912309320f5c1c144999fce0d7487c9215063e4464077815100a60cac0978105065a263a1c1d11d078e3cfc04583d107964424887810b0e721cfc3dc87b3116261fc1c184830fb215bc13f4383ad0204c2189c7f71e7e3f9c07c81a922320c2445e87410f260e0c1dd83d707b24474891937d06261f6416e848328910e0e7f388bd0e721ee40d491191b3a0e0c88484992976120c250849f221e44841d28429109f115c7664499870644240a88053223203bc0468fe7117a1d043c983090fee3cfc07c81a9223a0f0c46682dd2892120c3ec937d2432126485e438382a2014c88c80ef011a3f9c45e87410f2606a43fb8f3f07064474427813505ba23360098313210a0894891484f8706213c46681792e4243e2466d121223a14a488f484f9fce0e0c241911d02a2014c88c80ef011a0c243fb8f3f01f2213c3ec937d044a486484290bd00261266171910087070544029911901de02347f388bd0e721d4446694bb0946126425087f71e7e3f9c07c81a900a636749d0846508d6447c26e86e9126e0e0c460808f08aa15b2466c49f2c6123067f39121099605a245ec7f7291e3cfa45dd66d1d9922ae87c8179223d09ee138827b1be11fde97c810102a206a46ce87f7223a05cc88f940f05e614a489096a1221e05bc73a972b0906243491f805303620fb488483f715961064445911891530bcc17b812a91330f6490c4897a8f23b3244ac1a306e9224e045820307620dec9e2417582ea43e2447c4cb012662ca43fc52f223d21c69748fa290df1cecb52486781aa44644828ecc90b700ccac7484f87860efc884910f07025232412cd9d0296052409e8143223a43b47d18f3f0fef503cb9582f705e611bc24c82b486f308ac60b425982f60de2102c3d5014a05cc0b8828d0fee03b41148339282a1f94029846d040a3ad48578fdd21563e4c851809101f61234c59837f25ce4cf2102c03704b2081476e915f22de3edc8ba8fef0122034c1df81412dda1234a3e872526791fde83d825921991fc629691348f330e6c20d478f9d32398c2968e948f0f17e42b8928328cd1e0627983308ef713ec660823a8903120426e47638e5a1c7c69b80bc8ebb0c7c69c474d81f60ba408b4729850e63aa391c4a503111c760898a448ddf0cdc50446e987064cc2266cec7165109762ef866d0ef609720f8c5fd0a7a0f9435a85df046607c473b871d107e13344a046db81aa10ba0c2c3b503091b4e2f98e4485371a0c27e83470d9a1b6a0fbcaf7068e07dc14d86d18d9a213214dc29b0d9e0bac1a38b9d0d5721342dc927c853712ec57d850b30d507de1a38b5d0d06477c5ac850b097661ac5ad41ab83de0afc97d842703ee3934122829b1a925a1c0d5831924c5178e2f197b10df60afcc0392fb2e7239ca34ac53b0aee4a0233cc5772a3519d62e88958895b0bec25646738e6a63da336c5df0d89199e2fb92c08cbf197c4558abd0aee2afa32fcab715662ad2325c2cf14d518e60a094868c5719f49de4621abca3dc22f0d65122bd172eb9581828b8b00a4065400b9d063fb47da800b2085170e4be90d3138d16ee33182fe8b670d3c54e45af8bb2178451445a58a7a17fc2d745a388965dea2cbc6951ca1156e4b98bb4800b001431042b9800a0ae22abc0050ab51026002840884c70014131454b800a213a2a3c00518f115160028c548a870014b2d4533800a53f225ac005096908b6002822c89ff001496e44db800a4baa252c0051b25127600288e2892f001446f4457800a2332228c005293110fe00289e0887b0014454412b800a04aa20ec0052c91105e0029220881f001490f43ed800a5bd21e6c00526fd0a4600282908733) (q (ReplayFast.packedGroup 6 0x1bf459f85d10d6608dc2fc8b1107ca000c2538b1b0a3a5c142258b392ef616941cf87d0894f1744359894d0c8e19d223bc505162110661c181a9066e28bc19a8313164e4bb423b8a7b069e49e420c447786262c9ca0292d288330c4c59392e1251a2c041c7c0b727610e0e4cf838f06262c9c37e8b3f0ba20e0c53d9785163632b4588438386262c9c2748ca9108e17441c1438f86262c9c5a38a0116210e0e5888237314d0c4e4cf91cf06250d7653d9333145d0c4e189835d0aaa1c021aec313168a2c0446886fd168e0ac43c08aee85630ac4c178b1a85632c442ee84ed00464a7c517885506860b143e384f32cc6611c158431389ee1b349f642e981b2035474195db1db509662258476847f0d1c27842058fd22154417415f8dd2128c9fe40ad8cb608fa03ed389021501d60c48473030500567f38075205e0c4c7d1807d223a05041c180ad1e7e042c39c8751040a120c0af9121002a14842648169135a023c45d4205815a3cfc03a902f00fa447418986391f45057e0568f3f00fa447403a902f062621c2056c075205e44640b78e751fce024c0b890f902e60e0c03e911d06263e8c056837f0e8e1d4c3ae9100815b01d481780ef06263e8c241848d221e0f2c9e992312bfd01f603e911f00ea40bc0af83131f4605cc79f80ad1b2101f603a902f02be0c4c7d1820504b243e488c80ef07ae485461a8383217a0ba403e8f3f02de11b473a8fe72212024c18f83f71a721d543ab87490e4e045c03180a880fb44641eb807c84b3081403a835d205d081603a902f06263e8c38a8075205e0e0c87680ad06263e8c09f80151b3a05bc73a8fe70126081426584e722424ed424181190e8e4c9499e80a91d9a115c4e8420580ea40bc0b78e751fce024c1c1815f02d21d5c236872722120fdcb4a91191d9a081448240ad87ae446203ec075205e057c1898d911f4501d67f3801500ea01f488e911907ae01f488e80ad071e11b4884845f223e09647668095002a14ac88c912108325cac7d193b5135a1d5c290872723ea5914ab98e7488330e3c88f852b224201f488e80ad08da442412c8ecd012a00544128483093e126c7d1910f01f60464a3e837d077a1d1c27393a4871f01f488e84690159096688c807d223a00546ce81b587ae115a056d8611e7d01f644a807d02fe21fa03ecf3f1fce58e403e8e7501b20054412965480fb060443f407b8e6e517a03ac0d901aa225c73a40159fce01d47669119035240bc03e8e7501b201ec9928015223a02b47d1813d01f621841f986d9221e05d6ac2961680fb446403a8ecd00fa51b406f8015223a06a4817852f223e57047278a3680fb005488e81a90e5640ba03dc0ad1f4606a4817874700f60e547f3407b8e8e44040568fa300fa0ba485e807b002a447403a8ecd1b3a123488795c1052e0a6488c83250db101f60d4902f015a3e8c03e8fe680f706a48178e7501b21d6c05681b4802b44640d4902f015a3e8c09e80751d9a0054482815b02c23cfc87691011a7a01ea056c0751d9a00540568f3f029e05d4482911882eb01d4766819502ea4482056c0751d9a065489081a9205e096405681a9205e00540aa886684b309640d491c5205d09660d4902f19023f9a03ac0751fcd05d60d480ad205d02ee24185a080eb01d405d81a92202065c14590bd29ca4c3203ac1a9205e24c403a8fa3027a1cb43ac94fe815b14b488e407584b202b40d4902f12621cb43ac80d5017606740ba84ad020206a48178d9d00ea3d8c24f84a7223a0ad42978473223d09660d4902f12621cb43ac80d5071d0566173807c815b06a481789310e5a1d6412c81a9205e035449880ad08320b740ac8015063510663968759035240bc1c7d1c51e7d0966b8f90ec836b39e47d14175a1da05240d240ada17a06a481789310e5a1d6406a81a5035240bc49887310ee224cc842801500d235fc0d981d080fb04f4a3140159fce05d400a8083011606d403e80ad205e0c4c7d1813f083205bc0b98e75223e024c12c923108da2ffa12cc483093651f42659120815b06d41f980150346052412c80ad1ce9096603e801506120e3c7d182590833021c0458d911e7d0e3e03e8d7902e901f60da83f3002a44740a6838f1f461ecc73a807d08311ece18980ad205d1066189887f205d0e3e00a911d036a0fcc20c902f071e4c944308e750e5701f443f438f802a03ec1c7441981f610641c7c747071d1066992873b0ea61cac73a96951d9a064c20c472b82de5b9c79f4419a2020c4c7d18383012610643ae88aa8e2b3cfc52b95e48ae7024c6fd448f81b200dc54a417582ea06d6041808b087244620bac015061205d4189837682eb05d4bef801482eb3f9c0da8ecd1f460fcc00a80fb012a44044ad8747264a1d4cb4a875d02ea39d20dac0151f4604fc0da911f07e6443c18481932242295c7f3848f01f604743a387532232106473a92fd2212586c0b78f3e88333f9c04988c0836b06d488c438f92b644020dac015036a40bc1898fa307e6443c2059109077a0df47f380fb2202256c9d28746836b01f473a83f3221e013c00a8203029244642059109077a22fc7f3407d8826446200ad11921da08ac00a807d035240bc11190850076020c0458087186a42f4026820325fa44242b9957329963b241f984150c265e4c88f88d90c16570476680d5036a) (ReplayFast.packedGroup 6 0xbec2a5441185ba017c02e80690a8214fc29e8411195e171407a81011a26334404a81450e0a367c3b782f503c235b22e2c2dd00d601a409c8c710a8214fc29e9545083e48fc2418dbd07521efc3ba81e10d2910460358069027231c429f853d01c21714aa2841f247e120c6de83a90f7e1dd420886959ada0bd417c854b9b3e04ac0a28cd08823150429e81df03c209f416e80c900524cc2129c54b086e4e2c20882528c8b1804286842e89ab143427684d50c8a4f3a1fed3c924963ab2127c3e10bee174c3e387cf101a203c1fe9361049e554a275c34f055213aa333d5531036178e35983e50ccd14d62fb86948a6304a422a44f78a0e168219fc33f0d550a2614486fb119a0a2437e84f70a622ebcbc289c08a6313b429897a109ee26ecc348bb10d3623b2298c4f70a622eac5d88b9f28024a5445d4531af0a1a744de94130a02270c4dc8865103a22ea27bc4f70a622e9c284855500e64e045dd4531938613de14486fd0d16177425d940109da1f8c3158849174a15c438884d12f0614c226bc4bb280213b43eb428987e6135c29a84f7272e146c144881309a24e5c28d85e3086e22fc2b8858f237522fe5d286a9177113de27b8535117e135c40984d1175212ec46248c18ade15c45e044f789ee0d1cbfc44f789ae120c27b8521272d14d629a93970a36270a45fc6bf11820a2626b82890a6a2ef45d087e38cfa12ec45f42898a6a135c14487e28a6b2e9c5dd84d70b22134434d920e89af4e4426b98931765135e26b93911761135e13e9391272e204c28084d11376146c5d59401107e4b8c27683f309ae0f8c4248711108e1f3c2ee86af173e4da42fe9755097e14d4217809731d501ce33e8072919b23345de8bd30fc62eccbc289c48fc72ea427387e2919b15544609893138923164a28bc4918323042aa89c29183155446097a11375230633e84bb137222fe28493ce917b1bf493146c189d21b0245dc4e90cfa3a6c3148e6f17d122ae34e969e912f263c175898c912b196cb584281850206fa108c211139509e691a8ddf04f10fc61f882f08c331864819488b8c02135211ac097046e08d4c29487f8cfa2562438c6fd2aa1097619b823304b921a6285926d28ae49720f6c6070b1a07b4a064867878e4692431c1550f391e063018a9680a301443c0460f80a2183a3bdc0510ef506ae02881aa83ab01440ea427780a209da3bfc0510efd0576028815c90c30144776484f80a236a2421c0512ffd20ee0288c9e83eb01440fa482f80a23522195c051065520960288c628477014411d444180a21102137c05104dd08b6028822c837701440dd445580a21152038c05100e120660288d048fef0144470479d80a21e723f8c0512c511fa602889148fcb014444547d180a234623d9c0511a191e2e0288cfc85ab014416a473780a233a2198c05106611cae0288cd88e2b01443f2470f80a2335a37fc05119811ba60288cbc8da3014440c46cd80a2329a1f3c05107cd113e028844e8d930144421469980a248da01ac05100690236028808c8c7318e43c58ece8c733a7c7c146198fe244e22ffd1830a5a45fa2f5c4e91d2d135e26b84d907c62bda2d2d53d2c3916862fa861889e3173cc3144eb9dc23baa26ad2050dbd0a9627482a480a74334173912a80a30144029925b10c513261a19758895b173c63644a78c0239b223bc7d70d911166282933886bb175c4cc431393de27c42bb89ea854b4c6c363429b8d3213a473442898a064e3a11cc5dd0c021abc276850d272a211c41f87c70f9e4754901936125b21b7c37c82890c9a5f5a118ca1d066e2b7a0dfc07305362d12039c1bf15de01cc11c82a514f6267c0d49411145e0cdc1188b01086e62a48b49069200206040bf88a50bd508c611891cf164d0a9611c8231164e01cc1528b0109e610dcc5442a5847208c459382a5145e0d0c158d3f52e460f4405b94b91dea0d12152c231164e06fc5779333168e5d7c4cf423984622c9c0df8aef00e6234411c8b47133e0ac45808ac308b20d7211cd2d7133d08c623b8b1b06262c0427585dd04622d1c039823914f6204c3088b39054a2c4223bc231168e01cc11c939114f50c4e1188b47047229ec039881316724e4458d86111622501427492ad054908e60df8aef046e08c45a3807309d2267c4088b1b10262ce42ff823915ba076c9948b10847308c45a3807310222c6c27497b11622129c59f4231837e2bbc4cf81a9258a2c041188a7b266628bc1a1838e84634b145809405046228ba0dfc1bf260629ea0dfc8d1037e1e0459341bf80e61c3ca1c8b4680e701cc51781bf23fe2bba039c073167e0c4c59386ff0dfa2d145a382318bbe4af458840738c2601cc38084770da101ce23b81bf15de0cbc23b8239037e2bbc1898b2714f608c42fc82a9133e48041968b1b0cc6140c0398b11160219249f38b4488ef06fc93b4239837e2bbc18991f1164d06fe1898b27047206fc2738b00883317ccbcd92aa837f06fcbb48b448707141c3f4885510d2135211cc1bf168a08e4517823306262c9c35986fb0dfe2d1c59f85f516622c441f297bb040908e60df8349168906fe0df831309d22c9a0dfc383066e28bc19a8313164e1b344cf8419168e1ae437e8b3f0ba211dc2568a7b0c225e14a02891b04722c6c58081bf088a02948e644ad86262c9c20c8b4708ee))) (q (ReplayFast.packedGroup 6 0x14fc29e83bf0049046e006940f011a03ac0c140cb807200dc6688c85029e03ac04640018002374c1e380191b0e085402f8d3103720322000c05f1a6200646c3800d18e2046c0008d6d019636f409581b9041a60fc6a8412b807604ac42d8d508373013c06e800d00ba14fc29e924f0e1a1d7c3dc83a909060ed48e28cd0825700dc7c88c8481970e042ae840d0195000610380008237017c0958d30819757b42af81bd2e1e0bc2053c5410a7a046a041c0191b0e017c6988083010e080c05380cb1ba622646b6800102570efc064cdbd07025234064411b83be0a0c6da40cb8406037402e83c7000235b410e8d9f08221ef4b19400181ba01740008caf032a03262968dcc800301342a0853d050a077c38f87710e1a1cc400080bc814f080c043808300be34c41e880191b0e00342a0853f025e503c689802901ea334405380391b3e206461a8dd31ada0f1c02680cb023632bc04a870280bf0f4400c8d87001a01742a0853f02a233c407782031a26017c9fc940f005203d46688039014e367c40c8c351ba635b41e3804d019632bc06b809523ed029e014853d0a76029c6e98225113235446b694a504fa0a140648cae814f3344689841110121cecb73405f9a26080c0a880191b0e150429e818f1b6a32bc06b82872bee1cc43b887bd03be35b410e8d891b3e10446e940198a8214f46df83d101e202ac6cf805f1a620544678872b1e5a080c6e98d6d0032370c20888070e3e07841718db480330064b88405f9b7e02ac6cf800d02560ed466880a71b86218c10182211a26017c6a840a7814e36fa095cdbf07a200646e180a78a5e371c6eb840b014d0066078815510c61cac79682211ba635b400c8d508157089c055410ba7a636f202fc7730399006629d812b0ed61efa006c0191ada00340a9805f0416081c6e98d870e5636fa055c3d101e201fa02fc00d00be088c16e85410a7a00646b681e10e3e1d640858cd1015636e46df83d119e201fc69880eb23ba321202fc2dd0a8214f400c8d6d03c21dbc3b280ab1b7200340a9805f1b8614ec6a881cb049a06e41e38dbf1ba61cac1158d87266a095464241b985ba150429e80191ada07843b787650a7635440e5800d02161ddc3f6877519a200e40558db902a6013402e871701a220646e98585055e0e4a085c0ab1b72003417b82f318e20fb2055c00d1b6a054c00c8d6d00be370c16e85410a7e14f429d83c30156334408082fb0416081c6e98d8707221ed43d687750f7207941458caf06720f3c6de83a90912120c6e68195026102ae02f8dc30786017435987a90e8606e2006c0191ada017c6e182dd0a8214f46cf820903c21dbc3d0800d05f236e2006cd9f003235b410482dd0a8214f40f0876f0eca1ba466881cd1aa2017c6e187770fda10446e9873b264a0174a91958f049a00cca9083f3016e042c642800d015507362a0853b03991ba602f8dc31b3e0b742a0853d003235b410481e10eee1fb42088dd30ede4c9417d8db907aa11c46e3852f1a6205bc6898c850dd208a41128d872d323542374ccf11b7d161e114871485f70b742a0853d003235b40f0876f0f42017c6e182f98a7e14ec3214019a48e017c6e182f51b3e14ec29f82f905f631c400c83ed1b720f0c1c887b50f5e10446e987a10eb6053c02e8d51041e1ba4698858701a20692374c05d02e605bc6e38c8513f603442c3c8991b7d006617a8d9f00be370c16e8cd100321e3440484111ba660fc45a8d50882314f429d86a7042e0f1c2c3401999a2367c29d873b0eca006420846b38a7e14ec1c846ab84361ba22e2c0dd1b7e361c03dc21b0f39017e03d805f19a2367c2e282dd19211716104820f1ada10469238d5080f701ec698805f19a20b742a0853d05ea35b420881e10ede1cec22ed6391a25104610383939b0e0da46eb407b85ba017463885410a760e4c6e987e91b0e10443d4806b1b7211ac22e807b08a235447628d9f039a1e44911441180be171466843938726017c66884111b7201ac34ac7a90b8b1d0c689805d291d104616e8c710a8214f4235845d08a2367c10b81e11ada0be417d82b48727017c668805d0ede1cec0dcd48f1a2504ae29f853d090612846de83c1075101ee1e987e92b1e548c112803303721fc4477952080d714fc29d839111620eec6de84a12975017e16e8c710a8214fc29e853b00be01ec69881731b8e01ac0b7846d1ada32146dc81e107ee1dbc3d0839280bf017c6cf8c71041201ac6b6407b85ba017463885410a7e14f429d846d1b7201ac6b681e10ede1c7c3d087590722019c0d2406b85f20bec095405f98e222a202ecc7100ba34c40a1814b029204f46688dc31b3e33d4454805d1a6204f467a814319a204040a58dc300d614fc29e853b076a55bc241846d1b7a59e46dc405d80ba018c035853f1a26017c6cf814d028a04fc6e18cd119ea379ca0783b51b9a063c24184a1195e36f4034c42900f5017e1b58dd680bb018c03485410a7a0b7402e8dc3028e05040a68cd119ea367c17982f505ee344c6b681e10ede4c94638817302de371c64280932c8a0fb46dc405d882233d409d8cd100c6017c02e85410a7e05cc0b78dc71a26321407d80930e061c84b22846d1b71152e0b78c8488230b7403180690a8214f4208818f1a2636d465780950a9635b40f087352c69152e63882f505f2) (q (ReplayFast.packedGroup 6 0x84484b407d82a605647a7849f22de12ac8af83bf009e41140a5848302be05840ca8fef22a23b746f080f90e5245a487c80ab0e5645648bc807d139615fc3ec41619bb601d424e4159893e45bc822815f1bb606e40ac81cb093a11cc0b041cb839641140af849f22de06e40ac814b032a04b47f791511dba45a46f0872921f203c476588428397411424f916f037b05f40b041b9807a456423881618a5e45d20afc0d901aa3a14b478edc82b3053c09bd12b093e45bc255915f077e013c822814b0aea45a487c872b25aa085c8bc412b81ba15d2035c06b023b52348b4411b835e1caa06fc139027e04ec046912b1e9e0246111809081a3026406f80cd28da0344194843681a3037cbf7400d81ba035487c8edd1c5a035476e809901ba43e48b480d11bb6101420a800c821744ac1048217219a60fc8bc40cba7a6457a064cddb01a645a476e80a78326115a048d097043a4334115917901161b4400a803b0406021c0b78fef1d0a0a3406d989b0e4a1d9cb75915908ea02447db846d1de245ba048cddb0202118c8a88451050604bc37c818f1db901b60b9917480d70efc1e1915f0702456202fc04d06ce00541468d4d22a101761be83bd07190096b798567076900660bf8c7e801b0a440664001800233d40368cd101ee00346e1801906fe1d1c0008cf500da21bc668400d80da36fc02e8025195e029c0068db9139a2fca02ec025195e03246de80a7190a00346dc8dbf07a2000467a805d18e255a422b840b1a26064c6e385731b99009629f8541000233d40368cd101ee009402580a7190a024438287470e5e1c0c0648dbd1b7e017403588232bce63dc1d082dd04fa229c0ec8d6d2a2e354402f820f1b0e1dfc6cf406b800233d40368cd101ee009402580a7190a0244069806a8193029c642800119ea01b466880f7004a00346dc804b0a8214fc1c0965109060324657809125450326065800d1b720e040538c851b7e594424180e52e360fcc06440cb814e32146df800d1b7231c406880d901b6034cb8d8d311b0e32bc20094852bf60e1a064c06d19a2000467a88230e8e4c94b348d12814f00346dc92fd1b7d01b60068db908da370c0368c851a260064012800119ea012c2a0853f01f6024cbab406d801a36e42388dc70a5e05bc6984025801a36e401c803719a232140b78d3108da370c238802480d7150429f939e803300346dc800119ea120c246810a801b00646e1853b0a7e00343214049ac2e535c0244019803233446df83d7000233d40358d9f02c23642035c01919a200340008cf50a7e14ec1c888b12bca58041e28dbd05ba0b9c2418dd3095235b200cc00d0a7e14ec00c8dd3078a0e4200cc00d0a7e14ec1c8806d077a36fc6de8019195e039446a8dd68033056c3958d8707b6000467a80190fa248646cf83a71ad900662a0853d01d6321400c8d6d050a19cc0ef401981d632140008cf500ba157cb3a824b0066120caf6840705ba09f44b8811c801b1ed43d687a10eea1cb43ad800d1a6200641dd806d00ce0f0c1e283bd1b8636fc6e98dbd00d6361c8e28cd1014e03940758caf190a63dc13e82851ada59d40198406814f000467a85410a7a056c3e892191b3e62c46b6406b80320f146e98dbf0786370c3d48743000233d402e872b02b6528c6684019801a34c43d68745000233d400c8dc30d2a33440ad806b01ba17146c38dbf1ada344c3bf81591b3d01ae0068d310f421d6c0008e7919e9017e10982151b3e59dc6e94049891a216200cc03d0f5a1ea40068d310032344a012c52f1b8d00663a2800119ea012c02e85410a7e0e5407d8483091a045c3818dbd05ba023c04a8093195e321406f80cd1b6a1d346b682930952361c6e980dd042a01ba006c7a90e86000467a800d2d4a3342006c7ad007a000467a804b0a8214fc0b78c851a26024c07d87028003003400c80251b9a01246688101000236f4ab78dc30a5205cc6e34001803200340248cd1281e063c65783b5090600946e68d13000236e429f83bd00d2034c2a540498032344c0008db9007a150429f80f900d6063c6578049012a1c0c3d6805e80d7003400c8d1301f200046dc805d0a7a5124241806b0f7621646de84a11b86531417c406b803200046dc87a100bf0be40358dc2804b00640a880011b72003429e81911dee51244798dbd0906370c1df827f2c3e1aca00cc0011b7200f42a0853f1a6200640128cd100be37340ca8caf1a26012406a809501f21c0c4e7405f80be34c42968dbf1b86020e1eb8cba80bf006469880011b72003429f853d0a76120c094805f1b9a14b46e1956f1b7a0ef4b3c405f804a33440008db900ba14ec2558d131b7a03e403e4025800236e4006853f0a7a14ec1da8483004a373424f84ab1b8636f41e19678804b34c4296852b1b8611a46e340199a620034a078cd1000236e400c8dc307861acc3d4874308b90066006940f19a200046dc805d0a764cc49fe84a101ea01f46de40019b7e00646c3800d18e20f440008dc3004a34c467882031a26017c0c78db5195e0a1c06b8095017a1cc43b38771014e35b410c81cd1aa1017e235815e804b00046e183d1197600046e1849f1b9a14ac2328dc680030f4400c8d87001a017402f8d310106032c000940f19a2046c0a98d9f0192084c06e804f077e009492784830e7e04dc07a9714804b) (ReplayFast.packedGroup 6 0x1ae00880791f6d017e034818908d245a48b7847122b20f0c8228e8501b200447db813d009603c402f848d22be0f2c97f83b1108610e48bc837b22560fcc10b93c480bf3a147f7805f208901a67428fef208a00447db80d9027a02ea02fc0d900221c2c7db40318062411202dc2dd00223edc2369159078a45e4254967700a5005e0069044802301a400b904500b645bc008852d22ed016e8b48017208a01ac02f805a80d7005c822801122ee050c7a7846900d5016e03d84a122be013c241805b002e411400891770a5645d423484651e9e456475983a50f761ee4a6c870c80f712848af8017208a00448bb83bd22b21194035c52b22e9003606c800d1d09016e02d8069802e411400891770a5a45a4041916e80b7005c822801122ee016c296916e80b7016c00891771bb612848af842922d206d476e405b825a016c7a78017208a00448bb852b0a5a45a48ba916f07ae3b240358e851dba2fcc9778fee80bf376c06e80d901aa43e47428edd01a2570420284150521016e00b9045002200c68bb852b0a5a45d4234916e802f45a400b916f002245dc02d8173002203bc0188017015e18fc8b7917700b714a48ba403982de3a12018c1a9289200448bb964f2986453a00bc15100621284251805b22d20f5c0778cf1002e454401c8370802f376c01884a3002e041419d915922d204a41eb8cf10942457c1158223043a45e484b90cd2de615242a989f6802f45a41eb8cf101de016c7f78031094612842418151002245dc097818f1dba454403580171e9e05cc8ba816d099602448a8915f22560dc43f48f2d2ac245e486682e30aa62de200bcedd012a03bc1eb915f0072005414380d7017a005c39883c10e7a45e40ae9717225500e68af82270fd23cb4ab0912b22f243341719140802f00e476e80950406013c05f80690e62005c38c8145225608ac113821d22f23a1c1d590cc80b7016c7a782dd1fde45a41eb8cf1062e44ac009909704420dc202dc031025a12848af8483002245dc0b9964f29864b6c2369175119625fcb119158806305440089177006204c4099818f2c9e3b7402d8f4f08da05cc8ac917500be3a14b6d842922d238fc8af83d70901017e018801102a204c4099818f00b605bc7a7405b80b6593c71f80e709be20048b4405b9fde03e476e80952c9e45dc74281a7180e38fc0b484df04ee1d5c40096510e66239cb2f40319fde00448bb802902023d3c02d81a92cda3a140188edd00be597c21485e080bf3a1476e80d3005e1cc4397805f264a44acaea8367049a51bc146406b802245dc214968322bd016e083801122ee06a402d405f8e7a03d4af4405ba7fa593c0bb84dd229d004603d819100be004424f961311e600bc08289610a4d004603d81510322582c6ed801100b63a1406980db1dba45a487c93710806094c2708eb90a49016e03d819100be44ac008817702de3fbc7a780f900b643e40a8916914961cac84b97ab213d016e7a7805b00ce387c76e88812cd900468b7807b00223a140b78fef1e9e03e402f912b029a01ac8af804f077e1c6c109820f21f2292c84b406b9fde03e403d80e700be44ac0a681512d1a01ac2b0871b0406085c60b9178802301ec0a881910022457cb5080310239004602f912b22de05341df8037009e01f4927873f1fde01ec0a88191291e3d3cb9581730906004203ec05f015500468ba916f077e013c0528037225605344a480110fba1c948b491592f565754077811b0e2a0894146405f80f605440c88ddb00fa433402f915080fb127432d82f5043a243477b988f005e494202fc05f1dba3fbc04a807b032203842b081510516042c05e873100fa0b74479940f311e45bc7a79179028e0f1c755407d80be3b747f78095051601ec07080bd0e621dc4085807d1d0a05bc7a7813722f21d8c39c96e703c645bc6bc915e81c3035c070413782ba45a2085c07b040e03861b390f880fb0a2c37c98f7049a1cc43b889332a96425a02fc07b0322017caa280292cd9017e03d849f095645bc8af8367077e01f40b981771e9e385c0a3805e80fb01ec0c880e126da376c24e865b02a2582c03e405f802a3a1406d807b01c20644067966d04f600ac014946f121a017c866407d89c245a49c5920f0a4901ee822807d00f645bc8b483731fde45440a9814b1dba025439490f9044e03c403f98eb04fa0a2c09b90cc80f701ecbe781952f6d01ee7f790451dba02540858f4f028601ec8a8872921f21dfc8b4407b9fde3b740aa807b22a1054e0ca94790b9504de17a96ee82173fbc0aa8ddb2f9e454476e841d00f70254822912b029263ac394828b21f245a403d90cc815744ac107810a80fb41140af8483093e12ac8af815900fa02ac09b81531d09042e085909682a745bc1df804f208a052c6ed91690a5e45d40b0825302a63b741f9840b2d2a45640dcc7250f6201720b0d04522de44ac7a7814b002a084c6f9873f291e3fba0a9d12b1e9e00e48b78d8d22f25eac10b87dc826f01f489581591e9e00e424f916f0956457c1df804f208a052c241815f22d214bc8ba84131fde03e42ba90f91b1a5eac3ec40ab80fa05647a78039208a057c091813680fb01f40a981591e9e127c8b784ab22be0efc027904502be45a429780eb22ea1f9420991791fde03e40558015042a5e1a055c15301d61f948bc8f4f04d2))))) (q (q (q (ReplayFast.packedGroup 6 0x3a2cb8b97b90e7e1c9c03040c9934602fe4c7834f12f102f61b68361001a01f4459806586c206a4983806481770c7c26888c11ee6004c85940ad9eb244c484e80131ff102ae8048f71228a004c85840a78896130c1d6937680a74a948c9404b814e012c16e836106ce0db40d4940f00a653dc19781f900dd014e1b693a106da06a41b0800d01220b740d4836d06c200341b3804b281e01bc055821b02de05cc0ab80791dd2545c029919081570b1445940a780960d841b68813035205cc4259439014d014eba280532cc615b2053c2dd0096503c1b0836706da0034037921101230adc459406f88b61852025c1a905ba0d841b3836d009601bc0328615051e4a6a037c1bf00de06bc15d804b06ce0db4048806b0f3a461a048c1af00960db4041c72b230d01be037807d86da4e8203dc9dd245501be025836706da44c41b0836d0022263c037814512f2012c16e836d00f601f4a8b81f9213a00bc0d9820f27f23eec6fb873f0e821da43c981c9062a093417598ce80fb051486a82091ff25c5c3a08793062a0bac4d1407b85ba204c90890d503b6266a03cc2dd115a170a025c36100f20cbc1b6807900960adc9d088b280f30b741b0836d00f2286ca1b89a280f3263c1a5897880df01e4037836706da0b8c7a4407980f20db479a407986da3d641b68361001a0b7478b831f051e4a6c0d4898e80df0db47ac406d9d5e01b479882e71e1101b617282e31e0501ae898918d0d4e4652034c66318e5019619682d927f1018e330866f0cee19a422584ff0601017e32d85ba80b7196c33197b505fd012e1b0836d0021008627d80b70042016c045948b0311008602d831d09f602dc02580530bda5014126805f25ca1bfc395879d07360f2c98b80ad1142158c9c5827903120db41b382ff0de20b04010405f816e17b427d85c904c210940c4966f0475016e27d80b7058a08ec088818a80a702dc1388d752f120f4437f404b822606bcb744049816e1dea01ec4e90c5100e6343834f154e4efa018d7650e01005e07d82e5027e58444ad4011807a005c006c00d002200e424580311dba064c0244031801a45bc0088fb7007212348af8483007a019c03280311e9e04ec06b916921f20f2c76f96fb0da24bfc3098551294645e4bd58588809351e401e80311bb63a140c580db22d2094c87c403da2d200447db80311e9e03dc09d803d2cae411201ec03d22be0f2c006916f00223edc0188f4f01ee04ec077843907e600e424184b927a60ec48ac837b29d900f6006916f00223edc2468038801b45a40068483007100361eb94bb00223edc0188f4f01ee04ec822800d2cad00e60188f4f002258047db40319fde00447db80fb007200f40189158807b017c0088fb708da45bcb0b80ca806300c40b78e85012600dc0b99175007200447db80fb22d203bc02f815700960fdc01e87250e421d440b484cb22ee01248b783d7011a032406f82031242045c02d8718809345a4018816f1d0a05cc8ba83f701de017c0ab80111f6e012c0a096170786457c1e5808d0192224a01ec3f722d2017c01880111f6e5914b4a806301b63b7408b811921f200f48b7848b2c2e064c6ac915e807b45a401880111f6e0f5c3bf86ab00a500e68b480310e8e4c943a9803922de0f5c236846922b245d40b78e85012601bcb224039806201b43a3875300223edc0a080691dba01ac8ac83c30e9e1f843d080fb22d200e41ec83cb22f2457c2468049116215bc26040398e8e1d4c0088fb7028201a476e806b22b20f0c01e874b006245a407781570096023401c8203249d00e63a98031007201be0088fb701f6024c0648169099645da035c0111f6e03ec8b480311bb60f440b78e85012601ac8ba81690996029c8bb406ba2d20f4401880ef294d01a6018806901a600e2034c09500223edc0a0874b0e661d1c07d803122d203bc0ab804b2bee09f403490f90e5645e4b069097044202341e883cb22b2457c01e837d009237743828551219a06cc0fd406980223edc0a08733006245a407781572db2433444c9179078e08543ed803880bf01a48b7805f22ee00c4294806c80bf00447db8fef01f601a402f9159090600c4035915f00de05bc742809322ea45bc0088fb706fe1d1c8b4932507960324b22406f82e600c2035cfef002201a402f915906fa3edc07d916f090600c40b9816f22ea3a141fb837f2b3e0fd2034c05f22b200c423484c322ea01a424d915f02de3fbc742809307ee03240dc964480d33fbc8bb846922ea017c8ac8483006200447db816f1d0a0fdc04980fb0996589202fc46d006200e4008805f22ee45bc24180311f6e3fbc447806c80bf017c742916f090645a47f783d1006200447db81411bb603ec049837f0e8e1d2c992873300d205cc22b91751dba4cf456240698062055c0c98edd22a2034cc7b9635050e433487c80ed0436526c1e8916880bf05bc018c03100d245bc0ad846d22b245a402f83c5077a45e4491915e80bf01a48b7815b00be41148b480eb07ae0234101846d22b200f4018800d00223edc09e804b00de1ea403583f300ba0e348af837b2c7d01ae034916f22d20f5cab9805e80b7016c8af406980be06f4822405f80223edc822813d1d0a03640c4846908e245bc8ac83c322d23fbc07d806900be01ac0ba915e80d70054b7d806b042a081c8bc855f2199) (ReplayFast.packedGroup 6 0x191c0bb41798ad65f34947417789761a2c3ea88391ce212420bac5090a0a30b20b9c1db09a105c68c691930a5a41520b7c1550a6505b630084d481df605c0778a9e82d714dc1d0964282d30d34aa791ed0fe90586222868b0a7a1964441415f825a183c1fe415d871654443fd861a82b36064a9281f319f10516289814482af19041e7855f043e380a0a9c4792afa06320a8c17102f211ea0a3c0b7068606240c5800d008f044402341438b1e1a6c9804141851229b209ec0b72dd104de7438ea881b317442d240a981320a6414b8544813b21ac8324093a3060504049906502f63a3c06c817f1ffa323409b91b91f8a0d7c1fd91388127050483291831ffa38548b2831f0196027474780d9012637f47e2940f026e0b7498391ab138a052c92087590eb61d443b6932502d60d4c1aa825b2bae02a41f18bbf1cc102767fe906522ca460c18f814102fa323409b8fc501f604f404e913907f60b94435888d04fa576a04ed0650282323409b8fc523723ff48c18369222a34d404e82dd21ba0874b3d41419ffa460c0a09165063e3da40c180f902861d440b3809528f23bba0a1cffd20ca3da40a18739291d05067fe90651ed2050c0a081811d1e036467f41419ffa41947b4818723720d8c43a9860826f3864080940f2e56107ca61844b08d211bc23689372362032c2b6841b0162115208dc1432b0a579a065c33f068e60cc0658147037e046c57687e710aa2034a9b8ae30cf22baa08dc3493066051c06581bf026e1a0ca9b884d09fa173408d89910d62139c1f1899d1332259c2fa838304665eea08dc11b15fe139c0a086a5025a096458784b709dd050657f83e316324984288411b8a0e06a4256811b15f5032ec198147037e08fc5928b2101962c2209bc151047e5da41a3833f037e051c3438683109a13f48ef85cd028204dc0fb844b04ce1f9c42a88530ffe1ff4c1c814d173104de0d4811b15b60bac576411b89ce141c36e811b23c20e2c25b813682831a1c36e86b104ae05044a3855b0a7619fc2bb951b103e1edc3fe882882a30cfc0a38897037d05361758ad680b3194c32a8058828f624c59a9893069228cc0a881bf028e08f4c498af30d6a08cc0a68b1482a31b3cc498b42829b174c1f08534828f0d1ca9b9893160905165f6885524b905065ab8be482774b2c6124023804608e209bd3c903e9039e073850b155104be2e48249048e06ea08ec44b087d046e1f184e707f20e0a08bc84510a64f7a085c6130101041e352945906010416a138eca81570a0462b406588d20194006810506c603dc05592a7001a0b2416282c702b6343c3ce86cd07760f4c1ed8065020a0d8c1b486250dfa18b407b9355020e4d3c2078cc2820f041c35d8722820f5fd4083877d0a3e30c48b24107976e3ac40ee810720c605244b241079b5e1c8a082c15b058e1e7436683db1c6e041422f84e0820b03dc163815b0f3a0034082851f17250416032800d2f622044055c3b5032d01960ad86cd07b60b1c3ce846901ee019471b80ab2cc61482055c2c702b61e740328469001a2e4a032c2c702b61e741648d0f057e1b3407b86fd0c5a149c312836906c65cac23497f5058a003435b81052c9a453c0328111015653dc0fc87c5020e213c252410787a626fc4b789a716c1019616e806511663fb48218fb50b3a569a082d181230614ac82540f7898a130c36640f58bfe412a076c70f06dd03ae0758c0d0a063002075c5090a0a30aa073cab10a062ab2070c7010021037e04a814b31d5034e42485031d7903462ef8cac81970b8494884d2817f15a4b388564817b003c63f40bb8d022662027c04f009a4362056c05f067a02ae03c8a0b0b86028c4bd93331349028e5ca8bd681231ad47cd408389f6228a025c7df0095011e05b804680c70efc43340618c1221c202fc371001a0dca02dc2711bdd012eae083ea808f13ec11d40178d7a12d2006c36d002e020cb2781a900be1ae434f8047073206bc1b38307087a150c1b0941f2f62509c2d8805b080616fc2e09273001a012c0b7817301464f2416a83970dfe22ca025c1a906ce005c35c80830d3e017c18381af06da593c02396a12c1610f41b097b1284e140420185bf0b8249cc409800d009603b4031817701460b541c4858709f60e5c21b86ff26aa02ac03040478106005c1b3836d0e12011a031c05f06da005c041964f0d3e06a40d786b901da0d9c031847b0dce0e64384808c80bf0db41b383610106005ca0f97b1284e16c402d85c10d3e06a40d78813112a017c10d8ddf2f6a09e4613880b02ee5e542b680908157400489e80bb037d024621b91b480b70d2402d86d480431afc03e401786ce06a4041806306da4e84010870901da06bc046836100ca0bf444a800d0096024492388b3002e21f491a880b015613cc3d940ab913e453c2b680ab02e6470200bc6a3014e0c0429381d5229e3f448a290b12012464c107801681230db49d0836706c20084041870900ca06a4048800c810706a4025898c80fb08c45664065a9ee5ad476940218352008405e406182a244c48c9806102025cac6f396a10906463404191951ae6085c19940619ff244c47ac80ad01f253d4ab1820921a9008615b836d00fa0194025836700c20d84032898f134213b42748991132e00849fa4061849a268c05f913123223fe40b981771eb2)) (q (ReplayFast.packedGroup 6 0x341044027801a067408380e300f60d8c1ad8035006600ac1698027118e015417f81c30cd2138c0e78209834e03320e7c00d033a01ec01388c706c60d6c04583bb024a06041dc8c31009e0282013c2b7004e1bfa0e1c5c905a600ac019819d118e01540e191c90442013c9358125077606040508127a98630c2050d14520e6439474c81490412083a01ac127001a0674083807b06c60d6c12385b70b8e16fc1f380a109b60f3421b803505760adc38783ef146a0e14a3683bb186218748a290731d32073c75b804f091d091e006807b06c60a4c2638246852700340ce807b06c60d6c04583bb004e0a4c06386c91862451483990e5024a0524026820903023a64107c0371059041e071807b057e03340148133015f530c162807b26aa0b1c1b1835b001a0b740578107041e04940bf8c3119223dc2092cc7f0f3a2e4a083cc31216102be618914480f7530c1b1835b001a0fe4057807b001e0fdc8c981070986069c19e8988820f131403dc0af06c6003451a808106b60d8c0068a350e560fe4a61807b037d02be1fc836306b6003416282bf080231fc51a817102fe02bc05686cd024a041a200c2c705920afc1fc94c309060d8c1ad800d0802055492f89dd00a63f448398efb01aa3cda200c79d1a1e497c473899287f30d8c006840102fe066c09183f90d9a02bc07b8a3487f30034200819b024606040bf834306c60d6c27d84030e1e10dc1fc440395fa119a200c00d06c631fc07b83fdaace2e4a1fdc00d03350fe62618a3487ef1e9c50243f58d3e25a21f6c5010f16453a13ac4d1174a2ee413a8bae87d73dc495795e487b71a8c2b143d9901a554c4c943d789a6264a1e9d30700790d1605b834480e31824bd88070878f610c42a879a878b1744365891e8787184403843c189da0d821dfd80d10750ef627492b325e2616c22c43b3830223d21d3c34905d601f21d1c1132eb90c8633f856f10d10c4e184805e85cb4b8c1f284590a0a136432983210bc50b46a9e93948563141c28582608547184c1834297888200b4a7b90a72f7a06240c3929b0cc65cec9a7846d1075092ebe08188848f3bd451a4243803a5a7a10cc237069e180c370407180e21bf401ec03d29aa086419e8051044e148210cc99d007a06fc105867d037a211c406821913262fa42b59727073e3a6c1894219aa7e06fc4ca899303ff217c4cc41bda72a6244c01833509d20dec4cb82b1132106c627d8146807b00f4a9f820b037e26744cd89930c520586274899682a3194c127403d807a007437b80510a4100f60df81b10cfa1abc1d98151007a26c44ec89ef13fe27944e082cf02c100f60de89e313be00f44e941bd837a26a44eb89d509d2090a0dec4bb0ba219f44ac93c113d906c60d881be80e3204c37a86f10d0a1a7400e852100e206fc0a881b1848e0b9414b885f0379054606789e313ca274c4d585fd0c5215c41d384ed01b2260c57b841706f5033e4c984bb0cfa033c4ff93eb13ed033e9e0894513f101c6378869d00e20b44151881304964ff4b18967b117a0ddc0ff80cf00de01944d789a913560e8c7e095e51ec901c637a86f10cb61a74290807109e623d474693d907a2044c8e786cd18b60862038c6f1003a19a432d815103620044038837a87630b3c19b81f0834f1c3c1bb4063834e018c8d643ad967e2dec43f8b688757479c91284c71dea23d21d3c5d10f0d00162dc85b70b6a52d40028426874b1a0457543a190a20e6695992f10d810e5628384e911210b46a5d800d17a908eec07981102b1089e16b832f25360cb42e0824905b20b44545412f825e4a6a0ccc527298505be35e816f0331086618d8376842703e492a948e83cb08640f2823b044e164410943938d76127428c855681c3189431682628197032c0704031819600c203ec0cb00f902b606580ac8723032c267438d819613321c3c0cb1ca50e0e0658c148703032cc46437f81962a321bec0cb158d0dee06588b28147032c051437381962f621b8c0cb08750db60658c6886cf032c2d6436181961f321a9c0cb15710d2e0658a228693032cc67434781965d8a19fc0cb28e90cee065936a8667032c9ad432981964d9a18ac0cb26b90c1e06587008603032c5c542fb81962d5217cc0cb16fd0bde0658b7485e7032c55742f181962b02173c0cb14f90b9606589e685ab032c55542c181962ea214cc0cb18090a5e06589da8523032c589428f819626ca146c0cb18bd0a1e0658a66850b032c611427f81962f4a13dc0cb176509e60658af084ef032c4814269819623fa133c0cb177909860658c2e84b7032c5a0425981962db212bc0cb138909560658b9084a7032c60e42478196280a11fc0cb154908f60658c388477032c61d423181962e3a113c0cb184108960658a68843f032c5e8421981963132109c0cb18cd08460658ade841b032c5a4420b81962682103c0cb163907ee0658b2883ef032c51841f381962cea0f2c0cb17ed078e0658b5e83c3032c58141df819628620eec0cb14a907660658a5283ab032c52041cd819629920e5c0cb0bdd07260658c46837b032c4fe41bb81962cca0dcc0cb178906d60658956836714b486d41af819622cc69641a7878e30da0c8c4e93006211c40687cf0ba2141492b91f30ca6249a0c7ce9908a63bea0bac175181e140c601418da04e445429691108317) (q (ReplayFast.packedGroup 6 0x7d404ac6fd0c12041402f4081a9825a7c0fa407b863a0e9a03cc6131add01c6274986680df017c009837680d7165c73d883c80a713ecbba4045a716024a005c37b001501063098ea2806f098c7a24033867a4a6c12485c908825ef433b866b0cc6090c0d491ff260600a40ce8197006612ac091838909f611c41cb81832e061b34c5540338a3e0e4c1da84f506de5cec0c1402992aa033200cc9190d85004e0df833d00520afc162801906e200cc01b8029057e0b14009850106b60a9c19a804103ee08cc17386870f0203a41a7837d10a6195c1668b970fa64a240eb820705fa12ecbc640418082014c48c804480a719f43438a11123221e2020c67d0d0e177c43c933314e100de19e80330052004c19a8501058a0afc536860300821ac401b851900a609fc0ea82c104ce018e3e183e510aa494c0dc405380a6177c51d8a011471014eb568bbb257a2e9a020c96b13865f0c12b403784f20afc53686030a0210c436f885125e20b141d28e4680670cf401482c5003228cc19a82a7003200a416282bf0066396c72388470ef22bcc41f920914fe1e5c11b8037108a1ff43e98919002614041b1800d04ba097c01d81bf1346236c59a8ae1163e071c34584bb24da1ab42be8179073e51a424a8b2b022a04fc8e78197105a1b648344037803200a416282bf0066396c0098335006b2bcc53f8e47108e08dc48c89a30a322c54c538b2a80670064106402f8d4a485a014c019005208340148033037e0cd433e9891108e203400c802f054e554c58a4029802600a4280835b001a010401b8053006a04b44438343118e065a029c33d167e19f400980370a321a1c28083350686018c0298a011749014e175867d0d0e014c59b806309d2280401c8b690c1e2a82031cc0d14b201562ef887880a749742fd88512a8e0e6472f40378686096c19e83350026140459f8037166e19f43438e47108a20fc3fe91d50f861b7c6008ba50c0649b417586e5154100de59f867d0d0e00da020c0130a020a9c19a834300a606fc34380410b41014e2fa85d12d5a06fa020c5d503ed00de2fd89192a8d00d6118833506860cf40e68169043d00ce00c8b42805f17442ea8343044900a60df820b00320a9c19a867d005228142e8989107b2211a014c3350026140433e868701fa267200cc363054e0cd44098019037e082c038899d0da6266a013c17314d900660df836310220064009851b2f6200341ad88bd0686140419a8027143a084456a8ad109d2177c65686491505009e1b188110032090c409800d06b622f4bd892112d3e1a14009851b06860a9c19a806f076a0654013830d005219f401784d116460a9453c402f805e29b453a8a710c9607c4504402f83b6010479a8fe11d7e02541094029866a09e40f9804105cd009e409921100de06541da8ed12072431c7f5913113920a2cb85401986c6204401380190686204c1ad800d005209f490782bb057a00cc04483bb006a00bc1e8802a805f0b7440988f5227a461c0bf82e3032e4004210813320d25c2c01781fd1d7d00d62b081a1258e2cfc8349441227a0c2c18688c925a900ce1b1881310220d0c00c8027005209f41ad800d1dea069c93483b70272469c0198cbb02b61562019c56111ea44f40c090011d2641a4b858037105a085c77e402985ba0d8c2b0835b001a48948f3921107561cdc2638ef5076e05fc0c08063227a461c2108e9305c641a401b882d042e439a013c36300321584009851b10220d0c409835b001a0a9c19a802718d6507c09091e70e6e131c77a83b700c60eac89e817f030241a47b688a504a2080c1fa8eb6804f28740df8033004e0bdc12c83010d520be2013c5d50cfa19b436988472f1e2d9a00cc0130a360d8c408834310261b741ad800d032a231c635801904fa483c30880c700de009c50e8ef5034e49a40df813900520684019c23116e2177c1d64027918e0cd40378a1d004e06845b4823116e203445bd4027abf6009c015c6690cb6631c6224029a75201ac1ac876d0eb249041d988b8804f1ae41cb839b03960fc200cc36306b60034009819510220d0c46380e31026570491291e72c0e0b2c19c8ef50622080c263897500c606fc45c820f2751004e1b1800d066a004c52e9555272e593c00c83430336067491280e32ea1006637986851026297415381bf0416033c4f286d313c5004e1b1800d00f6009c0098c7f02fe06043c789e920e6402446e8f70802700341ad836300f6009c009833d057e0b144f49193015a01e400c8155015d00667e880190c41004e013807b13d200ac013807b00520d8cb958f7106b6451416e900900260d0c85882212e0225a401786a3247e06fcb97808924d248aa015c02700f600a41b1800d27fa04d40408a348053009c03d836306b60a9c01489e900a60a3c4d889b51356174434885a080530d8c006802700f600a44f4907280530d6c1b1800d003200a463f8a3502c606040df872b1a4a14b49154029801a0d8c1fe800d06b60d8c013801905fa086c03d83430302231c23380f12c4e0b2c1f984df04fa453c0c7401985fa086c00c815b02fe0492013c00d033601ec1b1800d033a009c0aa8a3501020afc313862f266e0f32013c00d033a01ec0138133005e00a49c1800d033a01ec1b1835b0056022c1dd81250302049c872804d014100ae071836306b6) (ReplayFast.packedGroup 6 0x34c53f929b045e089c01f91ff01a2077c17982f10baa051411f40d1aaba00fc068839514e90346349868f01a1034e0738a7514fe0b9caae84e9112222243498a8281a34c1c1138a86812b47fc19e805f260e06a4c0b989d06e9011628283bd25bd005e022801728721bb41e94017812a005a02cc64d00b102be2e984f6815719f41c840a18dfa55aa04dc67f04e5024e331822c811f0cf4125403f81422674057851d01a2011412d8b3f0cfa5c140559785011e00fc5278b69174a60c4550403f84b62cfc33e9785013600fc50a8a89157a29b434b83b0807f02ac04d825b01a6024c3628847107e48243cb803f1479024e049825a811f06a404740d38136096c2f58a1c81a3267405780a1019f0d0c04e40af967e2d0c04d80af107e475493085a6815f026c12d88f9165d01261a18048815b034c36140ab9232096a050cb3f1632096c33e809b161e25642eb8b2e803b13a4a994017803a1ae40d4930723fe4c0cbde833d2536198c33b82490052065c00b8557183102760d480748137026c592982f1339026e592899d167e096c2aa809b187a473c600886d15ed026e0d4825b0cfa1554183806f0612473c40b825b10664bc404d939517f1026e41891d510664bc412d929f272a2f7204ac51d008b0cf4022409395da0cdc516408f8a3a0216096819a80eb147401e40658dd60c1a01ec03d00ca0674bc2819b025a0114ae08075023a01fe521802880cb00f40ce8065030657040cd8183030e014c9d194e51211019601e819d03360ed47bc818908d2139403a94d52aaa5cfcb03814f02020c142f880450d72155427d8461086e114469680f506de0a9c03f80ab00c901fe21b81751ffa468c18f98de80cb10dc0328bef01d609d418f8ffc80cb0794032829915ee0b5411e827b04c2174c11b841880cb10dc25d8381235500f6aaa8045007a2672022c01d276500f6105803d0c2201940228309132653540df820b0ba2211c406934b108a1ff433e88170ae2278c4c397a3032227b201ed1c7007901de0b0980280cb082c2e8836f054e264caa9881d25e2011603981bd041500d69838032805b20d40c440218d0e06fa005c013057e0b1c00580f7005a604c010804510fa00d4a2d832d00ed00d6022805f0c4a002c0068a8f006a22ac22582c50592149435d93ef09e61c8a022c021001603dc016803508960da476586a509623ab41e783cb1d8238dcb324021805a00d4162804506d23b2c9538020808b017c3198625001a2a3caac802d006a002c45580f7058a0b24022940f254e01940c48c8d09560f7492496650a4901962798525035d01162258183030e13ec279973b094a3a443328525079212ba016c00b01ee112c16282c705920034366804500fe053c02f8a8f0c4a060c0c384fb2e7600b41ce8e90808b1b3416382c9008a0da434c8035058a00340c1818709f65cec04d801125360dea022c00b001a1c7201ac00b01ee0afc03280350d9a5704022811326b1011616382c9001a1a640c14035857e002c1648065116e22ac07b844b0906604c04280cd011e00d41b48ecb05ba22143ef900122d2461c7e4875d01f61d543a4811e806b0194005800d010a57ec94d82bf2b82066c1629355302622ac07b82c700be5564547887d0c4a18cc1e68665008a3ab427283c9006a362a042c06500160afc006812d032a3b2c02f8a8f0c4a01dc35e83cc80ef00347659559001622ac07b82c5057e02ba032c00b115603dc16282bf001a065c0ce8123025a12ac28c86cd1d96604c02f95590c660f741cd8397088201142728471030601dc0708de3006b14040518a0b04d619f46328085107e475449483490069011667380ad188100861bd80108017002c02282c700420b140068065030e13cc0298cc280cb002c15f800d00c90206853812e80db08341be827880cb11a403295c10311011600682c50016020403692a705ba0b1c01082bf0332453c291804500ca0dec8218f4d1f6a0ba408d408182aa5cacc1380a080db0b1c0058021057e0b24006967b27fa556404094f700a20fb4c4c81f90a46019404e8265131a18e4707806c81030034163967b2ab2008416282bf06f62fd48a440218dfa5ec4b3d805e80170b1416382c9001a020427d800b0dfa4d1404a805f0cb619a434c847d2e06060a005c08109e60b14006800b0d9a044c01094f72e02024c06880328127453c29182bf001a0114a7b86cd019e0da431b863302c60274a0182dd0125033e15f800d058e0b2402f817100fe0cac0fc83eb1fa10086005808109e60b1415f82c9001a033c29180e32ab218dc195802102e1038e00682c5035d033e00586cd010213cc27d800d01a20b2421c80ce8043028c00888e50041034618c83a2819f147c16282bf001a02be69680f5015b06fc1a483a70e0e01f2049c6191ed2384c8058c9080170034162808109f6022404980a10016189431680ad0c664d5427982bf030611c428f819d186202bc1e640ad89e613ec162800d28da330a050c131169e172a049c00b0c6e0204279800d01420fec8a78092801702b40058081088613ec00683d108fa19742a381828017017c76582dd058a4d54040844309e60034238817d08e64a9c05686351862147c05784510336002a057ce3b1bf2358c6e8920d193102b60068a3501430204279851e8103003404081130d9a)))) (q (q (ReplayFast.packedGroup 6 0x6203cc051003707e4571801b00ee01e4050860f106e078457c8af509d2280418f84a7037d080e2838a4681432b8c00d834f14dd01e60f08af700e60284184807910a61ff440b81be8143006c571807703521b7403782a300162e0c0f0834f014201cc03c80c19c92214203ccaf70a1601e457a40a195c6028433d401b8182006c57b81bf040613941b097a500ed080e0f0943110a24bc49f48afa8183143457a401b95ea0784060820315c6180400d851510a61ff424186dd14422be40df807309e6113440b830900160d0cbf58cfa84071b74b4482a3230d07e65718acf05d606fa0f1c5d715ad02ce0bc800b03525fac41280b3039d06cec178076834f1a1c25d8b5110a61ff418986ac809b013475341a1a03a06cc86e40f1a3aa4d0c9668a6c8103002c078407980425f92038d307067a01dc0ae8071253609242e485c10b720cb416c866323fe53dc98180e30d7a00d40c48331006e0efc4278651049501c603880e3260601dc066820d06a20842038d4f701c64c0c0ae91ff065a01dc02880cd2536170433586630d7a080c15381f9034e068403896cf067208a414b8197033a01e42998183095611c404040718aca01c41a88ad70d022b540f18ad880e317e459a8681165601c459e420381c605740e54007800e314a0f1c68f0729070603986c4832712ec103418b888a0f94306869b0baa08cc333818f031505ae1f28503088a175415682af031e1f543f9946902d6124a0c7c5f70f9e20349ed41618bee554c30d859f0ad649942154075868601d20add34b025f39dc40d412780e61b1a07bc12f024e0232076c16100ed02fe2aa807680fb1ad4995868d037d016e065800a804f064c029846908e6044c230811108e213cc27d84e512aa02fc07683091d96389c18d88432d8e30d4101822306ea009c2da85bd0d720a8c078402783260dd45b9946d0556065403f8375054651b4014851f1486056c181831100b606fc03e834900f6009c0778ae309a229b441587950371016e732805b1416342c714885c80ff1bac03f82b481db064c037836f00160a8c35c86ed01ee0f3205fc193032a07fc037836f01da0a9c005818f052a0a8cb4486b90dd614747fb82b5017e0ee41ee856b038215ec0df82db0c2e0bdc17c84f903c50706b4481c100f907fe4aa8ecb1c4e210cb638c3506ea25b401886b90dd61bb415a87c9053907167218196837b01cc361415d835201da0a1d303019903260a180c9164206fc0a1940514ee06ec05581911615050e0df80ab09f615dc2e7834302ba050c0e2854d0ffe20e4a0282a303fe29fc0de898483ff0c4c0cf4143837e02ac27d815d037e15dc2e781c50a9a1edc40f9247130a13c430d85f10bf20a9c0a197912e8e29e20aec577016e09c4bc482a702b906f63028b14804f0bac01341b18be615c406c40db81b6037473140ef8cfa09e205dc19b00ed02864848a6e80ef02ec03b80a1132901de030813500ee06fc10589930c52139427496b3132d01de03b80a11336145c4ca40a180c2264c09a81ff037d01de4c9820b00c204d40df867d00ee20fc97188470f9e17442fb80a1132e13a41f28505085e1364c2b80df008902861058191132d01860df80bb01c601841bd820b0cfa26344c789670cda20fc9048797078625e2030c0bb068606f400580a100c203bc0d897ee837b06fc05d820b00e606f4423880d07ae26620dec20b01c606f20d8c5ed016e3a7205dc0bb1345051e1cf8e9a819313d40a340bb819202ec02889968177032405d821f066a1b740d892a71dcd06c610584e91bda214497888f91331032605d820b0dba0dc40648227132e17a40d88990844f082c05d86dd019225e411384ed239e2642113c20b037e2a8c42892f127d2266205dc21f0416089c4c7837b066e50144c880bb0472264a05dc0bb0415089e10f8335065d087e0df820b06ba1a1c105867d10f2264a04ad3212ac6087a00fc01f31ed01963098094802f184c00b403f8c26019201ac035007d00ce019803e844b22ac01f400b801600fa0dec61303790016002803e81df03bc01f41538c26054a0a1c6130285055e0ab803e8197184c06540a1814200fa030c061007d07b60f6803e8443184cc4341ab835600fa10fd2f5007d086e309865e842f380c01f4213857200fa107c4b3007d0826b54803e83fb555401f41f19a9600fa0f7c9f5007d079630983e883b747ac01f41cf904200fa0e6c82f007d072e3098372838f318401f41c398a200fa0d7cbd5007d069e30992248343184c8f3419983de00fa0c7c613118d05f68fc803e82f3604c01f4175af2600fa0b9cbcf007d05c6b4f803e82df2f3401f4163ad5600fa0b0d2d7007d056eb9e803e82ab184c495414fa5f600fa0a2d829007d04e6be8803e826b5ec401f41338c2655f2098d341007d04be2c6803e824f162c01f41258c6200fa091c623007d048630f803e823f182c01f411d8c1200fa08dc607007d041e2f3803e820b179401f4101886a00fa07ec6fd007d03ee219803e81ef184c0e540f18c7a00fa075c63b007d039e320803e81c7090c00b40e1a3aa24a2069c4e91bd90346aae89192a8e180453840cd81a21af4bde833d23fe4c1c0d4803505ae198c33582d928164a6c0c381890b7217042e48037016a0efc42780cd16ee15e40b740d1a60e0cf40288017007e) (q (ReplayFast.packedGroup 6 0x446b40d98002226a056c00115c102760008b1e8133000460f40918002147a03fc00114fd01f60008b2a80eb0004625406b8002083202ec0011629014e0008b3c809700045794047800228ca01fc001113900f60008b34806f260424b40338002072a013cb4b0f862d4a012c01b003f011c09e401d801613ccb3298410b7e044c0e184c6800713b45d694008003000409a80ed044a07f40018520802f13b423b401182220422001c001023a002c07e817103521a6c1bb98171d96000c21c963b02e9000e00080fd001600da000c01d002201dc00181bf0a3a00fc00085d10382211c4068b0709a606c46194001803a004403b80030a3a146c0008343002e0a44130836d047a077413d83e50baa056a00ec01100ee000c28d81bf0a0200fc00e829106da01ac0f9401d8ba201cc0e08847108a212440687fd0e2249b42b8801d0121004603b80030a3606fc00884bb0d1614040008343007e1b5c055801f0382038c423884510921f3c40687d30ffa1c443f7926d0ad61604b93839f28d2125449d893f181204fc0b0812b0a6d007e03b80030a3606fc25d868b0d36183428080010686005c148885f145207240dc81b502d6062a008c69b0c1a01dc001851b037e14742808001068600fc10386d70382211c4068b0709a6063c1f28c28800701dc0ae819d0006504c334865b2e7e004403b94d500023b0c0ae803f002e155401581bf0716066c1da94512982006c01984e523ae01cc42383c50f8e203400f400380060394a6a9213037e0004761815d007e005c36e8c8d004a13ec03a40038006471cae094d5242600fc00b86dd037e009403a84fb02a9009614080d8800701dca6a82012b8200440ae8003030a066a001c1bf015600041a186d729aa484c761800302ba005c27d801b00665a2416880f5031a0684141821a803f399cb618c0a802301dca6a80011d86000c1a1815d002e2cb4bc285b10be2168c3ef804b003600cc1b38073031a331416840038026000601f8011007a1bb428080270006057401f801700ee146c28e833b037e014c085968909f6054c088801f00ba01f4297914b1dae000406a8e79034a3ecc0a49129031222bc1b487e51ec604cc1108137054200941a3915a80fb01f476c405d837e000c01f815d032640fa00fc33b0ba2070403988450ffa007c81f943d09762c5a00fc01f1dae14bc76c401f81aa01f429784e9229600040d28149102e2c5a000d68907e600043ac875b0e5a4c943d0801f1cfe04cc110915500ba456a03ec0d52d120fcc000916b229a12fc0d287590eb61cb499287a1003e3a04099822122ae01748ae4053807a01dc28d81bf002e0cec28e8501004e000c01f800102ba339c27284fb003600cc0a085d309ae1214423883f08ee3b540a5824f25c6331c8608bfc807b000c0ae803f190634b427d9688804f00fc01380032296057481d803d09f614bc8a6403d807e5a248a4402782ba00f43768003007e1ae40138189030e57040888ce701325a24020832504821152013c4e502ba00f403b8195037e000c01f8001002e1b7427d801b0066475c33e8847108a20fc3e3880d0f121ff40138b850306014cae093a3121209f414481d7061201fc3a2876d06b21a34167807d05de1ab407f8487023101fe3ac873900fe3e04b528f1c80ff25440d2402789f65a2400d84e5032a057401f903d12a2009c3b687591cf23ec2013c6eb08c21ae423982b5059a13ecb44815d007e40f49048195002e1b74013807f05ba0d641aa83272b4e3ec2013c113022211cc23084fb04fa0d6416e81ff1212009a001c003007e0042048cc0b09a6310a01fc03f09e600fc40a8076807f024401f86dd002e032403a4091807e027403981bf015a03242fb85d1002e0cec00d814109da1f8c1688847107e15dc9718091185102b6064801b160e13e4584403f807e005c36e80ad00ea057cbcb838c82bf01dc056803f0a3a5c144088291037e07cc1f285050ae21a24401839f0006168a056c03f002e01dcbc297a3069601cc1c681910dde033201fc01702a206fc25d81bf002e05440af80772ebe0e342228503015a0a441f2859303e6204ca6a803f0c1a1b5c1c8818f02ed02b62e8867d09d202b20a8c151040d057e00b8033013a057c0a8409d866a027403b415f82822124388801b002e00cc2768335097654cc29c8501034600f20a8ca25066e2b9a0a0c01700365004019412f81f61e62071c4bb0d1619f472586ac819f057c3319288817f02fc41d40cd819a29b205fc11110c102866dd900281231164282815080f306a4950851903ca28d203ac20d006702fc0fd8033040e006c27c81be806700ccbd180790036174c050809102820bcc11f83e300ee033c0df807503bd024600d853d0ba60a440df878707c215c417d809110362e6a050c0772e0a07ca03cd78500ed01d60978e66806701dc225869f1022147409680030961006e0f0801b00ee06a40198171001603f409a869b06ee605c7658439006f085c11580e6806701dc00d855515f200cc57b80730cea2bd2019c01b00ee01cc0718ae303521474bd197051022089403a81bf0cf6000c54985a3108e0e7c40281d317c63a6c5ed401b960a01dc03c801b0d7a4c1c19e81a923fe502c94d85b90b8217240198037031101e603c820303c209b400d807123fe619442892f10782) (ReplayFast.packedGroup 6 0x5c19a81a90016007c98380352f7a2b541b782cd005a1a4c176401f80020cd400580510036007c1c6405189da011e2ee81bc8073034c01c4017808e005c0288085107e475407892cd02850216039812700de391a028c047002e1a4c0289303276e1b8c42892f126a2156a023c05100e6011c3078873010e4f5c94585dd10a2006c97894051c8d014628383a101a5011e039803910a24bc4093866d00de289a01cd837181e2a8c54e4017802e20fc8ea80d3306e2d9200bc1e3038100560008245018e076a002c2c104b205a40ec400380020014005815d010a00540238051037e0bac1ba813906ee0cd418480ab0ad60854053801b000613b42ee80dd0072005c15984bf0f0902ae33e819f07be20cc2cd953a814f0004082800b01ce03ac07d81010be20cacb5685df14390146023800500a2029c5d380ab066a0d0c0398a3f0bbe008443c40ab800202ba028c051014f029c03b4051800205740058377000200140ae8085008e02ac00d81050cfa002c18480bd0c021f0c1ef885310a215ac3fe92f101ce05f4098891d01f604040b984b70656014419a8c1b0cda283466e40518002014205ec001000a057404280470156006c082800b06ea000433e8335068628e42ef866d2f8e211453687fd026215ac0cf40ab80021a1c33e800b002a13b42ee939510da045c9f087f9108e20fc3fe80710ef247541ba813906ee23a447586df066a28e418485a90c062474c3880aa808f000402380af82ba0142023c33d00960d0c0238001066a00140df867d00160054042815d0bbe08cc3368847108a21243bc87fd0e22017407180ed00ee0ddc1848817013a60bc03e84e90c92495cc38864f0d5a02ae25e84bf17950216280815d015601dc05780850a0202f2057c0ab00ba141428080af017b530c07f40af800205740058377302e01dc107807c815714042868507309501460058374800b01dc000800b03520dd419a8139015601ac0288333014e001403140958d4a04b47564005800200140d480af0272002c1bb8abb00a20254b9480bd020a233c4b680c7018a0bd4227832b035e03240ab8a3502320242064c6d9023204aa05ec00102624eac0a740058002002c0d480af06ea0cd409c80ab00d6014419980a700c600140d5406380d6018c14882e7037607dc1f285db0205018e03586b1058209fc066806303a902be053806c815701440fd40a7800206a4005833d06e901460d9800100d60084028800b239e0c5400d8207052206fc13c84bb07c21f0c175801510aa214c42b87cf0ffa1c44322853703760e4406b887b307a0c3c40b40a18cfa05948eb40999776296c43b8b7c80b7016c5d3887716d5022e9db93ad183618045dd8a5b2fee2df2043c6010bf6302a03cc00102dd01d6089810c80df13b404540658b662e8202fc4e70035013e3078252802701c40514001800206fa007c64700b100060b58077035200041a18375054e003c1c7801a801f01dc0b58001314a013c34380650bea003c2e980af104e168440d850123aa530c7758267069e0bca000c16b00ca01d4000806f002900060b5806500be0d9c00d80750ad615c403c804f0d0e01dc1538013000202bc0d3838d305e054203cc04f0bea003c077806d03ee07cca5a84eb05cd01d602f801b009e003ca8d881b23aa5f8c3f38501298607ea02fc16b00ca013c03b81a909f6473c055805f0196004c00a806f00ea5f7ca14407582d6013c00780770352140405e82b080df013c007856b06da15dc0dc835305d652d456b405f82d60194027800f066a0e3402f8507061250a42bb81ba809f003c0354041869e61da019c2df09a1003e0df867d00ee06a40b5800f00de0c240208375054e01d448e8033096e013a03ac5f50ba25cd441c404f808206fc00785f50ba201dc0d4814109ca4aa4287404180ee06a40df816b001e01bc18485f50cfa174419a801315265ab400a88450a021ff40cf891d0b02160c25b84bf0a5a41a463f818102fe02840cd819d01b63c9407c94e50082013c38d403380ee06a40b5805f0196003c0df867d0d0e0e54032819f123a5d8425b807500660c5c18c812d2f5e0e34161808d014e2c8a03ac1bf0aee003c33e8687072a05ac032807700f2156a007c16b010e0d0c0098015022205340df8087066a2a4c42287fd0cfa05ac00980c906125d8440b8077013a112cc17800f0c1e046404c814700e905360df8087066a2a4c42287fd0cfa05ac1a1801301920c2440b883f00ca174403b98171d96012c023809d046660bc03e805d1ece38842f14111808e0aa403f40c9a61a01da043c16b010e019603b930300c9021e065810b010e012a045c00d0035021e03b816b00be0c2406581bf0cfa1744064801b09da4e4c422883f0ffa205c04e982f00fa0b9402e405b94b64ae45284049829a06e2006c4e5001a021c0458049016e04440ae894a801b02dc1a184e5068a00340c440018002016a065c001019505ae00082a280db0004036407b800201ea09dc001027500c6000803082c3000414f415f8002396a0adc00107050556000837e82a70004548414980022a02051c0010145050600081f4827f0004135413d8002079a09bc0010f3d04d60008a0a826700044c5412b800249fa08ec001186104660008884821700041a440ff8002304a07ec001065103b600088da81c7))) (q (ReplayFast.packedGroup 6 0x1d40f5826f019e0734041402d8002002cbf58319062e00b40e680b5035900be00084fb020a009c035800b066a06fcbf5839106120c6418b802d07be073405a856b297e0202012c06b0a0e139c0078024804f01ac30085fb009e0cfa012c4e7004a01ac42a82050b4e0a12012d307004a16bc6bd823304f100962d783e309ce01ac2838287145207540ec8687233a14ec1e3888b040a153c3e780df26c10046008806c802f01ac30087c30dbe1a4c12a4011800206a4005833d260600d4bde818929ee502c1b7929b0cc61c4cc0b85b90b82389c05c8081017e5b44564400983f6001e003800900b9001e0048007002e0044274801900e601fc2748505107e4b8c99c86570c9e192406c803f07ca211c41f85ab25c6194c224844709b208d448c8926802300040d4800b049a0d0c039802507ca141427485dd26d24e540228847107e052c3e392e324062fec26c4007801201f403c9303001203f424184e90a0a0f9401387a50f461db43d587530eb200bc085803100e600440938919027a17f492b8847107e112440792e309b2001c191809702cd00c60088052805f0f9428284e9003605849b48865008a1f2c0a581a52482019c06a86db239a10b42fe84470751009e00480270023000400594f903da05e42a883e50a0a13a400a930304fa06a424180730216049c48c8847107e495c3e392e3088e1364017801b002213145098ac8802313ec22580bf0cc600c467c8129002100c6225853126ed00be28283990f960f942749369141e480cc27814b01be490421685990eb1009e1f2850509d24c0c13e80090906009c00d816126d2219402287cb029601cc08581bd24ae328c423844701be1f1c9b0842d2406613c2fe83a924821f043b0402787ca14142749303004e13643f588490216049a013c4e9260609f40858127000e0d5c191883f12325e6c0294007800213ec0d4811f04fa002c00190fd209e453450b835f1ea644bc0bd800700ad007e000800b09f60734264401780fa002600081a9002e002400f801b09da177401381bd107e4754018812d062e2dbc0cc819b0a0200bc49492b910e500c600085dd09da01c401981ed00724edc018808a8067177427681bd107e01cc038813f026a00cc343886d0a0e0f8c02c8e6102a500ce542838d01e22d32018d28d257249740194027803e006c2ee84ed0012005c03880730072009c018850d2572306c0118bba80631a9400f801b0bba13b40de883f23aa21143fe8847100a002400b844b005e183c586925d0a02141c09d809b181100be03885dd007201cc0328507177e551c015c60314e1009e000801f003617742768027037a20fc8ea801700e2002401c844b0352002c9db802b0086497443697c702a6005401780c5006605e435082090476056404684ab1186126c0878069021100be00a93af032e04a40ac402b80e200bc34080992572016a013c02b004d00be56b834d178500ae000802b000604942b5801f0036002400b8071035200bc096860f00623b941d780c30fed00c603885dd007201cc225937717be12dc280816d00ca2efcaa3860301a100be00085dd09da06f442387c7007201cc0d4800b302e4edc045836f13e62efc1f1805b0c565f1c25b8153035a02940c0817b07fd00ae00081790ad6007c00d85dd09da002400b807101ee01d4184832b00e600e4050808b13e6016a013c001002e00240018121003e01c422581a900161654a6d808907aa0f3c08c831b06de009c0158ea52fe1009e00d84ed00060cd41af8a49005e20fc9db8b8901c1007e00084fb0012005c03880030016246400f833506be07040398075107e475401d804103de048c0e6802716de07b40184027a3aa01c4078803700e24edc09f80272f8e1f0c0a44037800204140d486a5025a221c0f481970ce2225401b4041800200ec001801f06be0cd4004891909f6005c22581a902f6010408f811b038e492cae0804315920462021c001023e17c403893b72d5a04fa020c0010162002c03a84fb020a112c0d480812d36073423c847f15921974ae080a9008500ee00f80030012246419a81c1107e0d7c00b8071007600040018125024215ac03a84fb020a06a4005812f0846537c20d80f3071603c45d18ad70d4a024c944403b8002000c090801f0012246419a81c1107e47541af807500e613ec00b8071001605ec05a816301ee48644438031a76e2e2492e88790065007e0008009123213ec00b80710352000c005836f2a96007c05a802d00620494b3b803919cd00c60008073020a01c49db80390d8a20fc8ea8031275a1f0c04c40318002000c03986c5107e475400581a906de01c427489f322e241046e5917321ea425402080dd042a00ec0a981c5056600c40ca87830152013424c847680730e3495e834a805b000427d81050352000c00588250632130c1cd80fb012a071c1bc8080803f13eca854009800206a400583431706007c00d80b70011007e00080170352002c5c18343020e00e40008073272a20fc8ea824d04720d0c03880650a0e2efc49486df0c0602cc0a940178002002c00b8335003e5fac016810700730514bfd821d036e0742016c01f2606005c1c684e901a62144978801980e6006200fc017066a06a401c885125e2007c27485e9003613ec0c481bd016e246200fc0010072214497888530f12) (q (ReplayFast.packedGroup 5 0x15ac18483db06de0e7c19a84910cae03a2008c00910a61ff4001800d037e001400894b5072239aa008c003001a06fc007c1f3064206ea004c003037e0b8414840038002003400281bf001601ccaa4800f00060024170925d161a109c2e49665161100260008073035206fc005885310a21ff4978881706120dbc19a8e468007000400780730352002c001836f066a030401081bf05c200ac36f4003801e00140018073001a55240df84bb00424c1c184835f0d5a00244188a7515d20e3410c400f800201cc0df800d097606a4010800b00de2e0ca038116801b000400281a9000e00840df93070016081c573800d14e61e6c9998851144a4bc45c1940106320c5c00f801a801b0014003820700e60084983807902a228942ef8879160d002600096650b6e13cc0d48007003a0502002c00300120d7c1b580071d76050400284f301210026000800b00c206a41b7833d1706001c0df806d0cfa0024006800f05d62b54aa48ad2801f06fc33e800715ce5524574400d802e002603681bf0cfa001c8e7801b09da0034004809d0fc60172004c67d00460bac568400580ee0004005800f000a0d0c0d4836f000e00440838e591d763b2c0a08013003600241098024802700040078005068606a4005836f000e3aec0a08309002a139403c8013008e004c039813f000e21143fe8817026d0056000800b001e00141a181a906de001c00880151cb23aec76580f50032009600080030246003c0028343001600a421c809f08110066a028438802b0004005800f000a0d0c1b780071d760502007c001260601dc0d48035011d0016007833500060d9405d81152986005400383b5004a001400bc133015a01ac0af800700fa13a400c829b013900160108005069a01b403980171742015451d4017800e13a4aa48e7c800b001c0108027000a056c17b8255002e111425d92c8804f001c010807303c621e49d6954916c50096000800b20a23fd487f8a171ea90056003811c801f0004005800f02ba0dba007c0071d76003c001836b00220394003800306d60504765863e8023067403b400f80060dac003814109ca34b40df806d00f601cc006cae500964d5c50f40078366001c03b40098002002c05b8e9d03e1001e0038009002247fc00a807901460554013800f001a017a007c06b0a0e4fc442a83410fd60d0c8ff81a9001e0094b868386804b01ac1c7801b1082111c035884111f6112413b8024804f01ac024828c804b01ac30185d911f635ec1348234802b00041a1800b2fd6073c03c812d035220d2008c00100d6141c001800b00224c1c352812d004e009400d84fb005e018c00a802d06be) (ReplayFast.packedGroup 2 0x4035815f037e001c04e805d0fc6006c8e7807d12b2175c01e400180ee001c00085010a16141c28694c317f900060df800d0006003c00181bf0722000408d800500060044173800910a61ff43e9930704f206fc00684bb03520084005926d102e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37873 : (runProg 6 (evenMask 217) (s37873,get4 s37873 0) p37873).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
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
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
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
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z4049 := (m.poolC true [14, 21] [1] 0 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6008 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6667 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h26 h40 h48 h64 h77 h78 h90 h95 h96 h103 h106 h114 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u112 := (R u48 Z2454 48)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s37873 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3784,(R (R (R Z7387 u40 40) u64 64) u77 77),(R u1 Z4 1)⟩,⟨Z969,(R (R Z5048 u15 15) u124 124),Z969,Z969⟩,⟨Z1951,(R Z5721 u103 103),Z1951,Z1951⟩,⟨(R u53 Z2820 53),(R Z6632 u40 40),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z168 68),(R (R Z4128 u26 26) u90 90),Z7507,(R u68 Z168 68)⟩,⟨Z1132,(R Z5211 u103 103),Z1132,Z1132⟩,⟨(R u106 Z2188 106),Z5982,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u57 Z2951 57),Z6844,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4414,(R (R Z7659 u64 64) u95 95),(R u65 Z415 65)⟩,⟨(R Z1390 u95 95),(R (R (R Z5360 u26 26) u90 90) u124 124),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2401,Z6214,Z2401,Z2401⟩,⟨(R (R Z3311 u112 112) u124 124),Z7038,(R (R Z3311 u112 112) u124 124),(R (R Z3311 u112 112) u124 124)⟩⟩,⟨⟨(R u78 Z698 78),(R (R Z4926 u15 15) u103 103),(R (R Z7783 u40 40) u95 95),(R u78 Z698 78)⟩,⟨(R u65 Z1689 65),(R Z5494 u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2683,Z6442,Z2683,Z2683⟩,⟨Z3546,Z7192,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3829,Z7423,(R u65 Z23 65)⟩,⟨(R u68 Z1008 68),(R (R Z5076 u26 26) u90 90),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1973,(R Z5748 u103 103),Z1973,Z1973⟩,⟨Z2892,(R (R Z6669 u40 40) u64 64),Z2892,Z2892⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4192 u26 26) u90 90),Z7542,(R u65 Z214 65)⟩,⟨(R Z1179 u95 95),(R Z5264 u103 103),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2224,Z6030,Z2224,Z2224⟩,⟨(R u121 Z3039 121),Z6904,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z525,(R Z4534 u103 103),(R Z7686 u64 64),Z525⟩,⟨Z1455,(R (R (R Z5391 u26 26) u90 90) u114 114),Z1455,Z1455⟩,⟨(R (R Z2449 u103 103) u112 112),(R Z6286 u77 77),(R (R Z2449 u103 103) u112 112),(R (R Z2449 u103 103) u112 112)⟩,⟨Z3372,Z7077,Z3372,Z3372⟩⟩,⟨⟨(R (R Z757 u77 77) u95 95),(R (R (R Z4950 u15 15) u26 26) u90 90),(R Z7818 u40 40),(R (R Z757 u77 77) u95 95)⟩,⟨Z1770,(R Z5534 u103 103),Z1770,Z1770⟩,⟨(R u53 Z2725 53),Z6494,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3606,(R Z7232 u40 40),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3874,Z7449,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1062 117),Z5113,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z2082 u112 112),Z5816,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨Z2910,(R Z6710 u64 64),Z2910,Z2910⟩⟩,⟨⟨Z304,(R (R (R Z4291 u26 26) u90 90) u114 114),Z7580,Z304⟩,⟨(R u96 Z1219 96),Z5305,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R Z2266 u42 42),Z6094,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3175,Z6972,Z3175,Z3175⟩⟩,⟨⟨(R u4 Z555 4),Z4630,Z7728,(R u4 Z555 4)⟩,⟨(R u78 Z1536 78),(R (R Z5413 u26 26) u90 90),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6334,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3418,(R Z7119 u95 95),Z3418,Z3418⟩⟩,⟨⟨(R u65 Z854 65),(R Z4975 u15 15),(R Z7850 u64 64),(R u65 Z854 65)⟩,⟨(R u4 Z1828 4),(R Z5573 u114 114),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2745 117),(R Z6546 u40 40),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3651,(R Z7277 u64 64),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),(R (R (R Z4058 u15 15) u26 26) u90 90),(R Z7474 u40 40),(R u4 Z150 4)⟩,⟨Z1103,(R Z5184 u124 124),Z1103,Z1103⟩,⟨(R u106 Z2169 106),(R (R Z5861 u114 114) u124 124),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u121 Z2933 121),Z6791,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z365 68),Z4354,(R (R Z7622 u40 40) u64 64),(R u68 Z365 68)⟩,⟨Z1344,(R (R Z5326 u26 26) u90 90),Z1344,Z1344⟩,⟨(R Z2346 u77 77),Z6158,(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨(R Z3233 u64 64),(R Z7005 u95 95),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u68 Z592 68),Z4714,(R Z7754 u40 40),(R u68 Z592 68)⟩,⟨(R u96 Z1646 96),Z5453,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2659,Z6390,Z2659,Z2659⟩,⟨Z3475,(R Z7152 u40 40),Z3475,Z3475⟩⟩,⟨⟨Z941,(R (R Z5023 u15 15) u114 114),Z941,Z941⟩,⟨(R u53 Z1874 53),Z5678,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2763 53),(R (R Z6578 u40 40) u95 95),(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3732,(R (R Z7331 u64 64) u77 77),Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3794,(R (R Z7396 u64 64) u77 77),(R u1 Z10 1)⟩,⟨(R u4 Z978 4),(R (R Z5057 u26 26) u90 90),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1959,(R (R Z5726 u103 103) u114 114),Z1959,Z1959⟩,⟨(R u117 Z2834 117),Z6646,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z172 68),Z4154,(R Z7516 u40 40),(R u68 Z172 68)⟩,⟨Z1143,Z5218,Z1143,Z1143⟩,⟨Z2194,(R Z5994 u95 95),Z2194,Z2194⟩,⟨(R u57 Z3001 57),(R Z6852 u95 95),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R Z436 u77 77),(R Z4470 u103 103),(R Z7666 u64 64),(R Z436 u77 77)⟩,⟨Z1394,(R (R (R Z5365 u26 26) u90 90) u103 103),Z1394,Z1394⟩,⟨(R u48 Z2406 48),(R Z6230 u64 64),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3323,(R Z7044 u95 95),Z3323,Z3323⟩⟩,⟨⟨(R u78 (R Z702 u77 77) 78),(R Z4933 u15 15),(R Z7787 u95 95),(R u78 (R Z702 u77 77) 78)⟩,⟨Z1706,(R Z5500 u124 124),Z1706,Z1706⟩,⟨Z2691,Z6454,Z2691,Z2691⟩,⟨Z3575,Z7197,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3837,Z7430,(R u65 Z28 65)⟩,⟨(R u68 Z1015 68),(R (R (R Z5082 u26 26) u90 90) u114 114),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1995,(R Z5790 u114 114),Z1995,Z1995⟩,⟨Z2898,Z6674,Z2898,Z2898⟩⟩,⟨⟨(R Z250 u14 14),(R Z4230 u114 114),Z7558,(R Z250 u14 14)⟩,⟨Z1186,Z5277,Z1186,Z1186⟩,⟨Z2232,Z6050,Z2232,Z2232⟩,⟨(R Z3073 u64 64),(R (R Z6926 u40 40) u77 77),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z532,(R Z4546 u103 103),Z7692,Z532⟩,⟨Z1473,(R (R Z5395 u26 26) u90 90),Z1473,Z1473⟩,⟨(R u48 Z2455 48),Z6298,(R u48 Z2455 48),(R u48 Z2455 48)⟩,⟨Z3378,Z7087,Z3378,Z3378⟩⟩,⟨⟨(R u96 (R u78 Z787 78) 96),(R (R Z4955 u15 15) u103 103),(R Z7833 u40 40),(R u96 (R u78 Z787 78) 96)⟩,⟨Z1789,(R Z5540 u103 103),Z1789,Z1789⟩,⟨(R u53 Z2729 53),(R Z6512 u40 40),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3613,Z7243,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3878,(R Z7454 u95 95),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1069 117),(R Z5135 u124 124),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u57 Z2102 57),(R Z5829 u124 124),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2917 57),(R Z6730 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z328,(R (R Z4297 u26 26) u90 90),(R Z7588 u95 95),Z328⟩,⟨(R u96 Z1228 96),(R Z5311 u124 124),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2295,Z6114,Z2295,Z2295⟩,⟨(R Z3182 u64 64),Z6979,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u4 Z563 4),Z4642,(R (R Z7735 u40 40) u95 95),(R u4 Z563 4)⟩,⟨(R u78 Z1546 78),(R (R Z5417 u26 26) u90 90),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2576,(R Z6348 u64 64),Z2576,Z2576⟩,⟨Z3425,(R Z7127 u64 64),Z3425,Z3425⟩⟩,⟨⟨(R Z885 u26 26),(R Z4994 u15 15),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u68 Z1848 68),Z5577,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2751 117),Z6554,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3680,(R (R Z7282 u40 40) u64 64),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4074 u15 15),(R (R Z7478 u40 40) u64 64),(R u4 Z155 4)⟩,⟨Z1114,Z5192,Z1114,Z1114⟩,⟨(R u106 Z2175 106),(R Z5866 u124 124),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u121 Z2937 121),Z6801,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4377 u103 103),(R Z7637 u40 40),(R u68 Z372 68)⟩,⟨Z1358,(R (R Z5332 u26 26) u90 90),Z1358,Z1358⟩,⟨(R u48 Z2351 48),(R Z6170 u77 77),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3242,Z7018,Z3242,Z3242⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z4906 u15 15),(R (R Z7758 u40 40) u64 64),(R (R Z621 u14 14) u15 15)⟩,⟨(R u96 Z1650 96),(R Z5460 u103 103),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2665,Z6402,Z2665,Z2665⟩,⟨Z3493,(R Z7160 u40 40),Z3493,Z3493⟩⟩,⟨⟨Z945,(R Z5028 u15 15),Z945,Z945⟩,⟨(R u117 Z1905 117),(R Z5693 u114 114),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2787 117),(R Z6594 u95 95),(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z3738,(R (R Z7347 u40 40) u77 77),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3801,(R Z7405 u40 40),(R u1 Z14 1)⟩,⟨(R u4 Z986 4),(R Z5062 u103 103),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1964,(R Z5730 u103 103),Z1964,Z1964⟩,⟨(R u117 Z2847 117),(R Z6658 u40 40),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u1 Z176 1),Z4170,(R Z7525 u40 40),(R u1 Z176 1)⟩,⟨Z1158,(R Z5224 u103 103),Z1158,Z1158⟩,⟨Z2210,(R Z6008 u40 40),Z2210,Z2210⟩,⟨(R u57 Z3011 57),(R Z6872 u40 40),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),Z4496,(R Z7673 u40 40),(R u106 (R u78 Z473 78) 106)⟩,⟨(R Z1418 u26 26),(R (R (R (R Z5370 u26 26) u90 90) u103 103) u124 124),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨Z2413,(R Z6246 u77 77),Z2413,Z2413⟩,⟨Z3337,(R Z7056 u77 77),Z3337,Z3337⟩⟩,⟨⟨Z738,(R (R (R Z4940 u15 15) u26 26) u90 90),(R (R Z7793 u64 64) u95 95),Z738⟩,⟨(R Z1736 u42 42),(R Z5506 u124 124),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R (R Z2714 u114 114) u124 124),(R Z6472 u40 40),(R (R Z2714 u114 114) u124 124),(R (R Z2714 u114 114) u124 124)⟩,⟨Z3585,Z7213,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3858,(R Z7435 u95 95),(R u65 Z32 65)⟩,⟨(R u53 Z1027 53),(R (R Z5086 u26 26) u90 90),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2003,Z5795,Z2003,Z2003⟩,⟨Z2902,Z6690,Z2902,Z2902⟩⟩,⟨⟨(R u78 Z263 78),(R (R Z4258 u26 26) u90 90),(R Z7565 u64 64),(R u78 Z263 78)⟩,⟨(R Z1203 u32 32),Z5291,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2238,Z6062,Z2238,Z2238⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6947,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z541,Z4606,(R (R Z7704 u64 64) u95 95),Z541⟩,⟨(R Z1498 u77 77),(R (R (R (R Z5405 u26 26) u90 90) u114 114) u124 124),(R Z1498 u77 77),(R Z1498 u77 77)⟩,⟨(R (R u48 (R Z2475 u40 40) 48) u64 64),Z6309,(R (R u48 (R Z2475 u40 40) 48) u64 64),(R (R u48 (R Z2475 u40 40) 48) u64 64)⟩,⟨Z3385,(R Z7098 u95 95),Z3385,Z3385⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R Z4962 u15 15),(R Z7837 u40 40),(R u96 (R u78 Z798 78) 96)⟩,⟨(R Z1813 u103 103),(R Z5556 u124 124),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u117 Z2737 117),Z6526,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3635,(R Z7251 u40 40),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3882,(R Z7458 u95 95),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1081,(R (R Z5145 u103 103) u124 124),Z1081,Z1081⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5835 u124 124),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z2922 57),(R Z6747 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z334,(R (R (R Z4304 u26 26) u90 90) u124 124),(R Z7601 u95 95),Z334⟩,⟨(R u121 Z1274 121),(R (R (R Z5316 u26 26) u90 90) u103 103),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2308,Z6129,Z2308,Z2308⟩,⟨Z3200,(R Z6991 u64 64),Z3200,Z3200⟩⟩,⟨⟨(R u68 Z577 68),(R Z4678 u114 114),(R (R Z7740 u64 64) u95 95),(R u68 Z577 68)⟩,⟨Z1571,Z5426,Z1571,Z1571⟩,⟨Z2613,Z6361,Z2613,Z2613⟩,⟨Z3441,(R (R Z7139 u40 40) u95 95),Z3441,Z3441⟩⟩,⟨⟨(R (R Z914 u90 90) u114 114),(R Z5000 u15 15),(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,⟨(R u68 Z1857 68),Z5582,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2755 53),Z6560,(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3686,(R Z7291 u64 64),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4092 u15 15),(R Z7485 u64 64),(R u68 Z160 68)⟩,⟨Z1123,(R (R (R Z5197 u26 26) u90 90) u103 103),Z1123,Z1123⟩,⟨(R u106 Z2180 106),Z5914,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u121 Z2941 121),Z6824,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z379 68),Z4392,(R Z7646 u40 40),(R u68 Z379 68)⟩,⟨Z1369,(R (R Z5338 u26 26) u90 90),Z1369,Z1369⟩,⟨(R u106 Z2380 106),Z6186,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R Z3259 u95 95),(R Z7025 u40 40),(R Z3259 u95 95),(R Z3259 u95 95)⟩⟩,⟨⟨(R u78 Z690 78),(R Z4913 u15 15),Z7763,(R u78 Z690 78)⟩,⟨(R u96 (R Z1654 u95 95) 96),Z5477,(R u96 (R Z1654 u95 95) 96),(R u96 (R Z1654 u95 95) 96)⟩,⟨Z2671,(R Z6414 u95 95),Z2671,Z2671⟩,⟨Z3501,(R Z7171 u64 64),Z3501,Z3501⟩⟩,⟨⟨Z954,(R (R Z5033 u15 15) u124 124),Z954,Z954⟩,⟨(R Z1919 u103 103),Z5698,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨Z2806,(R Z6608 u40 40),Z2806,Z2806⟩,⟨Z3759,(R (R Z7363 u77 77) u95 95),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3823,Z7412,(R u1 Z18 1)⟩,⟨(R u68 Z999 68),Z5071,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1969,(R (R Z5741 u103 103) u114 114),Z1969,Z1969⟩,⟨(R (R Z2883 u40 40) u64 64),(R Z6664 u40 40),(R (R Z2883 u40 40) u64 64),(R (R Z2883 u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z202 65),Z4183,(R (R Z7533 u40 40) u95 95),(R u65 Z202 65)⟩,⟨Z1174,Z5233,Z1174,Z1174⟩,⟨Z2219,Z6020,Z2219,Z2219⟩,⟨(R u57 Z3015 57),(R Z6882 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R Z515 u15 15),Z4508,(R (R Z7677 u40 40) u64 64),(R Z515 u15 15)⟩,⟨(R u96 Z1426 96),(R (R Z5386 u26 26) u90 90),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2440,(R Z6262 u77 77),Z2440,Z2440⟩,⟨Z3353,Z7070,Z3353,Z3353⟩⟩,⟨⟨(R Z753 u77 77),(R (R (R (R Z4946 u15 15) u26 26) u90 90) u114 114),(R Z7805 u40 40),(R Z753 u77 77)⟩,⟨(R u106 Z1743 106),(R Z5526 u114 114),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R (R Z2718 u114 114) u124 124),Z6486,(R (R Z2718 u114 114) u124 124),(R (R Z2718 u114 114) u124 124)⟩,⟨Z3594,(R Z7221 u40 40),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3862,(R Z7443 u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1053 117),(R Z5104 u103 103),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R (R Z2078 u103 103) u112 112),Z5809,(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨Z2906,Z6702,Z2906,Z2906⟩⟩,⟨⟨Z277,(R (R Z4278 u26 26) u90 90),Z7574,Z277⟩,⟨Z1212,(R Z5301 u114 114),Z1212,Z1212⟩,⟨(R u48 Z2247 48),(R Z6078 u40 40),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6964,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z546,Z4620,(R Z7720 u40 40),Z546⟩,⟨(R (R (R Z1521 u14 14) u26 26) u32 32),(R (R (R Z5409 u26 26) u90 90) u124 124),(R (R (R Z1521 u14 14) u26 26) u32 32),(R (R (R Z1521 u14 14) u26 26) u32 32)⟩,⟨(R (R u48 (R Z2480 u40 40) 48) u64 64),Z6322,(R (R u48 (R Z2480 u40 40) 48) u64 64),(R (R u48 (R Z2480 u40 40) 48) u64 64)⟩,⟨Z3412,(R Z7109 u95 95),Z3412,Z3412⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4968 u15 15) u103 103),(R (R Z7841 u40 40) u64 64),(R u65 Z843 65)⟩,⟨(R Z1817 u103 103),Z5562,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u117 Z2741 117),Z6537,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3642,(R (R Z7259 u40 40) u95 95),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3886,(R Z7462 u40 40),(R u4 Z143 4)⟩,⟨Z1093,Z5168,Z1093,Z1093⟩,⟨(R u121 Z2128 121),(R (R Z5854 u114 114) u124 124),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2929 57),(R Z6777 u77 77),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4310 u26 26) u90 90),(R Z7617 u64 64),(R u4 Z345 4)⟩,⟨(R u121 Z1280 121),(R (R Z5322 u26 26) u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2319,Z6142,Z2319,Z2319⟩,⟨Z3208,Z6997,Z3208,Z3208⟩⟩,⟨⟨(R u68 Z586 68),(R Z4686 u114 114),(R Z7747 u64 64),(R u68 Z586 68)⟩,⟨(R (R Z1578 u15 15) u32 32),(R Z5448 u114 114),(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨Z2637,Z6374,Z2637,Z2637⟩,⟨Z3469,(R (R Z7144 u64 64) u95 95),Z3469,Z3469⟩⟩,⟨⟨Z922,(R (R Z5008 u15 15) u103 103),Z922,Z922⟩,⟨(R u68 Z1863 68),(R Z5655 u103 103),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2759 53),(R Z6566 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3726,(R (R Z7306 u64 64) u77 77),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4114 u15 15),(R Z7495 u40 40),(R u68 Z164 68)⟩,⟨Z1127,(R (R Z5203 u26 26) u90 90),Z1127,Z1127⟩,⟨(R u106 Z2184 106),(R Z5966 u77 77),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u121 Z2945 121),(R Z6838 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4403,(R Z7651 u64 64),(R u1 Z392 1)⟩,⟨Z1381,(R (R Z5355 u26 26) u90 90),Z1381,Z1381⟩,⟨(R u106 Z2391 106),Z6202,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3292,(R Z7033 u64 64),Z3292,Z3292⟩⟩,⟨⟨(R u78 Z694 78),(R (R (R Z4921 u15 15) u26 26) u90 90),(R Z7768 u64 64),(R u78 Z694 78)⟩,⟨(R u96 Z1658 96),Z5483,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2678,(R Z6428 u40 40),Z2678,Z2678⟩,⟨Z3531,(R Z7186 u77 77),Z3531,Z3531⟩⟩,⟨⟨Z964,(R (R Z5043 u15 15) u114 114),Z964,Z964⟩,⟨(R Z1945 u40 40),Z5704,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u53 Z2810 53),Z6620,(R u53 Z2810 53),(R u53 Z2810 53)⟩,⟨Z3775,(R (R (R Z7369 u64 64) u77 77) u95 95),Z3775,Z3775⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3787,(R (R Z7391 u64 64) u77 77),(R u1 Z5 1)⟩,⟨Z970,(R Z5052 u15 15),Z970,Z970⟩,⟨Z1952,(R (R Z5722 u103 103) u124 124),Z1952,Z1952⟩,⟨(R u53 Z2821 53),Z6634,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z169 68),Z4130,Z7510,(R u68 Z169 68)⟩,⟨Z1134,Z5213,Z1134,Z1134⟩,⟨Z2189,Z5986,Z2189,Z2189⟩,⟨(R u121 (R u106 Z2978 106) 121),Z6845,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4415,Z7660,(R u65 Z421 65)⟩,⟨Z1391,(R (R Z5361 u26 26) u90 90),Z1391,Z1391⟩,⟨(R u48 Z2402 48),Z6218,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3317,Z7040,Z3317,Z3317⟩⟩,⟨⟨(R u78 (R Z699 u77 77) 78),(R Z4928 u15 15),(R (R Z7784 u40 40) u95 95),(R u78 (R Z699 u77 77) 78)⟩,⟨(R u65 Z1692 65),(R (R Z5496 u114 114) u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2684,(R Z6446 u64 64),Z2684,Z2684⟩,⟨Z3547,(R Z7193 u95 95),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3830,Z7424,(R u65 Z24 65)⟩,⟨(R u68 Z1010 68),(R (R (R Z5077 u26 26) u90 90) u103 103),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1974,(R (R Z5750 u103 103) u124 124),Z1974,Z1974⟩,⟨Z2893,(R (R Z6670 u40 40) u64 64),Z2893,Z2893⟩⟩,⟨⟨(R Z225 u77 77),Z4200,(R Z7551 u64 64),(R Z225 u77 77)⟩,⟨(R Z1180 u95 95),(R (R Z5265 u103 103) u124 124),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z2225,Z6034,Z2225,Z2225⟩,⟨(R u121 Z3040 121),Z6910,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨Z526,(R Z4538 u103 103),(R Z7687 u64 64),Z526⟩,⟨Z1461,(R (R Z5392 u26 26) u90 90),Z1461,Z1461⟩,⟨(R Z2450 u112 112),(R (R Z6290 u64 64) u77 77),(R Z2450 u112 112),(R Z2450 u112 112)⟩,⟨Z3373,Z7080,Z3373,Z3373⟩⟩,⟨⟨Z758,(R (R (R Z4951 u15 15) u26 26) u90 90),(R Z7820 u40 40),Z758⟩,⟨Z1782,(R Z5537 u103 103),Z1782,Z1782⟩,⟨(R u53 Z2726 53),(R Z6498 u95 95),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3608,(R Z7237 u64 64),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3875,Z7450,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1064 117),Z5114,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2083,(R Z5823 u114 114),Z2083,Z2083⟩,⟨Z2911,Z6716,Z2911,Z2911⟩⟩,⟨⟨Z309,(R (R (R Z4292 u26 26) u90 90) u114 114),(R Z7582 u40 40),Z309⟩,⟨(R u96 Z1222 96),Z5306,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u106 Z2270 106),(R Z6098 u64 64),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R Z3179 u64 64),Z6974,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u4 Z557 4),Z4632,(R Z7729 u64 64),(R u4 Z557 4)⟩,⟨(R u96 (R u78 Z1540 78) 96),(R (R Z5414 u26 26) u90 90),(R u96 (R u78 Z1540 78) 96),(R u96 (R u78 Z1540 78) 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6338,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3420,(R Z7122 u40 40),Z3420,Z3420⟩⟩,⟨⟨Z859,(R (R Z4976 u15 15) u124 124),(R Z7852 u64 64),Z859⟩,⟨(R u4 Z1833 4),(R (R Z5574 u114 114) u124 124),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2747 117),Z6549,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3671,(R Z7279 u40 40),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R (R Z4060 u15 15) u26 26) u90 90),(R Z7475 u40 40),(R u4 Z152 4)⟩,⟨Z1105,Z5186,Z1105,Z1105⟩,⟨(R u106 Z2171 106),(R Z5862 u114 114),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u121 Z2934 121),(R Z6792 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z366 68),Z4362,(R Z7629 u64 64),(R u68 Z366 68)⟩,⟨Z1346,(R (R Z5328 u26 26) u90 90),Z1346,Z1346⟩,⟨(R Z2347 u77 77),Z6162,(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨(R Z3234 u64 64),(R Z7010 u40 40),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z595,Z4716,(R Z7755 u40 40),Z595⟩,⟨(R u96 Z1647 96),(R Z5455 u103 103),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2660,Z6392,Z2660,Z2660⟩,⟨Z3488,Z7156,Z3488,Z3488⟩⟩,⟨⟨Z942,(R Z5024 u15 15),Z942,Z942⟩,⟨(R u53 Z1879 53),Z5682,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2781 117),(R (R Z6580 u40 40) u95 95),(R u117 Z2781 117),(R u117 Z2781 117)⟩,⟨Z3733,(R Z7335 u77 77),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3795,Z7400,(R u1 Z11 1)⟩,⟨(R u4 Z980 4),Z5058,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1961,(R Z5727 u103 103),Z1961,Z1961⟩,⟨(R u117 Z2836 117),(R Z6650 u64 64),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u68 Z173 68),(R Z4165 u114 114),Z7518,(R u68 Z173 68)⟩,⟨Z1146,(R Z5219 u124 124),Z1146,Z1146⟩,⟨Z2196,Z5998,Z2196,Z2196⟩,⟨(R u57 Z3002 57),(R (R Z6855 u64 64) u95 95),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4484,(R Z7667 u40 40),(R (R Z462 u14 14) u42 42)⟩,⟨Z1403,(R (R (R (R Z5367 u26 26) u90 90) u103 103) u114 114),Z1403,Z1403⟩,⟨(R u48 Z2407 48),(R Z6234 u77 77),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3325,(R Z7047 u40 40),Z3325,Z3325⟩⟩,⟨⟨(R u78 (R Z703 u77 77) 78),(R Z4936 u15 15),(R Z7788 u95 95),(R u78 (R Z703 u77 77) 78)⟩,⟨Z1712,Z5501,Z1712,Z1712⟩,⟨Z2698,(R Z6458 u95 95),Z2698,Z2698⟩,⟨Z3581,Z7200,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3839,Z7431,(R u65 Z29 65)⟩,⟨(R u68 Z1016 68),(R (R Z5083 u26 26) u90 90),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1998 u40 40),Z5792,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2899,Z6678,Z2899,Z2899⟩⟩,⟨⟨(R Z253 u14 14),Z4252,(R Z7560 u64 64),(R Z253 u14 14)⟩,⟨Z1189,Z5283,Z1189,Z1189⟩,⟨Z2233,Z6054,Z2233,Z2233⟩,⟨(R Z3074 u64 64),Z6934,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z535,(R Z4598 u114 114),(R Z7696 u64 64),Z535⟩,⟨(R Z1495 u95 95),(R (R Z5396 u26 26) u90 90),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u48 Z2458 48),Z6302,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3380,(R Z7089 u40 40),Z3380,Z3380⟩⟩,⟨⟨(R u96 Z790 96),(R Z4957 u15 15),(R Z7834 u40 40),(R u96 Z790 96)⟩,⟨Z1790,Z5551,Z1790,Z1790⟩,⟨(R u53 Z2731 53),Z6514,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3620,Z7246,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3879,(R (R Z7455 u40 40) u95 95),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1070,Z5136,Z1070,Z1070⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5831,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z2918 57),Z6738,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z329 u103 103),(R (R Z4298 u26 26) u90 90),(R Z7591 u40 40),(R Z329 u103 103)⟩,⟨Z1231,Z5312,Z1231,Z1231⟩,⟨Z2299,Z6118,Z2299,Z2299⟩,⟨Z3183,Z6980,Z3183,Z3183⟩⟩,⟨⟨(R u4 Z564 4),Z4644,(R Z7736 u95 95),(R u4 Z564 4)⟩,⟨Z1564,(R Z5420 u103 103),Z1564,Z1564⟩,⟨Z2581,Z6350,Z2581,Z2581⟩,⟨Z3427,(R Z7131 u40 40),Z3427,Z3427⟩⟩,⟨⟨Z887,(R (R Z4996 u15 15) u114 114),Z887,Z887⟩,⟨(R u68 Z1851 68),(R Z5578 u124 124),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2752 117),Z6556,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3682,(R Z7286 u64 64),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4077 u15 15) u103 103),(R Z7482 u64 64),(R u4 Z156 4)⟩,⟨Z1116,(R (R Z5193 u26 26) u90 90),Z1116,Z1116⟩,⟨(R u106 Z2176 106),(R Z5867 u124 124),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 Z2938 121),(R Z6805 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4379 u103 103),Z7641,(R u68 Z373 68)⟩,⟨Z1363,(R (R (R Z5334 u26 26) u90 90) u114 114),Z1363,Z1363⟩,⟨Z2356,Z6174,Z2356,Z2356⟩,⟨Z3243,(R Z7021 u64 64),Z3243,Z3243⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R Z4907 u15 15),Z7759,(R (R Z622 u14 14) u15 15)⟩,⟨(R u96 Z1651 96),(R (R Z5461 u103 103) u124 124),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2666,Z6406,Z2666,Z2666⟩,⟨Z3495,(R Z7161 u40 40),Z3495,Z3495⟩⟩,⟨⟨Z948,(R (R Z5030 u15 15) u114 114),Z948,Z948⟩,⟨(R u117 Z1907 117),(R Z5694 u114 114),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2788 117),(R (R Z6598 u64 64) u95 95),(R u117 Z2788 117),(R u117 Z2788 117)⟩,⟨Z3739,(R (R Z7352 u64 64) u77 77),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3803,Z7408,(R u1 Z15 1)⟩,⟨(R u4 Z987 4),Z5068,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1965,(R Z5731 u103 103),Z1965,Z1965⟩,⟨Z2859,(R Z6660 u40 40),Z2859,Z2859⟩⟩,⟨⟨(R u1 Z180 1),Z4171,Z7526,(R u1 Z180 1)⟩,⟨Z1161,(R Z5229 u114 114),Z1161,Z1161⟩,⟨Z2212,Z6010,Z2212,Z2212⟩,⟨(R u57 Z3012 57),(R (R Z6873 u40 40) u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),Z4500,(R Z7674 u40 40),(R u106 (R u78 Z479 78) 106)⟩,⟨(R Z1419 u32 32),(R (R (R Z5371 u26 26) u90 90) u103 103),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2415,(R Z6253 u77 77),Z2415,Z2415⟩,⟨Z3341,(R (R Z7062 u40 40) u77 77),Z3341,Z3341⟩⟩,⟨⟨Z740,(R (R (R (R Z4941 u15 15) u26 26) u90 90) u103 103),(R (R Z7795 u64 64) u95 95),Z740⟩,⟨(R Z1737 u42 42),(R Z5507 u124 124),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R Z2715 u114 114),Z6474,(R Z2715 u114 114),(R Z2715 u114 114)⟩,⟨Z3586,(R Z7214 u64 64),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3859,(R Z7438 u40 40),(R u65 Z33 65)⟩,⟨(R u53 Z1032 53),(R (R Z5087 u26 26) u90 90),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2068,(R Z5802 u114 114),Z2068,Z2068⟩,⟨Z2903,Z6694,Z2903,Z2903⟩⟩,⟨⟨(R u78 Z268 78),(R (R Z4266 u26 26) u90 90),(R Z7566 u64 64),(R u78 Z268 78)⟩,⟨(R Z1207 u32 32),(R Z5298 u114 114),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2239,(R Z6066 u95 95),Z2239,Z2239⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6953 u40 40),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z543,(R Z4610 u124 124),(R Z7706 u40 40),Z543⟩,⟨(R (R Z1499 u77 77) u95 95),(R (R (R Z5406 u26 26) u90 90) u114 114),(R (R Z1499 u77 77) u95 95),(R (R Z1499 u77 77) u95 95)⟩,⟨(R (R u48 Z2477 48) u64 64),Z6310,(R (R u48 Z2477 48) u64 64),(R (R u48 Z2477 48) u64 64)⟩,⟨Z3386,(R Z7101 u40 40),Z3386,Z3386⟩⟩,⟨⟨Z811,(R Z4964 u15 15),(R Z7838 u40 40),Z811⟩,⟨(R Z1814 u103 103),Z5557,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u117 Z2738 117),(R Z6530 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3637,Z7252,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3883,(R Z7459 u95 95),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1087,(R Z5146 u103 103),Z1087,Z1087⟩,⟨(R u121 Z2121 121),(R Z5836 u124 124),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2926 57),(R Z6758 u40 40),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4306 u26 26) u90 90),(R Z7603 u95 95),(R u4 Z335 4)⟩,⟨(R u121 Z1276 121),(R (R Z5318 u26 26) u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2313,Z6130,Z2313,Z2313⟩,⟨Z3205,(R Z6992 u95 95),Z3205,Z3205⟩⟩,⟨⟨(R u68 Z580 68),(R Z4680 u114 114),(R Z7742 u40 40),(R u68 Z580 68)⟩,⟨(R (R Z1574 u15 15) u32 32),(R Z5428 u124 124),(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨Z2623,Z6362,Z2623,Z2623⟩,⟨Z3443,(R Z7141 u95 95),Z3443,Z3443⟩⟩,⟨⟨(R (R Z915 u90 90) u114 114),(R (R Z5003 u15 15) u103 103),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R u68 Z1859 68),(R Z5584 u124 124),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2756 53),Z6561,(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3719,(R Z7292 u64 64),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4098 u15 15) u114 114),(R Z7487 u64 64),(R u68 Z161 68)⟩,⟨Z1124,(R (R Z5199 u26 26) u90 90),Z1124,Z1124⟩,⟨(R u106 Z2181 106),Z5954,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u121 Z2942 121),Z6827,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z384,(R Z4398 u114 114),Z7647,Z384⟩,⟨Z1370,(R (R Z5339 u26 26) u90 90),Z1370,Z1370⟩,⟨(R u106 (R u78 Z2381 78) 106),Z6190,(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,⟨(R Z3260 u95 95),(R (R Z7026 u40 40) u64 64),(R Z3260 u95 95),(R Z3260 u95 95)⟩⟩,⟨⟨(R u78 Z691 78),(R Z4916 u15 15),Z7764,(R u78 Z691 78)⟩,⟨(R u96 (R Z1655 u95 95) 96),(R Z5478 u124 124),(R u96 (R Z1655 u95 95) 96),(R u96 (R Z1655 u95 95) 96)⟩,⟨Z2672,Z6418,Z2672,Z2672⟩,⟨Z3503,(R Z7172 u64 64),Z3503,Z3503⟩⟩,⟨⟨Z956,(R Z5034 u15 15),Z956,Z956⟩,⟨Z1924,(R Z5699 u124 124),Z1924,Z1924⟩,⟨(R u53 Z2807 53),Z6610,(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3761,(R (R (R Z7364 u40 40) u77 77) u95 95),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3826,(R Z7414 u95 95),(R u65 Z20 65)⟩,⟨(R u68 Z1002 68),Z5072,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1970,(R (R Z5744 u103 103) u124 124),Z1970,Z1970⟩,⟨(R (R Z2884 u40 40) u64 64),(R Z6666 u40 40),(R (R Z2884 u40 40) u64 64),(R (R Z2884 u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z207 65),Z4185,(R Z7535 u95 95),(R u65 Z207 65)⟩,⟨(R Z1176 u95 95),Z5234,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z2220,Z6022,Z2220,Z2220⟩,⟨(R u121 Z3036 121),(R Z6883 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z517,(R Z4518 u103 103),Z7679,Z517⟩,⟨(R (R Z1444 u90 90) u124 124),(R (R (R Z5387 u26 26) u90 90) u124 124),(R (R Z1444 u90 90) u124 124),(R (R Z1444 u90 90) u124 124)⟩,⟨Z2443,(R (R Z6270 u40 40) u77 77),Z2443,Z2443⟩,⟨Z3355,Z7071,Z3355,Z3355⟩⟩,⟨⟨(R (R Z754 u77 77) u95 95),(R (R (R Z4947 u15 15) u26 26) u90 90),(R Z7806 u40 40),(R (R Z754 u77 77) u95 95)⟩,⟨(R u106 Z1749 106),Z5527,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u53 Z2721 53),(R Z6490 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3595,Z7225,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3866,(R Z7444 u95 95),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1056 117),Z5107,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z2079 u103 103),Z5812,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨Z2907,Z6704,Z2907,Z2907⟩⟩,⟨⟨Z281,(R (R Z4280 u26 26) u90 90),Z7576,Z281⟩,⟨(R u96 Z1213 96),(R Z5302 u114 114),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u48 Z2248 48),(R Z6080 u40 40),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z6965 u40 40),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4625 u114 114),(R Z7721 u40 40),(R u4 Z548 4)⟩,⟨(R u96 Z1528 96),(R (R Z5410 u26 26) u90 90),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6326 u40 40),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3413,(R Z7112 u40 40),Z3413,Z3413⟩⟩,⟨⟨(R u65 Z845 65),(R Z4970 u15 15),(R (R Z7842 u40 40) u64 64),(R u65 Z845 65)⟩,⟨Z1818,(R Z5563 u124 124),Z1818,Z1818⟩,⟨(R u117 Z2742 117),Z6538,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3644,(R (R Z7264 u64 64) u95 95),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3954,Z7466,(R u4 Z144 4)⟩,⟨Z1096,(R Z5169 u124 124),Z1096,Z1096⟩,⟨(R u106 Z2163 106),(R Z5855 u114 114),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u121 Z2930 121),Z6781,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4311 u26 26) u90 90),(R Z7618 u40 40),(R u4 Z346 4)⟩,⟨(R Z1282 u90 90),(R (R Z5323 u26 26) u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2342,(R Z6146 u40 40),Z2342,Z2342⟩,⟨Z3209,Z6998,Z3209,Z3209⟩⟩,⟨⟨(R u68 Z587 68),Z4702,Z7749,(R u68 Z587 68)⟩,⟨(R u96 Z1643 96),Z5450,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2639,(R Z6378 u40 40),Z2639,Z2639⟩,⟨Z3470,(R Z7146 u40 40),Z3470,Z3470⟩⟩,⟨⟨Z935,(R (R Z5010 u15 15) u103 103),Z935,Z935⟩,⟨(R u68 Z1864 68),(R Z5658 u103 103),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2760 53),(R Z6568 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3727,(R (R Z7314 u40 40) u77 77),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4116 u15 15),(R Z7500 u64 64),(R u68 Z165 68)⟩,⟨Z1128,(R (R (R Z5205 u26 26) u90 90) u124 124),Z1128,Z1128⟩,⟨(R u106 Z2185 106),Z5970,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨Z2946,(R Z6839 u95 95),Z2946,Z2946⟩⟩,⟨⟨(R u1 Z398 1),Z4408,(R (R Z7654 u40 40) u95 95),(R u1 Z398 1)⟩,⟨Z1387,(R (R (R Z5357 u26 26) u90 90) u114 114),Z1387,Z1387⟩,⟨(R u106 (R u78 Z2392 78) 106),Z6206,(R u106 (R u78 Z2392 78) 106),(R u106 (R u78 Z2392 78) 106)⟩,⟨(R u96 Z3294 96),(R Z7035 u64 64),(R u96 Z3294 96),(R u96 Z3294 96)⟩⟩,⟨⟨(R u78 Z695 78),(R Z4922 u15 15),(R (R Z7770 u40 40) u95 95),(R u78 Z695 78)⟩,⟨Z1659,Z5484,Z1659,Z1659⟩,⟨Z2679,Z6430,Z2679,Z2679⟩,⟨Z3534,Z7189,Z3534,Z3534⟩⟩,⟨⟨Z966,(R (R (R Z5044 u15 15) u114 114) u124 124),Z966,Z966⟩,⟨(R Z1947 u40 40),(R Z5705 u124 124),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u53 Z2817 53),Z6622,(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3776,(R (R Z7384 u40 40) u77 77),Z3776,Z3776⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3789,(R Z7392 u77 77),(R u1 Z8 1)⟩,⟨(R u4 Z973 4),(R Z5053 u15 15),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1954,(R Z5723 u103 103),Z1954,Z1954⟩,⟨(R u53 Z2822 53),Z6638,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z170 68),Z4134,(R Z7511 u64 64),(R u68 Z170 68)⟩,⟨Z1135,Z5214,Z1135,Z1135⟩,⟨Z2191,Z5989,Z2191,Z2191⟩,⟨Z2999,(R Z6847 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z427 65),Z4416,(R Z7661 u40 40),(R u65 Z427 65)⟩,⟨(R Z1392 u95 95),(R (R Z5362 u26 26) u90 90),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u48 Z2403 48),Z6222,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3319,Z7041,Z3319,Z3319⟩⟩,⟨⟨(R u78 (R Z700 u77 77) 78),(R Z4929 u15 15),(R (R Z7785 u40 40) u95 95),(R u78 (R Z700 u77 77) 78)⟩,⟨(R u65 Z1698 65),(R Z5497 u114 114),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2689,Z6450,Z2689,Z2689⟩,⟨Z3548,Z7195,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3831,Z7426,(R u65 Z25 65)⟩,⟨(R u68 Z1012 68),(R (R Z5079 u26 26) u90 90),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1975,(R (R Z5751 u103 103) u124 124),Z1975,Z1975⟩,⟨Z2894,(R (R Z6671 u40 40) u64 64),Z2894,Z2894⟩⟩,⟨⟨Z228,(R Z4210 u103 103),(R Z7555 u40 40),Z228⟩,⟨(R Z1181 u95 95),(R Z5266 u103 103),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2226,Z6042,Z2226,Z2226⟩,⟨(R u121 Z3041 121),(R Z6911 u40 40),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨Z529,(R Z4540 u103 103),(R Z7688 u95 95),Z529⟩,⟨Z1469,(R (R Z5393 u26 26) u90 90),Z1469,Z1469⟩,⟨(R (R Z2451 u103 103) u112 112),(R (R Z6292 u64 64) u77 77),(R (R Z2451 u103 103) u112 112),(R (R Z2451 u103 103) u112 112)⟩,⟨Z3375,(R Z7081 u64 64),Z3375,Z3375⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R Z4952 u15 15),(R Z7821 u40 40),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨Z1787,(R Z5538 u103 103),Z1787,Z1787⟩,⟨(R u53 Z2727 53),Z6502,(R u53 Z2727 53),(R u53 Z2727 53)⟩,⟨Z3609,Z7238,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3876,(R Z7452 u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1065 117),Z5130,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u57 Z2095 57),(R (R Z5825 u114 114) u124 124),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2914 57),Z6719,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z315,(R (R Z4294 u26 26) u90 90),Z7586,Z315⟩,⟨(R u96 Z1223 96),Z5308,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u106 Z2272 106),(R Z6100 u64 64),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R Z3180 u64 64),(R Z6976 u40 40),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u4 Z560 4),Z4634,(R Z7731 u64 64),(R u4 Z560 4)⟩,⟨(R u96 Z1541 96),(R (R (R Z5415 u26 26) u90 90) u124 124),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6342,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3422,Z7123,Z3422,Z3422⟩⟩,⟨⟨Z864,(R Z4977 u15 15),Z864,Z864⟩,⟨(R u4 Z1834 4),(R Z5575 u114 114),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2748 117),Z6550,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3672,(R Z7280 u40 40),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4068 u15 15),(R Z7476 u40 40),(R u4 Z153 4)⟩,⟨Z1108,Z5188,Z1108,Z1108⟩,⟨(R u106 Z2173 106),(R Z5863 u124 124),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 Z2935 121),Z6798,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z367 68),Z4368,(R Z7631 u64 64),(R u68 Z367 68)⟩,⟨Z1347,(R (R (R Z5329 u26 26) u90 90) u103 103),Z1347,Z1347⟩,⟨Z2348,(R Z6166 u64 64),Z2348,Z2348⟩,⟨(R Z3235 u64 64),(R Z7015 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z619,(R Z4722 u124 124),(R Z7756 u40 40),Z619⟩,⟨(R u96 Z1648 96),(R Z5456 u103 103),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2661,Z6394,Z2661,Z2661⟩,⟨Z3489,(R Z7157 u64 64),Z3489,Z3489⟩⟩,⟨⟨Z943,(R Z5025 u15 15),Z943,Z943⟩,⟨(R u53 Z1885 53),(R Z5684 u124 124),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2782 117),(R Z6582 u95 95),(R u117 Z2782 117),(R u117 Z2782 117)⟩,⟨Z3735,(R (R Z7337 u40 40) u77 77),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3799,Z7401,(R u1 Z12 1)⟩,⟨(R u4 Z982 4),Z5059,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1962,(R Z5728 u103 103),Z1962,Z1962⟩,⟨(R u117 Z2843 117),(R Z6654 u40 40),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4166 u114 114),Z7520,(R u68 Z174 68)⟩,⟨Z1151,Z5220,Z1151,Z1151⟩,⟨Z2198,Z6002,Z2198,Z2198⟩,⟨(R u57 Z3003 57),(R Z6857 u40 40),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R (R (R Z466 u14 14) u26 26) u42 42),(R Z4490 u114 114),Z7671,(R (R (R Z466 u14 14) u26 26) u42 42)⟩,⟨Z1404,(R (R (R Z5368 u26 26) u90 90) u103 103),Z1404,Z1404⟩,⟨(R u48 Z2409 48),(R Z6238 u77 77),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3327,Z7048,Z3327,Z3327⟩⟩,⟨⟨(R u78 Z704 78),(R (R (R Z4937 u15 15) u26 26) u90 90),(R (R Z7790 u64 64) u95 95),(R u78 Z704 78)⟩,⟨(R Z1734 u42 42),Z5502,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2699,Z6462,Z2699,Z2699⟩,⟨Z3582,(R Z7201 u64 64),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3840,Z7432,(R u65 Z30 65)⟩,⟨Z1018,(R (R Z5084 u26 26) u90 90),Z1018,Z1018⟩,⟨(R Z1999 u40 40),(R Z5793 u124 124),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2900,Z6682,Z2900,Z2900⟩⟩,⟨⟨(R Z254 u14 14),(R (R Z4254 u26 26) u90 90),Z7562,(R Z254 u14 14)⟩,⟨Z1195,Z5284,Z1195,Z1195⟩,⟨Z2234,Z6058,Z2234,Z2234⟩,⟨(R Z3075 u64 64),(R Z6940 u40 40),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z538,(R Z4600 u114 114),(R (R Z7699 u40 40) u95 95),Z538⟩,⟨(R (R Z1496 u77 77) u95 95),(R (R (R Z5403 u26 26) u90 90) u114 114),(R (R Z1496 u77 77) u95 95),(R (R Z1496 u77 77) u95 95)⟩,⟨(R u48 Z2461 48),Z6304,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3382,Z7093,Z3382,Z3382⟩⟩,⟨⟨(R u96 Z792 96),(R Z4958 u15 15),(R Z7835 u40 40),(R u96 Z792 96)⟩,⟨Z1799,Z5554,Z1799,Z1799⟩,⟨(R u53 Z2735 53),Z6518,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3632,(R Z7247 u64 64),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3880,(R Z7456 u95 95),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1076,Z5137,Z1076,Z1076⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5833,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u57 Z2920 57),Z6740,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z330 u103 103),(R (R (R Z4302 u26 26) u90 90) u124 124),(R Z7596 u64 64),(R Z330 u103 103)⟩,⟨Z1235,(R (R Z5313 u26 26) u90 90),Z1235,Z1235⟩,⟨Z2302,Z6122,Z2302,Z2302⟩,⟨Z3198,(R Z6981 u64 64),Z3198,Z3198⟩⟩,⟨⟨(R u4 Z566 4),(R Z4674 u114 114),(R Z7737 u95 95),(R u4 Z566 4)⟩,⟨Z1566,Z5423,Z1566,Z1566⟩,⟨Z2582,Z6354,Z2582,Z2582⟩,⟨Z3428,Z7134,Z3428,Z3428⟩⟩,⟨⟨(R Z888 u26 26),(R Z4997 u15 15),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u68 Z1853 68),Z5579,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2753,Z6557,Z2753,Z2753⟩,⟨Z3683,Z7287,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4078 u15 15) u103 103),Z7483,(R u4 Z157 4)⟩,⟨Z1118,(R (R Z5194 u26 26) u90 90),Z1118,Z1118⟩,⟨(R u106 Z2177 106),Z5868,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 Z2939 121),Z6821,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4380 u103 103),(R Z7642 u64 64),(R u68 Z377 68)⟩,⟨Z1364,(R (R Z5336 u26 26) u90 90),Z1364,Z1364⟩,⟨(R u48 Z2362 48),Z6178,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3245,(R Z7023 u40 40),Z3245,Z3245⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R (R Z4910 u15 15) u103 103),Z7760,(R (R Z623 u14 14) u15 15)⟩,⟨(R u96 Z1652 96),(R Z5462 u103 103),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2667,Z6409,Z2667,Z2667⟩,⟨Z3498,(R (R Z7162 u40 40) u64 64),Z3498,Z3498⟩⟩,⟨⟨Z950,(R Z5031 u15 15),Z950,Z950⟩,⟨(R u117 Z1914 117),(R (R Z5695 u114 114) u124 124),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2789 117),Z6602,(R u117 Z2789 117),(R u117 Z2789 117)⟩,⟨Z3756,(R Z7359 u77 77),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3806,Z7409,(R u1 Z16 1)⟩,⟨(R u4 Z989 4),Z5069,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1966,(R (R Z5738 u103 103) u114 114),Z1966,Z1966⟩,⟨(R (R Z2880 u40 40) u64 64),(R Z6661 u40 40),(R (R Z2880 u40 40) u64 64),(R (R Z2880 u40 40) u64 64)⟩⟩,⟨⟨(R u1 Z186 1),Z4175,Z7527,(R u1 Z186 1)⟩,⟨Z1165,Z5230,Z1165,Z1165⟩,⟨Z2214,Z6014,Z2214,Z2214⟩,⟨(R u57 Z3013 57),(R Z6877 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z493,(R Z4502 u124 124),(R Z7675 u40 40),Z493⟩,⟨(R (R Z1420 u26 26) u32 32),(R (R (R Z5372 u26 26) u90 90) u103 103),(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,⟨Z2418,(R Z6254 u77 77),Z2418,Z2418⟩,⟨Z3351,(R Z7066 u77 77),Z3351,Z3351⟩⟩,⟨⟨Z749,(R (R (R Z4943 u15 15) u26 26) u90 90),(R (R Z7796 u64 64) u95 95),Z749⟩,⟨(R Z1738 u42 42),Z5508,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R (R Z2716 u114 114) u124 124),Z6478,(R (R Z2716 u114 114) u124 124),(R (R Z2716 u114 114) u124 124)⟩,⟨Z3589,Z7217,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3860,Z7439,(R u65 Z34 65)⟩,⟨(R u53 Z1036 53),Z5088,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z2072,(R (R Z5804 u114 114) u124 124),Z2072,Z2072⟩,⟨Z2904,(R Z6698 u64 64),Z2904,Z2904⟩⟩,⟨⟨(R u78 Z269 78),(R (R (R Z4270 u26 26) u90 90) u103 103),Z7567,(R u78 Z269 78)⟩,⟨(R Z1208 u32 32),(R Z5299 u114 114),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2241,Z6070,Z2241,Z2241⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6958 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z544,(R Z4612 u124 124),(R Z7718 u40 40),Z544⟩,⟨Z1500,(R (R (R Z5407 u26 26) u90 90) u114 114),Z1500,Z1500⟩,⟨(R (R u48 (R Z2478 u40 40) 48) u64 64),(R Z6314 u95 95),(R (R u48 (R Z2478 u40 40) 48) u64 64),(R (R u48 (R Z2478 u40 40) 48) u64 64)⟩,⟨Z3388,(R Z7106 u64 64),Z3388,Z3388⟩⟩,⟨⟨(R u1 Z814 1),(R Z4965 u15 15),(R (R Z7839 u40 40) u64 64),(R u1 Z814 1)⟩,⟨Z1815,(R Z5560 u114 114),Z1815,Z1815⟩,⟨(R u117 Z2739 117),(R Z6533 u95 95),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3639,Z7254,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3884,(R (R Z7460 u64 64) u95 95),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1088,Z5163,Z1088,Z1088⟩,⟨(R u121 Z2125 121),Z5837,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2927 57),Z6762,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4308 u26 26) u90 90),(R (R Z7604 u64 64) u95 95),(R u4 Z339 4)⟩,⟨(R u121 Z1277 121),(R (R Z5319 u26 26) u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2316,(R Z6134 u95 95),Z2316,Z2316⟩,⟨Z3206,(R Z6995 u40 40),Z3206,Z3206⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4682 u114 114) u124 124),Z7743,(R u68 Z581 68)⟩,⟨(R (R Z1576 u15 15) u32 32),Z5429,(R (R Z1576 u15 15) u32 32),(R (R Z1576 u15 15) u32 32)⟩,⟨Z2634,(R Z6366 u95 95),Z2634,Z2634⟩,⟨Z3445,(R Z7142 u95 95),Z3445,Z3445⟩⟩,⟨⟨(R (R Z916 u90 90) u114 114),(R (R Z5004 u15 15) u103 103),(R (R Z916 u90 90) u114 114),(R (R Z916 u90 90) u114 114)⟩,⟨(R u68 Z1860 68),(R Z5585 u124 124),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2757 53),Z6562,(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3721,(R (R Z7301 u40 40) u77 77),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4106 u15 15),(R Z7488 u64 64),(R u68 Z162 68)⟩,⟨Z1125,(R (R Z5200 u26 26) u90 90),Z1125,Z1125⟩,⟨(R u106 Z2182 106),Z5958,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u121 Z2943 121),(R Z6828 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z387,(R Z4400 u114 114),Z7648,Z387⟩,⟨Z1375,(R (R (R Z5352 u26 26) u90 90) u103 103),Z1375,Z1375⟩,⟨(R u78 Z2383 78),Z6193,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R Z3261 u95 95),(R Z7030 u64 64),(R Z3261 u95 95),(R Z3261 u95 95)⟩⟩,⟨⟨(R u78 Z692 78),(R Z4919 u15 15),(R Z7765 u64 64),(R u78 Z692 78)⟩,⟨(R u96 (R Z1656 u95 95) 96),Z5479,(R u96 (R Z1656 u95 95) 96),(R u96 (R Z1656 u95 95) 96)⟩,⟨Z2673,Z6422,Z2673,Z2673⟩,⟨Z3505,(R Z7176 u77 77),Z3505,Z3505⟩⟩,⟨⟨Z958,(R Z5035 u15 15),Z958,Z958⟩,⟨Z1931,Z5700,Z1931,Z1931⟩,⟨(R u53 Z2808 53),Z6614,(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3762,(R (R Z7367 u77 77) u95 95),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3827,(R Z7417 u40 40),(R u65 Z21 65)⟩,⟨(R u68 Z1004 68),(R (R Z5073 u26 26) u90 90),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1971,(R Z5745 u103 103),Z1971,Z1971⟩,⟨(R (R Z2885 u40 40) u64 64),(R Z6667 u40 40),(R (R Z2885 u40 40) u64 64),(R (R Z2885 u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z208 65),Z4187,(R (R Z7538 u64 64) u95 95),(R u65 Z208 65)⟩,⟨(R Z1177 u95 95),(R Z5260 u103 103),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2221,(R Z6026 u64 64),Z2221,Z2221⟩,⟨(R u121 Z3037 121),(R Z6895 u40 40),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R Z518 u15 15),(R Z4522 u103 103),(R Z7681 u64 64),(R Z518 u15 15)⟩,⟨Z1447,(R (R Z5388 u26 26) u90 90),Z1447,Z1447⟩,⟨Z2446,(R Z6274 u77 77),Z2446,Z2446⟩,⟨Z3357,Z7072,Z3357,Z3357⟩⟩,⟨⟨(R (R Z755 u77 77) u95 95),(R (R (R Z4948 u15 15) u26 26) u90 90),(R (R Z7807 u40 40) u64 64),(R (R Z755 u77 77) u95 95)⟩,⟨(R Z1761 u114 114),Z5528,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u53 Z2722 53),(R Z6492 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3596,(R Z7226 u64 64),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3868,(R Z7447 u40 40),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1058 117),Z5111,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R (R Z2080 u103 103) u112 112),Z5813,(R (R Z2080 u103 103) u112 112),(R (R Z2080 u103 103) u112 112)⟩,⟨Z2908,(R Z6706 u64 64),Z2908,Z2908⟩⟩,⟨⟨(R Z302 u15 15),(R (R Z4282 u26 26) u90 90),(R Z7577 u64 64),(R Z302 u15 15)⟩,⟨(R u96 Z1216 96),Z5303,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u48 Z2259 48),Z6082,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6967,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4626 u114 114),(R (R Z7722 u40 40) u64 64),(R u4 Z551 4)⟩,⟨(R u96 (R u78 Z1529 78) 96),(R (R Z5411 u26 26) u90 90),(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6328 u40 40),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3415,Z7116,Z3415,Z3415⟩⟩,⟨⟨(R u65 Z849 65),(R Z4971 u15 15),(R Z7845 u64 64),(R u65 Z849 65)⟩,⟨(R u4 Z1822 4),Z5564,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2743 117),Z6541,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3645,(R Z7266 u40 40),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4049 u15 15),(R Z7468 u40 40),(R u4 Z145 4)⟩,⟨Z1098,Z5170,Z1098,Z1098⟩,⟨(R u106 Z2164 106),(R Z5856 u114 114),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z2931 121),Z6783,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z351 4),Z4316,(R Z7620 u40 40),(R u4 Z351 4)⟩,⟨Z1341,(R (R (R Z5324 u26 26) u90 90) u124 124),Z1341,Z1341⟩,⟨(R Z2344 u77 77),(R Z6148 u40 40),(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3211,(R Z7000 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R u68 Z589 68),Z4704,Z7750,(R u68 Z589 68)⟩,⟨(R u96 Z1644 96),(R Z5451 u124 124),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2645,Z6382,Z2645,Z2645⟩,⟨Z3471,Z7150,Z3471,Z3471⟩⟩,⟨⟨Z938,(R (R Z5011 u15 15) u103 103),Z938,Z938⟩,⟨Z1865,(R Z5659 u103 103),Z1865,Z1865⟩,⟨(R u53 Z2761 53),(R Z6570 u95 95),(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3729,(R (R Z7319 u64 64) u77 77),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4126 u26 26) u90 90),Z7501,(R u68 Z166 68)⟩,⟨Z1129,(R (R Z5206 u26 26) u90 90),Z1129,Z1129⟩,⟨(R u106 Z2186 106),Z5974,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u57 Z2947 57),(R Z6842 u40 40),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4412 u124 124),(R Z7656 u95 95),(R u1 Z401 1)⟩,⟨(R Z1388 u95 95),(R (R Z5358 u26 26) u90 90),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u106 (R u78 Z2393 78) 106),(R Z6210 u40 40),(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩,⟨(R u96 Z3299 96),(R Z7036 u64 64),(R u96 Z3299 96),(R u96 Z3299 96)⟩⟩,⟨⟨(R u78 Z696 78),(R Z4923 u15 15),(R Z7780 u95 95),(R u78 Z696 78)⟩,⟨(R u1 Z1663 1),(R Z5485 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2680,Z6434,Z2680,Z2680⟩,⟨Z3540,Z7190,Z3540,Z3540⟩⟩,⟨⟨Z967,(R (R Z5045 u15 15) u114 114),Z967,Z967⟩,⟨(R Z1948 u40 40),(R Z5717 u103 103),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u53 Z2818 53),(R Z6626 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3778,(R (R Z7385 u40 40) u77 77),Z3778,Z3778⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3793,(R (R Z7394 u64 64) u77 77),(R u1 Z9 1)⟩,⟨(R u4 Z976 4),(R (R Z5054 u15 15) u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1957,(R Z5724 u103 103),Z1957,Z1957⟩,⟨(R u117 Z2833 117),Z6642,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z171 68),(R Z4146 u103 103),Z7512,(R u68 Z171 68)⟩,⟨Z1137,Z5217,Z1137,Z1137⟩,⟨Z2193,Z5990,Z2193,Z2193⟩,⟨(R u57 Z3000 57),(R (R Z6850 u40 40) u95 95),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4420,Z7665,(R u65 Z428 65)⟩,⟨(R Z1393 u95 95),(R (R (R Z5364 u26 26) u90 90) u103 103),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u48 Z2404 48),Z6226,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3321,Z7042,Z3321,Z3321⟩⟩,⟨⟨(R u78 (R Z701 u77 77) 78),(R Z4932 u15 15),(R (R (R Z7786 u40 40) u64 64) u95 95),(R u78 (R Z701 u77 77) 78)⟩,⟨(R u65 Z1700 65),(R Z5498 u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2690,Z6453,Z2690,Z2690⟩,⟨Z3550,(R Z7196 u40 40),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3835,(R Z7428 u40 40),(R u65 Z26 65)⟩,⟨(R u68 Z1013 68),(R (R Z5080 u26 26) u90 90),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1976,(R Z5752 u103 103),Z1976,Z1976⟩,⟨Z2895,(R (R Z6672 u40 40) u64 64),Z2895,Z2895⟩⟩,⟨⟨(R Z249 u14 14),Z4222,(R (R Z7556 u40 40) u64 64),(R Z249 u14 14)⟩,⟨Z1182,(R Z5267 u103 103),Z1182,Z1182⟩,⟨Z2228,Z6046,Z2228,Z2228⟩,⟨Z3072,(R Z6916 u64 64),Z3072,Z3072⟩⟩,⟨⟨Z531,(R (R Z4542 u103 103) u124 124),(R Z7691 u40 40),Z531⟩,⟨Z1472,(R (R (R Z5394 u26 26) u90 90) u124 124),Z1472,Z1472⟩,⟨(R (R Z2452 u103 103) u112 112),Z6294,(R (R Z2452 u103 103) u112 112),(R (R Z2452 u103 103) u112 112)⟩,⟨Z3376,Z7084,Z3376,Z3376⟩⟩,⟨⟨(R u78 Z786 78),(R Z4954 u15 15),(R (R Z7822 u40 40) u64 64),(R u78 Z786 78)⟩,⟨Z1788,(R (R Z5539 u103 103) u124 124),Z1788,Z1788⟩,⟨(R u53 Z2728 53),(R Z6510 u40 40),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3611,(R Z7242 u40 40),Z3611,Z3611⟩⟩⟩,⟨⟨⟨Z88,Z3877,(R Z7453 u95 95),Z88⟩,⟨(R u117 Z1067 117),(R Z5132 u114 114),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u57 Z2100 57),(R Z5826 u114 114),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2916 57),(R Z6725 u40 40),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z321,(R (R Z4296 u26 26) u90 90),(R Z7587 u64 64),Z321⟩,⟨(R u96 Z1226 96),(R Z5310 u124 124),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R (R Z2293 u112 112) u124 124),Z6110,(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨(R Z3181 u64 64),Z6978,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4638 u124 124),(R Z7733 u95 95),(R u4 Z561 4)⟩,⟨(R u96 (R u78 Z1542 78) 96),(R (R (R Z5416 u26 26) u90 90) u124 124),(R u96 (R u78 Z1542 78) 96),(R u96 (R u78 Z1542 78) 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6346 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3424,Z7126,Z3424,Z3424⟩⟩,⟨⟨Z877,(R Z4978 u15 15),Z877,Z877⟩,⟨(R u4 Z1838 4),(R Z5576 u114 114),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2749 117),Z6553,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3675,(R Z7281 u40 40),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4073 u15 15),(R Z7477 u40 40),(R u4 Z154 4)⟩,⟨Z1113,(R Z5190 u124 124),Z1113,Z1113⟩,⟨(R u106 Z2174 106),Z5864,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u121 Z2936 121),(R Z6800 u40 40),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z371 68),Z4376,(R Z7632 u64 64),(R u68 Z371 68)⟩,⟨Z1349,(R (R Z5331 u26 26) u90 90),Z1349,Z1349⟩,⟨(R u48 Z2350 48),(R Z6168 u64 64),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3237,(R Z7016 u40 40),Z3237,Z3237⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R (R (R Z4905 u15 15) u26 26) u90 90),(R Z7757 u40 40),(R (R Z620 u14 14) u15 15)⟩,⟨(R u96 Z1649 96),(R Z5459 u103 103),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2663,(R Z6398 u64 64),Z2663,Z2663⟩,⟨Z3491,(R Z7159 u40 40),Z3491,Z3491⟩⟩,⟨⟨Z944,(R Z5027 u15 15),Z944,Z944⟩,⟨(R u117 Z1903 117),Z5685,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2783 117),(R Z6586 u95 95),(R u117 Z2783 117),(R u117 Z2783 117)⟩,⟨Z3737,(R (R Z7342 u64 64) u77 77),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3800,(R Z7402 u95 95),(R u1 Z13 1)⟩,⟨(R u4 Z984 4),Z5061,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1963,(R (R Z5729 u103 103) u124 124),Z1963,Z1963⟩,⟨(R u117 Z2845 117),(R Z6656 u40 40),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z175,(R Z4167 u114 114),(R Z7522 u95 95),Z175⟩,⟨Z1156,Z5221,Z1156,Z1156⟩,⟨Z2207,(R Z6006 u40 40),Z2207,Z2207⟩,⟨(R u57 Z3010 57),(R Z6871 u40 40),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u78 Z467 78),(R Z4492 u114 114),(R Z7672 u64 64),(R u78 Z467 78)⟩,⟨(R (R Z1415 u26 26) u32 32),(R (R (R Z5369 u26 26) u90 90) u103 103),(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,⟨Z2412,(R Z6242 u77 77),Z2412,Z2412⟩,⟨Z3331,Z7051,Z3331,Z3331⟩⟩,⟨⟨Z736,(R (R (R Z4938 u15 15) u26 26) u90 90),(R Z7791 u95 95),Z736⟩,⟨Z1735,Z5504,Z1735,Z1735⟩,⟨(R (R Z2713 u114 114) u124 124),(R Z6470 u40 40),(R (R Z2713 u114 114) u124 124),(R (R Z2713 u114 114) u124 124)⟩,⟨Z3583,(R Z7209 u40 40),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3854,(R Z7433 u64 64),(R u65 Z31 65)⟩,⟨Z1023,(R (R (R Z5085 u26 26) u90 90) u124 124),Z1023,Z1023⟩,⟨(R Z2001 u40 40),Z5794,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2901,(R Z6686 u64 64),Z2901,Z2901⟩⟩,⟨⟨(R u78 Z262 78),(R (R Z4256 u26 26) u90 90),(R Z7563 u64 64),(R u78 Z262 78)⟩,⟨Z1198,Z5290,Z1198,Z1198⟩,⟨Z2236,Z6061,Z2236,Z2236⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6944,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z540,Z4604,(R Z7701 u95 95),Z540⟩,⟨(R (R Z1497 u77 77) u95 95),(R (R (R Z5404 u26 26) u90 90) u114 114),(R (R Z1497 u77 77) u95 95),(R (R Z1497 u77 77) u95 95)⟩,⟨(R u48 Z2467 48),Z6306,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3384,Z7096,Z3384,Z3384⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R Z4961 u15 15),(R (R Z7836 u40 40) u64 64),(R u96 (R u78 Z796 78) 96)⟩,⟨Z1805,Z5555,Z1805,Z1805⟩,⟨(R u53 Z2736 53),Z6520,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3633,(R Z7248 u95 95),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3881,(R Z7457 u95 95),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1079,(R Z5144 u103 103),Z1079,Z1079⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5834,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z2921 57),(R Z6742 u40 40),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z332 u103 103),(R (R (R Z4303 u26 26) u90 90) u124 124),(R (R Z7599 u40 40) u95 95),(R Z332 u103 103)⟩,⟨(R u57 Z1248 57),(R (R Z5315 u26 26) u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2304,Z6126,Z2304,Z2304⟩,⟨Z3199,(R Z6986 u40 40),Z3199,Z3199⟩⟩,⟨⟨(R u68 Z574 68),(R Z4676 u114 114),(R Z7739 u95 95),(R u68 Z574 68)⟩,⟨Z1568,(R Z5425 u114 114),Z1568,Z1568⟩,⟨Z2585,Z6358,Z2585,Z2585⟩,⟨Z3430,(R Z7136 u64 64),Z3430,Z3430⟩⟩,⟨⟨(R Z911 u90 90),(R (R Z4999 u15 15) u124 124),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R u68 Z1854 68),Z5580,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2754 53),Z6558,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3684,(R Z7289 u64 64),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4090 u15 15),Z7484,(R u4 Z158 4)⟩,⟨Z1121,(R (R Z5196 u26 26) u90 90),Z1121,Z1121⟩,⟨(R u106 Z2178 106),(R Z5872 u124 124),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u121 Z2940 121),(R Z6823 u40 40),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z378 68),Z4388,(R Z7643 u95 95),(R u68 Z378 68)⟩,⟨Z1365,(R (R (R Z5337 u26 26) u90 90) u124 124),Z1365,Z1365⟩,⟨(R u106 Z2379 106),Z6182,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3258,(R Z7024 u40 40),Z3258,Z3258⟩⟩,⟨⟨(R u78 Z689 78),(R Z4912 u15 15),(R Z7762 u64 64),(R u78 Z689 78)⟩,⟨(R u96 (R Z1653 u95 95) 96),Z5476,(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨Z2668,Z6410,Z2668,Z2668⟩,⟨Z3500,(R Z7169 u64 64),Z3500,Z3500⟩⟩,⟨⟨Z952,(R Z5032 u15 15),Z952,Z952⟩,⟨(R u117 Z1917 117),(R Z5696 u114 114),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R Z2805 u114 114),(R Z6606 u40 40),(R Z2805 u114 114),(R Z2805 u114 114)⟩,⟨Z3758,(R (R Z7361 u64 64) u77 77),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3808,Z7411,(R u1 Z17 1)⟩,⟨(R u4 Z990 4),(R Z5070 u124 124),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1968,(R (R (R Z5740 u103 103) u114 114) u124 124),Z1968,Z1968⟩,⟨(R Z2881 u64 64),(R Z6662 u40 40),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u1 Z192 1),(R Z4179 u124 124),(R Z7530 u64 64),(R u1 Z192 1)⟩,⟨Z1167,(R Z5232 u124 124),Z1167,Z1167⟩,⟨Z2216,Z6018,Z2216,Z2216⟩,⟨(R u57 Z3014 57),(R Z6880 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4504 u124 124),(R Z7676 u40 40),(R Z514 u15 15)⟩,⟨(R u96 Z1425 96),(R (R Z5382 u26 26) u90 90),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2439,(R (R Z6258 u77 77) u95 95),Z2439,Z2439⟩,⟨Z3352,(R (R Z7067 u64 64) u77 77),Z3352,Z3352⟩⟩,⟨⟨(R (R Z752 u77 77) u95 95),(R (R (R Z4944 u15 15) u26 26) u90 90),(R Z7803 u40 40),(R (R Z752 u77 77) u95 95)⟩,⟨(R u106 Z1740 106),Z5524,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R Z2717 u124 124),Z6482,(R Z2717 u124 124),(R Z2717 u124 124)⟩,⟨Z3591,Z7220,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3861,Z7442,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1038 53),Z5101,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R (R Z2077 u103 103) u112 112),(R Z5805 u114 114),(R (R Z2077 u103 103) u112 112),(R (R Z2077 u103 103) u112 112)⟩,⟨Z2905,(R Z6700 u64 64),Z2905,Z2905⟩⟩,⟨⟨(R u78 Z274 78),(R (R (R Z4272 u26 26) u90 90) u103 103),Z7568,(R u78 Z274 78)⟩,⟨(R u96 Z1210 96),(R (R Z5300 u114 114) u124 124),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2242,Z6074,Z2242,Z2242⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6961,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z545,Z4614,(R Z7719 u40 40),Z545⟩,⟨Z1509,(R (R Z5408 u26 26) u90 90),Z1509,Z1509⟩,⟨(R (R u48 (R Z2479 u40 40) 48) u64 64),Z6318,(R (R u48 (R Z2479 u40 40) 48) u64 64),(R (R u48 (R Z2479 u40 40) 48) u64 64)⟩,⟨Z3390,Z7107,Z3390,Z3390⟩⟩,⟨⟨(R u65 Z840 65),(R Z4967 u15 15),(R Z7840 u40 40),(R u65 Z840 65)⟩,⟨(R Z1816 u103 103),Z5561,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u117 Z2740 117),(R Z6534 u95 95),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3641,(R Z7256 u64 64),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3885,Z7461,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1090,Z5167,Z1090,Z1090⟩,⟨(R u121 Z2126 121),(R Z5853 u114 114),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2928 57),(R Z6763 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4309 u26 26) u90 90),(R Z7606 u40 40),(R u4 Z340 4)⟩,⟨(R u121 Z1279 121),(R (R (R Z5321 u26 26) u90 90) u114 114),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2318,Z6138,Z2318,Z2318⟩,⟨Z3207,Z6996,Z3207,Z3207⟩⟩,⟨⟨(R u68 Z583 68),(R Z4685 u114 114),Z7744,(R u68 Z583 68)⟩,⟨(R (R Z1577 u15 15) u32 32),Z5446,(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩,⟨Z2635,Z6370,Z2635,Z2635⟩,⟨Z3446,(R Z7143 u95 95),Z3446,Z3446⟩⟩,⟨⟨Z917,(R (R Z5007 u15 15) u103 103),Z917,Z917⟩,⟨(R u68 Z1862 68),Z5586,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2758 53),(R Z6565 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3722,(R Z7305 u77 77),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4110 u15 15) u124 124),Z7490,(R u68 Z163 68)⟩,⟨Z1126,(R (R (R Z5202 u26 26) u90 90) u114 114),Z1126,Z1126⟩,⟨(R u106 Z2183 106),Z5962,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u121 Z2944 121),(R Z6833 u40 40),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4401,Z7650,(R u1 Z389 1)⟩,⟨Z1377,(R (R Z5354 u26 26) u90 90),Z1377,Z1377⟩,⟨(R u78 Z2384 78),Z6194,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R Z3263 u95 95),Z7031,(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨(R u78 Z693 78),(R Z4920 u15 15),(R Z7767 u64 64),(R u78 Z693 78)⟩,⟨(R u96 (R Z1657 u95 95) 96),(R Z5482 u114 114),(R u96 (R Z1657 u95 95) 96),(R u96 (R Z1657 u95 95) 96)⟩,⟨Z2677,(R Z6426 u40 40),Z2677,Z2677⟩,⟨Z3506,(R (R Z7182 u40 40) u77 77),Z3506,Z3506⟩⟩,⟨⟨Z961,(R (R Z5042 u15 15) u114 114),Z961,Z961⟩,⟨Z1942,Z5703,Z1942,Z1942⟩,⟨(R u53 Z2809 53),Z6618,(R u53 Z2809 53),(R u53 Z2809 53)⟩,⟨Z3763,(R (R Z7368 u77 77) u95 95),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3828,Z7421,(R u65 Z22 65)⟩,⟨(R u68 Z1006 68),(R (R Z5074 u26 26) u90 90),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1972,(R Z5746 u103 103),Z1972,Z1972⟩,⟨Z2890,(R Z6668 u40 40),Z2890,Z2890⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4190 u26 26) u90 90),(R Z7540 u40 40),(R u65 Z213 65)⟩,⟨Z1178,(R Z5263 u103 103),Z1178,Z1178⟩,⟨Z2222,(R Z6028 u64 64),Z2222,Z2222⟩,⟨(R u121 Z3038 121),Z6902,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R Z519 u15 15),(R (R Z4530 u103 103) u114 114),(R Z7684 u64 64),(R Z519 u15 15)⟩,⟨Z1450,(R (R Z5389 u26 26) u90 90),Z1450,Z1450⟩,⟨(R (R Z2448 u103 103) u112 112),(R Z6278 u77 77),(R (R Z2448 u103 103) u112 112),(R (R Z2448 u103 103) u112 112)⟩,⟨Z3359,(R Z7076 u40 40),Z3359,Z3359⟩⟩,⟨⟨(R Z756 u95 95),(R (R (R (R Z4949 u15 15) u26 26) u90 90) u124 124),(R Z7816 u64 64),(R Z756 u95 95)⟩,⟨Z1765,(R Z5533 u103 103),Z1765,Z1765⟩,⟨(R u53 Z2724 53),Z6493,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3603,Z7227,Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3873,Z7448,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1059 117),(R Z5112 u124 124),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R (R Z2081 u103 103) u112 112),(R Z5814 u124 124),(R (R Z2081 u103 103) u112 112),(R (R Z2081 u103 103) u112 112)⟩,⟨Z2909,(R Z6708 u64 64),Z2909,Z2909⟩⟩,⟨⟨(R Z303 u15 15),(R (R (R Z4290 u26 26) u90 90) u114 114),Z7578,(R Z303 u15 15)⟩,⟨(R u96 Z1217 96),(R Z5304 u124 124),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u48 Z2261 48),Z6086,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3158,(R Z6970 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u4 Z554 4),(R Z4627 u114 114),(R Z7726 u64 64),(R u4 Z554 4)⟩,⟨(R u96 Z1530 96),(R (R (R Z5412 u26 26) u90 90) u124 124),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6330,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3417,(R Z7117 u64 64),Z3417,Z3417⟩⟩,⟨⟨(R u65 Z851 65),(R Z4974 u15 15),(R Z7847 u64 64),(R u65 Z851 65)⟩,⟨(R u4 Z1827 4),(R Z5572 u114 114),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2744 117),(R Z6545 u40 40),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3649,(R Z7272 u40 40),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),(R Z4050 u15 15),Z7472,(R u4 Z149 4)⟩,⟨Z1100,Z5183,Z1100,Z1100⟩,⟨(R u106 Z2166 106),(R (R Z5860 u114 114) u124 124),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u121 Z2932 121),(R Z6787 u40 40),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4346 u114 114),(R Z7621 u40 40),(R u68 Z361 68)⟩,⟨Z1343,(R (R Z5325 u26 26) u90 90),Z1343,Z1343⟩,⟨(R Z2345 u77 77),Z6150,(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨(R Z3232 u64 64),(R (R Z7003 u40 40) u95 95),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u68 Z590 68),Z4708,(R Z7753 u64 64),(R u68 Z590 68)⟩,⟨(R u96 Z1645 96),Z5452,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2649,Z6386,Z2649,Z2649⟩,⟨Z3472,(R Z7151 u64 64),Z3472,Z3472⟩⟩,⟨⟨Z940,(R Z5021 u15 15),Z940,Z940⟩,⟨Z1871,(R Z5677 u124 124),Z1871,Z1871⟩,⟨(R u53 Z2762 53),(R Z6574 u95 95),(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3730,(R (R Z7326 u40 40) u77 77),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4127 u26 26) u90 90),(R Z7506 u40 40),(R u68 Z167 68)⟩,⟨Z1131,(R (R Z5207 u26 26) u90 90),Z1131,Z1131⟩,⟨(R u106 Z2187 106),Z5978,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u57 Z2948 57),Z6843,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u1 Z402 1),Z4413,(R Z7657 u95 95),(R u1 Z402 1)⟩,⟨(R Z1389 u95 95),(R (R Z5359 u26 26) u90 90),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u78 Z2394 78),(R Z6212 u40 40),(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨(R u96 Z3305 96),(R Z7037 u77 77),(R u96 Z3305 96),(R u96 Z3305 96)⟩⟩,⟨⟨(R u78 Z697 78),(R Z4925 u15 15),(R (R Z7782 u40 40) u95 95),(R u78 Z697 78)⟩,⟨(R u1 Z1672 1),Z5486,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2681,Z6438,Z2681,Z2681⟩,⟨Z3545,Z7191,Z3545,Z3545⟩⟩,⟨⟨Z968,(R Z5047 u15 15),Z968,Z968⟩,⟨Z1949,(R (R Z5719 u103 103) u114 114),Z1949,Z1949⟩,⟨(R u53 Z2819 53),(R Z6630 u40 40),(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3780,(R (R Z7386 u40 40) u77 77),Z3780,Z3780⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37873 ok37873)
