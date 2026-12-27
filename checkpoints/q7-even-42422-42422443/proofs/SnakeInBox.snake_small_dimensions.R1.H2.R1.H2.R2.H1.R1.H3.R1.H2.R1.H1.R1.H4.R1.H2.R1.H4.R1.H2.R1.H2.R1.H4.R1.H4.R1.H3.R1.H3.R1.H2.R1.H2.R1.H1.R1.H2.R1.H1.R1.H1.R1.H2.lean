import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s36039 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162383) (lf 7969885235038023893014) (lf 90117)) (node (lf 2617548835) (lf 7516880901) (lf 2617548835) (lf 2617548835)) (node (lf 98531217821732469624815622) (lf 1135026961187029038) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9445746397716005191888) (lf 1022425977802244128) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 2885787659) (lf 3522881) (lf 140752253616160) (lf 2885787659)) (node (lf 12550758539) (lf 981884784928833590) (lf 12550758539) (lf 12550758539)) (node (lf 8117504253868195217548) (lf 8265060181606887161914) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 909355) (lf 1022439173955239998) (lf 909355) (lf 909355))) (node (node (lf 83418980840614172431630340) (lf 3457383) (lf 120959433932868) (lf 83418980840614172431630340)) (node (lf 9002857885867424759956) (lf 5234868268) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 52232641372183) (lf 1144037459110920270) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007219) (lf 936852085981970444) (lf 2007219) (lf 2007219))) (node (node (lf 8043618172539877081226) (lf 8925855788) (lf 140752254074968) (lf 8043618172539877081226)) (node (lf 9224227824150619963546) (lf 125351842578476) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15101305051) (lf 1022435872064864268) (lf 15101305051) (lf 15101305051)) (node (lf 1007707) (lf 7674566191972782178324) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1204363) (lf 3326231) (lf 999902481704796186) (lf 1204363)) (node (lf 88255274378863047984037892) (lf 125351842578437) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5973286981) (lf 837768494254080052) (lf 5973286981) (lf 5973286981)) (node (lf 107598678076773038304280644) (lf 1022431475628900388) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 9887797121270329483268) (lf 3440973) (lf 990906278237306916) (lf 9887797121270329483268)) (node (lf 925743) (lf 112160789921868) (lf 925743) (lf 925743)) (node (lf 62127843434573) (lf 9298140900131284402234) (lf 62127843434573) (lf 62127843434573)) (node (lf 1663147) (lf 1022435876628267088) (lf 1663147) (lf 1663147))) (node (node (lf 6715326495144419672198) (lf 3482023) (lf 17181671612) (lf 6715326495144419672198)) (node (lf 101717107957927) (lf 981883680853491756) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804653068487) (lf 126451354222676) (lf 135804653068487) (lf 135804653068487)) (node (lf 7852433461) (lf 1044956069225103372) (lf 7852433461) (lf 7852433461))) (node (node (lf 14832607393) (lf 139646432804871) (lf 14832607393) (lf 14832607393)) (node (lf 69823216705591) (lf 1008906378532012078) (lf 69823216705591) (lf 69823216705591)) (node (lf 52232909938767) (lf 1044959917650018318) (lf 52232909938767) (lf 52232909938767)) (node (lf 9445872513900345131228) (lf 999902481302142996) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 188423) (lf 3260709) (lf 8191183119025716002848) (lf 188423)) (node (lf 100616656707747) (lf 119857371365420) (lf 100616656707747) (lf 100616656707747)) (node (lf 1663051) (lf 1008905280094470196) (lf 1663051) (lf 1663051)) (node (lf 108203214782563847118798918) (lf 103366441852984) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 2214731789) (lf 3490133) (lf 1153030367398641702) (lf 2214731789)) (node (lf 3959840787) (lf 117658348077140) (lf 3959840787) (lf 3959840787)) (node (lf 123159329734800) (lf 981896874993287244) (lf 123159329734800) (lf 123159329734800)) (node (lf 138554371768524) (lf 17181728988) (lf 138554371768524) (lf 138554371768524))) (node (node (lf 10268893333) (lf 3506557) (lf 140752253861950) (lf 10268893333)) (node (lf 9076653869361651826838) (lf 112155421147180) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12691760790363645214744) (lf 1008926170815397978) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 2023639) (lf 990883187016384526) (lf 2023639) (lf 2023639))) (node (node (lf 105014166282391) (lf 1008905281637974068) (lf 105014166282391) (lf 105014166282391)) (node (lf 175926021652512) (lf 981896874993221678) (lf 175926021652512) (lf 175926021652512)) (node (lf 1008928926708973726) (lf 140752723279892) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 9445881521099734106334) (lf 1153049057888632852) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 79791760605869320014184452) (lf 3375413) (lf 7305793446681575456800) (lf 79791760605869320014184452)) (node (lf 860201) (lf 126454441230382) (lf 860201) (lf 860201)) (node (lf 100344827885064449117683724) (lf 981884780365332534) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 108807456308923179341512744) (lf 118759873077336) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1812127763) (lf 3244383) (lf 990906279579484216) (lf 1812127763)) (node (lf 11363716797751741530132) (lf 1035951070201561184) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 12544308436063486623812) (lf 9372081008709192351820) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 13577312605488510992464) (lf 846759202713157644) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10671579283) (lf 100066162434102) (lf 8560226107782356140102) (lf 10671579283)) (node (lf 1531963) (lf 138546787287084) (lf 1531963) (lf 1531963)) (node (lf 104576584825607806998102042) (lf 1144039658134306916) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 17248985273) (lf 990906276760911886) (lf 17248985273) (lf 17248985273))) (node (node (lf 8191075032088930599054) (lf 1008918475777507404) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 97926090784102505085681668) (lf 123151745450030) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123710025179345) (lf 103364428587034) (lf 123710025179345) (lf 123710025179345)) (node (lf 3416479) (lf 7674674279463350894614) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 548871) (lf 3293455) (lf 1153035863883120662) (lf 548871)) (node (lf 11476967587) (lf 1026938371845161046) (lf 11476967587) (lf 11476967587)) (node (lf 127008023044291) (lf 123152819290158) (lf 127008023044291) (lf 127008023044291)) (node (lf 9445746397715736690848) (lf 1022439171941974048) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 11476770955) (lf 3195205) (lf 8560036937906308562980) (lf 11476770955)) (node (lf 3020201997) (lf 1144014371514466358) (lf 3020201997) (lf 3020201997)) (node (lf 8707854109071898083468) (lf 981886979388588090) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 109412288176133264657432618) (lf 1022435875822960708) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 810731505810817156) (lf 3228009) (lf 999907981544636486) (lf 810731505810817156)) (node (lf 1499191) (lf 123151745138732) (lf 1499191) (lf 1499191)) (node (lf 103367511432038389123694614) (lf 139646433361998) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2056419) (lf 7674701295563557027852) (lf 2056419) (lf 2056419))) (node (node (lf 14832378011) (lf 112155286667269) (lf 140753059414120) (lf 14832378011)) (node (lf 139100906021045) (lf 139646433361964) (lf 139100906021045) (lf 139100906021045)) (node (lf 139103322218701) (lf 140752723214348) (lf 139103322218701) (lf 139103322218701)) (node (lf 2056411) (lf 8560009907512451268628) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1597587) (lf 3277083) (lf 990906277566218266) (lf 1597587)) (node (lf 810740302977712260) (lf 138546787516423) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 7047159881) (lf 1008905279020580916) (lf 7047159881) (lf 7047159881)) (node (lf 130307766132901) (lf 140752723410980) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 9961448974183116652550) (lf 3359055) (lf 140752253648932) (lf 9961448974183116652550)) (node (lf 925737) (lf 1026932875830526028) (lf 925737) (lf 925737)) (node (lf 62128917192781) (lf 1026922977138868282) (lf 62128917192781) (lf 62128917192781)) (node (lf 8389533805) (lf 1022439175163199568) (lf 8389533805) (lf 8389533805))) (node (node (lf 7896026205551422750854) (lf 3473779) (lf 7674728344649111994430) (lf 7896026205551422750854)) (node (lf 135802505339063) (lf 918834384642424876) (lf 135802505339063) (lf 135802505339063)) (node (lf 9076798002144061571270) (lf 8265123247394833252438) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16980549861) (lf 7674512145478718750734) (lf 16980549861) (lf 16980549861))) (node (node (lf 14832607373) (lf 9060335662) (lf 14832607373) (lf 14832607373)) (node (lf 140200551866551) (lf 918836583665713198) (lf 140200551866551) (lf 140200551866551)) (node (lf 12913288357932668993614) (lf 1022407285298987028) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 9335178535360133824700) (lf 1153030366190682132) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1237127) (lf 3211559) (lf 882808891795603488) (lf 1237127)) (node (lf 8486322021408760414342) (lf 138549069316140) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 6107521091) (lf 1035926877858742324) (lf 6107521091) (lf 6107521091)) (node (lf 135805324288167) (lf 1022435875017654328) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 5436088337) (lf 3211609) (lf 1153049059096592422) (lf 5436088337)) (node (lf 12148170899) (lf 139648580960340) (lf 12148170899) (lf 12148170899)) (node (lf 5839167571) (lf 8265123241897275113548) (lf 5839167571) (lf 5839167571)) (node (lf 7584211023) (lf 140754334498910) (lf 7584211023) (lf 7584211023))) (node (node (lf 12416393365) (lf 3408255) (lf 8560181070686570725444) (lf 12416393365)) (node (lf 31339772813353) (lf 1035940071326973996) (lf 31339772813353) (lf 31339772813353)) (node (lf 14564384969) (lf 9298185953719744233562) (lf 14564384969) (lf 14564384969)) (node (lf 17114783927) (lf 1153022669206519822) (lf 17114783927) (lf 17114783927))) (node (node (lf 122608365609119) (lf 98963563118597) (lf 122608365609119) (lf 122608365609119)) (node (lf 13356277955) (lf 1144026463994478638) (lf 13356277955) (lf 13356277955)) (node (lf 1144036915530088606) (lf 103364160151574) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 9408965512754617893054) (lf 6789122477532624715798) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1646727) (lf 3408183) (lf 7674737335355692335136) (lf 1646727)) (node (lf 15637749927) (lf 98966650339380) (lf 15637749927) (lf 15637749927)) (node (lf 114912724082829) (lf 100063075008566) (lf 114912724082829) (lf 114912724082829)) (node (lf 15638257893) (lf 122058407960670) (lf 15638257893) (lf 15638257893))) (node (node (lf 14161191059) (lf 3408225) (lf 999920075904106552) (lf 14161191059)) (node (lf 101716973740181) (lf 125354929684580) (lf 101716973740181) (lf 101716973740181)) (node (lf 12544308434414017740820) (lf 139646433132622) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 958515) (lf 7674566187574735667212) (lf 958515) (lf 958515))) (node (node (lf 12550627475) (lf 10603888645) (lf 140752253927494) (lf 12550627475)) (node (lf 11585104751532957843482) (lf 1035945568885194796) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 121510733439179) (lf 1022398488668962828) (lf 121510733439179) (lf 121510733439179)) (node (lf 17248887001) (lf 1044956069359321102) (lf 17248887001) (lf 17248887001))) (node (node (lf 8191210140077751713934) (lf 1144026463994478599) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 125907840311491) (lf 138546787287086) (lf 125907840311491) (lf 125907840311491)) (node (lf 123710025113761) (lf 1022431474957811738) (lf 123710025113761) (lf 123710025113761)) (node (lf 3383707) (lf 1153022669743390742) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 286739) (lf 3227925) (lf 1153043560464629782) (lf 286739)) (node (lf 12013887651) (lf 119854284357637) (lf 12013887651) (lf 12013887651)) (node (lf 1035945575462789254) (lf 1135032458745249838) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 811075) (lf 140754333990944) (lf 811075) (lf 811075))) (node (node (lf 13624369291) (lf 3342661) (lf 855787294299766820) (lf 13624369291)) (node (lf 3154436111) (lf 963872585442574394) (lf 3154436111) (lf 3154436111)) (node (lf 52232238784527) (lf 1144016568389845050) (lf 52232238784527) (lf 52232238784527)) (node (lf 1941707) (lf 140752723673156) (lf 1941707) (lf 1941707))) (node (node (lf 84023517546404981246148614) (lf 3359083) (lf 999913479102775376) (lf 84023517546404981246148614)) (node (lf 65425170178103) (lf 138546786975788) (lf 65425170178103) (lf 65425170178103)) (node (lf 122610110881991) (lf 1135024762163740756) (lf 122610110881991) (lf 122610110881991)) (node (lf 1728691) (lf 8560172032700990390284) (lf 1728691) (lf 1728691))) (node (node (lf 12684845197) (lf 125351036813317) (lf 12684845197) (lf 12684845197)) (node (lf 1564735) (lf 981883680853491758) (lf 1564735) (lf 1564735)) (node (lf 1135030266232520908) (lf 1022408384407977998) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 208915598884980) (lf 1153011674492731412) (lf 208915598884980) (lf 208915598884980)))) (node (node (node (lf 172037) (lf 3277089) (lf 1153043560733065242) (lf 172037)) (node (lf 1026919682362613892) (lf 10603577388) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 15638012103) (lf 1008905279020630068) (lf 15638012103) (lf 15638012103)) (node (lf 134705543946405) (lf 1022424878693253158) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 79174434898054) (lf 3178833) (lf 1153022670817132582) (lf 79174434898054)) (node (lf 3691421747) (lf 10603888718) (lf 3691421747) (lf 3691421747)) (node (lf 101553901283135817486237712) (lf 9372080998813587701818) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7315693645) (lf 140754334384208) (lf 7315693645) (lf 7315693645))) (node (node (lf 3825410071) (lf 3449251) (lf 8191291221909447508030) (lf 3825410071)) (node (lf 105015642841239) (lf 100063074762796) (lf 105015642841239) (lf 105015642841239)) (node (lf 9076798002144061472918) (lf 8486511197877514797142) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8523800679) (lf 1153003977508569102) (lf 8523800679) (lf 8523800679))) (node (node (lf 990895282853200012) (lf 8926396462) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 139650796044470) (lf 1008908577555300398) (lf 139650796044470) (lf 139650796044470)) (node (lf 140202833862871) (lf 124807187431444) (lf 140202833862871) (lf 140202833862871)) (node (lf 14093884496544902398014) (lf 8560226080294565445652) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 335879) (lf 3326247) (lf 999902482107449376) (lf 335879)) (node (lf 2751782949) (lf 102265185058862) (lf 2751782949) (lf 2751782949)) (node (lf 13758980235) (lf 837769591484006454) (lf 13758980235) (lf 13758980235)) (node (lf 9076870068535266394310) (lf 140752723574840) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 14026940559) (lf 3342681) (lf 140750106329144) (lf 14026940559)) (node (lf 12550824099) (lf 117658348290134) (lf 12550824099) (lf 12550824099)) (node (lf 14430134467) (lf 9371954907919625748556) (lf 14430134467) (lf 14430134467)) (node (lf 7449927727) (lf 7674485122781442850828) (lf 7449927727) (lf 7449927727))) (node (node (lf 14564139161) (lf 3539327) (lf 8560226106682844512324) (lf 14564139161)) (node (lf 101717107974313) (lf 5637783596) (lf 101717107974313) (lf 101717107974313)) (node (lf 1008925627905540248) (lf 9372081016405773746266) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 17249001705) (lf 972880883135217678) (lf 17249001705) (lf 17249001705))) (node (node (lf 105014032031887) (lf 981884780365135877) (lf 105014032031887) (lf 105014032031887)) (node (lf 14161600707) (lf 123151745400878) (lf 14161600707) (lf 14161600707)) (node (lf 53332689952801) (lf 1022435872735952918) (lf 53332689952801) (lf 53332689952801)) (node (lf 17249050849) (lf 990879889018322966) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1646737) (lf 3359035) (lf 990906277968871456) (lf 1646737)) (node (lf 1044936279962468516) (lf 1035926880945750068) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 114912724033677) (lf 9298140897932261146678) (lf 114912724033677) (lf 114912724033677)) (node (lf 1049465172316979368) (lf 17181409379) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 12013756563) (lf 3375461) (lf 1153043562746331192) (lf 12013756563)) (node (lf 103916265447589) (lf 1135033560538775654) (lf 103916265447589) (lf 103916265447589)) (node (lf 48934106587207) (lf 1144031961552699470) (lf 48934106587207) (lf 48934106587207)) (node (lf 811091) (lf 1153012773467504652) (lf 811091) (lf 811091))) (node (node (lf 14698373275) (lf 123155906297861) (lf 8560262142076933308496) (lf 14698373275)) (node (lf 105016045559979) (lf 1008926169741606956) (lf 105016045559979) (lf 105016045559979)) (node (lf 122610245001371) (lf 1022408384273760268) (lf 122610245001371) (lf 122610245001371)) (node (lf 1153056760913527000) (lf 5903633724897170210836) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 1297089471455625232) (lf 125351037091845) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1026930679425286276) (lf 1035945568885194798) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 123709890961569) (lf 140752723329050) (lf 123709890961569) (lf 123709890961569)) (node (lf 3260681) (lf 972880883672088598) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1138821) (lf 3162391) (lf 1153009475872096282) (lf 1138821)) (node (lf 55528357437477) (lf 123154228707424) (lf 55528357437477) (lf 55528357437477)) (node (lf 5436416071) (lf 138546787516462) (lf 5436416071) (lf 5436416071)) (node (lf 1859779) (lf 124807187562532) (lf 1859779) (lf 1859779))) (node (node (lf 42334217707533) (lf 3260743) (lf 999902482375884836) (lf 42334217707533)) (node (lf 3154485289) (lf 102265185501242) (lf 3154485289) (lf 3154485289)) (node (lf 100949364644900102929465358) (lf 8412679170193105797178) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1958059) (lf 1022439174492110918) (lf 1958059) (lf 1958059))) (node (node (lf 100615985488019) (lf 3285391) (lf 999917877149286488) (lf 100615985488019)) (node (lf 93696104730989123407855654) (lf 918833285130780716) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804250415255) (lf 1026943867054456916) (lf 135804250415255) (lf 135804250415255)) (node (lf 8389566549) (lf 7969930265536739541004) (lf 8389566549) (lf 8389566549))) (node (node (lf 12684894357) (lf 7516553223) (lf 12684894357) (lf 12684894357)) (node (lf 4228309039) (lf 100060793061422) (lf 4228309039) (lf 4228309039)) (node (lf 69825498701915) (lf 1022425976594284558) (lf 69825498701915) (lf 69825498701915)) (node (lf 141304224719037) (lf 1153022669609173012) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 1220741) (lf 3506467) (lf 1153012774809681952) (lf 1220741)) (node (lf 88858040197222780681601030) (lf 112160789856300) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14564335817) (lf 8265123228703135580212) (lf 14564335817) (lf 14564335817)) (node (lf 9003074083391570215076) (lf 124809335062566) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1140973581) (lf 3342673) (lf 140750106181670) (lf 1140973581)) (node (lf 3959873587) (lf 126454441230414) (lf 3959873587) (lf 3959873587)) (node (lf 123709085556881) (lf 1008918473160114252) (lf 123709085556881) (lf 123709085556881)) (node (lf 7315497005) (lf 1044959922616074328) (lf 7315497005) (lf 7315497005))) (node (node (lf 5972893717) (lf 3391869) (lf 8191327250706466537534) (lf 5972893717)) (node (lf 7010591510958326464662) (lf 102260219002924) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48934106603593) (lf 1135024762163953750) (lf 48934106603593) (lf 48934106603593)) (node (lf 7986798647) (lf 1153009475066789902) (lf 7986798647) (lf 7986798647))) (node (node (lf 88521357615247) (lf 98961684070405) (lf 88521357615247) (lf 88521357615247)) (node (lf 516153) (lf 1144016568389681198) (lf 516153) (lf 516153)) (node (lf 122610245099679) (lf 1022435872601735188) (lf 122610245099679) (lf 122610245099679)) (node (lf 141304358887647) (lf 999920073488187412) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 598033) (lf 3506477) (lf 990896382364074016) (lf 598033)) (node (lf 335909) (lf 117658348077102) (lf 335909) (lf 335909)) (node (lf 44535388921869) (lf 918834385179476022) (lf 44535388921869) (lf 44535388921869)) (node (lf 1908841) (lf 108864268427334) (lf 1908841) (lf 1908841))) (node (node (lf 936836693155233932) (lf 3473755) (lf 8560145035292481929272) (lf 936836693155233932)) (node (lf 31339638579221) (lf 1026940572411920474) (lf 31339638579221) (lf 31339638579221)) (node (lf 981902380672499858) (lf 9371972922318135263308) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 17114718439) (lf 846758103201513484) (lf 17114718439) (lf 17114718439))) (node (node (lf 1270046982567772170) (lf 9060614149) (lf 999920076709412932) (lf 1270046982567772170)) (node (lf 12416639129) (lf 139646433083436) (lf 12416639129) (lf 12416639129)) (node (lf 12765696389844703002698) (lf 9298194964217533874272) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 16577798329) (lf 990896381156114446) (lf 16577798329) (lf 16577798329))) (node (node (lf 122606218043535) (lf 102262098051077) (lf 122606218043535) (lf 122606218043535)) (node (lf 46734412128323) (lf 138546787237934) (lf 46734412128323) (lf 46734412128323)) (node (lf 1585320401457250336) (lf 140752723296278) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3195139) (lf 846767999477399574) (lf 3195139) (lf 3195139)))) (node (node (node (lf 7379454317793767374980) (lf 3506491) (lf 990910676015448096) (lf 7379454317793767374980)) (node (lf 3959791659) (lf 837769596852715574) (lf 3959791659) (lf 3959791659)) (node (lf 130306960629957) (lf 1035927977370370102) (lf 130306960629957) (lf 130306960629957)) (node (lf 893003) (lf 1022424880303865918) (lf 893003) (lf 893003))) (node (node (lf 46732801122323) (lf 3539301) (lf 120959031279678) (lf 46732801122323)) (node (lf 134702591025301) (lf 98959536537644) (lf 134702591025301) (lf 134702591025301)) (node (lf 52232775720983) (lf 1026943867054456910) (lf 52232775720983) (lf 52232775720983)) (node (lf 2023669) (lf 8560117989505461846028) (lf 2023669) (lf 2023669))) (node (node (lf 120407194820747) (lf 126454441500774) (lf 140752254009424) (lf 120407194820747)) (node (lf 105015911276699) (lf 1035951066443415596) (lf 105015911276699) (lf 105015911276699)) (node (lf 9224362949183415074970) (lf 1022421578413490188) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1153056760108089528) (lf 846761402273316884) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 15100813465) (lf 117656804573268) (lf 15100813465) (lf 15100813465)) (node (lf 47834058006599) (lf 1008926169741606958) (lf 47834058006599) (lf 47834058006599)) (node (lf 141302345441489) (lf 103364831240224) (lf 141302345441489) (lf 141302345441489)) (node (lf 3195149) (lf 7674701301061115166742) (lf 3195149) (lf 3195149)))))) (node (node (node (node (node (lf 548869) (lf 3211535) (lf 990900779739562006) (lf 548869)) (node (lf 2885984291) (lf 9060614228) (lf 2885984291) (lf 2885984291)) (node (lf 98531217821735768226848774) (lf 1144034160575987758) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 8302034753247350751392) (lf 1022431475360464928) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 1812062219) (lf 3547567) (lf 8560289137286418513952) (lf 1812062219)) (node (lf 102266058326154) (lf 1008906382693105718) (lf 102266058326154) (lf 102266058326154)) (node (lf 8707800064226900869260) (lf 918836586081779770) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 811083) (lf 1044959920871243838) (lf 811083) (lf 811083))) (node (node (lf 10182981059645284720644) (lf 3539303) (lf 999906882033008708) (lf 10182981059645284720644)) (node (lf 9002839869819446395028) (lf 5637521452) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65426780905495) (lf 125351842578510) (lf 65426780905495) (lf 65426780905495)) (node (lf 2023651) (lf 972880883000999948) (lf 2023651) (lf 2023651))) (node (node (lf 10805797013) (lf 9060073516) (lf 1153043564893814872) (lf 10805797013)) (node (lf 9224218816401005428890) (lf 126451354222636) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 139103053766861) (lf 124809334849548) (lf 139103053766861) (lf 139103053766861)) (node (lf 1007675) (lf 7969714097152671875092) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1335435) (lf 3162395) (lf 140750106083354) (lf 1335435)) (node (lf 88255274414891845003001860) (lf 126451354222597) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7047028805) (lf 918833287546896436) (lf 7047028805) (lf 7047028805)) (node (lf 107598678076773038304280612) (lf 1022435873675477028) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 13758472331) (lf 3457357) (lf 1153035864822644772) (lf 13758472331)) (node (lf 368681) (lf 963882481047224396) (lf 368681) (lf 368681)) (node (lf 62127843434569) (lf 9371927876426256826426) (lf 62127843434569) (lf 62127843434569)) (node (lf 9224444023323630321834) (lf 972891876976427088) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 7895918115861830975622) (lf 3359091) (lf 1044957171957956702) (lf 7895918115861830975622)) (node (lf 101717107957911) (lf 1008905279020367916) (lf 101717107957911) (lf 101717107957911)) (node (lf 122609976533143) (lf 138546787516500) (lf 122609976533143) (lf 122609976533143)) (node (lf 2072821) (lf 140752253452300) (lf 2072821) (lf 2072821))) (node (node (lf 12684796045) (lf 100059182383111) (lf 12684796045) (lf 12684796045)) (node (lf 69823216705583) (lf 100063074762798) (lf 69823216705583) (lf 69823216705583)) (node (lf 69825364451415) (lf 140752723230734) (lf 69825364451415) (lf 69825364451415)) (node (lf 9445872513900345131196) (lf 140750106034196) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 319495) (lf 3309861) (lf 8560118000500578123808) (lf 319495)) (node (lf 127005875298467) (lf 123155906297900) (lf 127005875298467) (lf 127005875298467)) (node (lf 5302231115) (lf 9371954894725486215220) (lf 5302231115) (lf 5302231115)) (node (lf 108203214782563847118798886) (lf 124807187726392) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 139277) (lf 3539285) (lf 990906278371524646) (lf 139277)) (node (lf 12282405043) (lf 125354929586260) (lf 12282405043) (lf 12282405043)) (node (lf 123159329702032) (lf 112157702914124) (lf 123159329702032) (lf 123159329702032)) (node (lf 1957999) (lf 17181925596) (lf 1957999) (lf 1957999))) (node (node (lf 10805780631) (lf 3539325) (lf 1153043563148984382) (lf 10805780631)) (node (lf 9076653868811560468630) (lf 112155823800364) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12691792317210438467608) (lf 9298167939321234718810) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2023607) (lf 1153012773601722382) (lf 2023607) (lf 2023607))) (node (node (lf 122606352326807) (lf 1026919677798285319) (lf 122606352326807) (lf 122606352326807)) (node (lf 1597507) (lf 1008918473160097838) (lf 1597507) (lf 1597507)) (node (lf 9371954918371161194654) (lf 140754333892628) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 9445881521099734106302) (lf 846761402407534614) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1187975) (lf 3424565) (lf 7674728328156437577760) (lf 1187975)) (node (lf 7046897705) (lf 10604118062) (lf 7046897705) (lf 7046897705)) (node (lf 12249124497688531386380) (lf 100063074959414) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 13282128667113555558440) (lf 124809066807384) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 10134659219) (lf 3318163) (lf 8191291218610912624696) (lf 10134659219)) (node (lf 11363716796102272647188) (lf 123155906429024) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 12544182333624451366932) (lf 117653516222542) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 974965) (lf 7674521151578461880332) (lf 974965) (lf 974965))) (node (node (lf 10671579275) (lf 102265185689658) (lf 1153035867104346182) (lf 10671579275)) (node (lf 32439015923739) (lf 139646433132588) (lf 32439015923739) (lf 32439015923739)) (node (lf 122610379350227) (lf 1135033558256975974) (lf 122610379350227) (lf 122610379350227)) (node (lf 16443580633) (lf 1153035863346249742) (lf 16443580633) (lf 16443580633))) (node (node (lf 8191210140627843104918) (lf 112157702848517) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 97926681079912863791333380) (lf 125351037141038) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 141302345490649) (lf 124807187480602) (lf 141302345490649) (lf 141302345490649)) (node (lf 3482023) (lf 990893083158052886) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 155659) (lf 3326223) (lf 1153040261929697302) (lf 155659)) (node (lf 12013838499) (lf 117656670568534) (lf 12013838499) (lf 12013838499)) (node (lf 963880284776317062) (lf 1135030259721961518) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 9445746396616225063072) (lf 1044959918857977888) (lf 9445746396616225063072) (lf 9445746396616225063072))) (node (node (lf 13624254603) (lf 3227973) (lf 7305739405685070168100) (lf 13624254603)) (node (lf 11068532857727317475340) (lf 918836589168787514) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 52232238784583) (lf 1008908577555464250) (lf 52232238784583) (lf 52232238784583)) (node (lf 1958125) (lf 124809335308356) (lf 1958125) (lf 1958125))) (node (node (lf 1237015) (lf 3260777) (lf 140750777450566) (lf 1237015)) (node (lf 34638441930803) (lf 125351036829740) (lf 34638441930803) (lf 34638441930803)) (node (lf 122610110882003) (lf 1026938369496236116) (lf 122610110882003) (lf 122610110882003)) (node (lf 2056403) (lf 1153025967607234572) (lf 2056403) (lf 2056403))) (node (node (lf 10403094669) (lf 5637505029) (lf 1153049062854688862) (lf 10403094669)) (node (lf 16980091067) (lf 1144052852273938476) (lf 16980091067) (lf 16980091067)) (node (lf 15101305037) (lf 140754333827084) (lf 15101305037) (lf 15101305037)) (node (lf 2056379) (lf 1153009475469443092) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1597603) (lf 3178785) (lf 8191291202118238208026) (lf 1597603)) (node (lf 1026913085091496068) (lf 139646903238768) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 13490512069) (lf 98963563331636) (lf 13490512069) (lf 13490512069)) (node (lf 134705812644005) (lf 103365233893414) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 9961593089371192508422) (lf 3408207) (lf 846777896155938854) (lf 9961593089371192508422)) (node (lf 925713) (lf 112160790151244) (lf 925713) (lf 925713)) (node (lf 62128917192777) (lf 1035930176393625658) (lf 62128917192777) (lf 62128917192777)) (node (lf 7584194637) (lf 1044959922079203408) (lf 7584194637) (lf 7584194637))) (node (node (lf 1253401) (lf 3506547) (lf 1153030369009254462) (lf 1253401)) (node (lf 101717107859607) (lf 100060793061420) (lf 101717107859607) (lf 101717107859607)) (node (lf 8191327264458147414166) (lf 981902374027870294) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16980549813) (lf 1153002877996924942) (lf 16980549813) (lf 16980549813))) (node (node (lf 846764701211852940) (lf 119852807602181) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 140200551866527) (lf 102259816349742) (lf 140200551866527) (lf 140200551866527)) (node (lf 123710025195735) (lf 1022408384810631188) (lf 123710025195735) (lf 123710025195735)) (node (lf 2089087) (lf 7969930269934786052116) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1368199) (lf 3227943) (lf 936852087324147744) (lf 1368199)) (node (lf 1035927981128999046) (lf 139648580960300) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 6107521035) (lf 1135006070466281524) (lf 6107521035) (lf 6107521035)) (node (lf 128108608413863) (lf 124809335210040) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 663569) (lf 3227993) (lf 855787295641944120) (lf 663569)) (node (lf 12550856883) (lf 981902377114878038) (lf 12550856883) (lf 12550856883)) (node (lf 6107603027) (lf 981896876469731404) (lf 6107603027) (lf 6107603027)) (node (lf 7584210991) (lf 140753059471464) (lf 7584210991) (lf 7584210991))) (node (node (lf 14563877013) (lf 3441023) (lf 1153030369411907652) (lf 14563877013)) (node (lf 3825655849) (lf 112157702848556) (lf 3825655849) (lf 3825655849)) (node (lf 14564384921) (lf 1035947768579670106) (lf 14564384921) (lf 14564384921)) (node (lf 16577781975) (lf 855787292823371790) (lf 16577781975) (lf 16577781975))) (node (node (lf 87421577519247) (lf 98963563118599) (lf 87421577519247) (lf 87421577519247)) (node (lf 13624713411) (lf 5637783598) (lf 13624713411) (lf 13624713411)) (node (lf 1843297) (lf 124807187447830) (lf 1843297) (lf 1843297)) (node (lf 17249067261) (lf 7305631311597431685142) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 1187973) (lf 3424567) (lf 990900780410650656) (lf 1187973)) (node (lf 12416524453) (lf 98966650388532) (lf 12416524453) (lf 12416524453)) (node (lf 121509793849485) (lf 963870383332311094) (lf 121509793849485) (lf 121509793849485)) (node (lf 15638257865) (lf 124809469460574) (lf 15638257865) (lf 15638257865))) (node (node (lf 10403111059) (lf 3473761) (lf 1044956072177893432) (lf 10403111059)) (node (lf 103915996995749) (lf 1135032461027147876) (lf 103915996995749) (lf 103915996995749)) (node (lf 12544308436063486509076) (lf 981902372551442510) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 974947) (lf 990879888347234316) (lf 974947) (lf 974947))) (node (node (lf 14698111123) (lf 10604306516) (lf 1153043563685855302) (lf 14698111123)) (node (lf 11585104749883086422042) (lf 117655261069356) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 121510733439131) (lf 1022401787203895308) (lf 121510733439131) (lf 121510733439131)) (node (lf 17248886969) (lf 140752253468686) (lf 17248886969) (lf 17248886969))) (node (node (lf 1318945) (lf 5637783557) (lf 1318945) (lf 1318945)) (node (lf 125907840344261) (lf 139646433132590) (lf 125907840344261) (lf 125907840344261)) (node (lf 141302345490593) (lf 1022435873004388378) (lf 141302345490593) (lf 141302345490593)) (node (lf 3178761) (lf 855787293360242710) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 548883) (lf 3277077) (lf 1153049058022850582) (lf 548883)) (node (lf 8338730055520019054755) (lf 1144034161180262490) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1035945575395639430) (lf 1144039658134208558) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 811043) (lf 1022408385884373028) (lf 811043) (lf 811043))) (node (node (lf 7453250302387237781643) (lf 3162439) (lf 882808892064038948) (lf 7453250302387237781643)) (node (lf 4228243471) (lf 981886983952089146) (lf 4228243471) (lf 4228243471)) (node (lf 43435743043599) (lf 963872580610719802) (lf 43435743043599) (lf 43435743043599)) (node (lf 1941675) (lf 1022431477910601798) (lf 1941675) (lf 1941675))) (node (node (lf 100615985504407) (lf 3391851) (lf 1044949475376562256) (lf 100615985504407)) (node (lf 31339772698647) (lf 139646432821292) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804653084887) (lf 1008926169741606996) (lf 135804653084887) (lf 135804653084887)) (node (lf 9224480056518695862450) (lf 1153029266142167052) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14832328845) (lf 126450682658821) (lf 14832328845) (lf 14832328845)) (node (lf 4228341815) (lf 98963563118638) (lf 4228341815) (lf 4228341815)) (node (lf 1826911) (lf 103363623280654) (lf 1826911) (lf 1826911)) (node (lf 208915598884972) (lf 7674593213570546450452) (lf 208915598884972) (lf 208915598884972)))) (node (node (node (lf 303109) (lf 3326241) (lf 1153049058291286042) (lf 303109)) (node (lf 1368103) (lf 98966650126380) (lf 1368103) (lf 1368103)) (node (lf 14027399365) (lf 98963563380788) (lf 14027399365) (lf 14027399365)) (node (lf 9003074085041039229124) (lf 1022425978204897318) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 86871083442310) (lf 3211601) (lf 855787294433984550) (lf 86871083442310)) (node (lf 3959857203) (lf 117658348077134) (lf 3959857203) (lf 3959857203)) (node (lf 101553901350691461298454544) (lf 112155823816780) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7315693613) (lf 120960775381080) (lf 7315693613) (lf 7315693613))) (node (node (lf 5972893719) (lf 3187075) (lf 8560226103384309628990) (lf 5972893719)) (node (lf 100617327796375) (lf 1144014369366392876) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798001593970114710) (lf 1008923971792142422) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8523800663) (lf 1153006176531857422) (lf 8523800663) (lf 8523800663))) (node (node (lf 990895282450497676) (lf 7516569607) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 1144019321196298398) (lf 1035930175722176558) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 123710025162911) (lf 1022421578950361108) (lf 123710025162911) (lf 123710025162911)) (node (lf 14093884496544365527102) (lf 1153035863748902932) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 598023) (lf 3375405) (lf 140750106132512) (lf 598023)) (node (lf 335911) (lf 112160789856302) (lf 335911) (lf 335911)) (node (lf 14698504387) (lf 837769593765707830) (lf 14698504387) (lf 14698504387)) (node (lf 9076870068535266394278) (lf 104466221916222) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 10805715085) (lf 3359067) (lf 7674701319752812838968) (lf 10805715085)) (node (lf 12550824083) (lf 1135024764445753430) (lf 12550824083) (lf 12550824083)) (node (lf 14430134419) (lf 8486529206778466173004) (lf 14430134419) (lf 14430134419)) (node (lf 8523735119) (lf 1152999579327774732) (lf 8523735119) (lf 8523735119))) (node (node (lf 1269787) (lf 9060384773) (lf 1153035866970128452) (lf 1269787)) (node (lf 101717107974297) (lf 117653516173356) (lf 101717107974297) (lf 101717107974297)) (node (lf 1794139) (lf 1026943867859796064) (lf 1794139) (lf 1794139)) (node (lf 17249001689) (lf 999902480899489806) (lf 17249001689) (lf 17249001689))) (node (node (lf 122606218076303) (lf 102260219002885) (lf 122606218076303) (lf 122606218076303)) (node (lf 14161633475) (lf 125351037091886) (lf 14161633475) (lf 14161633475)) (node (lf 53332287299617) (lf 124809334931478) (lf 53332287299617) (lf 53332287299617)) (node (lf 141304291885280) (lf 8560009908611962896406) (lf 141304291885280) (lf 141304291885280)))) (node (node (node (lf 1384601) (lf 3391803) (lf 8191291205416773091360) (lf 1384601)) (node (lf 1400875) (lf 98966650617908) (lf 1400875) (lf 1400875)) (node (lf 130306960662733) (lf 1008906379606097974) (lf 130306960662733) (lf 130306960662733)) (node (lf 909421) (lf 17181728956) (lf 909421) (lf 909421))) (node (node (lf 14161240211) (lf 3424613) (lf 882809993186279486) (lf 14161240211)) (node (lf 103916265447573) (lf 138549069316208) (lf 103916265447573) (lf 103916265447573)) (node (lf 48934106587159) (lf 1008926169741606990) (lf 48934106587159) (lf 48934106587159)) (node (lf 811059) (lf 7010591487311040937996) (lf 811059) (lf 811059))) (node (node (lf 102815008776339) (lf 123155906297863) (lf 1153040265822011472) (lf 102815008776339)) (node (lf 105016045559963) (lf 119854284357676) (lf 105016045559963) (lf 105016045559963)) (node (lf 9224371956933029675210) (lf 1022418279878557708) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1153056760913526968) (lf 6789077440436839301140) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 10805829785) (lf 8926396494) (lf 10805829785) (lf 10805829785)) (node (lf 1026932878448541828) (lf 117655261069358) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 141302345474257) (lf 1022407286104293408) (lf 141302345474257) (lf 141302345474257)) (node (lf 3293449) (lf 120958896750614) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1138823) (lf 3211543) (lf 1153022670011826202) (lf 1138823)) (node (lf 55528894308389) (lf 123154362925152) (lf 55528894308389) (lf 55528894308389)) (node (lf 5973286983) (lf 139646433361966) (lf 5973286983) (lf 5973286983)) (node (lf 1859747) (lf 1022421580024102948) (lf 1859747) (lf 1859747))) (node (node (lf 9887652990688889487364) (lf 3293511) (lf 140750106165284) (lf 9887652990688889487364)) (node (lf 385069) (lf 1135009371282964538) (lf 385069) (lf 385069)) (node (lf 100949364644899552838074382) (lf 963872582355566650) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1859787) (lf 1044959921408114758) (lf 1859787) (lf 1859787))) (node (node (lf 118208171532435) (lf 3408241) (lf 1044953873423073368) (lf 118208171532435)) (node (lf 93696104730989123407855638) (lf 98961281417260) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 122609976631495) (lf 123152819290196) (lf 122609976631495) (lf 122609976631495)) (node (lf 8389566517) (lf 990906276626694156) (lf 8389566517) (lf 8389566517))) (node (node (lf 14832378005) (lf 9060614188) (lf 14832378005) (lf 14832378005)) (node (lf 8523341879) (lf 100061195714606) (lf 8523341879) (lf 8523341879)) (node (lf 53332690001999) (lf 1022431474152505358) (lf 53332690001999) (lf 53332690001999)) (node (lf 141304224653501) (lf 936852086518841364) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1351813) (lf 3178789) (lf 846777895753285664) (lf 1351813)) (node (lf 88859811084653856798556166) (lf 10603839532) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15638077641) (lf 981883682330198068) (lf 15638077641) (lf 15638077641)) (node (lf 1892455) (lf 1022439172344627238) (lf 1892455) (lf 1892455))) (node (node (lf 2214731791) (lf 3375445) (lf 7674701309857208188966) (lf 2214731791)) (node (lf 3691405347) (lf 10604118094) (lf 3691405347) (lf 3691405347)) (node (lf 123159329734856) (lf 1035940071326990412) (lf 123159329734856) (lf 123159329734856)) (node (lf 16980484325) (lf 140752723837016) (lf 16980484325) (lf 16980484325))) (node (node (lf 3825475609) (lf 3416479) (lf 1153040264614051902) (lf 3825475609)) (node (lf 9076653869361651925158) (lf 963872580610506796) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287348809) (lf 1144031961552912470) (lf 53332287348809) (lf 53332287348809)) (node (lf 7986667575) (lf 1153011674090078222) (lf 7986667575) (lf 7986667575))) (node (node (lf 105014166282395) (lf 98961684070407) (lf 105014166282395) (lf 105014166282395)) (node (lf 4228325409) (lf 112155421147182) (lf 4228325409) (lf 4228325409)) (node (lf 140202699612319) (lf 124809334915092) (lf 140202699612319) (lf 140202699612319)) (node (lf 141304358887615) (lf 1044956069761974292) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 335897) (lf 3522861) (lf 8191210140623480274976) (lf 335897)) (node (lf 3825541157) (lf 119857371365422) (lf 3825541157) (lf 3825541157)) (node (lf 42336231399437) (lf 918834387058524214) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129454243941) (lf 124807858847814) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1204243) (lf 3490139) (lf 1153025970560024632) (lf 1204243)) (node (lf 29140480991253) (lf 119857371545690) (lf 29140480991253) (lf 29140480991253)) (node (lf 46734814781461) (lf 1035940071998275660) (lf 46734814781461) (lf 46734814781461)) (node (lf 62129856913489) (lf 7231790286609372577804) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1270064574753816586) (lf 10603560965) (lf 140752253911108) (lf 1270064574753816586)) (node (lf 12416622761) (lf 117653516222508) (lf 12416622761) (lf 12416622761)) (node (lf 12765696389844703002650) (lf 1135030259722092640) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 16577667257) (lf 1153025967741452302) (lf 16577667257) (lf 16577667257))) (node (node (lf 122608365592727) (lf 1144016568389681159) (lf 122608365592727) (lf 122608365592727)) (node (lf 55531042021443) (lf 139646433083438) (lf 55531042021443) (lf 55531042021443)) (node (lf 123710025212121) (lf 1022405086678351898) (lf 123710025212121) (lf 123710025212121)) (node (lf 3227907) (lf 7305658333195195957270) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1138699) (lf 3522875) (lf 1153040262600785952) (lf 1138699)) (node (lf 3959808043) (lf 100066161967158) (lf 3959808043) (lf 3959808043)) (node (lf 121509793800333) (lf 1135007169977909302) (lf 121509793800333) (lf 121509793800333)) (node (lf 892971) (lf 1022431477373730878) (lf 892971) (lf 892971))) (node (node (lf 46732801155093) (lf 3359079) (lf 1044939579771912254) (lf 46732801155093)) (node (lf 103915996881045) (lf 100059182383148) (lf 103915996881045) (lf 103915996881045)) (node (lf 48934106488855) (lf 1035951066443415630) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056437) (lf 1153022669072302092) (lf 2056437) (lf 2056437))) (node (node (lf 120409073901723) (lf 10604306544) (lf 1153043564356943952) (lf 120409073901723)) (node (lf 105015911211163) (lf 123152819290156) (lf 105015911211163) (lf 105015911211163)) (node (lf 9224371956382669815962) (lf 1022424876948422668) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1153055660596461752) (lf 7674539170375017906196) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 15100813457) (lf 119852807913477) (lf 15100813457) (lf 15100813457)) (node (lf 56630687948871) (lf 1026940568519524398) (lf 56630687948871) (lf 56630687948871)) (node (lf 123709622460577) (lf 124807187529760) (lf 123709622460577) (lf 123709622460577)) (node (lf 3244301) (lf 1153025968278323222) (lf 3244301) (lf 3244301)))))) (node (node (node (node (node (lf 90119) (lf 3244303) (lf 1153030366324899862) (lf 90119)) (node (lf 87650737709102135901454371) (lf 139646433132549) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 98531217821735768159698950) (lf 1026943867054456878) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9445746397716005191840) (lf 1022435873407041568) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 9597722763) (lf 3490115) (lf 1153043561135718432) (lf 9597722763)) (node (lf 3020251149) (lf 100066162245686) (lf 3020251149) (lf 3020251149)) (node (lf 8707854109071898132620) (lf 9371864826031473524794) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 811051) (lf 1022425980218163268) (lf 811051) (lf 811051))) (node (node (lf 12147925139) (lf 3178857) (lf 140750643232836) (lf 12147925139)) (node (lf 9002857884217955877012) (lf 117653515911212) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103367511432038939215151174) (lf 126451354222670) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023635) (lf 999902480765272076) (lf 2023635) (lf 2023635))) (node (node (lf 10805797005) (lf 98959536521221) (lf 1044957174105440350) (lf 10805797005)) (node (lf 9224227823600260169882) (lf 1144040757645852716) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14832853197) (lf 1022439170599796748) (lf 14832853197) (lf 14832853197)) (node (lf 2072827) (lf 990879888884105236) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1597579) (lf 3195163) (lf 1153029267081691162) (lf 1597579)) (node (lf 88255274414894044227608580) (lf 126451354222599) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 5973352521) (lf 9371864822732938641460) (lf 5973352521) (lf 5973352521)) (node (lf 107598678076771388835266596) (lf 124809335046180) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 918813498284261508) (lf 3490125) (lf 999920074561929252) (lf 918813498284261508)) (node (lf 7583670313) (lf 981896879556739148) (lf 7583670313) (lf 7583670313)) (node (lf 62128917192783) (lf 1008908578629353530) (lf 62128917192783) (lf 62128917192783)) (node (lf 1941613) (lf 124809335406672) (lf 1941613) (lf 1941613))) (node (node (lf 7896026202252887867526) (lf 3391859) (lf 140752388063326) (lf 7896026202252887867526)) (node (lf 105015777091751) (lf 98963563118636) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804653068439) (lf 139646433362004) (lf 135804653068439) (lf 135804653068439)) (node (lf 2007269) (lf 1153043559793541132) (lf 2007269) (lf 2007269))) (node (node (lf 14832279693) (lf 8926117934) (lf 14832279693) (lf 14832279693)) (node (lf 69823216672815) (lf 1135007169977434158) (lf 69823216672815) (lf 69823216672815)) (node (lf 69825364451407) (lf 140754333843470) (lf 69825364451407) (lf 69825364451407)) (node (lf 9445872513900345000124) (lf 990899680093700116) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 581639) (lf 3326245) (lf 1153022670414479392) (lf 581639)) (node (lf 819747502366670982) (lf 126454441230380) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 6107537483) (lf 1026919678603984948) (lf 6107537483) (lf 6107537483)) (node (lf 108203214782563297027211302) (lf 1022424879901212728) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 5435957261) (lf 3424599) (lf 1153035864956862502) (lf 5435957261)) (node (lf 12550840499) (lf 10604118100) (lf 12550840499) (lf 12550840499)) (node (lf 1008921229187940496) (lf 1135019264605585484) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 7584211047) (lf 1044959923018727518) (lf 7584211047) (lf 7584211047))) (node (node (lf 12416393367) (lf 3359103) (lf 1153049060707205182) (lf 12416393367)) (node (lf 1515577) (lf 963882476215304236) (lf 1515577) (lf 1515577)) (node (lf 12691792317210304249880) (lf 9371954915616207143002) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 17114783975) (lf 7674674275065304383502) (lf 17114783975) (lf 17114783975))) (node (node (lf 105014166282383) (lf 1026919680147488820) (lf 105014166282383) (lf 105014166282383)) (node (lf 4765294659) (lf 1035940071326973998) (lf 4765294659) (lf 4765294659)) (node (lf 1144037465621479582) (lf 1022405086409916438) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 9445881521099733975230) (lf 7674539171474529533974) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1253511) (lf 3473717) (lf 8560172043696106668064) (lf 1253511)) (node (lf 11342766245) (lf 138549069316142) (lf 11342766245) (lf 11342766245)) (node (lf 12249124496039062568972) (lf 1144014369366589494) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 13282160193960348811304) (lf 14765490275) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 10403094675) (lf 3342687) (lf 1153035866164822072) (lf 10403094675)) (node (lf 103916265447603) (lf 1135030262003892320) (lf 103916265447603) (lf 103916265447603)) (node (lf 12544308436063486623764) (lf 123151745450062) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 958563) (lf 1153003977374351372) (lf 958563) (lf 958563))) (node (node (lf 12550660251) (lf 112160790339660) (lf 1153040265150922822) (lf 12550660251)) (node (lf 11585104751532957909034) (lf 981902372551442476) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 122610379350219) (lf 1144052852273938544) (lf 122610379350219) (lf 122610379350219)) (node (lf 16443580601) (lf 1153040261392826382) (lf 16443580601) (lf 16443580601))) (node (node (lf 8191210140627843104910) (lf 112159246647372) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 97926681115941660810297348) (lf 126450682986542) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 123710025179297) (lf 1022421579353014298) (lf 123710025179297) (lf 123710025179297)) (node (lf 3514795) (lf 8191183113528157863958) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 286731) (lf 3178773) (lf 1044956069896192022) (lf 286731)) (node (lf 11476983971) (lf 117656804786262) (lf 11476983971) (lf 11476983971)) (node (lf 1035937878814244998) (lf 1144037459110920238) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 827491) (lf 140748226584608) (lf 827491) (lf 827491))) (node (node (lf 10403045515) (lf 3260741) (lf 990893084097576996) (lf 10403045515)) (node (lf 3154468879) (lf 102265185222714) (lf 3154468879) (lf 3154468879)) (node (lf 44535523106831) (lf 102262098214970) (lf 44535523106831) (lf 44535523106831)) (node (lf 1941731) (lf 1022439174357893188) (lf 1941731) (lf 1941731))) (node (node (lf 10256632912558071889926) (lf 3309929) (lf 972891881338503248) (lf 10256632912558071889926)) (node (lf 34638441930791) (lf 126450682675244) (lf 34638441930791) (lf 34638441930791)) (node (lf 119311441748167) (lf 1035945568885194836) (lf 119311441748167) (lf 119311441748167)) (node (lf 1859795) (lf 7674728317161321299980) (lf 1859795) (lf 1859795))) (node (node (lf 12684845205) (lf 117653515894789) (lf 12684845205) (lf 12684845205)) (node (lf 16980091061) (lf 98961281417262) (lf 16980091061) (lf 16980091061)) (node (lf 16980386013) (lf 1022405085873045518) (lf 16980386013) (lf 16980386013)) (node (lf 1711436586065756268) (lf 846766899831537684) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 7158066364012550996100) (lf 3211553) (lf 1153035864151556122) (lf 7158066364012550996100)) (node (lf 8412526037914533249156) (lf 139647037456496) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14027399367) (lf 1144013269854961716) (lf 14027399367) (lf 14027399367)) (node (lf 128108474179749) (lf 124807187578918) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 9961593105863934074886) (lf 3440975) (lf 7674674288259443916838) (lf 9961593105863934074886)) (node (lf 11216124825265393434640) (lf 1135019266887614540) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 62128917192721) (lf 1135009369001164858) (lf 62128917192721) (lf 62128917192721)) (node (lf 7584194605) (lf 140751447810128) (lf 7584194605) (lf 7584194605))) (node (node (lf 1677910037) (lf 3539315) (lf 7969930293024530235454) (lf 1677910037)) (node (lf 135802102669463) (lf 100061195714604) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076798002144061571222) (lf 9298140915524447191126) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16443547829) (lf 846759202847375374) (lf 16443547829) (lf 16443547829))) (node (node (lf 990879889287708812) (lf 126450682675205) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 140200551833759) (lf 102260219002926) (lf 140200551833759) (lf 140200551833759)) (node (lf 140202833862875) (lf 1022418280415428628) (lf 140202833862875) (lf 140202833862875)) (node (lf 14093884496544902529118) (lf 990906277163565076) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1630343) (lf 3260711) (lf 972880884343177248) (lf 1630343)) (node (lf 1035927981061849222) (lf 98966650126382) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13758980291) (lf 1144013269855240244) (lf 13758980291) (lf 13758980291)) (node (lf 131407143297191) (lf 1022439173552586808) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 9731956877) (lf 3277145) (lf 936852088934760504) (lf 9731956877)) (node (lf 12282388643) (lf 1008923974879150166) (lf 12282388643) (lf 12282388643)) (node (lf 6107619411) (lf 8412724216084984234060) (lf 6107619411) (lf 6107619411)) (node (lf 8523735143) (lf 5903597691702104670220) (lf 8523735143) (lf 8523735143))) (node (node (lf 12416458905) (lf 3473791) (lf 7969930296323065118788) (lf 12416458905)) (node (lf 3825655833) (lf 1135019264605519916) (lf 3825655833) (lf 3825655833)) (node (lf 15101272265) (lf 1135026961187209306) (lf 15101272265) (lf 15101272265)) (node (lf 16577781943) (lf 882808890587643918) (lf 16577781943) (lf 16577781943))) (node (node (lf 105014032031895) (lf 1144013269854748677) (lf 105014032031895) (lf 105014032031895)) (node (lf 14161584323) (lf 117653516173358) (lf 14161584323) (lf 14161584323)) (node (lf 53332690018385) (lf 1022424877619511318) (lf 53332690018385) (lf 53332690018385)) (node (lf 141304359002337) (lf 7674566193072293806102) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 1253521) (lf 3473719) (lf 8560181050895361425440) (lf 1253521)) (node (lf 15637749925) (lf 981883685417205812) (lf 15637749925) (lf 15637749925)) (node (lf 121510062301381) (lf 8265123229802647207990) (lf 121510062301381) (lf 121510062301381)) (node (lf 15638241481) (lf 127555966140515) (lf 15638241481) (lf 15638241481))) (node (node (lf 12013723795) (lf 3490145) (lf 140752253812792) (lf 12013723795)) (node (lf 103915996995733) (lf 1144039660281905252) (lf 103915996995733) (lf 103915996995733)) (node (lf 1761367) (lf 1008923970718318670) (lf 1761367) (lf 1761367)) (node (lf 974931) (lf 1153009474932572172) (lf 974931) (lf 974931))) (node (node (lf 12550627467) (lf 117658348478550) (lf 1153049061244076102) (lf 12550627467)) (node (lf 94905178124557991190806554) (lf 1135024762163740716) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 122610245066955) (lf 1022405085738827788) (lf 122610245066955) (lf 122610245066955)) (node (lf 17248755897) (lf 1153043559927758862) (lf 17248755897) (lf 17248755897))) (node (node (lf 6509830169) (lf 117653516173317) (lf 6509830169) (lf 6509830169)) (node (lf 918844288368394372) (lf 981902372551442478) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 123709890961617) (lf 124809334964250) (lf 123709890961617) (lf 123709890961617)) (node (lf 3211529) (lf 891816090379272214) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 548899) (lf 3293461) (lf 7674566195271317061658) (lf 548899)) (node (lf 1351717) (lf 1026943867054456839) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 126451354222638) (lf 1646665) (lf 1646665)) (node (lf 1876195) (lf 1022418281489170468) (lf 1876195) (lf 1876195))) (node (node (lf 1155085) (lf 3211591) (lf 936852087592583204) (lf 1155085)) (node (lf 34637770711055) (lf 1008908581716361274) (lf 34637770711055) (lf 34637770711055)) (node (lf 52232104501263) (lf 102262098264122) (lf 52232104501263) (lf 52232104501263)) (node (lf 1958115) (lf 1022435875957178438) (lf 1958115) (lf 1958115))) (node (node (lf 118208171548823) (lf 3441003) (lf 140751448539216) (lf 118208171548823)) (node (lf 34638307581975) (lf 819754091852234796) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610110881943) (lf 119854284357716) (lf 122610110881943) (lf 122610110881943)) (node (lf 2007157) (lf 7674737324360576057356) (lf 2007157) (lf 2007157))) (node (node (lf 14832607387) (lf 7516553221) (lf 14832607387) (lf 14832607387)) (node (lf 4228341807) (lf 837769590141796398) (lf 4228341807) (lf 4228341807)) (node (lf 53332690034775) (lf 124807187382286) (lf 53332690034775) (lf 53332690034775)) (node (lf 1711436586065756268) (lf 7674674278363839266836) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 565253) (lf 3359011) (lf 6789149504627947126816) (lf 565253)) (node (lf 30239321546787) (lf 100066161770540) (lf 30239321546787) (lf 30239321546787)) (node (lf 14564270277) (lf 1144013269855010868) (lf 14564270277) (lf 14564270277)) (node (lf 9003074085041039229092) (lf 1022431475763118118) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 86871016292486) (lf 3244369) (lf 936852087726800934) (lf 86871016292486)) (node (lf 3557187619) (lf 119857371365454) (lf 3557187619) (lf 3557187619)) (node (lf 101553901350691461164236816) (lf 963882476215320652) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 8389501005) (lf 124809335472216) (lf 8389501005) (lf 8389501005))) (node (node (lf 2214797333) (lf 3219847) (lf 1153035866567475262) (lf 2214797333)) (node (lf 105015642742935) (lf 918836583665713196) (lf 105015642742935) (lf 105015642742935)) (node (lf 1777753) (lf 9371954913417183887446) (lf 1777753) (lf 1777753)) (node (lf 8523800631) (lf 7674566188674247294990) (lf 8523800631) (lf 8523800631))) (node (node (lf 990895282853150860) (lf 9060614190) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 139650796044446) (lf 102262098051118) (lf 139650796044446) (lf 139650796044446)) (node (lf 140202833862815) (lf 1022424877485293588) (lf 140202833862815) (lf 140202833862815)) (node (lf 115457101795695841518534718) (lf 8191327227616722354196) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 204805) (lf 3440941) (lf 7674701306558673305632) (lf 204805)) (node (lf 3825541159) (lf 10603839534) (lf 3825541159) (lf 3825541159)) (node (lf 14698504331) (lf 9371783759039157452854) (lf 14698504331) (lf 14698504331)) (node (lf 9076843046387410583718) (lf 107764756799556) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 14026940557) (lf 3391835) (lf 990896383974686776) (lf 14026940557)) (node (lf 6863008549520194945170) (lf 1144031963700510806) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14698569923) (lf 1026932872743518284) (lf 14698569923) (lf 14698569923)) (node (lf 8523735087) (lf 5903624713299868942348) (lf 8523735087) (lf 8523735087))) (node (node (lf 50031738707987) (lf 8926167047) (lf 8560262135479863541828) (lf 50031738707987)) (node (lf 12416639157) (lf 123151745400876) (lf 12416639157) (lf 12416639157)) (node (lf 52232909840411) (lf 9298185957018279116896) (lf 52232909840411) (lf 52232909840411)) (node (lf 17249001657) (lf 140750105985038) (lf 17249001657) (lf 17249001657))) (node (node (lf 122608365592731) (lf 963872580610506757) (lf 122608365592731) (lf 122608365592731)) (node (lf 8338874188302428700867) (lf 126450682937390) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1585320401457315920) (lf 1022439171270885398) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3162371) (lf 1153009475603660822) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1646745) (lf 3440955) (lf 8560226086891635212320) (lf 1646745)) (node (lf 3154485291) (lf 1135006072748081204) (lf 3154485291) (lf 3154485291)) (node (lf 121510062301325) (lf 9371954895824997842998) (lf 121510062301325) (lf 121510062301325)) (node (lf 893027) (lf 17181409403) (lf 893027) (lf 893027))) (node (node (lf 7748434236364146507923) (lf 3457381) (lf 936853188714823742) (lf 7748434236364146507923)) (node (lf 101716973625493) (lf 139648580960368) (lf 101716973625493) (lf 101716973625493)) (node (lf 52232775721031) (lf 119854284357710) (lf 52232775721031) (lf 52232775721031)) (node (lf 679987) (lf 7305739392490930634764) (lf 679987) (lf 679987))) (node (node (lf 120407194820755) (lf 123155906617440) (lf 999920077514719312) (lf 120407194820755)) (node (lf 103916399648923) (lf 1135026961187029036) (lf 103916399648923) (lf 103916399648923)) (node (lf 9224371956933029675162) (lf 103363489062924) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153056760913395896) (lf 846759203250028564) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 10805829777) (lf 139647037456462) (lf 10805829777) (lf 10805829777)) (node (lf 1026932878649892996) (lf 1135024762163740718) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 123709890896033) (lf 1022408385615937568) (lf 123709890896033) (lf 123709890896033)) (node (lf 3326217) (lf 999902481436360726) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1335431) (lf 3227927) (lf 855787293628678170) (lf 1335431)) (node (lf 55528894341157) (lf 1144037459110920199) (lf 55528894341157) (lf 55528894341157)) (node (lf 7047028807) (lf 1144052852273938478) (lf 7047028807) (lf 7047028807)) (node (lf 1876069) (lf 1022424878559035428) (lf 1876069) (lf 1876069))) (node (node (lf 9887797105876965343236) (lf 3342663) (lf 7674701308757696561188) (lf 9887797105876965343236)) (node (lf 7583686701) (lf 1144016570537721914) (lf 7583686701) (lf 7583686701)) (node (lf 1712209) (lf 8265123232001670463546) (lf 1712209) (lf 1712209)) (node (lf 1859755) (lf 140752723689542) (lf 1859755) (lf 1859755))) (node (node (lf 118209782145171) (lf 3441009) (lf 140751985410136) (lf 118209782145171)) (node (lf 93696104730988573316399126) (lf 98961684070444) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 122609976631447) (lf 1135030259721961556) (lf 122609976631447) (lf 122609976631447)) (node (lf 7852564565) (lf 1153035863212032012) (lf 7852564565) (lf 7852564565))) (node (node (lf 12684894349) (lf 138546786959365) (lf 12684894349) (lf 12684894349)) (node (lf 8523341871) (lf 963870381587218478) (lf 8523341871) (lf 8523341871)) (node (lf 69825498701911) (lf 1022435872199081998) (lf 69825498701911) (lf 69825498701911)) (node (lf 141304224522429) (lf 972880883537870868) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 1613957) (lf 3195173) (lf 7674674284960909033504) (lf 1613957)) (node (lf 88859811120682653817520134) (lf 10603888684) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15638143177) (lf 8412724202890844700724) (lf 15638143177) (lf 15638143177)) (node (lf 65427989127207) (lf 1044959919260631078) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 139279) (lf 3424597) (lf 990896382766727206) (lf 139279)) (node (lf 3691405331) (lf 138549069316174) (lf 3691405331) (lf 3691405331)) (node (lf 1008921229187940496) (lf 112157702864972) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 15906676941) (lf 124809469722718) (lf 15906676941) (lf 15906676941))) (node (node (lf 5972959257) (lf 3441021) (lf 999920076306759742) (lf 5972959257)) (node (lf 9076653869361651925142) (lf 1008908577555300396) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287332425) (lf 8412724223781565628506) (lf 53332287332425) (lf 53332287332425)) (node (lf 2089207) (lf 846767998940528654) (lf 2089207) (lf 2089207))) (node (node (lf 122606352326811) (lf 963869282075574277) (lf 122606352326811) (lf 122606352326811)) (node (lf 516129) (lf 112155823800366) (lf 516129) (lf 516129)) (node (lf 140202699579551) (lf 1022439171136667668) (lf 140202699579551) (lf 140202699579551)) (node (lf 141304358756543) (lf 140752253517844) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 598041) (lf 3408175) (lf 8560145022098342395936) (lf 598041)) (node (lf 7046766629) (lf 123155906297902) (lf 7046766629) (lf 7046766629)) (node (lf 44535388872717) (lf 9371864823832450269238) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129454243913) (lf 114361826566224) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1543675923) (lf 3539291) (lf 1153029269094957112) (lf 1543675923)) (node (lf 31339638464533) (lf 1144034162723766362) (lf 31339638464533) (lf 31339638464533)) (node (lf 48933972254741) (lf 1135019264605814860) (lf 48933972254741) (lf 48933972254741)) (node (lf 7584194641) (lf 7674512144379207122956) (lf 7584194641) (lf 7584194641))) (node (node (lf 1270064576834265106) (lf 10604306476) (lf 1153049061109858372) (lf 1270064576834265106)) (node (lf 12416622745) (lf 123151745450028) (lf 12416622745) (lf 12416622745)) (node (lf 12765696389844702937114) (lf 1144037459111051360) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 17248985321) (lf 1153029266276384782) (lf 17248985321) (lf 17248985321))) (node (node (lf 122608365592719) (lf 963882476215304197) (lf 122608365592719) (lf 122608365592719)) (node (lf 46734412161093) (lf 117653516222510) (lf 46734412161093) (lf 46734412161093)) (node (lf 141302345490653) (lf 1022407285701640218) (lf 141302345490653) (lf 141302345490653)) (node (lf 3260675) (lf 7674593214670058078230) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1006739467) (lf 3350935) (lf 999920074293493792) (lf 1006739467)) (node (lf 3959775267) (lf 100066162016310) (lf 3959775267) (lf 3959775267)) (node (lf 130306960629901) (lf 1144014369366868022) (lf 130306960629901) (lf 130306960629901)) (node (lf 909411) (lf 1022435875420307518) (lf 909411) (lf 909411))) (node (node (lf 10182836929063844724740) (lf 3408231) (lf 140750240579646) (lf 10182836929063844724740)) (node (lf 6936804533563976614036) (lf 102258474074156) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 52232641470535) (lf 123152819290190) (lf 52232641470535) (lf 52232641470535)) (node (lf 2007267) (lf 855787292689154060) (lf 2007267) (lf 2007267))) (node (node (lf 120409073868947) (lf 138549069406332) (lf 1153049061915164752) (lf 120409073868947)) (node (lf 9224227824150620029098) (lf 1135030259721961516) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123709890977997) (lf 1022425976460066828) (lf 123709890977997) (lf 123709890977997)) (node (lf 1024123) (lf 1153006176934510612) (lf 1024123) (lf 1024123))) (node (node (lf 1008894837821472912) (lf 123154362794068) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 98530627489893313900199942) (lf 1035947767908483118) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 141302345441441) (lf 1022421579755667488) (lf 141302345441441) (lf 141302345441441)) (node (lf 3260685) (lf 1153029266813255702) (lf 3260685) (lf 3260685)))))) (node (node (node (node (node (lf 155655) (lf 3260687) (lf 990906277297782806) (lf 155655)) (node (lf 11208532131) (lf 981902372551442437) (lf 11208532131) (lf 11208532131)) (node (lf 127008023060679) (lf 1035951066443415598) (lf 127008023060679) (lf 127008023060679)) (node (lf 9445746397716005126304) (lf 124809335013408) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 10403029131) (lf 3178821) (lf 1153049058693939232) (lf 10403029131)) (node (lf 24741897609229) (lf 1135007172259708982) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854107422429315212) (lf 102260219166778) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 614443) (lf 1022431477776384068) (lf 614443) (lf 614443))) (node (node (lf 12147957909) (lf 3211625) (lf 972886383780364358) (lf 12147957909)) (node (lf 9002857885867424645268) (lf 119852807602220) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103367511432038939215151126) (lf 138546787516494) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023603) (lf 140750105968652) (lf 2023603) (lf 2023603))) (node (node (lf 12684894363) (lf 102258474057733) (lf 140752388325470) (lf 12684894363)) (node (lf 12685107381) (lf 138546787516460) (lf 12685107381) (lf 12685107381)) (node (lf 16980353243) (lf 1044959917515800588) (lf 16980353243) (lf 16980353243)) (node (lf 2089211) (lf 8191075026037589147668) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1335443) (lf 3244315) (lf 1153030366593335322) (lf 1335443)) (node (lf 125906229436579) (lf 138546787516421) (lf 125906229436579) (lf 125906229436579)) (node (lf 7047094345) (lf 98961684283444) (lf 7047094345) (lf 7047094345)) (node (lf 130307766132933) (lf 1044959919126413348) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 1171471) (lf 3539277) (lf 1044956070835716132) (lf 1171471)) (node (lf 925741) (lf 1008918477321011276) (lf 925741) (lf 925741)) (node (lf 62127843418185) (lf 9371954898024021098554) (lf 62127843418185) (lf 62127843418185)) (node (lf 7584194661) (lf 999913473130086480) (lf 7584194661) (lf 7584194661))) (node (node (lf 7896026205551489900678) (lf 3424627) (lf 140753059151976) (lf 7896026205551489900678)) (node (lf 105015777091735) (lf 837769590141796396) (lf 105015777091735) (lf 105015777091735)) (node (lf 135804116066455) (lf 1144052852273938516) (lf 135804116066455) (lf 135804116066455)) (node (lf 2007221) (lf 1153049057351761932) (lf 2007221) (lf 2007221))) (node (node (lf 14832607381) (lf 5234868231) (lf 14832607381) (lf 14832607381)) (node (lf 105015911309471) (lf 1144014369366392878) (lf 105015911309471) (lf 105015911309471)) (node (lf 69825364418639) (lf 1022405086275698708) (lf 69825364418639) (lf 69825364418639)) (node (lf 9445872513899808129212) (lf 1153029266679037972) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1171591) (lf 3162407) (lf 855787294031331360) (lf 1171591)) (node (lf 1035920284480454790) (lf 10604118060) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 6107553867) (lf 9371972909123995729972) (lf 6107553867) (lf 6107553867)) (node (lf 131407277777095) (lf 1022431476971077688) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 270353) (lf 3178841) (lf 140752253665318) (lf 270353)) (node (lf 12148170915) (lf 138549069316180) (lf 12148170915) (lf 12148170915)) (node (lf 1728595) (lf 963882477960216652) (lf 1728595) (lf 1728595)) (node (lf 8523751535) (lf 140752723886174) (lf 8523751535) (lf 8523751535))) (node (node (lf 14563877015) (lf 3383707) (lf 7674737355146901635140) (lf 14563877015)) (node (lf 3825655861) (lf 1008918473160097836) (lf 3825655861) (lf 3825655861)) (node (lf 15101272279) (lf 1026940569324912730) (lf 15101272279) (lf 15101272279)) (node (lf 17114783959) (lf 990893082621181966) (lf 17114783959) (lf 17114783959))) (node (node (lf 122606352326799) (lf 1035926879402246196) (lf 122606352326799) (lf 122606352326799)) (node (lf 97322144410151951708749891) (lf 112157702848558) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1144037465621446814) (lf 1022408384944848918) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 9445881521099197104318) (lf 1153006177068728342) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 1384583) (lf 3522869) (lf 1153029267484344352) (lf 1384583)) (node (lf 12416524455) (lf 139648580960302) (lf 12416524455) (lf 12416524455)) (node (lf 121510062301387) (lf 963870381587464246) (lf 121510062301387) (lf 121510062301387)) (node (lf 13282160193960214593576) (lf 15235514556) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 12013707411) (lf 3375457) (lf 990910677626060856) (lf 12013707411)) (node (lf 101716973740197) (lf 1144037461258649696) (lf 101716973740197) (lf 101716973740197)) (node (lf 102762974708232082422267924) (lf 7516880974) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 958547) (lf 1153006176397639692) (lf 958547) (lf 958547))) (node (node (lf 14698143899) (lf 10604306510) (lf 999920076843630662) (lf 14698143899)) (node (lf 11585104751532957909018) (lf 1008923970718318636) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 122610379350171) (lf 16845865059) (lf 122610379350171) (lf 122610379350171)) (node (lf 16443449529) (lf 999920073085534222) (lf 16443449529) (lf 16443449529))) (node (node (lf 8191210140627843072142) (lf 1144026463994478597) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 97926681115943860034904068) (lf 7516880942) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 141302345490641) (lf 1022424877887946778) (lf 141302345490641) (lf 141302345490641)) (node (lf 3547567) (lf 8560117995003019984918) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548875) (lf 3195157) (lf 140752253534230) (lf 548875)) (node (lf 12013854883) (lf 1144031961552699397) (lf 12013854883) (lf 12013854883)) (node (lf 8486466154191170060422) (lf 125351842578478) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 843875) (lf 140752723378208) (lf 843875) (lf 843875))) (node (node (lf 11476885643) (lf 3293509) (lf 8560118002699601379364) (lf 11476885643)) (node (lf 4228243495) (lf 102265185271866) (lf 4228243495) (lf 4228243495)) (node (lf 61029271347279) (lf 1135009369000886330) (lf 61029271347279) (lf 61029271347279)) (node (lf 2056429) (lf 1044959921273897028) (lf 2056429) (lf 2056429))) (node (node (lf 10256777027746147745798) (lf 3342697) (lf 120960239239248) (lf 10256777027746147745798)) (node (lf 34638441930775) (lf 7516569644) (lf 34638441930775) (lf 34638441930775)) (node (lf 119311441748119) (lf 117655261069396) (lf 119311441748119) (lf 119311441748119)) (node (lf 1859763) (lf 990899679556829196) (lf 1859763) (lf 1859763))) (node (node (lf 14832328853) (lf 119852807585797) (lf 14832328853) (lf 14832328853)) (node (lf 138551150198964) (lf 98961684070446) (lf 138551150198964) (lf 138551150198964)) (node (lf 16980353229) (lf 1022407284896333838) (lf 16980353229) (lf 16980353229)) (node (lf 1711436586065756268) (lf 7674584206371291693076) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 106501) (lf 3244321) (lf 140752253567002) (lf 106501)) (node (lf 1026919682161262724) (lf 1144052852273938439) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 14564270279) (lf 963869282075836468) (lf 14564270279) (lf 14564270279)) (node (lf 130307497435301) (lf 1022421580158320678) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 711647915559436422) (lf 3457359) (lf 8560118003799113007142) (lf 711647915559436422)) (node (lf 1466419) (lf 1144026466142371916) (lf 1466419) (lf 1466419)) (node (lf 101553310987325458780586000) (lf 1144016568390123578) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8389501029) (lf 140752723771472) (lf 8389501029) (lf 8389501029))) (node (node (lf 2214797335) (lf 3252619) (lf 990906279982137406) (lf 2214797335)) (node (lf 105015642841255) (lf 1008906378532012076) (lf 105015642841255) (lf 105015642841255)) (node (lf 9076770979996205891734) (lf 9371927891819419615318) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2023543) (lf 7305586271203111387150) (lf 2023543) (lf 2023543))) (node (node (lf 990895282853200020) (lf 126450682675207) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 105015844192414) (lf 963872580610506798) (lf 105015844192414) (lf 105015844192414)) (node (lf 123710025195679) (lf 103364025933844) (lf 123710025195679) (lf 123710025195679)) (node (lf 14093884496544902529086) (lf 8191291198819703324692) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 204807) (lf 3309863) (lf 120958896832544) (lf 204807)) (node (lf 1384489) (lf 100066161770542) (lf 1384489) (lf 1384489)) (node (lf 14698520779) (lf 9372080995515052818484) (lf 14698520779) (lf 14698520779)) (node (lf 135805189808295) (lf 1044959920468590648) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 10805715087) (lf 3293529) (lf 1044938479991849016) (lf 10805715087)) (node (lf 12282388627) (lf 1035945572643422294) (lf 12282388627) (lf 12282388627)) (node (lf 14698602707) (lf 1008918474234003532) (lf 14698602707) (lf 14698602707)) (node (lf 7449927759) (lf 846754804666581004) (lf 7449927759) (lf 7449927759))) (node (node (lf 14563942553) (lf 3506559) (lf 990906280384790596) (lf 14563942553)) (node (lf 3825639449) (lf 1144026463994478636) (lf 3825639449) (lf 3825639449)) (node (lf 15101272217) (lf 1144034160576168026) (lf 15101272217) (lf 15101272217)) (node (lf 16577650871) (lf 936852086116188174) (lf 16577650871) (lf 16577650871))) (node (node (lf 122606218076311) (lf 1144013269854748679) (lf 122606218076311) (lf 122606218076311)) (node (lf 13624729795) (lf 119852807864366) (lf 13624729795) (lf 13624729795)) (node (lf 53332690018337) (lf 1022425977131155478) (lf 53332690018337) (lf 53332690018337)) (node (lf 17249067233) (lf 7969714098252183502870) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 1384593) (lf 3522871) (lf 1153030366995988512) (lf 1384593)) (node (lf 15637881001) (lf 1008905283181477940) (lf 15637881001) (lf 15637881001)) (node (lf 130306155323589) (lf 981884781841825846) (lf 130306155323589) (lf 130306155323589)) (node (lf 15638241449) (lf 127558584074344) (lf 15638241449) (lf 15638241449))) (node (node (lf 14161207443) (lf 3514795) (lf 8560289150480558047288) (lf 14161207443)) (node (lf 99517816152213) (lf 126454441312358) (lf 99517816152213) (lf 99517816152213)) (node (lf 52232775721043) (lf 117655261069390) (lf 52232775721043) (lf 52232775721043)) (node (lf 974899) (lf 846766899294666764) (lf 974899) (lf 974899))) (node (node (lf 14698111115) (lf 119857371734106) (lf 990910679236673616) (lf 14698111115)) (node (lf 105016045559987) (lf 1144031961552699436) (lf 105016045559987) (lf 105016045559987)) (node (lf 122610245066907) (lf 1022407284762116108) (lf 122610245066907) (lf 122610245066907)) (node (lf 15638143161) (lf 1153049057485979662) (lf 15638143161) (lf 15638143161))) (node (node (lf 6509830161) (lf 123151745400839) (lf 6509830161) (lf 6509830161)) (node (lf 8412634141899923931268) (lf 1008923970718318638) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 141302345474265) (lf 1022439171539320858) (lf 141302345474265) (lf 141302345474265)) (node (lf 3227913) (lf 936852086653059094) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326229) (lf 8560009910810986151962) (lf 77978150488493595035746308)) (node (lf 24741763391523) (lf 1026943869403299936) (lf 24741763391523) (lf 24741763391523)) (node (lf 4899528773) (lf 1135033558256893998) (lf 4899528773) (lf 4899528773)) (node (lf 1892579) (lf 103365099675684) (lf 1892579) (lf 1892579))) (node (node (lf 42332338626571) (lf 3227975) (lf 120958896865316) (lf 42332338626571)) (node (lf 91277957943849737030778894) (lf 1026922980225876026) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 100949364644900102929465414) (lf 1135009369000935482) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1958091) (lf 124809335324742) (lf 1958091) (lf 1958091))) (node (node (lf 118209782161559) (lf 3457387) (lf 120960776110168) (lf 118209782161559)) (node (lf 65425170161703) (lf 837768490630152236) (lf 65425170161703) (lf 65425170161703)) (node (lf 119311441649815) (lf 1135026961187029076) (lf 119311441649815) (lf 119311441649815)) (node (lf 8389566565) (lf 1153030365653811212) (lf 8389566565) (lf 8389566565))) (node (node (lf 10805747853) (lf 8926396460) (lf 10805747853) (lf 10805747853)) (node (lf 8523341883) (lf 918834384642424878) (lf 8523341883) (lf 8523341883)) (node (lf 53332690034767) (lf 1022424877082640398) (lf 53332690034767) (lf 53332690034767)) (node (lf 208915598835820) (lf 990893083023835156) (lf 208915598835820) (lf 208915598835820)))) (node (node (node (lf 1155205) (lf 3424547) (lf 7305658338692754096160) (lf 1155205)) (node (lf 56628540203047) (lf 102265185058860) (lf 56628540203047) (lf 56628540203047)) (node (lf 15638012101) (lf 963869283820683316) (lf 15638012101) (lf 15638012101)) (node (lf 9003056068993060733092) (lf 1022435873809694758) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1187857) (lf 3260753) (lf 972880884745830438) (lf 1187857)) (node (lf 3557187603) (lf 123155906297934) (lf 3557187603) (lf 3557187603)) (node (lf 123709085556937) (lf 981896874993238092) (lf 123709085556937) (lf 123709085556937)) (node (lf 8389500973) (lf 1022439175700070488) (lf 8389500973) (lf 8389500973))) (node (node (lf 3825410069) (lf 3375485) (lf 990910678028714046) (lf 3825410069)) (node (lf 135801968320663) (lf 102259816349740) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287348821) (lf 1026938370301657174) (lf 53332287348821) (lf 53332287348821)) (node (lf 7986798679) (lf 990879888481452046) (lf 7986798679) (lf 7986798679))) (node (node (lf 88521357615255) (lf 819754097288069172) (lf 88521357615255) (lf 88521357615255)) (node (lf 139650796011678) (lf 1135009369000722478) (lf 139650796011678) (lf 139650796011678)) (node (lf 140202699612375) (lf 1022431474555158548) (lf 140202699612375) (lf 140202699612375)) (node (lf 141304358953151) (lf 1153040261795479572) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 204817) (lf 3457325) (lf 7969849211738563002400) (lf 204817)) (node (lf 7046766631) (lf 10603888686) (lf 7046766631) (lf 7046766631)) (node (lf 1679437) (lf 918834384776822838) (lf 1679437) (lf 1679437)) (node (lf 9076870067985174806694) (lf 124807724630084) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 14027071633) (lf 3440987) (lf 8191210153817619808312) (lf 14027071633)) (node (lf 1482805) (lf 1008926173902405722) (lf 1482805) (lf 1482805)) (node (lf 14698569875) (lf 9298185946023162839116) (lf 14698569875) (lf 14698569875)) (node (lf 7449731119) (lf 6051198665889813790732) (lf 7449731119) (lf 7449731119))) (node (node (lf 50031738707979) (lf 119855827861509) (lf 1153040265016705092) (lf 50031738707979)) (node (lf 12416639145) (lf 7516831788) (lf 12416639145) (lf 12416639145)) (node (lf 50033349713947) (lf 1035951067114553440) (lf 50033349713947) (lf 50033349713947)) (node (lf 16577798361) (lf 7674701296663068655630) (lf 16577798361) (lf 16577798361))) (node (node (lf 105014031999119) (lf 981886979388424197) (lf 105014031999119) (lf 105014031999119)) (node (lf 1613893) (lf 7516831790) (lf 1613893) (lf 1613893)) (node (lf 1585320401457315872) (lf 1044959918186889238) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3187075) (lf 7674584207470803320854) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1646761) (lf 3473723) (lf 1153035864554209312) (lf 1646761)) (node (lf 3020251171) (lf 1144013272002838580) (lf 3020251171) (lf 3020251171)) (node (lf 130306155323533) (lf 1026920778115612726) (lf 130306155323533) (lf 130306155323533)) (node (lf 1007725) (lf 17181925564) (lf 1007725) (lf 1007725))) (node (node (lf 1220629) (lf 3506533) (lf 972881985733853246) (lf 1220629)) (node (lf 134702591025317) (lf 1144052854421438588) (lf 134702591025317) (lf 134702591025317)) (node (lf 65427317923927) (lf 1144034160575987790) (lf 65427317923927) (lf 65427317923927)) (node (lf 111830139851395718072385586) (lf 7674674273965792755724) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 102815008776331) (lf 125354929872996) (lf 1044956073788506192) (lf 102815008776331)) (node (lf 103916399583387) (lf 1144034160575987756) (lf 103916399583387) (lf 103916399583387)) (node (lf 9224371956933029609626) (lf 124807187365900) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1108019664322756792) (lf 7969669061156398088212) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 15100813471) (lf 117653516222469) (lf 15100813471) (lf 15100813471)) (node (lf 1630279) (lf 1144031961552699438) (lf 1630279) (lf 1630279)) (node (lf 141302345474209) (lf 1022418281220735008) (lf 141302345474209) (lf 141302345474209)) (node (lf 3178765) (lf 140750106050582) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1597575) (lf 3277079) (lf 936852086921494554) (lf 1597575)) (node (lf 88253503491431971867082756) (lf 1144037459715145824) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5436416069) (lf 819754095744565300) (lf 5436416069) (lf 5436416069)) (node (lf 57731139018789) (lf 1022425978070679588) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 81000834017446539126980612) (lf 3375437) (lf 1153030367264423972) (lf 81000834017446539126980612)) (node (lf 7583686697) (lf 112160789872716) (lf 7583686697) (lf 7583686697)) (node (lf 53331750412365) (lf 981886980865081402) (lf 53331750412365) (lf 53331750412365)) (node (lf 2056395) (lf 972891875365814352) (lf 2056395) (lf 2056395))) (node (node (lf 118209782210711) (lf 3457393) (lf 122060556173406) (lf 118209782210711)) (node (lf 105015777091763) (lf 963869282075574316) (lf 105015777091763) (lf 105015777091763)) (node (lf 118211661586583) (lf 125351842578516) (lf 118211661586583) (lf 118211661586583)) (node (lf 7852564533) (lf 1153040261258608652) (lf 7852564533) (lf 7852564533))) (node (node (lf 14832377997) (lf 139646432804869) (lf 14832377997) (lf 14832377997)) (node (lf 34638576148527) (lf 981884780365135918) (lf 34638576148527) (lf 34638576148527)) (node (lf 69825498701903) (lf 124809334865934) (lf 69825498701903) (lf 69825498701903)) (node (lf 139104664395965) (lf 120958896734228) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 122887) (lf 3227941) (lf 990893083829141536) (lf 122887)) (node (lf 88859811120685952419553286) (lf 117658348077100) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8560262142083443769540) (lf 8486511179185817124916) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 57731273252903) (lf 140752723427366) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 5435957263) (lf 3473749) (lf 1153025969352065062) (lf 5435957263)) (node (lf 3959840803) (lf 139648580960334) (lf 3959840803) (lf 3959840803)) (node (lf 114912656949392) (lf 1144026463994495052) (lf 114912656949392) (lf 114912656949392)) (node (lf 16980484301) (lf 127558584336488) (lf 16980484301) (lf 16980484301))) (node (node (lf 5973155865) (lf 3473789) (lf 1044956072580546622) (lf 5973155865)) (node (lf 9076626847213796245654) (lf 102262098051116) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103971162662587912732344344) (lf 8486511200076538052698) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2023655) (lf 7305658328797149446158) (lf 2023655) (lf 2023655))) (node (node (lf 88521357582479) (lf 981883680853491717) (lf 88521357582479) (lf 88521357582479)) (node (lf 466977) (lf 963882476215304238) (lf 466977) (lf 466977)) (node (lf 1144037465621479638) (lf 1044959918052671508) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 140203773386943) (lf 8560289130689348747284) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 598057) (lf 3309873) (lf 1153025968949411872) (lf 598057)) (node (lf 466985) (lf 125354929586222) (lf 466985) (lf 466985)) (node (lf 12249124497688531386436) (lf 100061195911222) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 62129454243881) (lf 124808529936464) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1812111379) (lf 3162463) (lf 990900782021263416) (lf 1812111379)) (node (lf 11363716797751741530148) (lf 1026943870946803808) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 64327135043605) (lf 1144026463994773580) (lf 64327135043605) (lf 64327135043605)) (node (lf 7584161873) (lf 1153002877862707212) (lf 7584161873) (lf 7584161873))) (node (node (lf 1270064576834265098) (lf 98966650806324) (lf 990906280519008326) (lf 1270064576834265098)) (node (lf 833265998702641304) (lf 7516880940) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 12765696388194831515674) (lf 1135032458745348196) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 17248985305) (lf 1153030365788028942) (lf 17248985305) (lf 17248985305))) (node (node (lf 7010483411371519295630) (lf 963882479503720524) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 55531042086981) (lf 119852807913518) (lf 55531042086981) (lf 55531042086981)) (node (lf 123710025212065) (lf 1022418280818081818) (lf 123710025212065) (lf 123710025212065)) (node (lf 3326211) (lf 846777895082197014) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1812045835) (lf 3375425) (lf 1044956070567280672) (lf 1812045835)) (node (lf 12550758563) (lf 963870386419318838) (lf 12550758563) (lf 12550758563)) (node (lf 8707854109071898132676) (lf 918836583800078394) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 909387) (lf 124809335259198) (lf 909387) (lf 909387))) (node (node (lf 10182981044251920580612) (lf 3424615) (lf 936856487249707076) (lf 10182981044251920580612)) (node (lf 9002857885867424759972) (lf 112155286683692) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 47834326425623) (lf 1135030259721961550) (lf 47834326425623) (lf 47834326425623)) (node (lf 2007251) (lf 882808890453426188) (lf 2007251) (lf 2007251))) (node (node (lf 120409073868939) (lf 139648581034110) (lf 999920078051590232) (lf 120409073868939)) (node (lf 9224227824150620029082) (lf 1144037459110920236) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139103322218715) (lf 1022431474018287628) (lf 139103322218715) (lf 139103322218715)) (node (lf 1040507) (lf 6789122476433113088020) (lf 1040507) (lf 1040507))) (node (node (lf 1335331) (lf 125351037140999) (lf 1335331) (lf 1335331)) (node (lf 98531217785703672605851654) (lf 119854284357678) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 141302345375905) (lf 1022424878290599968) (lf 141302345375905) (lf 141302345375905)) (node (lf 3326221) (lf 7674737329858134196246) (lf 3326221) (lf 3326221)))))))
set_option maxRecDepth 524288 in
private def p36039 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23cc498893ca5a3144428b81e6a58b4b142a152cf918e206649988189277153c03c49259276249437b47f18fe20182961c1f125862072965d2cb01fe4b36464880f926a203a965c4210a8934d6030809b1a034afc3f64cf181ba043a676cced0b2a165c2cc8cf099db33b468085a11a6933b62d185a519d934be67985a71a5133de697859b19ed33ae2ce859f19d5485e0a381208ff3485c3fc52c1872e4b02435c93110d54b2638f89279262249c37b48cb925e232a963c82b100324cc40052c591964b0e497882ea5830e5460e52bf926a1fe295ec4390ee14aee06b8078a57305443b952b78ff224d440d52b587ae1382959c061044220f43f647f18fe203fc48c8812a43f1514030921f11994abe95787eea563232c957c92f11694ab6402883f925e20fa955c0d100f14aa613c8368a54f04c409f85068f1b467c38c86790f194a9626783d108154a8e1a1833b01d6051409152a184b2087a948c7890aee15d434b9290a53f035c0fe807509854a760c3819520b121ee43d888311b94a6e3c387450db21f0a8e6d1cd11a5231649888c4a533220c43d5297887214aa436c86d1203248448052298f060e849144945928a21c43d7c77f0f5e1bbc1b2529591d2175a949d1d1126d4a4638287c8a51f1a3c34583ad231d4a363c1839324514a2e26685950ab14a2649d88e8915324dc4a388a8a45b183c91652878e621b343d652858d361c342bc528387f61902940c43700f149fe3c591950706465c16882d3248d208e4998822a4fb487c03051958f161a8413f8281232949ee2668506a4f31b1c3d64917922e1a2293bc57f0f4a1bfc2b952758e8e1f02939c77d0e661ec2922c78b0e220b4416992450af549be3c5926f0ae949c63c5858102e215dc2ba86a124df1c441c247e18fc224e23f1c2cb0fc548ce3c084450d6a48ca936c16524c149ae4a388d2a3971e2c0bf8455239649a23d9c77f0f6549a63c5828102fe0e0a933c6d30f6523b639a87b08fcb1f94476526581d604a2915c78b059648aa931c5370a0d49863c582cb074e0dfa92fc78b07561f2292ec78b02f648f2298c74f023e0d0a295c5310e0a14aa92dc6d50efe1cd41d287aea4b31dfc3c6849324af1dfc39886cd0f5d19163078644a4ab1ad43cbc7190f2d468613482650c6924468d087ac8fd31fa44888688a4a716cc30452518d1224dc4a38910a49f185c30d824691b71f9446d52358f1648d2926c6b5249716943bf92490f1a24dc3f488d3128a2202924c5a5088e1b4c3bf86e30dce1eb4260855891ab24ec46a524788aa4916229802c889b1144226802ca4871eb4260c4c111a9490604883d301e600b291fc6190c3600b291ec4cf0b7215ea91dc7330b4e1eb291cc93f114724844515237927224ec48d47d78fae2004055523587161ea2919c9490fc223544a287e9126e1e343738558a4631b1c439c77f0f5d217630a87290d7618d23f1c74f023e0cf2249d22312890a5e307887310ee1f843f1885d11fa245c14b864509261a22917c93111fd244e4898688a45b0fec322522b874e0df2914c2b906c91eb63bf87aca44f234c4a3889ea44b234c911c947126d48860718108848b012c122521f92321fc290ec3c90819486e01d8265040e08b2183c32706bd0bf617e8701060d48664079217926a20b20afc4cf0ae905760af800b02b9485607480e70e25484e002800702b14846162837ca41f04843a78122a41b0b0c19e520b885a12fa904c7070e2214a2289c50b0a261c4a903c25f04c2410a902c0f30ade1362901c039029201e2290c64b08621482900c207045541963938300a0c7418c832841f20e941b635e8670a0c34184836841720c9418620e842320c1418e213842320c547fe215842d08fd14860258520a3fb012c13380788a430924015840e8a37148428d8712a3f710b426151f9809a10c403c51f7a10e1b7c83b51f59f161ef47c351f38c2e1e1c3a28712a3e30d7c8f7c727060947b6178835e907b24d441e51e984ca47a28f5c14d03f947a602582070491479e0078005000201841fe87eb112724cc44951e5896e01e28f1c1f70b6a18128f0c7e90f2b24dc3ca51df8f0a1aec39487a2a3bb476c3ca89370fd221c449183650d0a1bda8edc6750cf61bdc1b291d9924e24c443a51d780da15428eac4c90a6e14128e9c17502f200b28e8c94710e1473e8db85d4a39b251c47344c18fc2252225dc4bb00e213028e5c7110af5464e8c9857aa3931dfc1d186d504f61ecc8d78368a34f183438f86b3234d471e08f852ca38b0b1418251c391a6132c1ef87e9117613828e0c5370ba946fe30a863297072e0c14d8c14a37b20744978804a3771d3c38948818efe1b4c22387ad0dda15623f3c7e7110146e621a8770a36f466c47351b58f2619ec1b251b387d200b28d8c71b0d6e1e3a8d5c77f236146963bf91ab0fd224dc8d288730fc225248d8c7b10f661b8c339878ea34b0d9c37491a4a35f25248d6c93b10e546ae3bf8871128a0d9c37787b0a3530acc1b251a7843a18928d2c3690cf61e3a8d1c77f11a623543f487e1126e25243c686730f5946863448949122724ec489519f8f02132c2ac519d879210ac39283f090ff21fc8cdc9471289466635b8792a32f15e43888382a32b15e48c9c4d509ae00b28c8c3cf0825463e3a487c8a31b166c22183fb092d) (ReplayFast.packedGroup 6 0x46a63ea87dea33311148cf51978e3e4bf214bc6d7052d464e01792dca31b1df48ee4cf18efa46d24a3d28925451e363be878c926b1e248c946778cee476a319c6150c6524ce39b928292631e2493b492f8f16465a440c5a5110124b6367918c92571d3c8e349298e0a4bfa491c783235124860208cf0923f183c96a49198f064aa248bc7812515245601992a0921f1df48cc4307828a0c1a476c77f11d9242e2859204921309ac8f643698f060da2310c60d0c4103f601880fc8c83183c320422180660882111c0330445087e019821e87c700d41f143e1806a0f821f2c03507c9027e017809e813700bc04d409d805e0272050c02f014104460208110821f0104087410d80820432080c031020102a601f80a8815700fc05540ad807e02b211dc043047508f6021823c8473010c11c41038062040a1f3c03507cd08960198224847f010c11f40ff806203fa1ffc04507fd1006022840087fb01141fe4405808a1012201c04508051ec63bf87b0906b251c41a47f3928e1fca47dc94711f51f7648c87dc911b2464446484d92322132420c91910811ff648c87fc91df246448548079232201a45bc919116d226648c88988fb724bc3ed4897925e2422445c92f1115212e497884a903b24bc40e4811925e2042441c92f112d21be441886e90cf220c433485b9106216a1e3c8ef078d230647788c0914b23bc452490d9242245a479c921123d1fd649887f490c724c443148bd926222f2472c93111e521f643e88e4912321f444848e390fa243a468c87d11a122e643e88b8913b21f444e48df91c6243242fc8e310bd213e471884e9087238c42147d9926a1f62444c9351111209649a88248fab24cc3ea48859266237a423c933108d1bde49686f6907324ac37b483792521bda41ac9230ded1a2648a8688878f22141e34205907208123fac83704091fce41a820480c31fd403047ed8fe601823f5c7ed00c11f7e3f58060802f1f7c00b47dd8fba005a3edc7db002d1f663ec8016a65f25443da52678efe499a1b2c78306c90db63c1836c86cf1e0c1b3436b8f060daa3c9c77d0f251ed63bf87b48abb1e042ae45618f0215822acc7810ab1156e3c0855a8abf1e042af46238c1a188a312c60d0c490f3e02683cea42f012490b52a5809a4a9293ac78724e9483e024920ea65b099412251a18c2a4682910c03924414876026921ca4cb0124932523b8da648ea91ec7892479057e3c4815ea4231e2c908520184ca4802290c2690a41091e02582468493012c124424d80960932207c04d081d104e0268412881b0134206440b809a102a208c04d0821464602691908f8b1e1c3e247c38f0e1f0a3e3c7870f8d1f063c387c08f931e1c3e4518f8f0e463a125c04b049508ae01d822a8aef1e242bb45758f1215d21c2c78b070915ee3c4857a8ae71e242b945798f1215e23d2c7850f49084e30d821287ab18641ea40b1808e02c205ac0470169195e30b865682470124091412580920492094c0490251049e02481268167011c05940af808e02ba052c0370149042601c81088243012409046358c2a18d231bc6150c6d195630b86548ca7185c32946518c2e1942114c03b045108c601d8230845b00ec116422f807608ba1f7c03d07dd0fb601e83ec87e700f41f943f1807a0fc21fac03d07e90df63c5837c86ff1e2c1bf43818f160e021c1c78b070546c63be91b08c73185431c47a98f0a1ea23d3c7850f4d1e8e3c287a28f431e143d053118efa4c42986c77d26194c0601d9300a50b1e24942524f8096493a8cec03d23391f563ea8016a65717942a8532980c203f440787eca193432436f90c4970f2e1c993c2a1054e2c425c3cc1905362e1a992c40f0c320f4438953238e2603d498d53218d3a0a0413f8713263f1344269802ca63b414c88a85d322394c6e34e931aa59704e401a92caa6371a6c049923ea6330cec0ed833ea62f414c98ac3bf21a10f3e1e7840ca6271bf43818770a6231e043c18ca0a61f1c9430a86350ee609ac982437b86f61a8a298c2cb074e14c2986c7810efe35423bdc77b009a14aa985c443093e1262878d0f1077e42128e3c5b3238d4c0e7ad8291217d0d661ac9302a14b4614852861f22b118ce39291b90c651dee3a0852b0a5a0f4420647798ef21be43bd493b8a9a24ea984c147028a1dd2983c7070e024c163b8877302a20d7a981c35700f14c06033801d04594a26024804b0685044e3a1835902260cf2438c77d10e1190e30786d10e72190a49cd2891271190e11b8642a4471df491152ff8dfe143c3ba52fd8c1a23c4430862305be19641a287728f2b1df43ca52fb8e2e1abc3c7c77d0f1d4be643288579242215a97bd09b1f460b7486852f5888e467a979cdb11c320b7472152f18e4e4712976c71725d94bbe39d91dc90ff21fc1e052ed8d5e4962975c27b25191e463be8790a35309ec8d452238f1e25169118944915f248445751e18b461eb2438d1e110e14b2e26e92caa5d30b5438952e78342121a970c86d25c14b9616f88f591ea248443252e384f24a32970c2b1068e0c628ecd1d90ded4b7e1288e3c9a03340403052dd80c2340405048d391a6251c47385d4a5b7489c22f48ff91fe24c445652d9872e496296bc92111e91f5e01f87d6a5ab1b3432047ef925e1fbc0304833917207c443e8832a55f12cc9578060a5a7)) (q (ReplayFast.packedGroup 6 0x115ca6a8f130986034406a94db9e723bb403e809f0fee200405454d980ee535e03784c2a9ab0efc0f685cb09760a9c15582a905421d1c4d784c31e2710ec21684390a521bfc3b849afa75203544d78f1300fa020c7838ee7032a3c8a4d7c0d501a2115c7b68ed31e92173c0508f651ed61fec236888b1eba1dbc7b78423232600244d794d38cb60f8a789c0d508ae00fc054880510064afc0508f251df6173c78f8f2308da3c4c01a87ef08461dbc79354d181061f5aa67c41d0fdd533635494cb8e361e3aa64c2c3067511de39587a888d311a423b86a28683096c0198041026249f219cc3410e0e0ce2a63c5110aa1531623684bca9870fd41f68551003e19bc49d54c1920220daa5fc847047551c60669470a97b03c438954bb81a202c2a5cc0dd01fd52de105822ca96b17b42a854b38c5608b2a58c0fd0016026aa57c6bd295b1c9431a54ab865a0c8c38954a9907e1fec04d54a78c5a0fc2a52c46d07d9528e06f80fea943523c04f549f8a46102aa4ec81b2937203c07f549980160272a4bc0dd01fe2034a4ac8191241524e11e8847107520564218814a9230c4c100823ca91301f4a44548fa57e200aa46c0fd289a043aa44c0ab2912200aa45c0e102b6043c40e8826a9134afc04e548780fe026c0ad88230fed521604280cd015d1ebe8cd91d10f5d520e3878703067d52063c1947f121a21dc4a687aea8ff1bac379947d90e651ee8d78364a8f309ac115547785620d1c16f433b8e860ceaa3ac12f28c60384402881d021d4a0601e9280a8e718b41fa5471810a0292a37c4cf0a5951b626c87129a2f13342648d16a09b446488685d1209951ae3398872a8d34b4c31054678dde0d92a32c0e10219518e04180aaa8c31094755545f90861fb2a2ec327024d199e3f688df0ccd516e100821ea8b30fc423f545789261e4aa2ac4c909c9514e0a18126a8a3033c059544f81fa5136407881aa8971cac1c482c50f4651263498382a88f0ac49f05445893e331aa21c25d24f9510638c935aa8530b2c1d49427285150fe16583a906fd501e3589406a87b1ff4409543b888a1192a1cd27d119a1502a1bc7230ee150d6990837ca8271d0ca0954338d6a1e4aa18c0eb024550be376867f0ab150b61aa941ca357253c4a091aaa857323424f8c82a8531d241d487c2a84f1a641c2542585961c4aa11c535273d504e3939412a8431c84a108c328c47087438f8622a8431c74622541f8dde1ed2a0ec2c320c9506e46d894128331c643c854178e461dd2a0ac2cd048d504e1aa8774a8230b0c1aa82fea81f0304050540d843a0b7a9f8c3a905961d249f887c2a7cb1ad49f2540b8d5e1adc5c054098996156aa03c3df0c4950161db9403870e4f7aa00c2c52642484218dc34506354ffe22386d709354ff61ba8712a7f71e3c24987b0a7f34c841c153f78e5a46fa9cdc72527354fd63418558a7e71ad466753f18d324fbe1c2819506f94fb639e87c4a7d71cfc32b53e985621c6c9f053e7828204829f2c6b716954f8e35b8b5e90db21b418c53e18c1e1ce449353df858a0dfa8dac6d723694f761408380a7b7111c2228cbca7b320d449b53d7846e42fa931c4c924c54f5626684cb1a1d4f4e15c8366a7a3051c09353cf90ce1bda9e6c26704954f2e03684c4a7930b1418053c7828604829e2c80f0fd54f0e35e83f0a7831c6499d922523314efe0b8927ea77b05c49dc53bb8e6614dc3d891b70bad4ee622785850af14ede1628712a76b1c6429b8791276724e42eb53b18b1e1ea29d0c4cb27414aa622792a8a7371cfc9cd53af8cd21dc29d6c71327570f341f653a98e8a1b643e051a3a346156433c867f274f1e3c24987aca74b1c8449353a18e321e348d1855912924e829d1d19b0ab24e8633f87aca73f19643b8539d8cb20fdc328539b8cd24e429ccc8db0ab54e4632886550d1646849c88244a72f124c3c75395841608a29c9c8c112814e461038634a71f0f2420552ffa676127c97f8940a71b1e3c9498366a7170f7c270845f2713228c45f53878e8a19ac9c287708b1316249a553858db21d14217843d0ca14e0e2c687a0a70309a4122537f91aa15629bec58d0c014dee3b8872706bd4de61f0889100c14dde35d87290f414dd621784310ee118ce336863287d71af41f591be9073236c41c534f8d764d3a9b9c3df25154dc639192a3087a1dd29b7c0eb26db0514090536b8e464bf29b4c26f0ce14a563c69294a6cf0e1c1c153658d320e02282c505118a235a9b1c2570fdd4d861598366a6bf023405a51c78d62471a945d28b23314d764a488d523313fee7fd84fb22754d6e35b878e8f1b23543f0878ca6b30f7c29b84c90e3a13829abc7d910054d5606e935382224d4640c87dea69f1ca48df51db8e8201cc2a5877923b61dd29a6c58d0f494d2e35f87a0a693023405753478d221e829a2c73d0f814d0e2228916a39b47342eb53418c424cfe270933d918223da99dc6b50f1d4ce635f85830f4124b624f892ca5bb1ad496e9337a44a1e3a99ac0d101654cce45788d8a6631afc3d152ff8fca175297ec6bf0b1e1e8296ec4cd25ab11142ac52a98afa15ca951c7230ee54a862238558a517138445e88d6a50700a4090527781d60482902c52b0a52134c09051ed8b5647762678572a3b71c9433851c787be1882456c8ad118a14128dac2751219) (q (ReplayFast.packedGroup 6 0x4914aa5554d889e15f42bb554b82f655241c252458e224912aa4c6a104fe0a0449a55478752463a310c3df0c41551639a8872aa87113c2b9554184d608c2a9fc027045954f639984cd234554ee26695329267183c49955398286048aa9bc7110ac615bc8ca8384aa6b48942af55338f1e54c691292a0aa5f234c950552d85621cec41a552b804e0912a94c5b70f914ce639187cb2671549e82a83b9207949162bd8455248954962678528a3c31ccc8f055238ade49faa90c7432849547e24e951d8cb21b82454c8a90f1d50963c59424aa374a644a88872aa33113c91e55178b56057aa8ac39b10e54aa62d592a8aa2721cc3408364aa230b2c1be4837921a20da9e7d47705624f3aa87d3ab07da0f2429453ad8e821dc4334866d0eea09bc30a87c50ef64c24193830712120b949d68638aa1b4b5c46c46218c42117ca85c8a511ed46e61fa8437237154262d687c0aa0f09b41185505886e0fd2a81c39704f251f2a80c3fb2476169c4a688af092d53fe95088db12821e4aa7ec7870e9253ee1618712a9f309e41b254f7840e0912a7ac14f29e7035c0fe54f1a33621caa77c6bd08fe121c8df80d50cde19b403c54ed8cb61882906c74306aa4832a00c1711207133c9dc486f8f16500218ec643046e240c437831ca9d7539c0a38123242e143c1988756a9d3048c1d68124a9cf03b407787578ec61d5c38954e5852a08e2a71c2dd043d538609294df81de03b438954dd87fa536e44e880aa9ab008ca5fc0cf037e02baa50c1470a2e048aa4ac4dd27d70374080537b8d161a5c2414489a7d619c223ec4890d221202235c47d08d61a8a419c0c9106612ba973c2c7059a0d7a862c2d104fe0e0a62ac63f0475296631f823b08062274428446f8c4e11bc1f749af85ea042248ac89d1041217e36c87c8855b1fb442f82ac8cbb0e741ca839918a912b69d48915095a197484289af054243c41de91430e7a29641d692b32189460e2e9918294b329645308a55094a0fec8bd842d22d520eea5f883a935f12b432e908503de07b42e592e7098612ec15082a9054e0efc4d752e7a10a43168bd85d3218a460a94fc3e111221ffa862c9a70ede43c232ec4ad122a4ea415090c50cba4a7c83b84a50b9a41ec2e58411179a41bc2808551028e3f5294fc65d218a0a9c15582a1095a172c26184bb01a2035422b94da8cbb0efc0f690c5054e0aac15482a1095a24549d485cb0e7a1f149bd83ad0cba130c4d784ba8cbb173c2e881ed054e0aac15482a129be44548b981510ede4f3432e50c5854e0aac15482a1095a24549d4807500ee4a7c97381ed077a17442e794df226a44548b9843d26f60eb4125865d92121974862537b94aa166c52c52e7a0ee47dc2e6843d20f54a7e94f82a10e7a10ec21c87c514aa0eb43bc92b3887610e403b807526f54a7e21d843900ee01d415089150b36296439e87c5075a4dec3bc518b88ea1312792c0d509853c4e03b80730aa100460868011047126a686480fe895b24549d489a90e7a1f142568071019e104478984a51e4a40461508a549e4b24544d4873d0f8a12b406793a900e2104478984a9094a034c05b81bb202240c479282a71eda020ca509462a0231cf43e281c1122a26a425680cf275201c42088f1300da0a842e5855123153c4e8bd8f6322c60a8424a8bcd0a0229540e09008895b1cf43e086970f8a26a448a85cb2022053c0fe81bb0382071494f84ad1ec63c4c81680832012067c0cd8f1d1f6604b4959859b0b2e522a959c0b90156200c95f82a7013512b694f84a5095a12a4789819f03423d5495994891dcd4acea31808310064afc04e8f069e2715dc1508f12a53f45ec8188f6d094a12b425494630106200c95f809d1e4a067c8c350119352245480882a1253d40464d4873d0f821a5c3e2891505420a9c7898a31037640442bd529fa2f6460c2528bcd0a6e2f2a94bc431082140469d4870509aa1f1420981c5038240448c591732012458c7b184f9092a2f328c5c4a50b9a2f348c59164a02345ec8c1916b2022129427d8bcca3b71a2c34b8484a317140480550c99122205a4d4d3ed0b964a7c48a81bb054226a49a24f139e2616542cd8bce9e272fb42cb8bcc9353172c25d80d7098610cc4d48697219211d42bb8f12a19326a434b868b090e1614789d125054e2c142ca8b0693531a5c345819d25cd24562e587470f8a24544d4929f01ae0704261842d252d26a648a82a7054249d434b87470f8a26948bd8b010b2e28c458381bb2479269615382a129a9245615382ab05520a849d48f13122a26940f694df04ce09bc13590c90cba269e8bd86df2315197602185d122fa428c1008b0d0066197432d92b2934b0a9c15094dc922b3c4c15093a9292a245483b908523ee12942e689a5135241ec21e876f23b601e248acf13054e0aac15482a124ea1a543a387c5275207b4a6f891522f6449425284a90956269c8c9918703523c9248ac74709da1e1c2e885cf222a45cc0a88914a92b3c4c15382a124ea1a543a387c509da4ea43c3806d29ba07b4a6f94d522f644542e79173122b53848518a31075a092c1af90c50ece0b5c17982e504021c4c48a8fb30a1e20eca4a9008a9c31d1c3c38909075a0c7c52a87670b2e1c4c2678a5aa9bf0efc87285d121e1537683b94d5894a2c02789c2a705560a843a385cb0976) (ReplayFast.packedGroup 6 0x5274ae6563d865658ee133835ea86306dca185639837a07f2b1bc07d017202aab1ad4df024558ce217840aac63072cb04562f8a020ff2194c329063e1c4ab16c26d23f158ae3a487c4ac53003c04e54cf808a533a17bc727058a144a00dc20b05a9006600c801b00f10b9e17b82e70e25589e20c848b095d586e0e7961aa9634afca58562580da01bc18f82e506bd55ae21c956a8c8b249447e8644ac4711ec1f65621887617cc262561f85ce08b217cc10905d20be4389561d826a528a045c08901161a8ab0dc5152c11586621c81470a2a1542b0bc62d07dd585624880aaa94f10dca535613852a02a2b08c2652ac9583e24680aaac1b01bc03b80a5004a0fb23f8c0310fe1582e0188139084a1fc2b04c1472861581e1ca8922ac0b0f341f95603839e50c2b00c4fb021d57fe06f82dd01f957f6144809eabf718ac90d55f9828e145409155f7805608b2966c12f01c24b0c086453f81fe4b3429f55f58a3a03bc09155f381d6485aaf8c411082601c4af7c0250161475e03891d6a92f04b4a4b4003913249f400183fca43307c490c80fea71f10ac9c755ed806a108493e54a588665292af5c083015157a61df8e42abcf35fc2e98d80abcb39f42e98e7aabc73ae42e78ec4abc3023491f55df9bd6174c6f455dd86aa559aaedc0490096520aa97c4cb2a5d2a26aed8a9d07262a22aedc397073629e2aecc04901d648fc0b18120abaf02ec6cd55d58dbe380aae9cda702723812ae8c89307fd573e09695cd81ba0432adec7fb03da1fbaaddd5bb1d1e107c75552dfab7a4b7c71355cb827a04d46dc55c986560922ae3c0c12b8b01fc04d55c3819602f46cd55c18be6462aadfce5f0ba6398aadec25d04ae384aaddc42708463a1aadad5b50fd556e606080c91afd56de3f787eb0ff652c640794b0ab6b203c08155b388f60fcaad8c2f52acd56be75585d31d713646021803f1b2156b604280b0ab5709841298e3ca5c310bc9704e09ab52381470485cd1c0556a6ad48ea10b9e3aa2ad4c5d30ba23adaad3cdb90ba636daad2c81f021d568e06f92caab43243443b836aab3f1b7c752559d818201fc04d87f98ff207c2ab3c6150c36559aacdd1d110c1391e7238e4508ba35caaccc61f1bfd565e097810eab2b01140208dceab271c0c38686170c32103429755919c0e563e75285d31d695636343855eab17185430d826d04594d0635883df2681562674884dd1d75561e6ff84dd1c0956162ca84cd0ab5560e30a861907e1560646f87eca5c3185c30c8511081d190e39c83990c8608dc970557f9d763abc2e98e0eaafb11b421983eeaaf710cc06a8471098955e64a491ad06cd55d670383bf1c95462e06a918aaadf091c19f52bd8e061bf421d92bca6eb1c0c37e9374aadb10bc3b841798b4e2ada0bac17902ea48faab3c26b045934be3d58ced1a5d3cee6fb8df305ba369a795ce0f077e39426d2ce991d6e13ec6ea4da384de0d7a4e1c6150c2e01d4039867092ab1ca43d4464f82de05ac01640538082014c798464d828e145c09240538c9e1c9c0218f4300a60cac7a4864f008a3d7c9108f2b0c9a3d948ce87250ec63d7490d89c31edd19369108f2b00863d0c029832b1e92193c4aa84dd0c9a3d724aac0431e8626ec16e8f3b0e4a486a326c64f008a46747af40538c9e01147af8053233a3d72029d5671e5636940228f5f0c9a145c7b285231eda13b432780431e8613744aa8053137655b46d1861d24363cec30f82dd1ede1d947a4556d8092173c2e68f391ec6050c06b807923fa09947a482dd1e75014e26e8f6d09da0024003804f00a60b5c0808813102e223446883e10a7e115c2e585cf0b9a3ce47b1956b81ae12f2ab3c64f2ac71c9c9104f5b87920fc26d2c0451ebe193428b8f650a463db4276864f00863d0c2038431085a10ac8f48f6f1ec63d7479d85cd0c3e368c26e8f2b1ed648840cd872d0c1228526d1c009009e014c29f83e5111a2332326c64f00863d0c0228f5f0a423dbc6d18f651b4a01d403b8125004e038c32682489b4b368c7b280451ebe010c7a185211ede3694ab781249b4b193c0228f5f0052009c071840f0c9b3cac0228f5f00863d0c32686f90e4e467439295631eba3cec26e861f13fd368e0228f5f00863d0c2908f6f0c9e051c09280e30e4e46743b387251e563d747a4921b13873cec16e861f1385193e0218f43008a3d7c6d28da31eb6051c28b842f2ace049401494df0c9e103aab3c049066e0ccc19587730c964c927add56b1e72010c7a180451ebe55b4ab380431e8601147af8da51b463d6c014802701da0924abb8077081d3d6e0a180431e8601147af8da51b46049409095770382083c7ad824904ce0ee47a4556d808655b47a1556b808a3d7c6d28da32aea55dcab580451ebe010cab38f42aaef147c2938712aaeb010c7a19575008a3d7c199820f2ace0922abac2672ae70efc7a45571905a203c07e556b80863d0c0228f5f2ada1484ab5956f828a1de2ab6c33706561dd2ab5c1250a42009c3bc956984ce0922ab3c64b0c9e1dc2910c141244155961038228aac708b490d826d0ca50df6168827f06f9558632b93810ca1557e31c826d237d557625484a517754f760bf93dcaab73c141449098aab31d543b08712aaaf05c42c2927eaaab033c9a4555394aa167c52e55518092011c0f4554f82f6)))) (q (q (ReplayFast.packedGroup 6 0x12dc1f8575d886e0fb266bc6ab0d4e335abadc02903015d660798180aeaf110c232575581d65a0aba9cc7b05422e92ba8d75115e55526aa49245070546ce2ba85770e221a841c1472d8e5a46caba8c2a714915d3e1c286990d421f24382857aae931c741ef97492e9b132c222855eae9720d44785749aa1a1892ba3c3d108155d16345869708fd5d0e1e583f2ae8310d41f8573f91b246628d9c6bd237e46cc31a573d95ea0a9c525571dae265c741f6573b876e0dfab9cc6350c6e10ac1e486bd07d95c7eb93971f17115cde1538b8aae6b109ca5e573382960422b98c04d081200b2b97c267048d5cb634b857aae57051c0915729854e5c7ab93c2a72e4b0a6c60d57238996157ab90c3d309b149be93786a10aed5c7e1508b12ae3b5c4c03b8437045218d2b8dd5110d32463ab8cc02509b15c460b29710ae2f05ec2d79715aa9249141c251b3844e46cab89c6392abe08a257bc7cf15ed5c4616583a707095c3e1cd9544a6ff478426685a326fe2522b86c0e302455c2e39a919b23a221cc340928cae134bec49b91d123361c5c357938d06d21bbc3408872ae0f113c2bb52478e220b24923857aae0b16bcb81c5812e035bec32796ff8aea15dc26b96fd88aa00b2b7dc4d508a615cab73c02b07a25b9a8f2c4b923c956863c195a0adf31f3cb7bc73d0f855bd63c7893723a20e5c39a928d0d024e5ab70c9370d025b82218c43108155bce2c093bea553133c95449318f4e1a4449856f182ce15ea9cbd39710e55bbea659293124553e615994f88c8b183c32254ef8e4a53baa61c43529854fe63c593f8a86b1e2ca1a56e58d525b92459c0c51165150609c854085f3052417c4003808a000a90cc135243153fe2cb94fe94b3107452c53bb8b3a4eea990c78b26414c960269324a4531cd491442f78f160bdaa3ac0e128e94b0e07092c2acb3095cb2c56ed825e07c2a80c6d32a010c7639c831caa47158ca91547f8cfa51fa945c4cb25154dce38e9372adcf1b64b7355458d8e5512b67c41b2d9d4aee02492baabff04dcaff560f817e583aafec0c32bf9585605f9614ac0304ccb00559d825e5672b75c13501fd522605c9488a92b04cca4a4c5584ae3152a71c25b29c5081630982048feb184c3fa47f38c261fca1e3c611078d5b5e0a396d6ad8b10c4b62422d84da08b2237c43b08dd191e2188646ad470e34b51569187125a42a59c26d2965587e135961eac331784b0c5617886e585ab27c2692c9d588e21a9622aad717ecab5545b84a2516a4d7c149135d53261aa94c892671b3c499549f885a527aa2ec14528b94f9635493e4a8171aa4a054921825a248248fc731123d242e1e6890a8b131f442c44053807e014a7adc42b1eb556b606695acadd310d4ac1485f8e8a217aa8dc42d079d4cb6103932ca43b10ac90e520180764802914c3a12a3648a2b73c7452ac15abe16496aeadcb4e5caa2453f827214fab71d29912861e420f9c1f503e601e2b70d1d106c95b7e22785850aed5b762d2855c8ce719cc33d947c8e9b1d3432b56db8306062c06c56d987de009405256d78a320492434c92510d20c62b3dc3ed2cf60fc2b6ac42501961f7ab69c42d08215b460e59348ad9f13d424583fcad9b1d2c32a56cb80ee01d4122802702495b2602081330fdd4fde11493f704555b1e12b861f044308041104243809600b41218120ad8b192c20656c383a64d22b60c5470a5551ce21b9472845b18b411656bf827e1fbab5ec03511161fbc00483e08faf20ac00587d6ad7701b426156b9852257aab5bc7410a6559fe06a967ead6b024404786a2ad67115cb2346478c8e1032b58c4712c8d46868d08246ad5f0b1c01656ad805608aab55c3c929495aa606884bcad4f05f401656a58d6a111422f52bb82864aea9dbc78b276d5a8e2c78476ad4305b40b4923ead3f110c22f45898e461622b4ec52b0e8224a4294569b8c32185c38687030a525a66216840cad2f02ec402839d015946f6a3180e123795a561d39402ad27183c36287e892ab1aec4aa5691a4221cac34987a8ad1f25443d9568d8aee15e426785c6a7874f0c24244818902121435e8f5aa9db1a9ca765603abea580c2bc568b899e16dc2b9554b8e2254dcaa551dd8b724772b44c5bb0f895a1e0ad88231019527606e949cad0b107c1e2848b2c5d52e609694b8ac4f148c09148b3ac4e122c4595683828a0c9c0905681a57e22d2b3fc471014952f6ac0866281e703cca5e567d80fa59f2b2cc2952cb159f605c809cacf71af431a5679878a590ab3bc48b2c8559d61008238ace700d420f927ca8eb020c05d812f28ea522c2cb92c2ace310bc03c560f8106583ab37c75b0ece4852b36c45711691fe63fc809cacd70764a425669838e5212b33d27d119a150ab32c89d00c1598e0149661886611c41f6565f88ae0272b2ed27d106207c2b2dc457097559460149650acb318fc11f56578ebe1d4ca6f532b885e053c288932aacab1fec04e845707d9594e03f80c51a0258a2b28c5170815526e48a8400a37b46f408645418a82526c464564f8c960922ab8d57103e15936216840aac9710dc1f856498862103ab23c3c908560fb2b22c4350aa158a6062845d013922d603f809c916722d44598883257e58a4b21c41907f94b0e09792c3021d59061378078ac7f053c06781fcab9b154c2e0549d825a) (ReplayFast.packedGroup 6 0x5a8c61b58b99a2a166468d58b78b0e617ac5acd5b0b323532c59c3c907dd62c636386e0b15f1aac5a653fb8b324feac56c89d07fd62ae34b8486b1531e0c36a827b12191cae39587a48aaf1bc42ab98a78f0609e4356890cb14b1acc622589d8b3e499aa89d35d0f694f16c4e85a52a2524c62bf893082034f1408058a38b324b5241dc2011076088ac50d3771889627e22e87f8b13b1b4c2d287b4a68f15d42bb86ff268d626e36985a70f695bd615c83a12de962663488576b12f1604c2f58958d8e624e3698aba8577184c15d8834b123028c2288484b11f05040925857b0ae600ac46c673272d51ae26586748e971d2cc43487590ea1e82094c0ed025121c643883648ceb51ac33a867d272d622e37f86910af1477615c91dcb1131aa43c753b18d7e4ec29ecc60d27b24bea0bec2d302fa0dfac43d1bf2c8e4e4243ac6ff0ae50c6611b887510d60c62c42c4cb099234a29cec4430dc24e7424b5883828a0492c39c43b09795b9636396e4ab1b09ecc3955258b6e54921b6d58d06d9620695f80a0a3bb09e4a20929306c9160e227858323b951ae3be8925124e252449e946ab0ff1cac1c4886ea3c31b1c8f053f58f021eb44a593f5129161f6900833eb0f723d4171582b8d7e60aaacdc2b304f208741b5959b05c551f61d186d504f651f223bc38d08ed61e649388d70ab161de8e888f0af3f16ecbcf58758e560e343d158738dae110c3f4584fb09e5102bd0c4472f4161c62e087c4aa871614aa1586f8e220b3c229857ab0db24f445e84e4a8d751ac3c7586bab5a0792b7ed6fb2dfa15cac34c16f08aa15ea566c5a31599619e1be8246b0cb0acc9ec94cab0c74894a04443f87e610fac30c0cf015d5ae605e96b8859f0b34167585f82ce6142c2ed7432c0a15eac2dc0bb03e146961cb91a4b0b35a2c34b9802b01f603cc01837330af1a5cb8d585582f66142c29c7470e2561462dc815eb09f4a4c48c584d8da6607ac21c6b93085612e1758712b0930eb4bcf4913a35a5ef448958478ae606542bd487f90fe495ab8dc4cf0b6e15eaa12c2cb24d250fc1d48749284a5c6ac22c6a10af10c1601d80390609610e3698443290161068e894f8aa531d1ca94570d82825c32c1fc39d304d60f69ae87b0b0771d2c9fc5243a4864662c1cc8db233160debfb983596f660ce14d8c08b0633ef48c084dd22b560be260982d8b4a4bd2c15c5830f514fd649388d527e91bde3bf86f6adeb19ccb7a5829871649b2bffc783235a5ffa9d0c5a32741609e36a887282f305e456656e38daa5b8ac12c6c70d524e5aa78d4f1126d544e26092a08def51fc37b89272532252ca89547f8d0a51fa606cc0d194e0e745d856e38da62f42491d6e31245608e5738ad70b4a2adac10d11d220a13747d1581f8d6e4e5ab4ac1652d29607621b9582b03701f405c809eb03314b429584d10819605e84083bf21d96056ad681e0981b0e5c1ca8c0cb027068473b58118b76463ac07c7470b6e1f12c06c749075a5a22c05c593275160262de87c4b00f05942e0580582e24652c01c5b724e95d3e2dd83ab02f65d3ac00c7bd07095ffebde8924affb1d1c2de925eaff716ecb6fc1672dbd463e1d6918eaff310cc1fa57f7854e0a8458457f583be1ef40f051cd8b2e4734bf0544f81ba04b4a275351a6a2043abf9c14f03f90d4e161810706a60c02bf8c6d90ca15fbe21a83f4afdb23cc47557eb8e521aec31c57e98b7a1f22bf3c49f0b2e234c8cc57e595565f8e1d597ceafc3165c97a537389964dcabefc4432edd5f76031802cafb7113c24257d982920422bebc60f0d9e111c48657d5823a134c07a57d38e9e4c82be8c04d263e55dc07a57cf82ca500a25bc485096e121a977c77d07260ae497757cda3a25ef2be5d2472f931a6c389579d85721c64bce57c7874e5c5abe2c4292ccd5c96b928b88af871d0439382c526424d9a923c2c7248d5ed60b385810b5e5ed2be0c6cb29a12cce1538b32af7f5abc38957bd8d0a1bcc1b2579d89925e72bddc39514cd51be2a3874128dd08ce085823306855ee627b8926af6f187c1f157b583ee5ece0f1922103ca56b40d657b18e4a5c4a9b3c2c526cd50960be856f247e5092bd7c3df2d3d5eb63e7971eaf571084b3354d1854e2c4a458c0bf095e534445857a98e021c1c3bb57a7854e2d3abd2c5a125e95e8e949935aaf431b5c486579f82ce4a42bcec73b23195e6e11c884d909a207abcad795148d5e665c9829b16495e5e5b9829b17fd5e5614d8a62af2711142315791840e091ab79c3872de554963a39524af1f16040b89516af1b02acbc5d2c703e15e2641581f08ff301fc06087f8a0b30ee41df9058a89f513c086578781be03f2ab8c0df026a55c2bc2c031006a13a2bc1c2a72f030a8457d577f855e0e12bbec2cb0752509caa3577b8c1e1cdc41a52e9805200ac9745779893a117abbbc4a12d3d4cf699e8624a3b31e0c15c92e30e76476236dc3df0e3a183422286ab25ae228c48691c70db6117aa08c72728215dd63aa82f8aee72404499550baa1650ea442c8850b515dc60b385af0ae95dbe30786cf12195db62678712aed716aca9257698b66047c0f143e980560fa4b8942cf859e00b2bb3c6c92ecd5a8e35f96a2aecf128437057658b5e059caa657638db21d14329576181ca0422bafc43507d95c66b8c8180896f)) (q (ReplayFast.packedGroup 6 0x282c69c85a71a0d282e1c581710b2646cc2bf8a190b3a282c50695489433286450d95488f3f1e7c515cd65145a28acc02479f899e5e3c2c9955102f66154cc6859f1432286c6ad87410f3d66365eb954f85362d5a4f9d98b325a27ccaa7978f3319663e024804d0a65663657a955195c6167c55d554f93e664b457a93e395a2169c55d5271856219d24f9d92d2e4a662c0bd859327c65544aa789f30b3e49c450c53e3b3160e9c1c893e3126e466ccc69855331e6646635925b17e5663e39985a7304e2f5acc6d98b0b020e9ccc689490fc24f8acc6d98d0b3e318c92d8bd6b31b302492d8c72a6af4d5c05553e38f221e4c38c93e2b31764b4657998b194a167c646598bb25a32bc64685a71532625c64d592db25a5e541d59987976a0a6c59f596782ce48f23cfd549248a1e7cbe4592db25a659ccc381712e3566262e69054b30f2aeccc3859324e22b8acc3c59b15a1659e54c992d8b26659c39e992cb2cf164cba787ab0e0a133c3e28c9b191a166cbd68ca4ae9f05ecba787070e22659abc6c07d2f1966161de90fcb3070c4c11e53e781c64f9ab38c04d2ce1660611b922d11fa46b4975571bae361a5ca94597f839a57ca7cfd1011f3e137488b597d929246b4cbdc39729f162b6c56806090d30ac4390834710d165e636a9222b2ef10b4207522d8e6e48b2bdfc7270f121a6c22a97beaf931e24be4857aaf971c9c3c484cf0b6e1d1cbe5971ab2eb132439986f6b2e71cc43da59718b0e1cae1c6872ab2df161c9a343198e720c628d7d4f9235e626a9d2c4cb27495f360518486a4a31e0c3c7893f126e5f34ca2518d8c1a1abc92892fa8de71bc437286eb0de64632b10c0d52c415e4e35a9792b2a7654c49b547b84f20e5c911d22332de1ba4a3d596f90e61b8c911596d87425512ca4c8db129e237494c9948b2d709b411542d185a209fc1c2522d8d9e48b2b6ec4472db965a61348338b11b021c016576d8f125db2b70c6f50dda1b9c1cb8673311a5b843c758db82ca4d9a67bcced19ed44b62e8912c8e8b1d1436c97f131b6194acb3d72d0f91659684087bd20f956363c1958cb2c3658423f59638d5e64d2cb0c1a909056556caa91c6b2bf1a8423f595d8b0247b2cadc1b92aa965661cb9396b2af2fb42d38bceb2ab4b4c92a584d87366132ca9d19b24b56546061828ab29f032c06385d8a74749ac9d1540582a65012ca6c581308b05c4c229366b2971b1c36a8be691db0e6c4765949872e519aca3c6d5073a1ecaa2ac4930f6546ae29b9454850f1a1c143519fa33e236c8d554678f661ec43409466846708cc284594584f65e82ca1c07503f964ee264993ab283132c1ef84e8b27f1694933593da5322544933593b8a6e1382a0fc77f0da6110c4868877129a507c1b25939888a132c35883df0efe1834c90919926e6236446b92d71146243445e91c708ca117c36684e904ba109c06281390cc9542e1ef950b280d5c261cb9708aeef1a9c1ef977724a94b6e35383df088a466425492daa7431ccc9d059378d8e1ecac9ac4cb2a6564ce252879712724702bbbd2392eed64c615c93e0b0c7618c3cb58c58cb66312c97c4cb0b2e54cabb9d77311b164b6c9687c8adeb1cd4b7a592d82ce5cb2c95c6a90f2d4896ba6922524a964a61cb8873324f124ca0c5917888e645ac92c3ab0b6a1f12ac0c5b5321d0a1e14384648ccb560433259238e464e0ac90d1992a1a501ac8fc42f081d647635a86ed0dc64cdc96a56b5ad6a5d62c8dc08d0301590621d9640b2331f44c6b59178da64dfac8ac49f0b364702c89c49f0b36115c2e5853722fe45d48eb98e2b22316743999278b21f0eb4b155543899e16e4aa1590d85621c84492535da6ba1ecac85c7b30f1a2522a8ac7352a29642621d9368b17b1f843c94cab8f9e151cc5e4bb397660a8465559078dce1e3ac82c7cb0959640e1068244903b1cf43e44011903a212c008590180fa02a2c7fc12702421d04a6f58fd8e461e82b76c7670a1e1c4a963c0bb2dda4b1caf550db877a436a080c13901be0402c7dd1c707be542ac02d8cf0b0e6012c7cc7dd10520562c7bc4cd0b424a82c7ac8eb0ba963ce68095c6a5bb168496e58f181ba1fc2bd1d7a325c563be222890ca5df133497758ed90ba5844329483b84a220eabdbc4232f6d0fa635e83e8aa7b1664a9e57718b025dc2c4dc7333135501e38e9406b0131d1cc04546f8b5651ba8e3c71d238d335e3548cd68c471acc31148758f9a21d2b0fc20b2c3d633e2c3838b02e20e0c38098cf125d4eb639293acab43110cad052e58d66188c10e92e4b1d704d43f858e997ea305c1fd8bd8ad3f1ac4b4f431985720c6497548758b5a15fcc7487a110ea1be434b9508b1d316b434586912a121c142b94689a7c21a22c73c6970ae563962c681670b5e4d1ac71c4390979638634587a2afe31d14bf858df8b5a550ac6ec3af0f89632e03a98cab1b74cb4b9c55a18d925682c6ac38d31a963663e698d78b1a4ddac6ac58d0e554e269c48464ad170f3cb4558d3873e298ac68d8030d2e161cb45569f87be127cb4f58cf8d221ea2c66c8f3318d632e03684beb19323a42ea5293a5264baac63c6c9094a1b82c62c6c50dc1630e3c387470e2614cc904814729be0482c60c3d70cb24d3aa46c12d01ba5232c5fc27b06c962f630487470a5610b4c0c58bb998e) (q (ReplayFast.packedGroup 6 0x1074ce159db81aa00dc74499cb33ca106c74781451d0a09bc8fc5435808667dcce48e309d1b37fc09a8de70062031c3f788051d1a365caf58291052638c473c832533913a360188dff026a031c3f7882f006e03dc386870f0c3618640238085005a03d4b358e8d03e2173cd0042ad81ee00c4386870f0c361864cfe8e31008667fc12999eb1bfe04d41de8e79055a0a446cb8047341e50d401b80cd010a00b4ced80aea86b683ccf599fd1c62094c02199ef006235eca3c9434b41f67f47188031008667fc12999eb1bfe04d41de8e79055a0a446cb9a0d83a24d7ad00ce890eda3a42156ce87340267bc3f78805055a51e472b8d7b0d361a34cb0819128e2379caf58d96b403680474859eb876e67fc95f99eb28f257146f39a0b83123a2aa3cc6150c360a24a3c5a05ad922012cf3c0df33cd680e0ca8e8ab3fb099c92753258612573a1dbc81b076e67f4ce443b7903600c47188043076e37340969a03340a1fac99299ff81963a1a992c3b71b9a0374992881b087210b4d058e8898ab315431f801508014c961db8dcd10360374381870f0e12185c37e99ff1d12564c9929a0bac023a12cffc3b71b9a206c0a8892109da67fc7469a098bc21542d02cdcd0c2e186420a99e50ede3a3c20e8e85081e67d62768920b3cb1054381870f0e12185c37e8e890836564ccf259efb4123a1ab2cc0b932010eded028e79076e02dc06180c7017a35ec6ff8d97010a070405743b79c62681473c81452cb200c434a99f51d1e67bccfc8135027237fc74481c10eda049c1db851524e9682621295bb0ede3a22d03c39b174568161de8dff1cae06847455a018dbe1dac74759fb837e07f2b2cce3110920c24cfd83272cb267d47478257340208e410095dd1c39680673c87030d2a1f241ce971eacb30c9c73c83091092680409a81391bfe3a2499581c32bf23a1401096590ede3a3ab2cd65930c2365ad00c3271cf20c2442480310c2a186cd009a03340a0804a3cd4791c396816a728d9703b202cad01c25733ea3a3ad00c253016e0c9c73c8309008621243f599ef1d1e57743b78e1d1d12080421294e51d0e03446cb59fb8612206ccfd59ff89da185c30c84f90a023a24c8f8e84b3fb0cac18499fbab9e3732cfcc04304ae1faacfbc043008238c41958dccb3eb1dac74859f38f4267c60d087a2b3df1054ce5841d33db669c742532981ba4ca2cf5cd7b33d3067472b59e7826a03f2cf2d3251d0957960b1923e972b0e6c5ca51b38b3e46ca6fed5e51bf9678e38b97a2811b5af43fd40398072186c30c808d01ca00b2cf0c2b933bf09e443859dd97725e8c58959db83ae03d2cecc6170c3609a41244dd79b8e375c31f8dceb3af16cc9f359d580ea01dc1af5461a8c210a42138ea0a8c3518475c557d8c2a1864abe59d38c2a18642c283f2b3a3115c1f959bbb3763b2ace7c61b0c2a08aace6c2f12acd672e21184291d115bfe0a496feb393185c30d9568b38f185c30c840cb38b185c30c969932c1670e2068e84b3833a1430f8e1eb37f185430d9478b37b35ec6c084dd1ad166ee71f863f1d39561eac38da6ab333b2c748861f1c513586acc8e0a982735841508c12b04f3584c138c4cb33f1a74387999eb213185430b9908b37307148f558778c2a185c9b446238c4661dca7c59b79c4235bc22e8e1cb36b0d541c759b39aee395c22e8e5eab1356246e057dd9ada0a246f9406b8c36186403597dcb3630a446fa4ddf9bbe0efc6ed4d6b9bba0a246b559af814a06cacd6c269048d66ae037807303f966a671282891b05669e30b86190a2e103acd2ce130c3e38c2cd1d6a1070966862199582b33f5a841c15599ab3237cacced5bf1bf55f3634d868d2f99666e136803b333310f424458558c361864c2a53838d1a1bf49c1599785660b7accac2b31069664eb9282a716fd662e71482891b1164b6134924eb1e71c0c386870f0e121bf40e081bb2645633630a8617319301c40378670b0cf12a45bf58558c9e4a12af4d5e91bf5567eacf8ebeabab57547054beb85422faac13c21d17115f5630a861b32d55f4e712861f1d155cc634d86150d1a186421995e1890a0fcaa1acdff1af6379c060813531e54aae07595e0a4c31dd4915c43d0ce1428e21c84c290df151ca1b43058e4e0c1443747e38b621f12298c4392555101e354924a86ef42048bc85d1230d05ce0b98981074e1f8c08f82cb0a62099c3a7928902ca0b441c283772fa60a0437f87610ece14bcb9884072faa07cc0d3817696c742048c085d322f105ce4c0874f05960e9c94487e3023e4984915943502e61bfc3b3852e93632d8c1538d24932f428c1448f1c82ef05dc8a0437785a2091a0bbc3bd210105ce0b98177130214c41d387e304ce0ddc13f973130cd26064c0829b054e26c24c0c9810542265ab7fc2f306bd46ee16791baa2cf1cf43e795089ecf45d47b3848d22cd5ade1fd9168a2d73d8c24a91629edb45ec8b5848d1ed959460268049099e5adab16c747099e663aaa8d8c911aa1f8496a86e72675540603480650aa14d2e2219500a3671abc943865b319a2532516c723269528aeb7d91d32dfd00ee01d962c943710bcb28864c9433099c1224a0d941a16742d18d40941b34cc2cc8d2a941709d435b839d0daa1dfc222890f127e24dc486919b13e71bacc13479fb25a662c4f9879f1456) (ReplayFast.packedGroup 6 0x3d6c0428111014e55f475580c92b5e04f4a308e9b008a37546c3802f2cb9375608880a71b6f185430c95b29b53037c3f84da19b6e063c6f44d9f9cae04426cec0850222029cabe80c12bbe3a4c03f802f0c2a1864a6787fb2bc1366630a86170ce1363e13792809ae735bcad88d72814f044430a86192c96029a697c3bf1c91029e08899a1014d178e09e812f1ba1029e04281112b1e51846ea99cf0bc634bc6d080a71b3a363c6cc813d0066097403088b91b36185430c83f308ae12d636f84b4814f0214088803d0c2a1a3430d8619014e04f4ae5812f1ba2038c024802d31220fca053cda1010a04446ea99cf0bc634bca30958f1b3e09840888dd5339e029c01f80852b1e5972053c033014e36a40c58ddc9b4302142f18d2f02223754ce794612b1e368475c8e27007e04f401981f1105e36543f74e1f808a010c7194df58042046405745e3ab5a178a6f9ce8f1d2d178e2f181109bcf3a1c0884dd580ee560a6ccc0451cae36626e7c13b1c9136a6019802f1add367e01f80850222185c0f8882b1062200490e8d9524fa00cc710960f1c3d3656127924f25bd34be06495d6814f00c40198da8810b044404280a71a5e36522f1d9a10bc53656ac18d95032e5cc26cac03d2b065cc472d94849a5f02146f385f7022255f4b7480a71be606240cf819b1b9e560c03a80770856518406787030d2a1c340fe81c5037e071caca852f0f923694927971f1c6238ec6978ea91d6e37547628e811b7a095c18a802f018a04e49aa40a7810a029c6cf81a11b2937cec0e8110810b029c08886150c323634b2599a11c16559c6f9825d0066011c01e86170c36380c21395d52dd23814ae180cb2bfa20fcb648dc501c648fc04297dd1bea099cae44df59bea516c16b9220abfb00e46ed87fb1c0e185430c95b307e635b422b807f2bf95786b2f83f2abab380cad68d6d018a369c70584272ace37cc12e8033008e00f4aea97dd133257849558dc5025a185430c99d1232557864cc8d6d1b4e376cae287fb0fde04e4b748e04ab871c0c37e85350eed559ecdf9566a40709bc9014e8d85f6562a72dc61b0c32011c0428e5a9bcf0444b748de69cb700b4386870f037e06e407a4de7822260749894dcfb3a64a12053c1110c2a185c30c8e5b243a3a34ac1964b2dd210cc6f38dcf014e17ac98940a78222560c2198617243a379c6e786190c2a592c03a807100d25ba41f980a70222578401e87030dfa1ddc381870d0e1e1c2437e91eb2b86070c99180f5014648faaf2c5e52fe5570e74581fc9d33167cc114e8d8c2e4874700848d1d31396e08886151d1a396c7ad8e009cb70444cd08e5a9d170584af24e5b8222185430c964b1cae3a2c0ce8e5a9d17395c74d8e871d26109c05f8e8a9d2718547ad8e929d1b04447468e993342570caf0c1970336178aae1d81d33423aac20e8db700623aac01f80a72b860984b748ea102721fbc3fd86150c320fcc752845708f659f46bf5567add2523e38186fd0eed50d609698f09013213c404543188365afa74cd9a11c053a4619599c89d1b044420c8e8d1c0e607424e80bf0c2a18641f9845708f635b403e809d0ffe22e4aea84b09d1b3a340884e8f9d6a13ec6e944e9899213a2746c49d083202fc30a86191d120fcc745c5e3031206840cd96e90c2a186422b95832c9601dc74594891ad13a2e018803f0c2a186c1158de31aee398c7378e190106027409c825d1a013a260cf819d1ccd178e34d86150d1a1864af045c98e061c343de85c50b92178c2974e878c2a18641f94e858f7a171273ccecb0dbe3aba697cd811afe36142e68d2e9caf18547ad4e459d7a3a5c2808dd29c635c7c381870d0c2e48742998ced19d733ac6974dcf9d52123474c4da59b4a38c427a84f91b9d38c674a85011ba138760a194309bff012407580369bcf124424a8e929b9b523c04d4db5885e669a6cbc10f104235ee4688542881f030496143b78e061c34024804d0a5d0c0621c8550822304447454039808e00e2156c6170c3265da088c1111b6a069c72b411182220ab412f8e44822335ec1568e45026e0c046e680dd076e03f4cff8110876f0ab472286150c360b5c747411181ba010474382ad1c8a04dc01886170c322034409881924fa1054add84191d0a103c276811106120c4ccec8e3086030ab47228d9710260c0470e95ff076e379a01bc61b0c3200dcc464301855a391409b8d97102603dc38786fd2ace0b5c18080fd01be680c6f34d979af667fc6bd8e871b2e0ab47228137006249f40218e311bfe01dc9274dff806235ec7438d97055a391409b927d008a671c7424d97882a109420c99ed1d1135ee1568e45026e03dc38786fd1d1a379c06f8d7b05ae0c0c07e880d100237fc6cb86152d7248047184dff855a03dc38786fd1af60c0c72286150c3603441df83b91bfe3a4473c81c50bfe07f4039822a9af70ab47228d7b077e37fa6bdd5671c3a3a346f380df055a391409b943501fa204c3fe99e91af60a24a3c55678c2a186c117547980fe030c04d5435855a391430a861b1d1f0b741178e1c9d1b3a34d058dfe9d1b0ab41df8e44855b0ab41dbda031cad0ab61db92bf1bce0ab46bd80c328f25712156cde701be50d415683b7101e67a46ff813501fa0b5cab38e1d33863a3412e99091d1d670e15686170c321054ced876f1d1e))))) (q (q (q (ReplayFast.packedGroup 6 0xeacba753c98d8e5f021a9c72706a54ede39393c8a75b1c9c9db53798e4e53f217fc72705fd4db62db962ca6ab1c9ca5946fb8df61bf437f86f905f14b3e3c393aca46b1df49ec51b38e3251aa8d1c71f2b35248e38d8922a29f1e04bd046db8f021b6a7b3c39b2e153a3e1e4964c94b3095c52c4a1f8b32468a4bfd6150ba25e2a4bec0dd01f925ee22e96bd0ff60274002800f26f125e61e6964a92ef1c9cafd497586564db2053c0c9014d25b622e95bc92d704b406e85012b9256924b3c5cd259d259682983bb21a1258e3f091ad0566532c33d836492c3654c99d495f93021a74cd1495d8e4648d23d4c7230f5121161c5895487df25fc4ae8975003e01a44b38977108a25941f7849f12d60f7c8a7484592ba25dc4b38975108a257c4be86af12f646cc4bc896112da3a3c4b54961889e0134025801f00ce01a4b6684890d1651624afc845003e01a422786bf28b125764b3895d12ea21144b2844f0d7a5f6cb46895f094a25ea4afc191221d25764ba859f12ba54344228f670b8e257c38d92ff0a6a287a4aec9672d02543430a8975108a167c4b1896b0e323d9c4ae85c70d6e4d5472b8960ad03259c4ba88450b3e3d9c2e384cf30895436a86933312f954364ba884512ce167c4be950d0b8e3d9aa86d377009a012426787410a5e1da4a864a1f809a01242678a1eaa1b1ca400e801f00ce01a49a782292cf54cce35d8476943f1d0429749f5a6ee1da49a748458b8a21144fa4a1380ca018c0fe4845908a3d9c4b349f58b8a287c50989f50b2e3d9e02680471ecd24b68cc950d238d20569a19333125909fe4c0827f2d4d0cc619887128403080440a43038e4e0c0ab2fc51527a159063b0875529bd57f60a295f529560484093852529bd57be01e8d7908ba39eaaf0c9812c81575e28092c2abab1074a214de9805e37a2088c0bb0221572640388990156003c1fe55c384b20a3cb3a55bf878a105c1f2553f84d60bd4a9f89aea82b00bc05c87de91ff052c0848727135e10d43b7875b2cf60f3417c46418e861dda19ec64111fe125a19cc339282a0cf2adec0c11169452620f842722914e76018802f1da94b9636488f3115e12849ce50bd88861b2424b4f5985260a4485e4f419e820a3c7ac46238e3e4b941dc8622a1b7436c82f83b92089436e1df90daa8b710841f052ada8b64ab4b5c55b9864e0c1c39398feab670734baa54438066510aaaac1b72aa956be099810eab5312a42508c8aa38b1c8c32c865b0ee21cfc5d944eb87124712271c4eb0dce138aacac6790f254b3e09c84f90a864b3c4905593817e1234056558f861e573a861cf61052a430a99bc719266e5c8a9bcc03508ba107c9bc557d8f9e6492ab3c68b0f8553fe1ca96eea32f53e410e91d1232d503638f940ca44f5a7c91397e0a9c708dc916530786521c4c1729306a69b1c8c3e8934ca58b4b140f8547d856651f2a30c3a328c1526e399859d274d518613d9978a87b1c642d29934a86b124cc4452d3892a52227dac3df25a53e1e7c38faf0ba63ed29c6c79d0bde1f4a9bfc5993292628a9aac3a133c121c615c8870a5a746c496991a6a6a71c74c9c5341808250d2964c39b2dc9456626e9158a55711149bf528180824d4a376c6ed24f1493e30692c89fcb1334a7f4ec58d521e4a75cc5db0bde1f02755c38f03693aa6159938c9d271aa47474e91a89e141a747c59b32653a2635b99de9d0f01f405c8dcd32013a0638e93409cb71f44c7e4e578e9e1c9c161976c9c9f0f7c8d3496f8d524962437c7d110dd21164b385a512dd027e06182892d8e211441f88910ff65edc007809e9c7b0344905442b885662ca71dc3bf1fc938ce068842d2bde103240ad4e3102a57fa310c6b10c4136de6db80c71c6638ec0d48dfa9c77031c7034e339d1236de0618db69bcf1374a4e4dd58e061c346ea852e9bbb38f41898e4e9bab10b4ac94db79b06031c6b681a11aed3686a4d89209b3f00f41eb99c10c7e66926cec6170c325a626cdc3c507f935febcd810c9ae70304b0e84b5a87a22d2088c0df2431029e20c927c810b107493e403d82225ba4088981d007a56ac01e824f249d00f608880a72afa518404286150c3200f47508eb9019235cc6bf95b307e636040c784571bd622d43ff88b9096935fe01e8d9f1d2a35cc0428111014e55f475080c91d72572c6dc8031299e38ca6b9c1110c2a3d6ca4783451baa35cc01e8d81010a0444053957d1d420324a308e311bce115c6bf8deb2b7a22d26bfc111014e55f404281952b7d00f60428db703de02146db948f0222029cabe94611b3e38c46ee813d0c2a18646d080310fd64afc1f98111014e55f46cf80850ba656a42e5813d007a1c0c386845708f635fc6ce967d0ace366c02392ab03a614bc2e04da1810a36dc2e9948f0222029cabe94611b3e38c409e83450c2a1864ad983f31b4235cc6bf84571bd35a043f54db78222185430c99d10222029cabe80850c2a18646f480a7022255f4a30948f1bba367c7188085027a0d1472b8db71ae638ec3f58061257e22e445a957d096a368271dce31010a04f41a28d7300c222e471d4db79b6e044272bc0a7022255f4a30948f1b3e38c4042813d00621fbc719c82f1c6538ee088957d096a35fa719c1f1010935ce0188033005e35cc6b44e319c3e3a44aca4de9ab6656e26eec1110c2a) (ReplayFast.packedGroup 6 0x31445a498b8d9212944c5467d8cfe19f4c3c4bf1ac52117494f4b6981c2056a570c1712e292ae6153829b178d29c602582072d8d288630a87250e2528464eb85992731283e3988733141e05cc5b4829b17e1283e3988a6105362912503c9d70b3260e2502c59913ae1ec43d988db285d2806496942326e527ee16182fe93ef00c409a80c70fbd00461298011100a02a4005800d1afd27c60a5964493db14544f5c1c32e1902b624880ac93c702e4bc596588f6b1cd44eb88db0b321dfc26585590cfe1a0c3da990d1291275e2cc894f13ae1eca4eec7250ee5275e2cc894f326e1b4c4eb49d9885a5aa24ebc6d517ad275636a8c1893a70e2c2c849d18d9a65ca215c42b2c0a5fbc29449b993a2263c4dc859313a635643e5990f15c1274e4e8898f1372164c3a487cf321e1f04345992315e127464e88593321e263c4dc89d30b421f3c67d49d3875a1f3c6988c071aae05cc08f86a9241a2ecca7f8c3e93a3263c4dc859315c2298457786a90f9e4fb455c8391075216845d98acf2dde151ca098a70937f0e5492849bd888a54d499d49b98b264ea436c918f0f9e26b6571899d854229724c7c5930b2e263c4ce86d9231e26ae52a82a1157526762cb8bd5054234124cac2c306aa0e3419f82ff04ca5e424c7c98f0b32165c1508d08932358dc03e8dcc8117022c052498f8b2e16645ed498d8c9247a24c5c5d52fda1b824c4c71f043a0efcccb83bd308221824b7c78131dd25663a9898687d31af43c586a305020fa401644e9aa3a1dc2273c4e709d2229e4ac8a01114e26524b4c73d0ee92566153898b12af1c64be193933111254e06a84be923f632c30148fb84d60d7a37ac39710e625248d687e10f221ba467844e989ce264c27489fb12a6160437a8a050e621b3450086a911f61c6c4dc96f313a61e4c1cb94f091f71aa4366873112a625bccac839113a65b344b446f593261f3c2d6985913d65bec4fb84132d6d13a627386f50e3200d40188957283224f449b88bd23a2138cbc284e90a6a131c4c496e12f5a23ec4df941313a24bac4d548fb8b0223ec43a921d09fa277448f89ec92af1c6401a803112ae13a445e895892af1c64a0c893d117a5e14263898d12ae281c4df8741070e5ae24c6d78f329a26f237ac71912b200cc01886f49313275c4ea85810a8e13f4954964710e9256649e9418923f1ad4bab92390f1d23ee95498df141d229e38c97c32726510243ac0351e1e4402273c99309ce267242dc02f006a111435593892f85139e42d88a70b1200bc01980350062256434886bb132a26244c8871d29fa501c32d898f11e223dc2bf887523da466c47d88c1133e263494384e7123d25663e89922914f262c42dc85b054e280242dc58910b60a9c4f1485b805e00cc01a86b912b250ec45088a7117a216cbe18721269a0a2c153827913b20e244e44959935a0a9c50889592e9227624d6c6b90fa200bc01982790516215442c88e5114a501cc6b8a21135a27c2511c39b278926b6017803508861aac2508460933b289c153899c930f4854b9944fd8e825daa273c4f509fa139a4c2c033006226144c889870e3e0accc3d97c69327264c511829d13593c3e017803500623c3c0d18fa4af8f00cc01a871f0c495f0e2659784a5f30b8c97c828a8deb22f443197850dea0b8ababc02f006a5d5a45fc71909965e1445f88a3005e00d435a943aaf8303840ac57bf85265162adcc145038256e2bd7c0c304a63404a3c4e8b8496093403b802b081922b639b83fb0d9e168422384cd115a125a4c0c9811d1514c64c08530ad432604b5057a1930263cabcdc98130a95d564c097caae9f2604bdf41f3930207cab38c9812ce146ee4c091baae2b2604b8a4a2b930228aa9dfc981277d5bce4c096f2ae932604c02554993025522167c981059d474e4c091d2adfb2604b7e5731930260eab8bc98130dd5c2e4c0987ea84b2604a12570593025f42b81c9812f855c064c09702addb2604be3472d93021cb2b66c9812e2d47964c091e4ad8f2604b8052479302491ab5fc9812e094aee4c092ba8487260412156af93025abaaa5c9812a95555e4c095568c9f260432755d9930257620bac98102e954de4c09536a9df2604a77524593024912a91c9812a45530e4c094c2a7f326049fc531f93024c7a990c98126414c8e4c09322a637260498d5241930249021acc98106b124ee4c0893aa32b26048ca527f930249fa226c981089948fe4c0923e926b260449a51fd930247f28fcc98123f100b64c0802c80f3260403c4b45977e0a6c5a256bd9e0e0a2484d56b99302667c9d654558f0e614a340c24b279a09a43bc467b8cf61a04a2a878ead4f13542678412ad3f5154c4451b78da61ccc2cd87ad236e6452b40c6d9048d59d6098810caa771654a9d564b8e825bb2053c045014d259e2128966a74b1e049d25431808a50c2182c2c5060946363be918cac5b1ac4bd74cf78b9633dab0ac71d32c50a1e33d8286abf713b4c894cab8b6232aaaeac7813289572638c9934ab4b1c64c9752358e2e48d213fc08f04fd566e02295d4a17b128485e4d998876366274cc7ab1d3155f606799b8aa1b1c74ca0550b8d6263eaa7ec6b12a150c661cf8318a9971ac4ba4497d825a25f26cdc4171b3513ae39384eaa9670944b3a546b8e7a55f2a2cc0bb2bd51f8e3a387e2a7b3)) (q (ReplayFast.packedGroup 6 0x4d6e0758124a3270a9c8c952ad8e4a46fa1f0c1352c3a36a44098009111a0f82764c1470aa1384602080310fbe2064cfa85509947328c7648e10a3f3053cb224ec98f0e1e142e587d29d631e1c3c287d299471e1c3c285cb0fa6604c7614c919946165c6484e119d6238442e88ec8a37b107cb294bf1883e0f145f8515b8d1a1a6c2415157891a583ca6d8d9aa1df03143ef87ef10021fecb1b849f0139438e39382ef0e2518c631883f4a06f01140219036a1630704adc878b0f0e0eca857c25f04c2094c85750a984a642c2812c32731053ff686495be9f27051cb384f7ba1c61b7c8774a11899628427aec02b2e250cc6287833092d712544b5401185260c540084013838a5142005d2cb09ba002c0098bf09e8b32f46618ccf2fc2332a794cef71d0e3d1278fc49530c93b767c98f8f1dba3ca47bd828925590b3e16781f7059e163478f4489a2f212247914f1f8f961c8c39e82cf0f421a2c3e085e50eea1dc4137814d0d1a1e142d897d10bd25be43d293770b1263540fd819d030e06641af91f906120ca40599605063e45e40658f1f2152122622e915a863f2ae451c42cf8f961cf4391878526e20b3c0a6831f0f424ddc3d2868b0d1a1a44349819d0f861d34abe81fd01261cac038806f00c65894118835f0e260c94109931f28da1dc4ba384889e3f45e478f8f5d08ba3c8a18fc7cb0e7a1c8c18f935b0e9b1f040e487c2863f4fd4167814d26e21f2c39e87230f0a07f40cf8587034201c406787a323be1a2c34686910d261f043e1809328921dc49b498c1063e0c943a6851b0b813d767ae90251f4e3ff409c91bc9e3f3c7c22e9156b183368ca2583aeaac30f54b57544980c601bc8eb85130a16144418f83d52d5e0d7a9fac7cb0e7a51227afcf6d0922122c7af42cfa6e21f2c39e82cf27ea5126391858f0342477c8dc53f58f961c8c39e87750f424ddc35f97eea6e31f2c391818928910b3e3e587230e7a0b3c3e1868b33e542a6769848d1e2d0b3e3e587230e7a1dd40a782cf0f421a2c3e081c903fa035c8bc87cb059e4ddc39187a10e7a1dd40a7868b0f8207240fe806f0f4a0e3411880cf016e06643c287730d1a53ac0ce8f2326e21f2c14490a8a6e32c2c7de90ed04be014c09b937122b6107c1ef9192a6e34dc47fe897b883e25ea9b8d341083e456a167c7cb0e461cf43ba814f0ee64dc43c293f503fa06840cf806f00c6033c3d191df28da1a2c34686910d2619c493a80930a26142c28883d509120b3c1079560a7eb1f2c39181c9268a4d6e34599f08cfb19f49fa46e78d6e09d43be84470dae630448688d9127e4a84373935ab1831bc43729532b16763843e15891923a631a336c7070e021dcc336866f00f1623605d8f4eb0ff11341ea802c8a0b133428298f6a4a7151c929587b854e2c0ac3cc6ab11e6228c22f98c10dc161be302860130cf053406b95e0a44709e4911518d888e1b248c6584b8e4e612a298c0470a61619605c896ab0b30f14441888b29a60ffac2ac42904c6599ab17c4192c5d614e1048228b08b098c0188137299d60ee2c884d92e4206941e68482b0731234b0794db07fd56de01895b698ab211c4498c54b04710ec261581d8c5a587c4bc8712b00b22743ff57f98c5a4802bf6c0dd2b2d5f46a6f95388a8313ec06e8540a8db053c2a852a78efa6192283d2a7078204bc09e8506a68f185431c97b1004e082ca3651cf8a6e64442ce91ce972315fc9a34a4d972216ec52657cb8b464662bc8c0232f2109261078248a2671a343d04c478f565f1c6235129893e2d5a84ed133213a187c8944ae795ce2cf2623cc4716e15f1ebe385990b3a2d92be3cb770b2a2dbaa06c4a928192b9e597839f16112b362e98fb295972b2c5668ae69dab5f1c76e80c91da95f1e06280c11f015f0e316950687430e8c1d0579180420b52bb5c8e70bad5d5e025826900f15c5688297f92229470e38e91c32e995bd68e79936ade7082c11751978566465a6a2c5cb1a891b2e36586c90d8a2f52623c5a316cd2b5e38e8721188d2b365668ad6a307460c8bd55a9981212845e8540d89422d5247ad40d11ea469aab6c61f161550ae27c8cf099033204a158ca4990356a464084a518fd40ce81686df20652b7684a82891e010e861d08b9a95972b2c56e859515a92b2e2ce8599159545ce2e885cf22e5299e0e581aa8cd70e845334651849647f439f866b2ada1942b77c73f0cd263b20bcc1790b3e167455956cd8bda638a675cced19d55b0e014802b05a93a662cc85a516a9351674c8599156933de26c875699d733ac67b8d448ccf187c2118666ad7365ac17f56b787164d32a9ac6790dce1562a8ec6bf0b1e2572a7fc71b2de953c639383550ee551260c387a4a8830ea4b15543585660d925c0c4532e9d2c2e5c082a1161550be39187cb26614f2e036835ea7330b0c1aa83028c470acc3115393831e4eda9c4cb8930ce2d3a85ad0cd21ea0c3485a533f899611141ef940732424cec47b85cd114a117a99dc3df267e501a94fc58d16fd49c63d287a70e025122339c39b0e6a0ae47b38673126e1e4a930c721056665d2928c73d253649843b9523980ea4f2a8f6c26d04de0c0a8f4d4353221463e39a839b24e13e96159924e9e1f0bc41144dcd8512571a6cbc0b92b8935fe06796c29a6304cc20d84fb0a8533c60998d96987f) (q (ReplayFast.packedGroup 6 0xfd49d5802914420bb408455f98462052cca98551087a3dcaa75c72705e61dcaa43c2310296654c2da84bb0aa210f40d38f739ee645e2963c723213b0e344c34f738dbe4622118d09d0bb617842f282310b264b1cafc995322f2654c3c38f730dbe3b04a7591889ee7654c3c396f90d2a3dcca7387672fba47da963c1ad290a172cca9948732ca3dac817900f05424b1ace0cab109422a82a43c1ad290a654c2e590811ed64504817900f05264b1a84ec231213a068425d81a9338217042a99953215a3ecc8168f1d01be0a9ca4359c184622a9acdfc7130ee60b9498259b98c2e18549158e78ad972a9c872509db2a608c425d8aa722f142368eb97f2846366fc2da91d71e26654c25d85bb0e7a08c4ad681dd01621f0c01280230d165d7c0d68591071a1c8cb8e822924a21dbc84691f6846366fc2da8f1332a612ec2dd873d04620eb484e8591071a1c8c982876f31814276ca999b884633c4cca984bb0e7a1f0c0ef868b028e154421e84350c6647dcb658591071a08c4846d7f72892423484e56cb83be12ec8bc8bc31e825b2c19598f2b37f16d4ca985bb059e1644cdcc4bb334f62348bc59a59f160efc7cc59a38c960cfacd0c711067d43561de83bf21a9667e36f90d2b32f161426c59538f9e654acbcc2ed0e2565de1538a3cb2eb3f9cc84556f839a5822113c3af32d64e6416182272add65ce04380a4b2d70e1c1d79399058661f2cb1d6e908fd657e05881e0a78711f401284512785654e3e582a1054e5fdc5c395a9160a3a4c581594daf3615c4ab058078ace16427eec171300d2a0e7ee8a82b28b4854177822b0e2600ac26c5941ab5a06aac9cc45101252a0e5418a8714f629fc7498a7ca0070104801447f8d1a1a6c23f59358d1a1a6c2435365a6ca207291fc70f0e1a48fab57d6af20c9623e071988e954f638455384a1156d418e8319934ab6f42b48318f892b6e3ba2c9acf891fa60104994556182de15bcab08712b26764cc2b385bb2fe606aac99c1b5036658e60a796389e5f01047975147a292451cb2e4fcb808a01047e54f0d806a00bc786592f886a0f34b3d5913828e4d6ac84c3bf1ef66424870590da0b20ef486a58f3b1e641fab40c2072d013bce1de83bf1de564262e89148b203428c24158ff9e363a1c7b058fbb09647cac79d0592fba438283fd07f20e15cb625184ab156d3dce0a38f729eb33d6438786952f920dcc40e4f598f0e1c4c3db83752e5a20727a0cf591e813dce3c3812327a21d24a6f4ef59ee63bd27e2cfc51f9963c62178410a1970ee41df905aa1570a9c1508af8a0bb5fc482e851110bd3f7e7ef90cb062a42aa78fc41d1e3d63be7438f4ea1ff4254889861f21fd62bebfb8b070b2e56a2a93d0cd077243d27bfcf7f2a4d451e211841d228d3c267438f089eff3dfc866588da11a5fda7fcc3b91ff1434e8699526afbb1b7c86c50d3877e0ef4869428d850a0a34743575b8666083c126560b8ff659f2aaec6a90d5a62ba6d4c1351b513cfe0228043007e3cfaa5bc02331dd3b6e0188035005e3b6a8f9c229296e582a856c0c7215945868b0841722a13dfe1dd90f49e5f01147974ef59dea3dc40988f7e954f63845534fff808a01047ff50d9877a0efc86c50bb849e092c8574fe7b11a04bc09d86df1fcd42b606580c31dd13b5e0188033005e3b5a853c0252eb54236150955ca0bb5d8c8f99055841e0cbc16a4d619ac25f745854ff9a0ba1b7c82a4fe1a11a096c13190a69fbb3f748698ff9062642ea7eed0ad1fc20c347ee50ad861e0c5485658ef804e0602c76c69332bd6236097813b1fc10ce63a48338a06b097c1299034a47f03d491f52e98c324ba284ec3bd21393f4e36f8fd2a0ff1b7c83f5149819207c441788310fde029c8a44fdb80823f6ac32c0c931193e267c48f80ae270ef48654f73826a3dca3dbc7870f6e0dbc3895565819661921f3c4230c3e0f9cb89508f84c2096412f9565211d3c4615382a11d0d3c3678886df1e19638eb79822f2c17186c3895565849e55948574f898dbe3e22821c6df208556d6bc88180a30710747084fdb808a010c7ed508da11a09748755173819e050ccfd503781be582a1f3c3e70ff53f268b9918287cf222c1f34f63806256d277cc0c91ec53bd609b8135025a3f22572c4a929112b7e8229067206e406483b813723792a5677c80851de9290e5218ae5152a2b7ccf18a829e6b3cd48be841d22c53cd6213841922d93b469bc98dc9d9b3b447668f34b1c312a42528a9e9d9b031405f8ecc9e6b3ba405c8f349da3030406480bb1da1315620e8c54b1bf3f1c8048f312c1e4012a78c74329e13dce09d812f1ee5011e02380cd00f13d8e05d8f62803310cc00c41038206566c40958d783f207ec03c4b07854e1a7e1508b068033035400c468f8d1e1a7c2425469a5f61c5ca3458c185422f0c8725883854e2bfaad4c2a705422c0257fc2a115fd439687283bf20ed189e31386c09f9f04d47e74bc3aaba56a45e15865817a3cd2c09cfe1077e3f32b0bc4712c2d3f5e360808a9f8b3b8c7eb8dcd1f894fd602593f4ae270a240505653854e0a845184f2f807e3cbab22c2892ad956fe05e80c31d9951261538b0aa7eb5abc016820723dd3f3e09c812d1f9d3dde097813d1eed260e15382a11305006600c967ea6e3186c346870f27ee0c0a042c0450109) (ReplayFast.packedGroup 6 0x17842d687bf01ca052c0848727031a3b740c7877305de0bfc38883790c4e16b40ea823085df075439380e505de09b438999452e421204314837a81d303940748fdd09020be2108d9530e7a4a6c3e198f10d161a5c34a82110412028c072814b02121c9c39e99530f0e27c4a8085510976558421e90dc9dbb063c0c6948699a71224acc99bb19a50de638983792d69335e8fb90c3215e00bc76e4321a3ee3cbc85081351df10826190876f32a608242ed85e11ee50c86051820906420644ca985e5262d0dd65109740864308242a685db0bc216d42d6873d01461e1c81c876706ea0c84cb193c32eb10c8610485b5014616b41ba90a70bca176c0da90390ece1dbc2f0873d32a61e1cbaf832119ae4e0c1d780f309020ca266bc20932a6028c2f285e10bb640e43b7876706ea16b42da81b5214e5d7c19081b5336a0eba190c5b50b5a1cf42c987872df21a2c34a98fd255a03cc9af8cd709021c4c17295b5064240a21bad0390412176c2f281b50bca17842da80a332a64d7c3b3876f0a9e15342ed85ad0e7a164c3c3837306ea5be4345869523b663f4389890b255a335c06c91fd205140e610485db014616b42da906d0bc240e48ed90a72ebe654c34598fd0463164c118506d8412176c2f281b501460dd410485e10b6a40e42ed99530d1663f48ed86950b5a164c3c38f730eae242c1185039841217942ed81b501460824b7c8373260e08242ed85e5036a654c10485e51e56082405196f906e61cf43c380f3041216d405185ad214e15342f085db03024f0cbaf995309120a9c51c503582a21542541c4391e4918ee05d80c11da508261048249a3ae428a104d9530492028c0c88209087a51b42b8c76f262d12062b79718849308243b180a30f0e10f42a889c30ede586ca368ef523ae3c4c81a9953260a15bc2b385710eae4d2476682490f7e0de454193392fb611f424086bd20da5d04ccc863b07860cbc9008ed71e5e290c876825f2072439425284ab315940e61df906e9507082421e99530ede40d4a3696ca8493159c39e929b2072434c928824926ee2a0a982d0350b814586b7384d8a1a74a6ccb48338a06b0824051995303aa06f43b790da8413028c10481931fd3654c7b94209a06a3fa439e80a332a61e1c869820920723c4c8b081b52573159c2e05161832a0dcc242847d32c61afc485838f0e4e4ae2869d1d721a664cc8b050d3a1a6028c1b991610ade159c98293078e4e1c8c1c753059e26540439e99530f0e5e6c95cd3070ee5458681a85c0a1a740d47f4873d0146654c3c3929b30e21f0c2b785710d2a63c4a808f1325720f5432791610ece2a9c86951618ee61c4c0a892e6a06b654c051903503263dca8a3c06f06bd40d68a380a332a6075439e87c31fd240d28a3c73d32a6028c0ea87c30d1616ec86ed965208b1c8c3d181950f4140e6c3887c30ace476a7f4c0a323ae58e2541caa715053f9e24496bd14713be68a4965d228e458276ecf2f1e6a3fa477c965c99ef41147ea8313207124261e684d8803f1d9cb3782f9130e13641ad801f12751b7639286bd295a48544d7877287d72904ae48a3a8147028c108c5b52ca5028e8eb90a30145082622785c08147028cb2940e982965ccc2a88727087a1dca051d95307d63c4c074878733721b743b781510aa210d448487bf075a0eac05181a51ee5028e7b980a3035211ac1418211041247c2484c73d0f861a2c34b99613386445236ed95301d24dac1f595ad0ca216ec36e87bf0756028c789995333721e1c4848cf708d6605a67bc2830056009c1088cf692131cf4ca987730e4e0e3c98b46dd8e7a654c3e181df0d161a5c0a38551086a658498b46518e7a47e43a6819f2e890faeca980e933a21cf42dd91d71e26115c2c987870a6a66e485699d30b1e43743df81db03ba0eb436e876f02a21d9c32893052066430c8fb85512ce20fac7ed82d72b7a10543fd881133ce24240d3953f2cde671cc1d86a52066430cade87f710023d54c6f96bd291204bcace8de904c2262a484c1ab12123f0436f8edc8dbb03a486e83ad03ba076cca991d71e26674485684570dba052c2a89671082a4e1421e8f2f049640cc85790c323ee3f9c6f446dd81d2674c2c7859321ba0eacca999d103560e3cca9873d0e4e1dcc29a865921ca56a4bfb86dd13154376ca9873d33a21f0c81ad37b086a15440a890daa03740d415483bf1df643748de901aa06b419c7769019206a46f2cedc4d914412b7e56f8eecb3a7654cce8847d13e206b2ce8c73d23f24dec3a659b18dfa1c3c38693229b1b66c46c655bf818e56face7c38f035d3fa6097813b1fd1404e80986df201162ae34598aaaacb031cab259c38dbe449a074d9c301d2176cca99120b38f1dcc90a82f8a57310d41fa85510e4a4ae2ce1d95301d212ecc469114b383654ca3682cf087a65962c88f72abf31224aaecf6b29123c8aa43c7230f49430e79386df1e3942867e086df1f6508c6aae848932ca45e2074c231034e03a2814c48932ca294c861912e81d308c40a580e908726822074c231290e5c342c999530f0e57e42e585ad0bca67040d1814b01d2042417d8f1b20e2401c81490a105125672074c0e901ce3dcc7528756b383153439e99530f0e67049c192c6b383654c3c3873d03465f74244955d32cb670454f8aad2b922a92beec14b2ebe)))) (q (q (ReplayFast.packedGroup 6 0x7dc3284481887217ec792431f802656b418f848109710c7e00995ad32a6007c0098481063e65cc0f0431f863e475a240c013033e007cca993ed268a06ecab586970aee120225cc01f0026064c0f0431f81aa181a112c0c1013903a60b081630e5a05941c740b381a212fa051c3ab324a1f1c38394268027007cca987870e7a4d1434c869501461c9c059942d002663749d682c5070603cc07487bf079a0892074c73d01461c9c00f9953268a1a543c380b3285a03a400998dd0d320b141c180f325e24eb41ad876f0d160c7c9fb802b044b05c426c401d9dda1174833401381d2054400f9953268a02cc00985c10f7e10d42a8857d0b16476a009c0b30026007410481b4803b1e1c39e801f32a64d143458695014603a418f80130ede4ab49f680b306b60b5c85691f72186428409a82252066683406c84b90b9624ec0f8801d105a08acb5e94b08973654c074876f0146007c16b801323ee42b4850822520664d14345832182ce4372009c73d003e654c9a28695014603a43b7872701664fb411882d7275263c4ab580130376430c85090330642154c240c1f733810c8606f807f02b6209c408897d13ba3fba18fc76f086a4eacbf782e729590bf68ae845d1e4d03a600f9953268a1a5c9d498f1014602cc83287110e7a1c9c3b982fd087a09b4338862d07aa50b49db93ed075e03a40d5816313065aba074c1f728d902ce39e801f32a64fb49a2869501461c9c118878701d21efc18f835501664e6218fc73d003e654c9f693450d2a028c393823101d21efc3c3831f0e4e1dbc1ad82f1325e66fa18fc73d003e654c9f693450d2a028c393823101d20c7c2c591db0972153c9b587bf07ae1e1c3b9865901660c0c4c1866d170e512435494688167612c1e680b2863f654c00f84ad2fed08c63c38147121503a6051899d32a6007c1c382d727524fb429a80e90ede0d541d78231032a059c18f8607093a0a9c58382a12b522c344568b04846306b410490ad23ee40cc8508225895a55c2074c0a3133a654c00f872727da1cf43b9843d19a6172c11280e9032a683419040e9b2a6007c9d484e70b9606b410480e8844b0e1c39393450d2a1a2c9f6873d27523b44cb582272756557a074d953003e42b439e80a30e4e1dcc9d498f1321e439416b80e906060b1c12682a71dea12040f8882d107a20c411897ef0c3a0efc854822489030a84153848081d33bd4a39932d01d1334eca980a3133a12ecc60499db2a6007c1c38727268a1a5434b93ed0e7a4ea40a7956b030e06844ce8577338207dc76898dd0e220d54a7891ed044d089605382252115278e245962e93bb3d7cad4499d8f0e242ea6f94e8890333dc57d40b3ae82529c4ee40a3803e654c9a280b301461efc2e084810afb11b40da4481803e654c9a280b301461efc21a85c123b6162c05ac55102a24c5a059d953003e4d1405187bf0b821a2c9f68481016663f48ed933507560744ce740b38166162c8eb40b3a7da02d439e8787016602c4c87802500425e44ba09997144102d639e878706de0eac05980b523ae0094010857d33b65d023dfc6970d1662ac24186278bda0922240c01f32a64d1434580a30c4e11b4c7e93ed0b8212040d64627803e654c9f687bf01464d148ed81950c4d1efe39e8787028e53a401480ef01da0dd2313d953003e028c9a291db0b8207842c584ad1339170634b868b0b82475c8fc99008b8317c42fd91da841317b425d41fba0d6125479b40a38b8208240fd9953014606542b845c183f606d400f9953268a1a2cc7e93ed0902028a190cef521020efc1508efb13c63d22104c0a3003e654c9a2868b208a07ec00f995327da028cab793a931e21704b2987870e7a4fb49a2868b0d2a08249d4990f03a2059c1bc85cb0a9e17b48568edb0642093c1af824b19ad082621a97ef0e4a08243b945c183f6007cca993ed014606d4240c373071d0dee211841d22950c7eca984bb1ee507ee18f843d28da17c4051801f32a64d14ab5814f27da06ec345818703f6530c1bd95071fcd0dee33797b1003a635a18fd953014655ac0c48f7285df04d409d8f988147594cca9801f01461c8c3b193450d2e1bfc2bd8379063e0bba1bcc4bb32c90c7e00f9953268a1a5c05186ff0af61d8cca9956b338217c47b940a38146594a074cfdb2035028e05181ad01d21634177c1ab28d60e3a118cfdb1dea406a074d953003e3c4c9f680e902a20d7c1d6965281d3028cca9801f23ae3c4c9d4873d0ee610f43388551028e594c9a2868b32be0094011971c8147007cca993ed2ad6028c2f880e904231dbc7b942098ede4eacbf78329261d03a6ca9873d003e4fb405181fb0be255ac0a78773298607dc244831e8147053c39e8f1323ae51b421e877306be0eb4bf9401f814608240c5801f014608240c780e50296042407489f10aa2060621c847c81d31cf42d685b50bc2153423e93c332c6242c9d68180803f028c104818b0146007c0e9935e803f082405180e502960424393873d031e1e1c10887bf003e5ba497080e922ce5404ca640e9b2a6007c30d86170412028c072814b02121cf40c686150e1e03a41ad8247135e1dbc97096e9042207540c785c10bc2334a074c7272d721dca00fc0a304220754104873d32a61e1c07485ad0bc208c4b6d801e84630824051878732a61cf410881d501d2) (q (ReplayFast.packedGroup 6 0x19b43ab816105a91d5e910850f0e4e0bb4761871285ab03a400d9851033227740f085bd05a91d4e3ab82ed130d0b561c8849d0a6a0b52336c01b01d219b43a0875f033205843a9479b8f261c64c3647538fa61e1cbfa804901c64884287931b32f119b63c28741258e1036b74993487e316f493a42eb8e8e5fa200dc2eb003603a40d681c511fd0bae175801b334e0bac00d80e908ae45e40298fbd21da3c8c817955d0196128c61f803104be04dc68042eb81d23b3c0d642d5ae3e3b74b7a97f680373a2c00d80cf038a3b3c2a482d5311a44bc1dc90e085ab4f0c058401b9d163b3c75887690ebe03a417583f10092070c08f85190a1e046c98d87130036217c3e4975b23b63d045e182a731fd006e3e9899d0f3625742a4801b05aa07cc107827087e33a2c1758ecf0ed20fc42068485854e5032206c6df12750fc615382a107e20ee479443f19e123d5a175ce8b1d9e1da427681c903820bac3e987470f76497c1c782d7156e0fc4a4686df20190cbeba08f5b09a214ca175ce8b059e1e6c0748e8b029e1da476781c903823ac43af98510a921d4c4ae899d03ea0bac1e589f5065e19b46698ef3081a1294456440d9ec2401c8af91771e3e3eb2197c04d0a1a59c4cd8871331c609c419783b087974eacb23853285d7152423e91db090a0f2cba0967b2dde584420682eb0a653b3e21c80d709853a2e07481ac99a745d436f9184956f3eb4a46900693bb077c28a81e481d3061c074493b9e4240347b48fbb21d644fc767958e81d303a4c0b44b7956e2772204d573077e3a1c77d40e981d206e40e8816119a509067fc84b682c3034485140e9830e06340b387410ebe0644074876901b224ec2a585491da23ac40e68ef506e607540b181610e2214349d5907f08120cfc025807904824c7a204cf0d1e5e0ec4bf890bb321105860e6837303aa663c2998eeb130201e4389816108123a2c1d6832f05861f4c138934f2de53a2eb61984b1d1609c249dc1910a961da42a480e91da23ac40e681d501b211f4775850d0ed207340ea9565127641fa775d98f0a6601e41e481609da303a4669c76931e5311e3c593fc82c3019c0b08163130200b4389820f041609c2485c37307610baecd083b083f709c4175801a81d303a40ea84391e4a242c66940e98976115c21c8f2509da07ec0e680e91f0a3bac79b8f1b1fa103a621c8f250976536485180b702c20594031898103f607343a987690ebe311c3c387cb01d224ec2868f5b31f65124c5790a4988f1da485180b71da224ee1df8c4683f7115c968890b03f624ea78dcecf12413bce1538b7f1d322dc276ed7f72e3e16645834a95924200c440d881f257e0aa415383bf281e2a52768c7530ed21d7c25d84391e4a53643e9899d0f0a1afc286871320aa4e54a568f5b090e62ac329951a9d9f206c40f92bf100e606c14e96589217242c7794cf7b102206a623cfe31e8e3e5c87590df188e43a266bd99f21b12da60418b6899a74a741dc903e988f10744b54ae5a6d60e3a55bd573077e522477d49dd9e725224776499d871a1f4a49dcf3729123baa485c2a705420efc7438f4691ff43b41dc9140896b031425a48ad8dbe2b947b447bf988e5f1c5bf46dd873a0e5c5d44671a196435c1de90408cdb3c6c36f8f208b83420c36f90728a9f405c36f9014896f410c81e448185420a9c58243f18dbe3eea1bccfbf0dbe3eba190c13b025e3f8a18fc0bb01823b3a124c6a70d5a2c2a118c0d1269102ce21c80b2803f53ac36e973300520fc2009d6530026654c00f93450462069c0cd831f0ae2092218fc1a50b1627c43df4249802608c4ca9801f268a1a543c3819b034e1a2c10493172cde23fc4d792ad2892670c87f42318026654c00f990f311e08c4ad6819703160782118c01f32a64d143458013321e623c34b814b0462092418f876f0642063498b43218872078429880d129b219bccaf84bf004a12da18fc01f32a6004cc87988f0462092418f818d22410c7e21c93450d2a1a5c345873d02961e1c0f0853101a25364caf84bf004a1b7425b42498462007cca993450026052c3038249087a1542124c60723b61a2cc7e83210c0e476c34b857706f108c611880d70bf6428a118c01302963fa421e81f70aa1004e1248013063e051cca9801f0cda1204a7480292c4656b42e093a931e21e1c39e93450d2a539c11887670ce24f4419a8f3f214255948fb90af006204d42a785cb1df119c6ca9801f063e004cad693a931e2051c336848129d2009cc87824d1e7e1cf49a2869504621d9c3c394e7049200a4b1185c1214255948fb90af006204d42568ef88cdb004c0cf8248890358ac9e8991330d50926336831f028e004cca9801f0f0e1cf49f6934529d255bc3458695005203bc07694df31fa288439397412e8a1204124867127a25104ce74671a8d6673a336c31f028e004cca9801f0f0e4fb49a294e92ade1a2c34b869531fa15dca7383790a9a254c7b9431f863e594a328c7230f45153e25c854e8b8311d4104454f895a2ada0fdc1fb20f912e67af916b1ed90c7e25c801f32a6004cad681e1063e1dbc0c89316863f12e400f9953002656b418f854f08e211d49d498f11f7a46248408f6b201e461c8b4837b018e25aa2a7c0130972007cad681e10326007cca984b909cf181c1bb97f68973654c009831f0902) (ReplayFast.packedGroup 6 0x10f427681df097607ec00e8485065d007627681a903f642b40d38ef50e820f2c14f8edb094212a425389ef003a0aa4b2e41df80121dbc00d81a71dea06a4b2987690cb214d427684572a32163c17785930b7a0cbc24e81612b7e077c25b822707220cc40f8898b2dea1aa4693801f1aa10cc6415882d10324afc198967d09463cc2198cedf12423b92197d0ad044e436c0ee82fd854e0a8420442ef88ae0024b29801b0352069c3b7876909da07840b0829f9dea42b40fd822721e217440f8882b105a206495f99a512423f1c61f8ee483f73c74804907703f640b2113cf8b1dda40641978fd4803f165ca9740098036068400f85490036089c28a8517001247dc25d91f72316115c236829f20c23bb4843908520de419c79c849530b2582a14fc16123ed090602287eb00c2222444e82ee8013090425d8549003609048c5801f044e069c23684570a2e152c0048f271f8245b48ae8135008a105c17e824f053e0a942988e871edd0bf60639192801311cc23692ad034e115c0ca800885df0f14a69840080133b6c28b8009026a0bbc7be8dc31dbe3e9c7d4964b2b7a0f14b0f87fb1f22222cbdb400984c2145c1bd80c70a9615242768009008a533c3ef87fb077e0a8415383bd18aa02847788d8b1df63c2cb25962523f900261bd90271e2e452cade840d0ff6010c00480531116430429897b704ca427a120c01f044e14544d385170036069c2a484ed066206a485081350062430c856824108ce45f48b682fd0ba20fb40f883c31056224cb3b446784c21b7c8b194cf0ff60a9c1de90e52b8e44d4ad990328663269c22b81a904833cd48508135218642b4120917d22da1744459424184c21b7c8b180452325089e00d81950036007c0d3854b0a9213b41138fd523ee462c80c8eed01864e747768f8b210e248409682611036207c7088085257e108c83788b52d66419a113c01f00361524113918b09da596c233824106f20cc2251c82b105a206495f9499021d089e00d82270352430a120c2411f8d119e7728ee701c2565c40f8807054251640b08ed286f30384acb881b257e596cade433185420a9c74381611e650906ade87f710020a84b2c81611e61089e8fb84ed2066404c0fdc12f01c2043c40d92bf054e571a00fc01b0342119c3af876d0036152c2a481a91506007c120811b0a1e047c28b94552fe25d6c11380490756075c06c81fb00f10906541801f0b7a1eac233801b035242b40ca81a70eda1e742a5854909da3bd40f183310b22115c1208379240e3e242e08fd31242384441084a3095621f42d4437980361e7423381a703520654541801f0eda16f40f183310b22115c276824119a65fda120d0ad04823e242a78fcd1dd20cbe197892086630eac367838e848342b41538240865f4adc45a4241877e604c7ca8ef719ee5fb2074c0e12b2d007e5418787003606543af879d0a961d040748331003d03a654184670eda03a43de822799ae0902074ca8308ce006c0d490ad032a069c3b6879d0a961d042a484ed003e0cbcbf88533099e164422b850d2e5a03a4127908f070e089a074cef501d21edc2e88e3b1c220de23dbc97112e5143677a90ad30260aa42868f8920d2460c83a450d9dea604c1df8a951f290cbe541801b0f3a1db43af8467034e06a40ca801f1dea1e1c856874109da14343db838f05ae612c9bc8ed72e720cbc5218c4719a6481c8314cd38ba20efc7bd4c479dea604c15382a9188e0104adb4c47b0260efca468f94956f143402689dd075d007eb8d801e93bb61a4b8b446780360684b29801b032a1d7c3ce8a830f0e08240b084732ff6119c23689dd237e1eec3518273160e51245c3918d2b512a0e00d879d0fa529e601e83d71e4a64d425d497392e6597252ec07f291527d60b08f25327212ea4c3c7470f0e051c198d4df066204824bdc0c512f525fe064897e92bf1b1cb4f4959838a5e82190c1350641028e2da80a292771e04beb48ff864e42c2335c39f0cd502b605f80ac915b1aa4c634875807e5052437c2512921217e09693ea8f3304d47bb422184a2088227ec54709f91d8e1358f0e8eaf1c3c4af47538e8221ba367d36d2ea919b613296808a1716ec9ec44e7804e5c12080c03102010cf6367833c881b03046f4432181825e3217dc4bb1e4a1032176c8191241024626787412df659442b9974f0aea024434d87890a921da43af87d301e6311c8dd905d2d16630a16ac2a7271108461cc839514f1007e150975114ba295452b8a5b0d52569200dd6530422006c3b78f7302c2007a108c76d0035007e00f801b0eda084200fc4391e4a006c3b68f231e223daa00dc01b033a605c3b4801f0036067483f83bf21d61b7c87040e99f1238447e9401f9506006e00d819905da3b0400f80e930a2139c17682d5210242b4cb2801b0e8210f43ab832105f60f2c1bb81f1105a4afc791902f091222d217dc7410a163b0c33642ed8036066400d8769003e139c16a907f2b3e3ac43e9875f0a921d042de89592fba0bec17688751fc25154287850d32ea011480144e78e821d4c00d868f09cd1d4e3cc801b0ed20b543a0959f0f0a4272347c6fd2265139e3c292c6803f0b5400d847d0d1e10d4ac1874103321d4c00f866d0a16139a3a9c4352b061da43af895905f60bb44ce992f28a919b63b1875285ab12ec00d8741081a))) (q (ReplayFast.packedGroup 6 0x14cc3218513055e2a6456d8923072a298a491cabb14c65f8443d98be8c870b3c3e5874131ba2a6456d8abb0b2e5f8487888dd06aa4a644d34533859e1f2c3a085bd07e2643cc0480d90d160e44cc39797071a190c29982b90566307a321c6590ede190c2cb90f08c872f5c6318c2b0c863412299c4cb25464c3c1a294210a665f845eb8c6306323412299c78311ae237494c97bd317e249c60a8739174502460048923012227bc562409180361d0426785b704021a5cc0195290ebe0244bb68987032a2adc29949ef9246288ca0c8937001227bc56d4a2380122bca4d3c9a714c527be93597e11575269eb038a729247006c00489a71a4632545f38395124630cc4fa8b5f18d24a4c48749a78036269c1c786cf82ce1b3a4d3c01b0012269c4fa89ee943f327c5ff92eb18dd27be4f78d07191a2d5c63187192f4527d61d6816e93df2e1ca0c893724d65f84bcb49a7934e506449b926b23a227bcbf08c8d17ae581c61549ef993e30ec4e8d60717fd269e6568c191a9a341c625899dac0e21ecbf0432fa8022b245638ab114d62a842cf832e932f0e5c1ce8a5093171e4ca9a879092ff1c6c61849458e6a288a0f3c1e706e60782481d6e1072e16645029949129215643f0959491cf166426583973292275c50285590fca23044a48687088217548d6849d06ca658437492b491030e54c5f445186b601e2107d2490f2224dc935919b110105be08f920c82d74e8c473401b801214d400d816b06c20e2c1c387d30cde1e7c0b7820f0cd6348c68d8cc31866339c197c71b25fd083e0b8874130be16e40d09651248a43c43b3976c82df35746b28d2519be342438c92fe82d7006c004816b0fa6267447698b715ea2b8c54c8397155629cc5238451157505ae00d8741001214d44818785071a1c8c1bd84cf316e161cbb687a126ee12ec34586912fde638c1f782010af2164c2888153032205ac0b783d5005a46ec1078a850cae2e0c57a832f13a225248d693d31902265c59f45c195b6132c5718a9926fe2aaa1bdc38d001214d44bf89450a6a00241c6837b12fd102655c8b4a86f700242e08c9f19962dcc61d8cf506f610222e0c0090b821edc6528ccf19fa31045bd8409872e10224bfcd251a9e337c6ae97e71a11240e4818af512e72b14335cae315e62aac3358aba9207153c267874102ce16e491e965117020e3a335c7190b3e4bfa00dc741001219ac3af87d3133a0e2c47698b70036240cbb6859302a60abc57a8a99072e47241b3929912a2499c5eb48ed801223b44b8cd25128b62e464a8b5f18660e5ccbd929912a2499c67348ed80125c944768ca51a822dec620839732f64a644a88cfd0b82499a476c0090f6e327c5b98c3b072e21f6cbd929912a233d41bd92668f6f16643db9949072e5f845028b5732fa30aa3dbcc8d2fc2236c44589d68cd700249b5866b070e5004337c7b715e62b1457a8ae315b619bc1ce8a628f6f05cc3db887d1a4a346c68a8b5f186631a435b871b0e6a0e6c9fd487d82e61c64b92887d1a82310463984cb231d21f60b99419126e49ac8cd887c916731bc92d8bfe90fb21f41bd88ed18dd21f638c84cb143e5f8439a8c628f6f35946ad8d231a9a312c63d87b587361ed2335d36b001219acaa1801b1206164c0a98af315ea469454c467b95e62b6c57a8a9915c60e5c337466ba6d600242a7c66b0a9d19be2cc87b68cd719ac6928ce73172325468a84472dc265242ac466b8cde19ec3358397193d19ae2e08397099619ac646467b8cde1c6443e8c9f19ea0deca0c86d30cf6251243ec5c110fa1edc652466f8cde353a445c397073a2ed243ec4cb0b8219bc3db8cfd32924a823dbc78d12922812337c5c109963424335d531283117062e085990b4a33f22e0cd5d0b2e34221bdcd4f06f635022a7cd651a4632b46a698b5099665249508d068a1b4f0454f9615155112de556922715d512ae3599196894f166456d44679556127c55d44518b3e102636986b904f253e4a0f92990dd64cba1d2c6b72b910dee2cf8cf4848311440584201899e611a00dc4cf089e611a004c01b00121a34386869b2dd208043ce87d304820cc42db98468483006c0ca801b00121c3438781a706f603d607a824086f7002400d82010a92462c34a879d0fa61c0c28a87c92ca60de6024811b03ae4c6a198d9610b210cbe33583a514a1090621c869d098627d40354201803600241008e790872462c0d08241032a13b46f88d891c1e0de46ec42418012080473c801b034200f401a96e909da36d40d384bb08ae3b2c7078dc11d3a031c130837b026a090217ec7030e1a1c3c37e97c905fa1642100c01b032a080217ec7030d361c3434699c50a65080600d8009138610f4c6697570c2a1a54ccd876f034e06a47288e3f1c5237c46e0998b0401002600d81a100110bbe981828f05263d0a113c4191b4107ee20c983881b316f49d44009803606a4004401d810625fa004c01b032a594c00e80090ede1da40fd801b003a069c177939d044e145c02480090ede1da42a5843d04120364bab8079049e19bca828adf1f15089e00e85170a2a00243b48457044e0bbc842906f1dda4b4c79c42ef844e00243b7876905f90a7e1e284170801089eb29801d00121dbc3b481fb83ae436a00ec01b032a00720efc5d103e1007600d81a9034e594c004876f0ed2) (q (ReplayFast.packedGroup 6 0x3b9e1fd8ee69df7243ca198b4284670fec49f82331279285e39985a3142d2c3e13c827b161d2d4e1538b529d871ccc1cb8ec331353bde39f8669310d3b0e76189489deb0e5c9304ef3894261e2778c27b07465202777c7330b46544a776d1d312693bae0a294e0972b0e745ca4ee99196150a773d22d1dcb0a549ff4edf90ee220276dc7250ee13b66884910709f23fb2769d1d1072a5ef4ac6490190f663da119c901118a08cc916486d8e7608dc1cc886d24593b4688e8ff709f24492767c6ab25c93b0e26489869d630fec19e4e9b89925302745c71b254d25fe38c897e930f1c844c34e51872e55e43d94e4d91b625047624e3b83ca0c1c0f04e3992ca43f20bac70d0e0605d2708cceb2249383e777845d212505d638781752f911c1e39390650e0e1dca6f8c7991f9e3e0a31dc63b01723ce26f4cec528322b12528c03d07ae456a108c21114a20e4c5274dc3aa6e15e26dac031005e3b6251aca37072628d26c5c25f04c2433a6a8d9d52472451c262422984d608a2682c0752d75119ec70846699a7334c6824d279eba4d1a669cfc919a534167e4907a9a03035c8f54cf78e8629e221bc4372ead328e23a8ca308d5335e35493f28eb31d943ac871299a742142e6907698ab037cb439786988f411c1dc903a98631d543b081452c69039ebba80e72ab1300e06f968733cd2dde187967495bf13d420d8542956f2d1ca068b7a95533d2ca448efc95430fd41f980772bed2a5e0138108952b460480784fb22d11d7622784ba87df1d743a8871285ab0b541f74a83859a1d0c5104a798e4e53ea521c4dd0a81288e1339902942f1b1c9214a0386aa5044900931893fb183438e91d893df18343c182b32e96469a4f0c7232a41269e931944f2355261e15997fe92e71e0c7d24971b2f62c2a491c1670af123b625491ce8f6f2b441538a3e8eaf6324c39468f876643e233ec2c306aa50443a1987c8cf72a3c54b83df151519c616a8d5c8cdf1adca3d445186ba1142335d117209e173c88f4667a22e413c2e9910e8a67199c29985cf0ba245ba333d07920fa173483845c9a44260522e0c25d0ccd153e0b385768a6745d42e9917e8a27098493e450d91b6275a25bc0bb2f16518a1f7ccdf093e34221bdc26104b2094c844434d85ba0a2458c432fa0b2643481f42718b32132c33e424d994a0e5c6ae420188725aa20c0c4350301024601e8423082e3a6a00dc5490e82006c386958301220934cc7827126da16e42c3820084e3024400d838b071a09c434787cb11d90bf64fe8a1707be2782126c0910036093417dc5872f350936048801b001214d41c5838d04e21a3c3e589712e3e09342e08ae2849b0024048801b04e21a3c3e5838d071625c42a49583007a185412682fd00361524ac1827101221a3c3e5971f00120e343b4838b12e21c343a086150e121bf4c718ebf2fa619c46544271812206843ce827105f50bf66a983df199d0bee00d870d01221d0430a87090dfa0e34c71803d00123cac3b78e291d96187c574427181221e7400d869507e2163c1c5837a81eb00f401a8db71ba6010407a424d9302186cbe687b7130d0806942979b0322018c1f79935097903d609880e126a10246286809100361a6c004853501ea0bec491971f070e5004335832e81eb024400d86950e1a1c2430a86fd0a961d042a48009070e638c33797fd01ea3b043b4876d0402145428885c90eae14cc50142018d2a5ff401e80350e1a185c30d998f2a8e2a1412690bb04e201e405b8e251c723afc7258043069a199a07ac09100361a540048549070e1c343a086150e121bf4c71866f2ffa560c34d869d0e1e1a340d381a1032a06a4198838501ea1da43b687bd1ac2144c1df8e4c81eb49d485181610a2a018c991409180361a6c0488549001214d407a85b704010bee2dc820081eb5c7c34d82010b7203d42c2897281eb29e41f7979a8123006c30a8617001203d468d8d5b1aae354c65287190d5e024496c971e81eb152400d95830d361854346800905fa2b142a785930a2a03d417d9961096e2b6a07ac69b0e1a1c3c34681a7032a03d4198454f80120bf4562867b071e152400d95830d2a4d143b4876d0a9e55d4bf9819900de4dc22a7c00905fa2b1433d801b0d2a4d143b68769071e1524ac1869b0d1a069c19894d926e10bf62a4801b2b061a5438687410012153c1f885bd0eda663c40e82fd2aea06740cc8958930f64d4be681a3247d0bf64c081a906f20bf2473c73507360ac48d9487da5325a3a3dbc0490a1e145c08d987e8d7f2ddc14d8c028b83170435f8a9911ce2b6a338c39700121edc61d887d16e5190ec9e997a8037006c286c0093069024638c8791126e47445718c0925d6581c63989f51881006e048838b003512de28684b71579006e048801b0012248c32189870eda2b1468a85bd075605cc5f38ce718d2165c1cc8671034244f24c3c3191589248e3a084cf0b6e603c3af8f588c87024400d80090a6a190c3b685330b7a0eac491867103d6261c6a693b32831261e94a91cd1a0d248ebcb85973319190e048801b00120c64299c51315e62b6c55d941b25e9144e56d859715750c661d598088123144c00d80910f960024c688ce7192a0b3c3e58d150b2e2b142de990f01b22f9c8788c691a420d1418c4513803602443e598d1003602443c387230012) (ReplayFast.packedGroup 6 0x172c38186fd013e0cec3ba4d798e06185430b86fd1af1027e00687030c2a185c37e809f035a17cc6bcc7710a5b4af49b4433b8be63d7a072c0d50149027e2e58f5f035203d2035ce9500790036035800d2bd101ae6d985cb0c2e186c03581492b62385404f80e50072063c76686030c1604243b583552ad237dc96f8d911b81027e006806b2b6238542e586170c3606c46d587cf0ed61774b8f8dfb06aa55a404f85e30675027e34e870f070600f4c4793e706f219c47418d791c3657bc04f8e2e86774b7c381870d0c2e18646db852d1b8e0cec2098da49b57003470a806b2b62172c30b861b0c1237ec1aa95691bee34c62f18dc71b5636dc38186fd0ee236cc01e80350c2e186493e833b119a13b4b24965d1c0a37146988e009bf748842f1803d07ae37eccd98d770ff2378a70ac00d00d606947334df7b3ae623a6e7cdb71b83178c6c64dab9c52094471f4d959bf604f4731406b801a172c035800b9b6600f47318e5f1aee002c6d8406b9b2a00f41eb800d0b96064c23f806a93874b2c6dd40879b6e00f41eb8e6f1b6238646e58f9f04ba4d02035c08732e601ac06d89c29b2b00342e580f49ae338146d395a31bb5270e01e8e63259636c207ac03d1cc636c4ad18de2801b00340c68d95291e64b407a44c584be096470a433b9b6600f401a8e7a81eb00346b88d95291e069c30190ad1d1a270c2e584c5067603d407199d702490cee4858db3007a00d4381870f29064c6419d80e31f4e589c2768e1f1cf536560068dc11b66172c30b861b0ed656c417981a724425cbc2f18db725be371c6c645e38bc6389a6c6c03d006a59747034d7183460032485cdf71b9e3812006cdb30b96365400681951ec500362e58d951b56242ca4797d51b6638d46e08e370fa20034cec8d71008636346d9803d006a59726d5cdb3007a38147018dab1b4d0036a4798cd138600326c6c25504a23852006c70f291e5f54181838f061236cc71a948f1c6e00f401a869d070e5c44ac5992d098a520c6b88043001a36346fa812309da39eebd58fbb1c0936366c68db3807a107c2108ea09b2b06a4757490b807a0f5c6e087cf0fa2172c3b595bb1b2a3aec0d68e7b1cfa5c7c01e890b0ce236ca73ec3872d42019c032835e9cf70d541b9838e9b6739f46d98e7b001635e21b9c7030e1e5a841b992889d773654757c1910b963d7a6cacdc10ed61f442e58d949c6f572cae94e35807a031c76a8e051c0636ae0058d6c801b010c01e80350fd61fb495f884f047252cc0068e212c5235ba33dd71f007a18541cb867a9b2b06a401e83d72b7600d430b861b215a3654ab495ab1ae2010c6d58e051b4e3a7475d4dab8c2e186cab48d71008600f401a8eae9ae300f46b88e371c6a002c6d54fbb807a00d43f597ab257e3a846f5896d1b0136560d490ad032a00f41eb95bb006a1a7438786150c2e186c1aa95dd1ac20e3cae583851b2a5cbc1938dc72cb93d8e01e8eb51d4a36ec0058d829d7704e490f4d8d807a00d4ab28d8d1b223abeae5965c9b83182c0d3860b0b9636260d4803d1d76108401e8ebb1d5e37040058d889d3b00f41eb95869bcb00f41eb8ebb2b123abc6e08139019613147b14dd9807a39f46d995a31bc915069ba8415007a0f5c75d95891d3a37042a08dd89f731e74198434184da48aa07acdb7007a185c30c8eb51bda38947258dd30842096c1a080e1103e03d4b0084ed2c923a5a7d7c4752c413eb66cc948e9bef04fc09e8df69c4f38140998dc49b8f010c0208dc69c2756ac13082593392577471344c584b2094c709406380d2018c2624fa9ab32662c5854fa783b65c3236ec6dd17920e546424fa5aca65e527ccc5250a3a4eb2571c46715c53e5ea26885e9f2b01140208fff1f96174c8004f91950a634c54c4f8d81ae47ea7c5c42d23153e2623a84ba9d2b105c2108e949f0b11741a64ae3954e2b8a004c00900253e0e6418cdf07462f1a7bec2570109004605e801083cf02c40f34f7b8e82151ca0b430d861a3f7c7f5831321653dde64f85a519190c367ef830f061a3f627b8c64b33593db62968f6d0e224fe27b7c0310fdd3cde89190992206556cab64b95851e2e5278bd0b305223d2a6f8d04d1e6e3c5a3ccc7991be11906cd186409edb1be437f852c9ed31244a314f619f7245648bf4f5f807a36ec6f695a31d693d5ecea8f2f097d0b56640839705a937c67e78df102663dc27a4cf571e9245c4211914c9ebb03749404f57884a3d5a120d21d0482120c03883ce9eb300c40198f8c848309042414f57883e109c8aa4f49884210a48a84f3f884a12bc9588f3e9e8f0984be2454b8a96152403c4f438cd24ab2796c041007e3cb279ec043007e3cf27a0c11f30292e561498f3c8ce30e5c5ca42d585aa19c279fc4250a853cde2e785cd20953cce85597989e63446427d8ff49e5f01bc9e54f2982865382793c1391ee93c8e665849f19e93c861cc8c6e89df13bcbdc4e118b7e3842436c2b1068e21b278fd287170519e6917867931213c6e9d1976a996b3c6c65a84a919dd3c6e25294449e2f44442e99050840b236c102487d874621f4c5f4f118c3e198a488c77f0daa09d44884f0f89ea14047f84f0d87a2104a2d3c5a70b4a168c67745a799ea169c6954bcdb2ae168c2d28bcc9e170e74d034f0985362daa368c60f0da225ba693c7251a4d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x185404f8e791ac200e47148ecb03da170201cc03d07ae56ec30a8b7b199e354c6b599b707be187c10c8da91b7d00de006876f0eda1a54381869b0e1a151c2ed8eb90af65c7c7638e790b4d003601c95e9001a0634031400d807257a401b80630072523c0068195010e564201bc0630072523c006870f006e4194ac592f313822604537403780c600e40068195291e00dc043cd990876535a01bc03d07ae36cc23f803680c700e4aba8087034e018c043c0392bd1018e01c948f0dfa1c0c3ba800d007a1c3c3ce80631b323ebc127826d23da36344e180871c0a369c6ed8e9d1e7610844dd8100810f523c30b86150eae115c6cc870f23da1bf43818775010e040c34e870f071e60043e940878b9e34ba031c039291e06a4bea8039121600f404f84c5011a03d40318e031d3a25ea031c03d07ae018cad395df010e391caff88130ffa3732046c0391ae2027c6d9803d07ae377c1df8dad1c92391c26e83e080c713146d9803d2b4e577c1f084dd1a5d00e601c8063031a399c01c818f00c7023408281b1011a018c01c95b102920bcc91081091baa036c1568e3101421dac03585e31b6e3ad47128ebf1ba63a5ca21881f2c0104160468d7900710286760808d80720694ad881a733fa00f401a8e631bc636546bb8e191c5a108414480432f5d018e01c8063031a399c01c818f00c700e4031808d2b2206c417992210bc600f47038ea51bda627c6c1408d811a1dac03180392b62069c1f3408d801a018cabf808d0e1e1a3437e87a3007256c4381803d07ae1a6c241870d0c2a185c30d859105fa37ecbe48355020a55a498d8d3103b24f9a046c1a70071018e031808d1c0d018e6d980392b62003401e80350c2a031c031876b011a564475a8e251d7e04f412e861f142a5972046c1a50071021e71185d31c41018e01c81a51d8100e60508e070a5a028404680391c6e003403181b50a5a1dac6c4800d00720234050852d1c6e018c6ff8dd5055a01ac3b5808680c700f41eb869b0d1a064424383730f96018c4ae82fb13020de46ea95b30cf639fa1bccacb0b863af21b9d9cd018e0dcc3b5838f007a00d430b861b05ae0d741aa95692bb24b7c6ea8dc7055a01ac3f5880f007a3ad46dd94951ba50286050876b06f202340c9803d07ae18546c48d6086f302340c980a10ed60de43ce840d9b120f9e01e86151aee3864b228e6e86f3003401c808d014206543b58d890326031c1bc861b0c321644031864e86f3115c01e8e631b6235dc70c8e6f09ba0f9a050c9df011b02340d7808d1c0e0234760876b0c361d8c063803d07ae185475a8dbb1bda3afc21084dd01be384cbe989ff31d502360468039035600347c4408d801a02342c786170c2a00e438186fd0f3a1d5c3b8408d807202340d584750072003425d408d8352270c01c8e37001a00f4386852d0ed6363425d8457277202847028ddb1d3a382c6b68421116a098404640a188ae1dac01e83d70142578cce582610206173c6f58d81081a36747184103807a36f475b8def1ae63612050c4570ed61a7438786170c360de41c2838f05ae0d54178956925be367401e80351c6201ac3f592bf020602842068d6a820700f41eb8d6f337a35a46be81031b0d363606380c31ad914b630a87030dfa1dc430b852d007135ce26e8d729ae335c401e49c3801a60da1bcc7bd0b7e17141bc8dd48073003401e83d71b6600e423f95911b1a00de7b1803d0c2a0bf401b80db13863ad26c6cf5f007300e40068d8d2afe38242b3999d1b2300f41eb869b0d1a3ee26c6c0391b1a064c0054d8d832a00e24fcc523024d0cee34e870f070e0c1c1c240f5abce35b201cc0f500726674704800d007a0f5c34d869d0e1e1a343ce87d306621ef42dd8dfd070a0cea07ac9f901e9362601e83d70d1a186c13593f693f300e4006803d07ae1a6c386869d0e1e1a34cb0879d0b221f4cc2385bb0f7a0e146ec833b871e0d54108409f818e032c7014039aafe00e407a409183b6517201cd57f1b110036387800d013e00e4a478d9900e609b40489761031a0bfa048c039291e00346cc80670dfa1c0c3ba85f30fa2027c38791ed2d4202446ff8eaa812300e4a47800d1b321bf438187750be609a412785cb1b6e37546e382ad00d627e201cc00d0122052404f976106aa063caec8dd5055a01ac2f180390c2e186cab48d912b62172c0c595bf06761dac96f8d8c941337cc0d149f99c6e3632048c9f9001a0cec3b587d11c6e00f41eb809f0b96185430b861b141206d41b9838f06ba0d5417895691ac24b7caec803d006a36dc6ea82ad1c620244b2e4a0986761dac00685e713f238dc04f85cb007a00d4381870d0e12185430b861b0dfa37fc6db8dd5055a38c40488da5141209ac8f995dd05ae55a4ad587eb2cce203c6dc897d1ba1282604f8dff001a375415680910322021a1b9c3731cf927e604f800d0be6277e0ca8e72834700f430a89df13f20f7c504409f801a00f41eb87030d361a3437e809f1b561dd4a478d990be610ec0378e670346121c25f4dab801a0cec2f9809f1b5606c417992211baa0ab43b580911c62178c6db87d10b960e3c6e0824f1b19370634e870f070a0cec3b5800d0be6027c6d581b105e648846ea82ad012238c4ad885cb2dfe0c9496f8dce9b570cec00685f3013e35e60d18e66867735e4006409f801a) (ReplayFast.packedGroup 6 0xa84370936707be297c32c930e938b16c43a393a90c12632c4e1d205085a5a6494198189383164c9e049bbb0164f02387c70f0b022b6c38789b78b020a8452d499985422fb24cad19b0c1e1cc492b9693124e0e44139977e932326448cc49818e7e28023a5c6690e951c3e2c5858d2e7a1c3c5568aab080e2a7a387c58d13021c3c5638af314ca46641ce899191b6253cc9b4981aca6298c5058a4692f765dc56249598e324f943c7490b8d8e642a47fcb072f2d21f610e80388f471e1435d8d268f3b2ae43b9caff08111d8e150987a8eb33b647878f308eaf30041508d4c87ef2bac1fb83fb27362bc2389c7371d611c3e2d28abc8017002c7cc470d80163ca2384c00b1dd51c0e0058ca28dfb002c3ac46a3801630c234ec00b21c51a6e0058cf687df002c1f74695801629e2346c00b2ab1039e00580e68cf7002c4f0464f801658d231dc00b29c1187e0058fd68c37002c47f461980165f4230bc00b3039185600595b88117002c04543e980160fa22ffc00b2bf917f600596408bc7002ca5545c3801651522e0c00b1cad169e005976c8a83002cb5a44e78016139a296c00b27590bde00582f681e7002c079451b8016595a173c00b05cd0ca6005832885f3002c17c4505801659ba262c00b2aed130e00594de8927002ca9044838016539a235c00b08d511a6005846888ff002c90a44758016146a206c00b0d450f9e005871287c3124cc9b43b7878a10021bcc39b15f50dce012802b08a624d21a6c9dd2f910d06bb998f6867724cc5fe433988526812121ccaf04862ed2180c2a117810bf61508bce85f732149258c7e855b0e5c549424398a6258464141a38d2e11541218652833348dcbb3418d957a1284556417580161d94afe414984ba3c42088c6d51de1042636a887c820b370c93741038e3e27ba080c0950c7503d605c899081431f447bd409f8bf653d2046d233323a49e2043c03f21dd01ae00d92ce80d304f49624067806246f2032c0330b81018e38e933e809b1d0c4ca404ba5360ce2024c5a10a0900f635b922280731c7499d403780fe3152006c4dd0221002e00580391ccd002e01b800b001a006c01e85fb2a0100f601b801b0072002c026804900d2003401e83d708fe51b40d185e51c8900e601b800b009a012c024800d0e1e185430b819b00721db43b495db0342419498092f3138a271c4db8d9f1bba375a01cc0f51ce500de005804d0092003401e806b006e00e40cb8eb51d2e374c5218dba807300dc01e83d700161a6c3468487013d00de0058067006e018c7d64037801a0684387819f0336002c30a803720ca4c04043403780160134024800d076e067c52881a31b4a00dc0d0870f033600e403280670e061dac50981c9251236248f840378072002c1db804d0092003401e83d70bee17fc2f5847f006d00e6005800d007a0f5c38186fd0eea023404f9935033a065c01c409f809201341db8a08811b1c0c37e877500c700340d0819b00731c3c00580670c3618541158065009200f48f883091cc636c46f38dca806f36940d1400b8072018c006819b006e186c38790650c2a067c117800b011a1da41f3408d806e39ca005c063001a002c2fa80d73046523a031c03700c6003400585f5006e1a5437e8d010312066c0cf8959011a5a6c40e817519d639aa005c039006e002c006819f03361c3c30a861b00c641941178086801700dc73380370e1e002c006819b20ca067ca47958b010f1c3c8328a51007a0f5c6d88e191aee66cc1a68e428017002c01cc0371ccd002e006800b033e00dc3b5840c80171c0c37e8771001a61dc03880370d1a1e8c386870f001606240cd819f14a21644be4808d23d5002e01b800d0b96066c0cf800a806f0034043814f003600dc2fd8300806f021c00d800d029e1c0c34a86fd006e00e43b985fd033a06840c381992f36475c0fe8959011a1f246758ebc811b1c0c384808c807300dc043800d339a067401c4037810e0034387876f0ed200dc07a8199033a0c0c04f4087801a00f41eb869b0d1a021c05093130bfe06740d0848709750286006808701ae1c0c37e843b30ce1dd42ff84c2811b071c0e199b0810f00340cc8087001a1c0c37e8777339a0684046803d030e3ad4752959f1bda36ec6c199a90186384c4cc84dd206d021e00681990142021c38797d5060503d60d0800c8143021c006958b03420664046809f807a0f5c23f8e4b1c4a3a946c18f851b7502360ce800c810f36cc30b861b30ee1dac9ba8e31010e0b5c179941305e255a46f2408784de1dac00698770d1a061c0cc81a131fa0e3c19d854080c71db473940378e06185430b86fd06821dca006c00d00c600dc3b695e880c739cc01bc00d00c61db401b957480c73b0401bc1a7006d006e2a3801a806f06a40ca800d006e17b400d843902c2021a01bc037001a00f41eb87030d361c3434686fd00c61dcc2f7879d032a027c01e83d70d361a34031800d0e061bf401b87730bde023400d801332c200f430a8d910b762b1455583df15d1027e2bd8330811b018c00687030dfa00dc9c68772810f1c0c38485512a02051ccd84063806e00343b48f2a806f065401b40398eda00f41eb86151f5100de00680370bda10e400d9034806f0034ce6803d07ae1a6c34686170c3200dc00d991f03526584718800d0ede1db401e803507ae)) (q (ReplayFast.packedGroup 6 0x18e215dcbd9182e2fd4c7485a106790a5e9d48c170e72183c15c844509964d143618781106e09e4588411185422eda080c58b02021e042da87cf28d64ea49a293ed27b61b0c1c881111986320c62d8bc719b6132c38c82b904f61ce433b82ba82231e0435a811109961c64cc39255266e1bcc49f893d12de09ec1b18ba327c23052088cc69192a2f9c6738d21057209ec11b8739052e2202080c58b0b6a51ac08089df09961c643c087cf2752622449e82a117522e5cc988bc4820316d408884ed0d5216d42e587cf27524fb430486cb1956229c1c8849d0216075c029831b05424954153893f114623ccbc986e11d0e04047b284071e710c6e35482bd0f260a8449f893d17362f94479886b05721ce418d83dc857b0a845d641118222277c38c836d05422ea49778b9682231aa43e7873d27521824365849d0222495449f88f30dc219643b887790e4e3d5a15dc60f0d11044635482bb0f2624dc150926b31ee2f2a046c5810b1a02343ab82bd011a06342c5858d0222359466e8d23195a15541cb86c51a7216cc08f852b1832591c13d8cdd0996289c5148d07305a16949e288d926a61bac3988d5f2baa358c3528f428d8b275477745558b1a023408882bd1aca31ec6568c190daa09ec9144111811a16342c582fb0b1a162c04682bd0aaa1b1435584450f364b044c885a502222f623cdcbb7073a26442d28c8e8d8b33145f48c97088a1aac0884555811a1634b9b4407827a3d1a1eed2532a3e1de215ec08d0b0216343ab818d011a16342c582bd1aca337469183dd02e6306469c86d5073a3bba1eec4cb1aca31ec4a28d0685f70a9c5a642bd811a1634993428585422fa2046c08d0b0223fa121c2a1173d02360c685810b1602341218285057a0bec1078cbc85f7111435a82fb07ba492c92a9225278224fc49b815323365da41c88f770d8a2f5a1eec6b52742326ca308bf285f73254a308be6857b32bc6928cdf0e321ad4bd6878f126e474460d960728263132142c2430b160a1415e84070d520beca308bba85f71aa417d436d85422efa15ec18d011a090c1428407088a1b1c15e922502a6495449b919b127e1aa41ee9769072215541b6803d16011c3e09a965c8aab0a845d543dda4aa24dc8cd893f0d8e4aac22286a907ba0db43378b0487bb1b1c9558baf14162cea1b6c3a331521bac91842bd880e1aa415e946117950aee1508bdc850b162cbd3808d031a2fac4e0858b244a054c142811f03c214ac71e97ad0c110a1638c82a11201090e046818d0b1605cc9f2824327aa5c7c3c9893724d60a1466193a1198d0a1696a85a317e6282c5b54243811a06340b9971f1d8a24dc8cd91e1090102360c6858b011a0a1415d82432f590aee2c5818d011a0a1415d83dd0e32622449b91d1233649ac49f84cb080e1aa4338890b2dca48c437586ef18a20db42aa98a917310f7633883dd05422e6a1eec6a90743515caa242bd975a282c59c42bbaf5a0232142c16505765eb414282bd18b62e8c5058b30857b4e844738959126e466c92d8bf32e062e4a142c16505090aeebd682bb0e32622449b919b080e1b1ca8a8c570d8e1c64c448937233654542038b9914162caa15dc2bb18b22e6c5058b2c8577101c36386a92e1e0e6c4a689492dca1f84372871b121e2d0c4b7827331b6309a046c58b011a0aec15e82438742090c62d8ba318a6111435a811084871c643398242874331a43398c94857b32bc6928c7d0e320e4c15c8e8917110aee04685810b1a4c340c6858b2e3e059414282bb18b64e844738cc72e06308a15dc71909960d8435a88bf1e164f0492a92252496164c49f89370c12228c24e97932d4a01fc1ec8c630e6a258433a82bb13660af4c7c428598d2330c5f3994b25562584687871b2e0630ca046c6a90b16172c04683b1050a19c489d905f027a0e8438c93a11216255cb7298890b2624fc30488f3093a62c40638f470542268a1d0c4070742277a142cbeb16660a8438c99dc811b16042c6930d031a162c0b2870f0e325c7c04692c905422e5a046c719311224fc47988a3126e24f44ab86c709960d843548445011a26f44ca85930c121274bc996a53162030c03f83dd07be09843318905120e238c41192bf02b2484ca3c80df00c20a143cd813d1c1a25ba480cbdb25ba2fda387cbeb080e2f2c6598a0b16a11b164f998a887434f243548ce9190e317c5e583a132da5b9413d894d0dca25ba1fbc2a117bd06360c683f70b022b6a1fbc9b7031b1c3c362858d031a1eac57b8a65157a4fc454d858b282626e453a8ad31202581a0c6c58d15e61eac2c5858d13762bdc4e28ad3155a2af40c685a125ea236445188af2c5a0fdc85e49bb8b1a2b1a362c70f0f9e1c3c2c586c50b621d1c9d48609319626e44e146c58d8a162c5628aab0e322aec96e8ad08d8b162c4dd86c5137316c430493a90fc632ac19389690ef25a7439298c924151b1635489dd0e321b143c7893724d62a8cbd28a9e8d8b1aa492a93c1127e164c4dc88a311e618249a286c5093a1a2c37096a50542196432d83d7255a297a4efc2a1177926ee4e286a90e7a26ecc6e859313ba277cae48a9e93bf1cf44e098dc93bb2ac45608e4d31ed26ee354997713762a8c54f89c78b4257224ddc9bb0e7a1aa43659225278249540a98593127e18249a288a311e6127434586992d4a) (q (ReplayFast.packedGroup 6 0x11a638184690a6527fe4ff91390ba644c24ffc5cf22591ce639c89ff291a280a39cc73923e9280e7ea85d3201127fe7db948d2015234e9a184a911a527ce1ca8393173127be2ce99111e3d1a9e35398c482d705ac2ea454981ca06b2278c4f10a9126fe85c831321a126ee2c089be936b1ac44dd499b8b7626b24c1c98313360a6c4da4101875a04024f2d135091a44aa368c2750da119be369866e93c3165c95041a38346546a4eec73d0f96505a4eac73d0f9650da4e2cf0917e5270694987908203478c0fb8100860714ec3ef42ff86060bfa4dfc5ad0aee15d434b87052a1101d603a89b292ef25dc1f3432986521dd24ded8f1252e1dc2258c27b096126ee26584452715028e0b280a293730fec89549b790ee2534a3346ed8b3223644a686ed0ab10eceb9d83b2936706bc0d989a381a607f24cad5670f41130e261851927a125e607593c692e310bc2ed94c692df18b44bc869c906f038c09296d7106d25a622b956a92c33ff407f495d85ea58424acc3c5006a011412e806111225edc254806492af010c9b14953aac606aa4a2c0d32fe524960a5970d27ce038c910920f0a1e1a52487c46d0975242ea6e94628de7208440c88d110561bcc2a1490189ea01a22d4d6970b5122fe43d9606914f0514b1e4871825e5192435c13d0852173cb2e48698e821dd48ce969c906f143c17c479b88765d5a042c2630109007609a801c8df713b49c74323a7ce038cb86832d06461bec28783e68eaf032c7b44739959a3eda338c7272e164fe41c886708def0f7c51e46f380b207c2356d2a50ae91a2607083150219190e2d8855a8987130c90b45618a8e004a2adc08d0c09155e04686028643124419044ff9f2e2482278c4ff09e2402a2a4d16509e640121e5d64707961524295455597620a6c59e44b18e6e155224cc7410b4d0c0e0d3830288c309ec4df86e50dd2453c76f435397c20a8468d424d8b660d4c2dc85bd0b26093423096e3093233f468d8447072e467c6ad84b118825a8c9ae8cce89330e5cb719937129223548d684991a32642c8cc8d55199a5a8c4b88c3c89331264353860d072e64dc4a491ad11aa5b8c2ab8ce5233232e4b518c2932f62d522abc397326e253422395d5314e2c221b1c3630ac112661cb993712921f8424c9889072e64dc353860d129a33fcaea8c0a89331c5c38e8d1c88c3164c2de85b30b720d4c1268d411a7a0e5cc9b89490fc211846a18717311111862d985b906a635041cb8593326e25342de824d1a7a33cc4a491ad2dc61e0c2ab88af11461a9c30696a31a26332422184a107be1184486424dadc609346798d41072e64dc4a68949235a1f8424c8557987265ec5b844999a82344cc958d432d4633242218ef2849b12641cb96e3049a155c67e8d1b305e1eca2abd6e32d461ecc4a6894911aa155c67291991971155e97a92a12dba155c5ae424dadc609341cb855b19ca642c67f455b888e156c1538b7c8ab70e5c8cf803d16b909361b08cfd049a356c223919f1a3512661b0849919fa093462084b18c862dea24cd6e3093230a45918447072e09e4356948089330acc1cb9937021225248d6997b16111186230828d09310d4e2d985bd33250bee8ef8b0a831b0d4c0c682fb07160a9c9a68b46880f0ac43bf924f28910d4e1a9818d168a645cad4435385f607bc5a2818d1982101c8e741efb19e161c349895c831b0bec0c68b4506c22794ba48ccb2d6e333c39985a30f62253c3f2894911aa252c46284cd0ab6645c2ac8cc3089614dc9dd926323aa17540f780e10832056425888b710510bee33b98830d1206345a28cc305f60b5c3998ccb1696168c13c87b11296252445e88c5235a4b8c1b286e909ca1bac66742fb968a330c2648689071a06343c2858708ee4ccc3488cd51696183438e91d918b60d4c17d85930aee059c55542fb96962d14264873319aa1c7437b82af0c1a476462d87b1129246b448c81530af215dc3828a0305f51bae3e898d48d131a2436ecc230d970a9c58c46c589ca1ba41b24689831a2d14930873328fa2ef233bcba905362cd2338c153142106363d5839b073a1b741c58a5324da2e5a059c0b33196063232ec4cb0b323c6a322c6eb0fd118e63e785b527d915561fd860f0f06133422389250c8a20dc4558ee50ced13a630787371d3624ca00fc4a5003d13962ca84cd24c614dca2784e488131aa4a9d44079e4612a42528cb687bb6234c1b8409093e6632088c65d022108e61488239101259621b6c6c90fd104463388110867b0e74518431dac66442a18dcad115b6168455d430187265e7217ecf0706423e8a17dc7430e4e193c33e42bba756288214bcbc905362d3a142c3fb0091063631d81e082232e9c1c98bb8811b063404681010f9e5602080c5810b1a04043ab858b0b0204042da87cf0e7a51ac9a293ed0c121b0c1c8849d0222332c68a8c9f17fe31bc35a871904f621c2088c6a905fa0c041fb977724aa0a8449f8bfb11e61c9427441018202162c2c687810b6a1f3c39e946b27524fb41c881111a4631ec60c8d07195a358c26582b90c1e660411b87391a7221a46558c4b02161c9c9cf831c82230becba9946b050a1aac08882a1088a16d43e78609093a4d1434593ed27521cf460b8739052e1c5438e89690ee23044959865912a60aec655811b00d6543c0e681ab135e) (ReplayFast.packedGroup 6 0x53e40ab83110536087c31287f507b61f5210fc63d047d086e04a809c820709e4159821d0d661c7c8d192f902ae027204cc4cb0852108c5d6409580fe112c2af4039810226c4265805104061c7c22286b107be02542e5821b043a3ed472794fd324200e447b802f0132164c29a88a51182117c5e08103093a123a081ccb1145e0acc08188f509ee615210dc9b107be1ac4222805104061c7c4cf89a1043609dc5c5421b8102080c02889b1012a1c7c39187d10b1a292c5c481f70cb62ee45c285931301025604a8b7f244e2d6204ac6b1043a018c5db8ca681030a5c4d880510406087c04a89a1133e0f7c35884450e3e1874ba694cb2386236446b821b0852228c45e846508be2f0406287eb257e026c04086db304d025610f820300a2267c4d0827d17160e2c358861d02a64314117809500c64a7c84b4095933e268413e8b8b07160f7c26586b1088a196438f861d0c1a1e0404a84651142227c45e926b2a1a13848cc82db0b264e94277872f16de10ac3a991011dfe2dfc0cf85cf209102560a9899f134209f45c5838b07be1ac4222871f0c3a18343c08095056a26d422f85351142227c45e926b2a1a466407b82db0b2606ac0d993a509de16343978b6f16fe2cac215922722e603d47a642b580fe086c1b0871f084e031404d87fb0fee1fbc411834f01f62f04461886705c20adc0ac427d87be1ac4222871f04ef1e3c912893f127a4b5c45188bd280e1194b528bc1043601fc21380c51a69087e1ef86b1088a080c38f861d1f6a08747278063299653f447b88f902a6025445288c110ce117ca86829b28ee03dc60e838b218a06cc117858d1c1e31d4b02867a80a30a5c02882030e3e18343c08445043e132c42d83df2a1624b48e386211d0223c447b84a924d62304ba6950d00fe03e4caa827709ea13dc1e3883505660ad4c7c8a1d145e5adc4ed4277843e080c02884cb125a3a0438f84450c4212a421291c711ee23045e084a10a862214463421f97d601464d88cdf0996080c38f860d0f0211141ef86b12a1624b48e38e810c4223c447b84250b9a49ac460974d2a1a2f0403f80f900a2287413b88cd1052150c27b999502b1014610191c711ee2304a8680f92a1623c4935974d00fe0f7c265871f1782239449e892d1d02111431085cd093a109429a8593018a00bc358860d0f02014413e91b1091e28bc13b92af1052087a247d7ad26f909f68e388f71182542c478926b2e9a132c38f8bc11d0211143108425018a00bcae287fb13421fba028c203238e23dc460950d01f2542c478926b2e9a01fc1ef84cb125a3a04222871f0c42173421280c5005e1ac4306878100a209dc41489cd2b8a1fec3ff88b90966123c24581590fd20f1c13e87da939b1e0430684cb088a0f7c358950b125a080c38f8621238e23c447b8e81084a1734460926b2e9a01fca8680f900a209dc4148d09043f49acba684450f02087a13bc0c5005e22dc3fe84b30136123c24587e9078e09dc3ee42038c3a18343c08c25139e273461a84450d622b5c2658bbd0b962efc101950b238e3a0431080c511e223dc212926b11825d34a868bc100fe037cbc3880d1026208c45b87fd24fa026c15284b3043f123c0ac82790fd1080e6128bbd186a080c30e8ad7127e1ac453b92551776313a101cc350d620f7c22292d71146501c22f943b04ba031410f8081050e52a4101421f843e30d25e0c4cb07be543409c84e0977f1ac461a83df088a27344e79199125a4dccc9088d911ae097421488a3117a117ca1d950d018a04e43f5883d0406087e36d8c4c8407080c143821e977b309461a8c43244e30b25ddcc3507be11142c697ad03ee2ee42c9919926e6236429a88a32ef2182a5dcc6050c0e14d424e89b4976f0acc1ef8e4f11ea23c41dc98408abf132c13c82b306d621e446d855e83d307a40f180cf01612ed662184a918492d363b18b5f05362f9a376c6c7088a2d3437644bfb3aa12fa253cbb1094e35025d8c599135912fe7978da3097e05343054baf8bbe176c0464afd976a0a9c57e4bad8e3a4cf4270464f831a3342196c2c30e4e5c34327832d20c92eae3a78694941b172c5068d4f0b2a34ea5d4c18d19bd2e9e4458a069737050ca794b97820218e25c0c6390f9e151c08047cd8b621d1c3e687c10d16648a5b8c5bd32092d7639382c51412636a4efc9df19852d3622284a930f12d0e3e5948687ef0fdc68a4b398dd21b8ca814b338e36526a2f9c2b3021117be2ee85f30bee17bc2ab436585720d924c1c47f2fb119c64c186708aaf260c2ab455b9306156a321c9830c8502364c1808c869b260c1a6437393060dca596c98330cd152e4c1854a9657260c7b64b0193063bb2082c983020911464c1845095ff260cb574afb930661ba570c98315c12bde4c18d8e87d3260c1f4427f930609fa578c9832bc12bae4c19202959b260c5c041f3930607ca515c98314552b2e4c193be9583260caa44aa393065bf254fc9832e6129e64c1970a94eb260ca124a6f93065c02532c9832dd91cb64c1872c94bf260c8f24a5193065b1a521c983248d28a64c196be944f260caa54a159306555a509c9832a6d0c164c183049423260ca774a0b9306548a504c9832641280e4c1924086b3260c1ac493593064652381c98324fd11364c1844c8a67260c49a402d930600b203cc98300f1)))) (q (q (ReplayFast.packedGroup 6 0x2a2037c24f00e601bc1288df908660064309861124ee048409393e71bc2008406d80ed1b5e09dc0188e4115ee47f47368e2b0852010c05789f71b260b7604187d484a310cc00c804f0c2618440a192bb00ae035c1278de104a2514c9e393e70042036c0768daf006209dc7208af723fa39b47158429008602bc6c980bd010646a213bcdaf0042093c307860d04ee39b4136879b1c2e38ac16e883b052202bc6c942779b5e008427684331ace18443078429062224144838893107a10041118e591cca385c273846d0c61094600c80571bc2093c0a186130c1e07040df8e531b2602f414995eb100a212c44b823b1c56099c21b8e41062239b211ec1250a3639c2110c04f0a85077e3098611024a036c3ea978880b74e3c72c401984ee38ac1298333003209ac18486130c1e09dc715823d108e016c6d7803104a239541938e530086077c730804f2daa397421992bb077a37e200cc3090c26183c13b8e2b047a212441e82511caa0ccc0a281df1cc2183470b8221062e10942148e5d1cda09bc00c82891ae90c5e18486130c1e09dc715823d0c1a0ccc02d885111c6213c6d7803104a239540a28043009e1fb405b8af70cc639b2128c33304ee38ac19a8daf01c60c5c12889af1c2d0cd60ef8e61084209dc71583090c26183c146888f109e094c11e433384ee38ac0ef8e610612184c3078e4104aa08f44248889066636bc19a8e55066f108414643359c8209dc71582550612184c307823d109220f41998daf0446385ca0e81df1cc2214447183112f8639b2111c6130c1a0b74111433383be398472083090c26183c13b8e2b04aa08f442888e3062239b46b383171caa48844fd874312dd0c5e18486130c1e09dc715823d108e010c0ef8e61009e00d421087df1cca066c0d28df9018235d2188c60f0c1a098c2148662851b184430684dd07c9077e02d828d062238ac1958e41283a077c131825b0dfe39b470b921b040e5fe43148f4323410c46146825504ae0bd672082978ede39b2146c05b1b5e00c40a38309009e184c30782771c56010c11e884710560a346fc829705ea364c05d87df082a15442e5804f30b50bd614b828d1bf20c24309860f04ee38ac11e884710562124021805b1b5e00c40a3804f0c2258c46f080df0fb201fc6ba80cd05ea075c0ec8e531cd2017472e84390aa20d642fc896485eb58c46fc8daf0062051c027972b005206bcb118e5505c63974064841f0fbd0b8e21c94b4852f0a3418486130c1e09dc715823d10a2227402d861109da145408f85171cd23964b3b84051cba12546c99485046206aa146c3090c26183c13b8e2b047a214444e8611051a13b428a811f0a2e39a472c9677080a397424a93351b250a3618486130c1e09dc715823d1092010c02d8daf0062184470e8de101be1f6403d8083297e364a13bc3351ca60cac1dc8e40847f145c72c8045009e04c420e9664845f0eec72041df9ace0954131825b1c5639b470b8333066e25da098c6110c1e13b428b8e59083a100202dc05b04fa37e202dc05b02570efc720405d8192077a02dc32706565324910404f8c26183c02d804f1bf204d409d812f1b5e39046e4805d06120cac9108e2b29260a3202ec04f1bf204bc6e481351b5e04ec720813d1cc204ac6b38836809f09dc02780571b9204b40c18dae80af06dc4bc404f84ee015c02e86111bc2013c720813f026e04c47308daf1b9227b49f3988f1cd206fc27685171b26396402ac4951215013e6f0827d1b5e04b46e481391cc2037c02a804f00b6184c30882971aea034c1718905108e1f540418d93037e08bc11f8e2a85c71dbc736805d00b60b86307860d0cc50a5e6f0827d1b5e04e4730876f1cda037c02a804f00ba016c30986110c1e183403f87d9120e198a146c6130c1a0a5a13bc2771cc204e4146429785ae0bd414b427784ee3724096828c85b701fc15bc1971ae90ad60c18de0852f088c70b42778612015c02d86130c1e09dc0db81c1037e37847298d9301060a5c715823d1012584a14bc32b1c8204dc146cdaf04fb066c732427786120154027805b0c261844307827d1b2609dc06d80eb01c637846d78083026e1f647208849065608f471542778612017402d812b1ace184c308860f2a72528490784ed0a1e396434a84011136213c11e827684fb017402d812b1ace184430780cf1bea54e4a50920f09da143c72c86950802226c427823f04ef38ac1958e41244204dc6d7423f8c26183c11e8309015e008490b422f8656535450c421f854233f20ccc6ab0332495210dd3771615080e22186c90d56228c457890d08c60a3498541558f960b3c5a1800916c5040e162867081f7151c2ab40f9a8be088a001c0c90916000a04cc0e1285502561cb8279308502063c0844706d90146224844b0fa900e602882030e3e18343c080811362132c01c89e913ce2d3c64286b3043a0acc13c809902066544145826101f2025404e80fb0ff60b8c8d1884b10ca21840aa92d723a220d431294f907b61f6c3f98317051e087a081c2b3043a1acc26586590e3e2154429885910ae2394431897323a21f9449f862505c60b7c39794f909ba0d1418891b118ba338495197ad1312337c66885d70cb6263a07cc2790566087435984cb0e3e1fbc3ef87fb108e040c07c821b0516215442988e510c625cc8e882df06d6) (q (ReplayFast.packedGroup 6 0x13b400e8895053e396428b8e6109ba26a419b401d8032003402b8de101be000472a80350c26184444483371cc2145c72c80451cca1f6403f819f1ae900360008e55006a184c3088df900de00746d7800d1cd207640ed81cf1b26394c6f0803f0176020c06f98f90fb2200c1ca95ea801b00cc0068df90032359c2e78e611ce2051c28d8124806700746d7800d00de37e40008e550032183c276811b006639a42e78e611ce2193472c8045082e0edc44987691cda09844fb4033803a36bc03780011caa013c3068515039e148c7308de11cb2137406f8960803b01bc6fc80011caa0064307988f09da0074734851503b2076c0e785231cc2364c7298de11cb210841db8883100a5efa00ec019311e13b4071800d1bf2000472a8035009e359c30785cf1cc2399432696d70a1e396417c81a5008a105c1db8e411aea224c12f80c10fbd00360378019001a37840e681cf1ca639a400e8daf311e025c27680331cb10076037800d1bc2072c6c980011caa007473084211bf2013c1468889105a616a006c0011caa007473084211bf200346d784dd051a4324b0e400d8002395400e8e61084201bc00c804f0c1e623c276800d1b26075c7298073012f0064c478df91ace488439384c505d208ba006c019311e13b40068e690002395400e8e61084237e401a804f1ace184c308860d007e02ec91082d70e4e015472c85270a3e131434e82e91c2e390412d80f8801b000472a801d1cc210840378df90032013c30781d91b2600346d7988f09da148c039c5431cb2231c44983b6803b01bc6fc80011caa00d400c804f028e00749ad8de100e639a40ec8d93007e02ec04181de80e7051c00c801d1bf2000472a80ad009e184430784171cca0b8c72e805d09165744415401d9bf2000472a80351ace1844307860d09da145428785190a2e39a472c8045082e0edc44a889b1126222446f882b07c600cc6f08e71003a1da46d78e6d2442052434e8e168067000472a84170c1e0edc44188e100de37e40e581cd1b26394c24a85a8803b115c02786130c22037c3ec985b03e2025c6c994711ae9000600c80011cba007403980331bf2174c2e88e612cbe39a2019c0331bc2006400e93e71b5e359ca2993c70052009c01080ed015e39b408a81311c822bfc420822d102604aa057c01d0032514c276814300e64f9c6d780310002397406586110c1e183413084270dbe08fc3308e61120a17344498e69080227e472c4073803200749f380011cba183c306807328a64f1c07680af11de21040988e6d04c2109c36f86608263008401380291b5e359c08a8e4115fe097c111822d1c2d02be00e801900e64f1c0768021004e00a4a2980331bc24f9c6d78d67102602bc73681151c822bfc116812babfe385a08ac4d30df902be466801d003201cca2984ed27ce36bc01880011cba032c0278261084e08fc2a18e6080e70074037cd671bf20ef41df8e531c8239c42fe96828067006400e93e71b5e00c40008e5d0196013c02b936f2be649946fc8e411cc213b42e9825f084a088446788cd1086237c053927d04460c4472c80431c2e39b471582072c9d007600c801d00ae0734019401d803a39a40e181db006701cc6fc401d9bc2000472e80331cc210942e6806f1cb200740df8d9309225acc458401d9bc2000472e80331cc2173421280cb0032013c6fc807303ae364c00e8491010636bc055988f100a13b4774406f800239740198e610b9a109402786112d9e13d444988c70a8500ce00c8d67028e00cc6fc80af1bc201bc6d78837025502be0008e5d00321844b0d80eb32fe644c0e58e690c9a394c2768d931cb20a4cb3b94db2b2501be0198df900de020c057406f81be00cc6fc80310002397400c804f0c2618440378d9303b239a402e882b0faa0114056ca1b1cb101be0008e5d003a0c5a019c0011cba006430986110c1e015c0e081c3037e37847298e691b2607ec149803f01063964056864d1006036c07187d9006236ba000c0190866000473080331bf24aec02b824f1bc201bc0e081bf1ca6364c14980bd010602a44028883107e212c11d8e2b04ce09941348e411c2e39b41118131311e36ba037c0570866485c9f380292cc20fb423681b28067000473081470032359c11e8033018e000473080190c1e14647388e6508da1db43b497ef0ebe39b46c59391132608fa019c0011cc2145c7474001886609446fc806f0066000408a81450255045600c93e700f249dc06a81aa806700c40178daf1aea050406a807880030004736842904c201bc1288df9018e10cc1998e590792527c734964d022a01e40688d93007e21aa000c2511bf200646b38277000238ac1068e5900660ccc12f82591c82385c1039355131a185a019cd670c1e00c40198993051e36bc70b8649005625bc1164333808a031c02786110c1e1f7c449840109ea0c5e73481db00e50a3e019802f1c2e585c6ba420d8792191c237820c8003094c000427784a237e40638019009e359c02f841b1cb20f24a4f864708de39a42e7820d1c5608ec4239788841b593c325820d2a36103211dc6130c1e08ea037c2511bf201bc13b8e6d04de04aa11dc23b051e0a4472981d71b2509de1278429000238ac133812a8003031c0278001015f364c0eb8073877a394a000c0430c26183c148823b108e212c3ef88050002) (ReplayFast.packedGroup 6 0x16c00c403b817201f407c4033801a395400c9661004a0064006967f1ca9005e0068e55003210cc019814b002e35d423880d52c1a01e200bc03b001a395400c80171cda107472c805bad56399200bc017006500ee01d8033003a00046e48041009e030c3f688df00b6005c736405b85c200ee0068e5504be098412c8e411cda385c316953e806700640068e5500023724730803f1cca5aac72c841b0066066c44e8df9104203a4056401980320076018802f00e636ba00cce5d00b637e4064800d1caa00046e4804f0c22007473485d1003236bc06e81f11056224c40c89e3015e565a00cc0190075007600e8e61022a176c7324115822a00ec0e9805b1bf200747308e651ce2159c7428e530eda08ba08ac03b1cba00046e48d93003236bc06e812b00fa35d40c98e6480773784098807f1aea0524407882500b637e40008dc91cba003472a801d1cc210d434186e50de2399423d81a52c8e36bc72c961d083200ec27081150a0222ec734926b23a2176c2ac903502ba39041dd97bc8293016c6fc80011b92038472e80c9003a39840068e550082013c40d959710e213b49c78e711cb21db420c8e4106961faa098c05b1bf200046e480e10082184c30887d90fba20b440d882910e2016c6fc80011b92038472e804f0d061bc4342805d02b2056c946887b0ab1016e0068e55003a398421a8e5d00023724020804f0c2618440a7805b1bc203840988d75005e031403f87d90faa1fdc0a48d93019e01e412787eb083222d4b598e58829300046e480e1025504c60cf8e6480b7003472a801d1cc210d40008dc9026213b4a3685e51cd2140402d4131800237240c18daf01ba00c402086130c22248440d87d9030a35d403e995b1b2500ee308860f044d007600e8df91cba00ec6d780011b9204c407082b48263397400e8df9007636bc01f813103060b6c6f041318002372402086130c2256bc40d87d9005e0ada095c0bf001a39540008dc90082013c30986110fb203e440d848d021e02be37d8e588077003472a80011b9200ec05740f98c2618449ab40af815e39a40008dc901ba00c402086130c22248440d87d91cca067c6ba807d00fe364c6bf8de0815f00044b38dc8803b397406485d3003a36bc0008dc9009e07c44158819007e248204bc04f1af500fe0068e550002372401dc4ed09f6016a00ece5d0ba60324212800d1caa00046e4804f03e220ac44980331cb2591c22b938f09da4b0c251801d1bc100ce308860f09f61002006c6110c1a00340198e6108420cdc1f18daf012e00cc730800d1cca0cdc6d780011b92183c0c78de101c2066c01f8e59011a00ea01fd601122a00fa01dc00d0066398419b8daf0c22183421083e308ae39940cd8df9000237240c78de101c200d4020804f0c2627647c58d931aea0c7c04187d90faa200c3f587f728f20a64b2c4033801a184430680f91cba04ac6fc80d700660f8c22b96cd1cc900ce07c8e5d087204ac6fc814f01ae01e412780af1b5e108c20b80331cda39644248b2d007620f472082231c2d04ae1df8e410eda39c207cc00d006a00046e48041009e1844307860d083e0f8c22e8e651aea03e4720819f1bf2032473887691cda098cb9a41158002372406486110c1e13b46d092c31cb217442888e6881f31844306800d083e0f8c22e8d751cca03e40cf8df881f30a5c064860d006a00046e48041009e183c1309734815f00d400b8e6d084609f46fc80011b920104027860f0c1a098406394bc815b063c6f040979cba1174039cd75034a399200bc7691ce1003644788871122213c4008817001a105402f8421083e108c20b8e611cba39b472c80171b5e01cc06880d51b2635d4b2c82911c565b140158f70802f206400b407380023724309860f02962bacbab8e41330638aa00bc0011b92573c4be83470ede3902006c0351122005c73080011b9201040278073001a031c6fc407380c201be12f826105e9005e0068df91122205c0008dc9002e36bc06e84dd2dd500fe27d829e803b062c6ba4017806a221c00b8de10033063c73240178002372402086130c2203843ea807b010601fc6c98d75019a02c2006c887006a00640068e6109ba005c6d7400d911e213c0198891110e00d40008dc90082013c3098611001a02dc06780d300c2364c6ba825304be096403e8e2b1c82385c3ea895d01ba36ba006c01d1cba053c447884f0066221c44980350002372401f8e592d0a39a400695e4807f22440008dc90082013cb38824f0196018200ec14f111e213c01988871126237c0008dc90c1e183406b84390bf601e4a36824f09da198c14f8e6d1cb22cb4bab801c806700046e4860f0842107c21184171cc239747368e59029e035c3cd8b2d003b00ec7158e4110de385a00cc891102e00046e48019297236ba00cc887006a005e0008dc90082184c3088197030635d46f0807f01c21f52006c0011b9201043098611037a071c6f08d9301c20b72000c0011b5e09f400640018032003402b8de10286000472a80350c26184406f801d037e364c01f80830faa1f644438803066e398473285f1002e51b4171842f1cba583c72c40178002395430880350032003402b8de101be00740df8d93007e184c04187d5110e0cdc7308017113a183c2768517053e396200ec019001a015c6f080df00023954027860f28a6))) (q (ReplayFast.packedGroup 6 0x37c88e813901fe20440c18f070122018205ed821015310cca6240918106201441396370b2e056a030c0b91f46037c0418061100a209caf5839502b1018688e8fa30272204446580ff304211b456f8055ac8e442a01fc5cd084a02fc2489463033e20144058f070fde22e407a82a50965005600a80218be2448200ac02100c2005408d809e802b018421c92bb0122015c81180210a2e13b40a18019224a04840df81c11eaa43f4039803f1eaa020c8858293017a02a400a8805083a20448938b2d04da4344aff909a802b00c47aa8083049e01140558055100a00543f7813721a209bc1339127172a296485c40618122015c81180210a2e442c2768019224a445420c8061037e3d5405f960f22ae0154401910507864afc890819f1e0e59b4baf406180324494010851722164454245841901220114287851909da39dc90b84c327ce00a40768fa301960dd48828d9b113a00c473b84830ece362c868813700c1048e0cf8f068123008408f89450042047c091801d20463c1c03f80210a2e442c2768019224a122c04891051b366014b1440918042143c28b910b023e3c1c00e902301223e8c4d6841900fe39dc09f81498ece178a09fc02f21a2025c09b80872c7e3d52091c09f22290246010811f1cee2492010c143003238740108123024a06fc01f81832046037c07b8f550106643c8928f0703ea06cc6768e1102b65b7c1b988292d9a58cc40384b92c6d008670e9023028600648928e7701c63e8c0c1809127a20cb40108119819e37d2010cf0700523d540109637092a0c72010cf071eaa02e40298027100a200c01092bf21a2571411496bc8123387481181831e0e038c7d181431cee06fc08c80531eaa02e40399463100a008486887670eb61c32039c019224a125450d910a804300c41a28137032e1fbc20a8550803302440e1802121a2052481180190bca14544f68fa3026e4cac88580452c3244540cb8073128a3c1a039c06723f2441200cc091038600640398f07018a44542f48b9a8033006478380738306024200cc02121a2447409f8149204602440a181c302ea442c29180192c4e27ac01480db1f46527c88a81b9002e11748828073012e1fc20dcd38f304105d60a4902300fe00bc01090d1223a04fc0488143038657d473b8045083606e4a18927d0fda1fec40988df013a115c0ba81151f466084aff978721360b5ca398aa12c22449c30e90b90c7e198a08ad70d022a4f9a0bac02121a2447409f841b005e01140dc927d1026052481180910386528c7d1970d09da05d20dcc021032f097c8684175a23a106c022802f21a204fca1c40218122070c73b85ff0e0205d485c8197004243f20cbc1c30c36517419395b3335616c41d941758656099ca958974804300847aa81492046020c04881c3017a014c73b85ff0e02050cafa829502ea02a440281970612597c9f386fd223a3e8c893813908523dba0cbc0211eaa02440e18e770bfe05440c2cf070307067c89041758122070c73b825702ea449a0a8c2950e4e5964402884b2966426caa082290c5607fc893825729c9052600e809080430244010917281ab4414c108bf080430244aaa81c31cee17fc37c81432bea177ca4298610366008417c4091a0a603540489316828b52140d5409181226612098c42f0eb61c24ba385e282570efc8294097a1a2096c04b40d5a0a6035498a4097812e426a06ac13101aa408c07cc1932241035606a8e77029217fc09880f91f46145488e85232216106c0229053027a13b409580df224214fcc10847b0e4e150c46687650e4a449c5509443213503560a48131028a03e47d18515223a148c885841b008a414c095931d01aa44845788193224e408c06f83bd04c243f4c7596832cc660820a4c1310a2a4474291910b0836414c29284ed0256047c2d9806922424c74959918a8263414c09881db330904c673b85ff12a6414cad9998481f3149428e8e7701c60be407c412b818202ec783966b1ea903e60a080e30a3a39dc07c8121022b2eac91040f983b638e200cc4250032527c88a40af8842243c88240ad8b9e106c4804097a1a2095413190b92ff2449a039c04500df4e3c885405b80b6178488a84270ede449a02dc1510aa214443b7910b083a449a02cc25b2cb9013e0e281b921fa408c18a8689109a570a01fcfa30077066c8904033a04600760c491208033106c210910b0792441200bc4b52945003621c85fb28d9000601d80331cc200fc0008dc9002e36bc06e8019001a39542e595af1036208400e8d752d62025c20d8e58803b013c0008dc9002e36bc06e801d0032010430986110fb201fc03e8de10462364a027c03b0b9600cc73080011b9200fc00b8daf01ba56bc40c882b1042013c0fb8df903e2016404b403b8002372400b8daf01ba00cc730803f2b5e206c30886130002372400b8daf01ba007402087d9001a395400c84332af635d403e8e651b2611b4b5440338076005c6d7801900de37e40198d750182016c72c80011b92013c2e585e103e239a4415850105d900ee00b801900de00ec6c98033001a39542be820080df003472a80192ad611b4732403b8c22184c0008dc9002e36bc06e801d008200cc6ba807d0fb2206c3ea805b1cb2013c01d892107f201bc43a403b8002372400b8daf01ba00740208033007635d202dc00d1caa) (q (ReplayFast.packedGroup 6 0x1cc034826122910016001911d002a414c08a8003223a005482980610156286c2178147224e53c402c92211f4600c409a81f1105a20bc95f880f015a0f248828423224259744ab85ed000a001c02990b9222a58a407e832b1e0e4bdc1328046815b003cb1940ab802a414c0308003223a051c0078033221601140559115083202b4c479913024a01a47d19023005207c44198031096e20ac41884572cba3d5444988b72ebe093c2599105078a11741ff8f070cbe011c21e9126815b442c20c80ac80b3098c12b8058815b00548298061022a01ce00a905329e248847d1813503e201cc41740ab802a414c0308003223a17b40569127083a02ac09a80691f4653c491040ad802a15c2055c003223a003c00a905303e220bc055988f322602b2055c01520a60454039d12729e248847d18031308a255c02cd0d1065642e2001c01520a604f429a800f006600648928059304244849c7910b083613d456f88c7119a224c45b840307fa0f0ca52800322290166c478055a8264882007ce7700e6003c88585270a3e015402c98212442038c39382f90ee9016600c9125002a414c039911d0b9e01641a94055801e442c28f85270032449400a905300e644742e784ed006639dc02a845701564454238846d036206d407582f910d102ae09e80c91e7d015602a800f802a414c039911d027a006489285cf09da00cc20d8543118e232444992bf1b360ff488283c3001e02ac88a843307da414c22b8471044a3c1a055c4ed006601cc88e841b002a414c09e8019224a173c2a188c71126100c1fe83c31b36441446688b70007032400184b3095e197c22b975d224d01ce28b910b09da00548298019224a03bc03985d1222a448407a811f00c202ac20b910508da0822055c01520a602ac89381158ede4c52055c045028e00cc00a90531cee045486888371f4609844fb91e71002661405581d71ea903d673b850f01ea04668688115802a04aa07ac7670bc6130a077c01520a639dc09d813500d243447d1811f064501ce03991150066005482980ef00b2408c25b81611ea903be02c89ad0066005482981cb1eaa44840c7819305f901ce276851701de442a02cc01520a601647d18135003201cc3048517221644542e584ed01df1064019801520a60064892805d106620ac22b88932cf2590c88283c32ebd0166039911500320054304851722161064022850f0a32414c06486070b9639dc071892505f248840d2811f21a21a747838069213600bc02c4073802a00640774069828e00548298e77027604d486888371f4500ce00c9125006601a403980f50232145c2f68115221612547aa81cb0159046600a80690032156a08ac03301ea01cc0348019224a145c2f6910b092a3d54a428231036503d60398069002a006489291150c12122c28b910a80e701a400a8019224a01cc2ad972b01ea00a488a96330916442a07ac033002a01cc03496090bda06ba039c069002a0064892807303963d54248911501df156c05dc5ed224101ce03485cb002a414c0198fa30032449481180df00e6018490c80ad0bda60840d5858b271e51c488584951ea902b600a81ae80e700540348019224a39dc88a8609091612448858f552c66286c0eb83d121fa05244b2406980663e8c00a90530032449403480ad00e6408c0d581af01be02ec88a80c90916124490c910b1eaa4e3c06698211e263e4a05dcfa300c255ec8c5921908726082039c06900e6006489280eb0396059c7aa8e110922643c88a8d05024902b6034801520a6006489285d10b9e445488e84391d9101ce0348033002a414c00c9125135a17442e791152242447421c918b2c1206aa034c01520a60064892806900e644742e789ac80e701a400c91250a2e442c2458495222a4cd47aa4069806600548298019224a047c03485d10b9e4454890911d0872462c0398a671ea901a608f8033003244941a980690a2e01cc8858f550916058488a40698e82608489080691eb648748ce93ae80d34494885852909161344a52911480c3030405d8f072b5a3d5201fc0c9084a01a2019c14101c600548298019224a39dc910872700664474a09988f0e821dd43b882f90a3e442c24580ad222a02dc5784033a44200cc0a080150032449473b803f2216122c24a91151eaa075c2988e3906a220da01fc5172c66286c1e8869a806700548298019224a39dc01985cf124a4472019ce772e1a00648928033222a4cd47aa84952216147c08a4033ae1a005400c9125093a122c88585170c1226b200ac03b002a018400c803f006644747d1813909da445421291250b9a150c464880f257e037cbc391210a7e0b5c0cf98211e0e1d040628c3f2b8a115cb5e950f154218bc3194061802a447406b80ef00c2408c890811903363e8c05e813901be0d4c07f881101ea048a08cc0ef173503d600c9125037e02447aa406181de06dc5cd403f80c200fc077c5f5224100fe0308015223a00fcb868fa3027200c4a2983092a7203bc70e90230032449473b91150c02109407a80531eaa020c05f8491015620143f7819f049e065c78386150bc60cac87e8151217103d601f95390232514a030c03f002a447400c912500c244542e689ac80c32e6c01fce1d2046005488e8019224a06fc0e080531eaa43f401d8fa3006204e489081f7007e445406b80bd1f46) (ReplayFast.packedGroup 6 0x7c441588191242573c276800e802b0084008c0031fee00147d180dd025a006407f8011222a005c89280031fee00744d68015000a3e8c4068813103224842cd803b006629a200ec0031fee005c892801d204600640089115000a3e8c06e812d0086414c07f880d1026200440c803b21a22ddc87e81c50eae3d5200ac0031fee005c8928019002244540028fa305ae217c27f880d102613b428088192216573c184803b21a21c1c1898014803b00147d180031fee004488a801d0032005c892804320a606ec87e80dd025a03fca4e8813061e00ec868404381ba03242e89218803b005c8928011222a26b42e8801d20a5005e00b801900063fdc0028fa3292e527427691212572075487e83990726059457e40178032004488a853500063fdc0028fa32046005c829961d292e5274406873b1002208c0218f55028a414c0ee998480870324b078b690092518a00bc0190022445429a902300063fdc0028fa301ba04b407f949d101a20044118017038e07247aa90fd0106010c1cf97c0802f000c7fb80051f46037409680ff101a208ca4b84ed2046164c4d68017036652147aa95cd16d1005e0018ff7000a3e8c06e812d01fe2034411949703d6067c2eb8f0711d2005c03f88d508b2245c0ad4043817e57aa00cc011222a000c7fb80051f4604b4020801900ee105421a842f087a4414885912709b6137c89080471242573c28183090086013c0c49023033e3c1c033825d04ae426ca7b90b8809f00448298309224e442c882911500063fdc0028fa3025a00c40208e750002013c85c94f7213609744ac8ef8809f04b4018804104ae67e477c880f12b24f3c4be4047a24e44540018ff7000a3e8c09680311036207c40780431efa566c04290b921364344103897d05ae08a2021c0c9018a048c8294019802244540018ff7000a3e8c06e812d003251b4276810f103e00ec019948c8077000c7fb80051f4604b401880410ede449c06584270a2500ce16b80031fee00147d1812d0062010486892f70196097c93e9673084e4414be191268033448400c90230022445482980c903263c1c019931700063fdc0028fa301ba04b40188041206a1dbc02d84ed224e043c289881e8067004488a80031fee00147d1812d224a174402e89ad064220ac7aa881903a22484ae790fd09da0c3c0194019800a054c0d59053000a3e8c00891150192000c7fb80dd025a00c405a84ed021e4b0c40f85d1100e4494288910b2c1e029c7aa824f019a152a008c00508720064890801103d6462c0d54033a06a4342008d12100063fdc0028fa301ba04b4829819f1e0e0034276810f10364afc019801121fa07147aa89692cf900ce04f9052802310e406b814f00063fdc0028fa3025a00cc1ac91fd08a223ec85c909b0022013c7aa40338772434200cc01d003213b48298033007603e4783403b88ae000c7fb80051f460374096810f10364afc060967d013a3d5403d94ba8067006427680031fee00147d180dd025a043c40f880710364afc82980f91e0e030401482011ea900a603e96590536026a00cc6272241005629090b8800b00ec0024007a71e4412002c007000a2ebc8904005a0a6001c2c98015000a408c89081a51e0e006488e931d015e000c7fb8e77006613b427d910b2da610b439f840b00520f4417c93148067030401780031fee04bc02080e91036207c95f927d0546571a00cc07f018200bc0018ff701c24474097804106a61fe4ace840f259a07c42798539003220acb2e91051046116c1ec815b02b21f542ac8279057208d410b8204803344740018ff709da13ec0374015800e00542ed9120802b052c0018ff720a604bc00a9121031e06948118f070182103c0f884ed105a27c417192bf220a25b488a4015a242414c030814b000e000c7fb812f1cee25c488580150aa227c41718415087a441488a912712b2426c00c9314802b414c0018ff7031e408c0708007029625c488585350b2604bc27680e91036207c0d292bf104a2264783807f2b7a571ca45815908ae1ae42a982790b22477cbf791051b360a7c4b6893b31e9001e82980031fee449400385cb0ba2173c88a9121223a10e40c7814b0aa2408c276947501d206947aa881b1e0e034495f95bd08ae5b32003d053224a001c89080031fee04bc020818f20460694783802f0182103c0f895d7259a13b44178831221600543f780031fee010473b800f224e098ca2190d12136006628289ae802b003c8938423084e44147479114801f0c240018ff70ede14844df400780063b4488e905300063fdc09786f301d2408c002c18f2241000e0078003311e001c02a400380863e8c00a9053000e447409e8005000600cc00c8f5530b61f5c90c4019803200540018005000e011c3048352808f001c00a801901a2011c302858b28e25b440d54047800a000c1a94043802a00d60309052800f0014001800f002a414c0a38007311e04947d180db018e4862003c0050006001c2a68352800f0014007801520a639dc08c832b0ede0d643b383552172449c05b81312442010c12b910b1f461074018870e800b003c00a9053003200148924003801e00548298019224a000c002c5d10b9e4454890911d028e0b8a001c00f002a414c001911d028e00148eb8f130aa23e4c20a8435087210f48859105222a449c02280350192))))) (q (q (q (ReplayFast.packedGroup 6 0x61ca43411582320634c8c87d10afe04540ce81210f421a442bc96050911048e69b8c9b176e2daa090c6ff024215e208dc0ff021e048c3e8857f1722164c08c9517031a07bcc8c811b0f6e049c39986c70f5a396c4a586910af20a9c2638b0b12e628da093cac5148e2ba45db8a9882471f442bf9081323203fc2bf810f0232048c2d587d1031a049cc8c80ff021e046c0f781230256164c0a9849d0bc21f4412482a7077a2c2cc9b894d129223cc8d698b126c24712095c59302a62a6415998931ca1049e03397ef290e0644244412382461f442bf860503de0ed44cb91430a8e4f8a091c7d10afe18140f7811b054e28f451b85471dea28fa090d7430911046e3e8857f0e5628cc1538a7282331f442bf8a2c821f03fc08741158f4a622c3d3410f822a043c3e8857f0e5607bc4d88a4b153a2edc53b4115b2322bb2087c589155d03fe3e898e50d7e03fc083c7d10b1a0e2c0b2927081ff1f44c6a80ff32321f44c7285890fa201841fb810f054e351c0838c3a821f0e5c590926116c9041e5db82a7199503fe07e87d131c903f664f80dd85422bf206ad5170b56037406a40f9b07e298a07ac47702ce6262078c7cf24ea1a643a385f103f206840c4838316561c0400740ef8e6e0a12076c743065103ae1c88ae081d3170406d40e38b76059ccb740dd8e220b340788aa281b7625ca3785810b564aa4a8b80572be6247c93b40d7835e17240d840d58e9e169a068cb951e2d033e17880cda79a084a064d713188d025e4cb8096818301e41af841505ae00c205fc72705ca0f9a05ec73b1072561205dc21d007502e62549128816f45041498f6a805f098401780c30672596205ac455005902bea248c76815b1f3c2b0810127d901862a38060815704b401840a9831e4f7a053d3f723dd027e1ae8107276d00c60208031265102763e5936a81370aec1fa4097af762a72043c40b0eb20122042c14d11f5020e2f787d280fb27fc82b998920b501ce0398cf50b2a33ba039c59b0b2e34aa01cc03919b101be209843e80d3284c29640678c162ebc3044063b2a20274145406183ee16cc2ad405f8e7a3b6a02ec38f0005016e32b84310ca501662b1853280ab3b8c78c84fb1e29014e26a83d4809f1cd4c26404989022712023c7410795010e1298238807f179c25d401d9c66007201dc6b100c500d649a892e80671cdc1194029805e021a012c73f0c810086a0c8efa803b56b412040198b423b9a00bc78104e1005622683e8801f048409384d301da170a003c74100361dd2002c1ad05e606c2001c007006a003c00180051da2005c7aa81c72cd2005200bc0070172061200ac0071e0e031499a9114800b001c05b800f00063fdc0028fa3292e4484c10819f1e0e031488a85f50151001e007911d00063fdc0028fa301ba001c00b8f550032445498e9121002a14dc0c4819f20463c1cad7881b103e4afc4038c3f093e58da00ac0031fee00147d180dd025a03fc0018ff7008200147d18031025a003c88e8019222a1094409927d101a206400a84fb221613b41308253224e42e499285208033001c2e5800f223a000c7fb80051f460064010910b002e3d5400385cb00063fdc0028fa301ba007401290532dd6448440688131f1620043fe80291e0d009600385cb00423e348854021802e3d5400385cb001e44740018ff7000a3e8c20d84fb12d6449400a801d893a003c88e80051f46608426e84332af6448423684bd2e2a035c8ef9807035500668928ed10b9e414c89080d70031005e007911d000e005c89285cd222a03442e7905300063b447fb80051f4603740968031008256bc40d881f101e007493e8021304203fa010c43300750076007911d00063fdc0028fa301ba04b429e80fe802f001c007911d000a3e8c0018ff7002e14ec29e9496802f001c00780172216007488a931d038e033c007911d00063fdc0028fa330c25214012807b1e0e035401080330077093c04b814d00f100ce01896c92ca9008606780070b96650a00ec00f223a000c7fb84fb01a2172c00780051f46000c7fb9121003302f4a4b4017800e172c00780051f46000c7fb801700324c74068842d097a44842369821292d00660e39450802f172c007911d00063fdc0028fa301ba04b42768537271e441407f88130ffa223400b9115263a59a40e398611e0e01ecb14401781a210b4b2684bd0786115ca2d4007801e447400b910b083600147d1800700063fdc06e8cf0802f003c88e80051f46001c00a91213042000c7fb964708ae11b423d91151e0e109400b8019204600743fd967d32b63d5200ec00f223a000c7fb80051f4604b4774401981ba22d495b95ae802f0014007801530424474890964708da445401f9052802b000c7fb8005292e3e8a003c00f223a000c7fb80051f460374096804109da13ec885801501fe204c00b95ed000d005e0018ff7000a3e8c06e812d002a03fc40b88d1001e447402f8544802b003c88e80031fee13ec88584ed000a06e2007c0031fee00147d180dd025a39d400080110b9600548298061001e48640f8882b105a206440789212b9e25f4264872105620d24a9690d110c21dbc16f825d224d003e008801520a601842e580031fee00147d1812d00620104b2e800f01764452007c011002a414c03085cb00063fdc0028fa3025a1064213910b224e) (ReplayFast.packedGroup 6 0x18c153898500a21f6444388951036043493d85090a76516ca7683fe80c71124266804513922c9402887d9329e1fdc40d8063021a0864181927a82ab0924c528b2482a31a1c1b1414b8dd22ce44408af882931ccc2ce87b1129246b446a894b118a22f448b86870cfe48a4362414782821ccc2ce83970f62252c45e84ed012a351c61d96a3031a050e9ac83f6828313b404a83f711da063415396a31641005e0718017169904862ce84cd25aa236c08789d6802f1ccc2ce87ab09da025401c87850a6e13243908ef5024206342c78141002e19740b593a303d6127445d993b23560f5c16c98ed08fa5d142df846906ee1db48744141812a547407e4121899214dc399859d11da048432e83bd3079048604a8b7310fa351a07ac0950f461d449a740e3807260da022c04500821422064cc47077e032204ac0f50282038c04a8143024207bcb5196df0b260a9c59d8b1f028b17cc58240f5828602540a08b53012a050c0a081ef01ea0a9c59d40f5828605045a280e301ea167c04a8cb50efe0e5ca3f8203136d02560f7809502860484c5b8c9a812b02540a18121316e2daa04ac14301c604840a28147012a62dc677414782860484c5b8b44828b038c1cb814301ea048422b8583317633bccbd859f3279050e0a482a709da038c0a3818d2d4603d40a281431e66167476185f31605051e07180f50292051c0a1414981ea050c27680e3029206340a291b7012a2d7a0a4c1450286038cb51923b129246b40a48b5f32f630ca0a4c0e32d4605140f7888b24c23cca0a2c1ef028a661a0a3d1b70ec505160f780dc828707bc0a18b37054e32320a1c1432d46038c0a481451dea0a9c58d41438b0e07bc071873301ea1674276818d028e4ccc0a183970f62252c45e814911da4d64681414789da038c0c681ef01ea050c0a3814996a20a9c673414791da051677a8c2a8287321c4768c8c828362dc09040f5824262dc2c380e30f5600e4b71814102865a8c07a84770c9e164c3458691072e248c3d98705129a05145bd8b6716aa02e49a58ecf16f105160a18039024262dc07187ab2d46193c0a080950289050e09098b7007205041a980e302862d540a2c2a719f9050e01c814316463b0c5b3414380720e5c1538c41235e34ca0a0c03903de1552071c0e32e3d04fe1538d3a82775e9c5d441378e7e03b2071c1210f96038a09ac39321e904be264835281732adc05c8b41094a2d2a093c5691599048609087cb32e2048499c873d0f961c8c01c89ad024e12ec0f7858702aa4ddc5238a9914e612ac5744121935600e44d6812703de04bc1c6973d0b3e499c4a491ad026a12940904135948e2a64a7c8a728243049c0f7812f071a5cf401c89ad0b3e499c4a698950efe0a9c51b8a3305663944a3f812102a6133c9dc8203147104c61538af4825f161c01c89ad0e461ea4c158691025e15cc2678131157e2abc56495fb15a904c601c8ae3097605e48ba412f8b0e00e43d486912d1a054c352868b0e4660ac571895503de049c2c985c7025e1d041578131312a1ecc4a6894911e646b409a8a3b1472291c5858ecf0d4e291209ac2a712322a62098cabf14962a7457a8aaf04f20004ad0412f8e461262093c12707221c8c3e5873d0b0e2652095c7cb0e7a62ca093c1ef012d048e0a3863a822b35745bd81151aa504861cb8a3f24c228f2083c9f315fa0e64628405b8e460b5c02d8ae52661016e030810700b64ddc2c3971f072e65ec94c8951140a23fa02dc2a700b5041e03082a7195e320c65493770b0e32545d38c9e80c3041c030811b85362bf208cc0dd195101863e58060820f1f2c16b8361020e2b94a174107854e041c13c811902361ae422287830e7a0b5c0908d1f01da339c5f38d212ede21dcb0341218242340c4ce8c0e8243154c3e5873d05ae1aec8ef80ed0242466446c88dd2532581c5eb893b182904862c9806b00e5046e08381190aa600e47a288bf178d04662c38ccb0d7209e43c1873d05ae161c6a380ed1a96274443b97df19e9041e13c87cb0e7a0b3c391803916864ddc4ca8391286a21e446d82a719aa12ec5b1801b1a6e4d0c6a380e315d103b635d80ed2c8e3d0a07fc6cd0e62490c5a640ed8cd21954b08885c80cf60fc57e405b8536303a01cc0390f9a016c00987d131aa00e4c6c87230b121cf42c696b7132a0e4405098fd0d161f042da811880b716343e898fd0d1600e4391873d132a1f34167858931b263543c2806713ba275421d84bf26d203b4192805b07a2195a050cc23190633542558b4a80c30e2c00140398b121bacc8c80a100c200e458582a719a901862c486dc80735adcc8c858901fe1bac05080390fa206343a980610cb228e43118a8a814316345a680a102365c7c3e880ff3232048408381f7054e285c5858b3b0e3a2ee41cb8593132104863e886eb01fe64640838121184230dc59298a11396272413c85a326a5048609184cb0e665f2c46c88d711ba4b5c94c81211c9e25cc59f4121843665ec654411b81421bac07f99192e3e5adc3db8a170233049c53940a181fe64643e885470ea602842c6865915f6164c2d9892d04360a9c5744115872e12aa087c397073a2bf207fc589021e03fcc8c87d131aa5adc1fb8a6d14822a4c5528bb715b1043e087811b023216ac2f4811482331f445c88187126104563e8857f022a)) (q (ReplayFast.packedGroup 6 0x5f82028c389020501360038a3d000e0254520971f000e00e44d6804d14720cf4503404d80722ec4b51951d146628dc2f98a3080771bb496d8b0a801700e4503899116f5001e5a682a7000e002c01d951d009a046c1cb997b2532254414d809500722ffc5028c08809b001cb51800b0076547404a80391882308461d859932925f84615403b8f965c7a005d36b000f011404a80390016001c391874300760ea43e5812b13a6265201dc007001600ecc1481308077001c0058039007660a44d6403b800e002c55c84cb140e1664c51839111b6253c943804d0076283c93c8b82809b0e24b4880a9285900ee55c8007001604dc01d80bb054e60a4574403b81fa0142003cab90076011c003971e808f043c503403b9572002c0038017014200ec01c8ca7194a303401c89910b4a322a01dc039135a047c01d838d0cfa013412686bb008e3d0a01dc11f007200ec126804700b60a9c6208bb71aa5016e3a186bb2f625fac9a7820b040e1dac19f403b823e1d0c391803b0d7603b48ef8633049a006c3bd403b80720a9c08a8c40800f00e4c1b800b1572005c3c287230f96012401d8f3317560d54c3a800712521aec33e403b8176016a005cab901c6018435c80f52e4e00ec030872701c62ae422284cb002e1f2c39e98750d161aec9a285930ab2280446c88dd015e4a6400582a71a6d002e3e5803930ea1a2c9a2873d0f8612ec00592e300cd002e2c987cb0e560b3c16b801728960bdc005818f0e7100ee0308727012a1e1439f80d907120b14296803b0f961b645a193a92896063cb73816d02d24fd48b084750cad00ee03080d9058a0e2439f8ab90d72038c07a8727021a282407f8a9f02a65d3446b88bd023200eca86821501ee13aa08cd8db15d9043600b813e81b32ae435c80e300c203d400b80d9027e005c55c80e300c2036435c80f50e4e025407f8c13244e34241ef92270d72111425492db08be227c8e88c9125c6319207fc6bb0e95036639f8727088a132c3e5987525364ea435d85930ab2280446e80af253203649718c9881b303641d740f5802e03d408684cb3146236c4a788d9114616645038f1f0e7e03fa086c59925b6512207fc44501fe0e6c63540ff87221eac01c8a7905aa117c1cb83df023103d626598a311b6253c2cc87270d761bb49438ef7170501860718ab9099601842cc98a311b6253c07a80bb0f6a02bc94386ed024103d607180610b322ae450380fd01ea1bb407f812081fb132cc5188d7117a236445185990e3a4b6c1ef803b2f0a0a1c4e5935281eb0e6c0574061854e038c55c8061189a1f2c60f8c2b0b2e489c97a8c4511ba477c94c838b25c6046a030cab901c602ec030971e81c700e41539832814300e41538d3280cf1ae45d986d115f9005e00b971f01c601140338b4d0a6e165439187cb25fa03d407e93730ee6165429b87230f964bf407a80fd26e61cf416b82a7021a336c94d839101420eac555410d8e6e051a07ec061161503d639e87cb0e4214dc16b84cd0b2a1e0427680950f0a187435d8633026e349c03083d701364a2cc9d82af16925dec45d406781c6005c0338b4d01fa04340228537099a165427680950f0a04ec39e814118462c949a1937311ae237462288bd118a4a6435d91df026e349c1c58c4907ae046c39b80f482830504365413b984a0504626410d80721f2c0868bb5189903f609d87cb01c601140338723169a04ec0a180fd3106050629b859511a503f61c691df0a6e13342ca941302822d2c62d8cd50c1a1c748ec80fc82870e3429b84ed0072004c3e582cf262e0d5481a93870286316c66d873b028f0a1465e414389da0e3416787cb262e0d548ef80130a6e16540a0d34326e6237458580af25324b8c57497e3023104ee00b971e821b011429b84cd0b2a13b42ea88e911aa4b5409d40fdafca320a07ad2e31d22138a033c017013a5c7a031c07f1805011604a88fe802f038c04a8017008a019c03180f50b1e211407e40f580c602541fb84ed031a23b4264877f026e048461d8adb193e27bc39098291296511c63740638e5213b4031810d0b1e4bf442280f507ae050415e8c9482831334399859d0e424e8c45d993a821b13b40864121826e2e0a031c4ed00c6043609b818d13de13049a14063aa3a018a033c04501c60e5c033810d1dea0522086c7330b3a0e5c3d88949235a0434a3e997b1605043658e82a71865019e04a83f701c6011404a8ef5028230ea022c0e309da5a8c0c68095008a0fdcca592aa808b13b4b51818d0e66167426488ed008a4b5446d894f00ce0482022c0952f2d005e00b80e30e6616742768095008a0e2ca8e818d021a05540a18b251876000422289111725050e04a991112922354153934316410436276951d031a04344768b4c821b13b4a8e818d0e66167404a80671296252445e88d52686050c6a34067b07e1ec41c897cf14c5011600b80e30e66011403384ed012a252c4a488bd11aa018cb51818d02324d0c0a14063962e0a9c6104045802e038c399859d09da0e5c3d8894911aa46b40a384cd25aa0634b518063008a4b8c9758af8808b011436386d51725018e5858051854e3112022c3970e6616743d88949235a2354266947f0efe252c4a6814b124e05441b48155122611242238157057e0b040a488c512a21f9c283804525aa253c3f2885725ae) (q (ReplayFast.packedGroup 6 0x1c556409d800e2c4204bc00716e902560038b6c8123001c5244087800e2df2042c0070d8101fe0038d4880eb001c608406f800e348a035c00716c10176003838f004d014e0618d3480a3001c5478a9b15322a347498a90806b23ecb1d8212805324d41688105070a114c22a82d30059009e3c487550ec21db43b5802700521f3c01a80512df6014c0a6805d134647accd58a5100e24b9cb3d85a70c6e186479b8ff3222e13e4024405d80ba059c51585750d5a15dc94887112fe21a841d680cc80bb6124cea4053806a014401487cf0eda19ac4d6816701ad01460288028806b00a401a80518b763e92021c05b1eb206aca4289ad15c63fbc825909522263e6c886986504ba10a4a4e85371eb900d62c280290f9e1d543b0876d006a01441a6804302ce06240354051805200d41ab80270ec21dac02986370b0a1f3c3b684cf09aa01447d2981103e612ec36c806e80a315ac2678029006a0d5c3b087550f12260c3e7876d035656b471d86a3135a1edc6f88759085a570201ac7610eaa00d43b6805d00ea133c3c4805080eb1d843aa803500ba014c3b6876b00521f3ccea80270f1201d40a681892c7615ecbb183cf2a4a0146028804880eb16146a886370f12260c6f889ad000e3cbc2c2878902ce5bc40d586970c3d01763c484d525d1014e2c28027006a1e243aa87610ed6014ccea967b2d86026a029c76b0ec2009c01487cf00a61d543c4898300ba059c1d6809480bb00a43b685852c8e54943c486a300fd014e2c2818906e66174b3d863500e2675494791ea80a36754384840b0eb1010e3e784ba8053001c3b087550f12260c04187d3005206cc0d780d30bd615dcb838455014900a60038083006a059c1da809721f1009e1359395000e009c0b3802901061d543c48761006a1a342d3856f14e2010c1da894680872a2434740298f12009c1358053004e1e2413580290ade010a014c7610eda009c0b387890eaa5bec528820b0b4e1a8c3e780290cd626b2014c7cf23d601c404340278eaa1d84013802900ba01442d685bb035e05344d9405d8f1211fc4d74051800e1f4c2f581ae8053009c3aa876b02be15d42bb97070e22135c02886910d2e11544d782070ca64644014805d255a4eac03899ae80bb001c3e9826b006a1e243aa876d15423e7c02e80752f6a1a8a03ac0070eb20d0cbd68d11185e324ca7f8c6680bb001c1c883070eb25eb46888d0b25da3432014c0270aee1dac2ba84d7135e115434897070f9e4a440429541255a01d49d54027800e09ac3c487550ec21db43b580830bde01749ca96110d1a169cbb180270d460242013c26b272a08a401389af0ad2008c2d398532a820dcc3c48085103a07a4345810b0e124ab418494a5012a07cc20a8029306d0256ca081e4810b09ac18383ad1e5e0214caf4091ad4e01fe3ac87b680bb09ac3c48563008500d601a805d218a08a202ecacb006a09ac3c480538ad6010e9ca868c806b2b2c003804333aa3cbc01a87610ed617bc041850b23d605c456090c50f7a15942db817d070200b43498a230c6a5d8c2088053142a5b6402e4035800e11549ee817f239600d43de80828087001c3b082cb14ea124c02192690106135c26a83250e0600b413f821280b7016c7f8812d1f39016e0998f2680870b2c249951106fe135413f40298aee067c0148f031fe2229c0df90b700b63d440ff8042805336d40149111203e3c047f791131f36030c45381bf0272037c1308f3d1e9e1fbc04840298b9a448c7828fa120423fd4130813900fe06fc0148f528127173409984f9203e2974780406b9be226b2033c2610cc901765608a0b0f120172030c1c923d5017607381aa80b729441b98b01033e024a028c3d309ae02d2023c7cf008e151c0fb83af282600e2023c1f70a8e1f3c2d893a90e8e51040fc80f1008d01360038af2808f270c30040458f9e059c4dd403baf022cc201cc00700b9005e0038b86801700942954007808e00ec003809516e600e45bd800b002e2d5c2cb8b4b0f961c8c3a38b5f14022c2c17d86bb00d616f4523403b8072011c003800b002e02e425d87cb0e4601143a3804d0d161aec1f88b0b0076277a026c00b0f96011401c8047002e12ec16780070ca2006c1a98cd30b7a28f2022c047007260dc0038095009a2904026800b000e00e43c08045095a12ec05c85931d5a28e451d82032e7d013600b8b710015011e04e800a808b1f2c005403ba372001c37b9152802f005c0038b6b05422c12005c00b000e005c0228b1f2e3e00e404a87bf16b600ec1c58145167500ee3918095000e00e400587bf002e2d9c5b2971f27622dac01d818c808b0254003803900161efc00b8b6716ca5c7cb51818d16d600ec5ad400b808a01343a0971f000e00e4023835300a25a8c5ae8b47167a0e5c74c800a80a300e45bd803906a62c8c265805102e62cf458482b300723a64084405180720d4c39087230efe2cbc1cd87352e1e252c4a49447080e261c5bc8b3d2a3a03fa023cb4d009a5c7c003804700a205cc08784cb0b32275c50288db12925f842ac91ad0d0e05cc58d9435166d01462658599000e01441cb89d7140a236c4a48559235a1a1ca1a8365162901460038051140e016ca8e8b270f6a2c5a02dcb290f6a2c62028c007073a0de2023d71f000e1d0402896a3008e2cd45a083970a1a) (ReplayFast.packedGroup 6 0x28f2026c81d0b262a140268abb158a014456d83a5148d01460268019135a2b1438c8abb0b2654a4568853706024bfc0288aab14264ef200cc63900f6006456d858100f90066035807b0f9e4a6c3f18787009a298c5778abb15a22a6436b84470b42020c1fd8a73011222ac47e849b092e0064a71849d13ca2a1478687490d2902262d0878d1589021664f82b31875020e38d82b3096101fe12382ee80fb1f3c2d687c50f8e1c14c73407b8f9e1f8c0098b971f4901be1d4806b00dd00a61d4806b005201beb15806f06323e92014cb4d005201ec3dc85931f4a0ea400b871900d660dc175850b2e2249b402488ff0d261a843c6941911d224f48e088bd093a64ec1eb813880530ea4165801700d660dc03d87b90b2601c40149403070a23fc799871b0f2224f44a088bd0fca2d349e0879d1f4a0bac024993b23820f5c24e98ec80f75df4038c1651f4901be7ee942880d71f3c0518fa480cb1ddc013877080b7035406d40598f125dc4b6f81670dfe1c1426b81e30246247c0924055952e29ba029c12b00050106c1b83dd2aa21e7201bc71b2a79003e0668bff0e2e1abca9d4007801e17742c980270eaa1d843b5815303aa074c00387870b7a03cc054818f2f9e06540c981630e5a009c096845706b60d54018868d055e00dc020805300de0a9c0354053a812237494c805300a9007e29b801e80a7014c15380c280ab132c01d8b0b012a021c306871d0179014e13c836a80830fdc04b80ff00fe040c090813113f900de1aa940b025a00043c9893d126e49ac01b8353310a1c64a0489271a521cec63640378f2624dc935803730c61574ac2844719c500de1fb8719006e2dcc64f97a318dd00de01b8aa919120e4c63040379d262662018c71109b25ab48f7402f820a02ec05280d901a6205405a400f8bba009c2e285dd06ba0d543b0876d0f7a003c01781a103124f7c1aa8345008226b2017c7610f7a1e1c1ad80270eaa1dac0178031070e1c4490893df06fa0c1434980f3031e242405340318ec20d543b5876d0eaa009c2ee87bd0f7200bc018859305e202a4a578037049200dc4bd82a707d60242018c35d06aa003c3c3835b068a26b40188041806e0104021c2a70121010601b8de912861f9c02082a7146901061e08feb21ee40744bd82ab05520a9c09e804101c214f429b895b26a100de5428ac5009a2a645238f9123b900c638894b70a82063c8f7822b0d7a02a2017c76106ba0d5400787b90f7a1e1c2ee8593004e1d543b6876b0a5a1a3417380bf05d20b243cc802f08ae00c40d5815332361504352847908e63b344d68f2d006e010c1c98a810212618c53e4043952603b4c318a8e806f2aa487a90f3212243ec252806480630b1c2358089050500be01385dd0151009e02d80310b0a00fc3b08755004e0d54018805300b616143c4856301ce159c01780bf05ce14b401b876d0ed6020c2dd87bd0b6e010c4d68467026a0142029c7890bfe16e4384403180b6161401b84bb004e00c404980ab01320d54017876d075e084403e4031804e0314179805b03520bc476b802f0ec21d541aa87890126290c2d387090eda1e64055809906e6049c2bd8585006e0d6c1ae82d70ed6078c0f083b10f7612ec85683dd009200c431a87452e7218dc349824b019e3e5402a809b06f60164038841500f61fbc02987fb05123f140608f8e80633b5c3cc83f3010a3d242068a232ec60decaf88f950fde1fec7e280311f623e1c7d5886b1f01031604c805b0b0a00dc017876d097637c2055c3871581026601b98368127059c7d24083800e016e01b802702561d843aa802f1f4a0d6c1ae83550f1216ec51592e70b4e1c240b39815000900de017802706b60d743b6808d1f4a16bc01a86030046297c072800582ce001201ac5af145500be7d2802f006a153c3b08755004e0d543c4835d06b600bc01a8a2b25ce169c384876d089e00dc3e7875d00920f74803916f09f245d201bc1f7025500d62d785bb025500be013835b06aa1e243aa876d0ed600d42dd85630392070c0e3852d0d1a02fc16382450222067c068802e806b17dc01b8755004e049c01a96f0805f3fac7a58efd21ee00bc87d4037adbe12ea01ac76b0ec21d5401381a10f12066c1aa84cf0e1215ac3b6835b06ba0d5416b855303e607d40cf841500b600d404180370126446c7ce910d04c2032c06040379eea3f0c01b8ee0812713e404c948d1ef1020e041910d01263fba041c05b0196173488d8ff11f3a098406040359fea3c148918fa12222031413080aa804f009c7d2805d01061c445138371074e04ec0a681c9006a0684515413b80ba3e942858007004e01747d28083144e0e9c7978167099e135c812850b027615dc2d7812a827f1df49f4413b88aa15b40f3408380ba1e247d280270d1a0dbc28581670052001e00380828273001c1984137800e601a099c0072ea104c60038d16825b001c988412b800e1f4a090c00718e1046e0038c008233001c60b4115800e2b4a086c00717e9042e0038abc8213001c5434105800e356a081c007194103fe0038d2c81fb001c56340f7800e2fa207ac0071ab103c60038ba481db001c54d40e3800e302a06fc00717b103660038d3881a7001c68340cd800e3062061c007195902ee0038d4c816b001c6b140af800e0e3a054c0070b2102960038cdc8143)))) (q (q (ReplayFast.packedGroup 6 0x3cd406383bd03da019c8a2405f80c2010c00c876f087a51b486d40438066003c9f6859325360a8405a8d21008614dc89d4043877a4ed2019c019253600cc07a8d570d5233ec9f68353138e266c69f4033801e00640198105053a021a019c00f00c24a6c00c80332282010c32c807507f645a4af8841331e23dac0158779052a5cbc8634043a3124a5c8b483fb043d00ce00780190086335c019821f126662f447e40338032010c66b80610e7a4fb42c9865900ea0fec01980130cb6017c3b88ccd0e2a22a485e40338032018403a865927da01e4097803280f3006429a80ef13363502021c06100320d4c26480430cb201d403c80330a6a03bc2c28d4080671cdc9f685930e7a006402f87711aa61c0439392fb246a00cc62082b118e501e600c806106a6010c03a86590e3213249f6859300261aa432d805f2a66161469e40758cb233f4009865b00be33e2021c00f0e7a4fb400c8787043e1c643be8933068223f43f092fb09d262241578d411aa6158c510400f80c24a6c00c800f0026010c0718c0717a21aa403a893311fa1f843cb835280eb196432d805f1809010e030800f00264fb42c9929b008601f403c86590cb6017c03a8e9317c501f608c8e9317c901e625287130cf224ca021c73d00862bf4030800f00264a6c3c38bd500f22e343939413137a1dd408387091ff644aa03cc7370c1e037c3548e8b09922f2a021c00f134a01e4030800f00261cf43e186c327da164c94d80990d5201f45e78bd501361b84021891a8137196432d805f17a501f6749807d0cb21dc438a840907ed01f635488ad123a246c917807d0675026606f811b003e03da03cd3ed0b7604cc9f68a13001e006403c93bd178501e600786a90e7a4fb403485bb0aa6018400987c30d2e1a6494d801900f2159ca1483850e0204a43c989bd09e224f45268a61027e293a03cd1791a0a5b4cb018a94801f1cf49f6929b0032302460a8bd700f22ffc0078c0f01de0d04392942280f316ec5314061a7da01062de8fa4805f1adc7f286e71739006e2538af4801b0034008c1f71f49003600d80110019006e00d908d00231db4008401b8eda00bc008c01b002100be0208079005e1db43b78061029e3c4c04c8011034245047b98f8281335f3c0b2835f24da5c440d08935006d01e63b6946d086a00440ce81a1091101063b68003033a51b40d08180805f1db4008876d0eb61d3403093ed0b265a24009929b0a6a06740d091db005e010447f40618eda004400d91d70eda004400d819d0ede1d6cabe814f03d601840fe81a101323c4c1c8834500f259c41af8439086a060425c8325075a122432a8cbf10fe32ea04cc76d06b61144b388439086a12e4afc40958d6a3b4c3ca405b825645ea027c05b012a026406d804f0f565064107893714f649ac8cd8f670736239c39a8873151a29a433f94052e45013e54083f7156a1c640278a4080b72b14153805a8133026410789aa8133026404a92a909fa591ca37811701d2488408e8547099e1e2404d80a10b261d3c537858132ba00ac1668a832a2e054c0518f9f3062061c1f781a301f5028e54797091585028604a80a1255203a42d585812a2e51bc27e854702a64884b2391a51ec22a3a050c3f7055a1c644af8ada81370254bc7809994b60a8456d4095935a02546f4893724d6466c6a2994714ae296cbf08a54812b02546f489372336133c0b8805b0d6e0264ca382a714c502668cd877f0b26554c2bd86d504ea60fc2208644812b26b404c89490fc20254a0c8a8f12060fdc2e0867314f902664d68997313a2a3403d8a54812b1f84a0c8a8f14d60e5c4b1409394b6295c9128a5280b7024c51c805b1482493451d405b812628e435a80990f5602544d685812f1e03a4a8b805b146e28cc0a98715072e3aa2049ca3b0132024c4d692a9041e290204cca3f14761b4c04c8a410e66291c3548a3d0e324e9ccac98250b2603ac51b4099a74228f204aca4b0127291c049859f1475024e51e833d01110086010805d94620a8452340218126008404a95430d9e059cc4b805d30ad0256285816700a22cf404a8b6706a62b9cbce803a8043024cbfd80990b96025401d850b004225043f28049169a1e741809915166d026636785cb0a1600e4aa1805d8a1602bc04a803b00ba12ec05c90cd068e3cca04ac095012f60340139811075a0b0ca64866d05fe5e7a04ad80d004e0eb428580af2ff612ec05c952681271a7c5b9409180760e641cd8b1280634edc1ad803081130f84c9540838b6a02b203ec8d50fc2641c4f04007800e4e4a03dc6d5009a1bd449b86e30f21011e00c8547008e190a01bd71f002e23fcc1b8049006e3cca028c7cf1375013613d83a30daa1eba021c8d50fc2262a01fc019135a01340288043009a5bdc40e8593003226b4a948585002600fc571807b00fa03f408a80a10a6e645474f8ea3040623aa03ec019135a20742c9952915c601ec39e82a7147a1df4c958e93127e2d1476782030c1e2b3a03dc10b15662ac48e089393255010e02696f7003226b403d9529004e004c03e804302162acc558877d0a6e1cec26487193256439c89b8eb3126e0c2c41a4043adee2074026807b004e010c2c98019135a65dc252992b12821f9486a85d880fb29f453d8a7f1d26042203dc04d003226b4028c04320221aa41538a412b4a) (q (ReplayFast.packedGroup 6 0x2c1cad48fe50901001e5fc8bd131ee2fba001c019000612ec015800d1f4a142c2de8bc3015262bc8ba40038052000c175803e8007000c00c800d00121a2c34c86d9000e06840ca93ef0082482400e81e52ca5001e36c869900520064006800300121cf43c58071070a1c0438882d3000e482429785bd0f7217fc9e390da800f1a5c34591ff243a62ac792974480070df400c802b001a000c003807107024d941bf82730d32164c38082d3002a594c175850b00362fe40718b0917a20e941a9401b801a006c06f80f7021a007c08d401b801a09247628937000256a40408b06800f0df439e878b0e4e14b4182921127be03cc50186930d32023c3e187c9005a01a41e68007090e062c00d8a110061000e015873d000648449ef869902a61f2403497e3012604ca001c37d003200ac3c5800d005e000c1c0943f04521a4c34c82811e5e35440458bc301623c0456e98ee800700bc00c80291e5e3544001876d02ca26b48f586671be2006409b402f80520df400c802b001a12ec017803300862f0c85a9381006d010e25d800d02ca015c5538f7e806700bc00c800d061a00cc134803702ca66ac0644037a6ca0dfcb2985bd00265ea2017c0190056293c285816526ca2e645d080f1173e00ec2c985bd005d00ce1be824480570a84006402783ee00aa00dc387013d00365a697950036005c0138033001a353c03d8bfe801b0034019801b002e240cb8f4033804e00dc5ff8037002e0034a0c893723a224f446288bd00660c24013801b06c21c6444096070dde02144fa8d2b00e6269a01bc017001a506449b91d124d624f446288bd00660eb4184801b0e32132c4f08bd71102581c3778c2b09ca05bc6774033804e005c0069419126e49ac019804b18dd00ce00b9419126e4744935802700360d8438c89c1001a287cbf08bd6804f005c006801b06c200cc01387190f2224dc8e897fb006e0e4c5878364806f005c6318ba3012a316a013c5cb301a0eb401380972ff612ec05783dd2a4d00ce00d971f002e003438c8791126e466c1cb807b313a2f5a00dd7950066006c02180170e32142c57e8791127e22bc451850b191a1b5c2dd879f0aa6005c00685cb0efa0574bfd88290cee12ec64087fd0d6a4c2c22184631d4e46d46cb401b802e003438c8791126e466c023804500360124b8f800d0b9623fc01b8f0b1409006e2e5801b141a05ccb8f85991165012e26589e118c501160068c9f195e16640224047802e1c643c889372336010c0a9879f008a005c38c8791126e466c023804994c6651c57a4047801a172c02385b924ba54643ae83dd00b5010e00b800d0b961c64019879f1f4a010c0958791126e466c022817b206240bc2b2923d008f5c7cca38bf324762f5a022cafd328e32ba021cfa500661e7c00b800d0b961c64285879112821f940218c9b23825fec6404043801a142c2dd879f0b96059caa184bb190240aa019c8ff001a132c00b87190f2224dc93589e100662f5a01bc17300525a5401b40338996005c00687190f2224dc93589e12a9d0036c1a8033001a010c00b8719008a011c3c78937233601242c0985f2eca29940258733247660fc5eb404b802e33bc5a28c9b012a2fca024c0170e321e3c49b919b0092012c5b98cf51a5619bc0b98c9e8097005c38c878f126e50f46778173191a01345eb4049802e4e8491d8cf4808f005cc1a8033008e5d949f24047802e1adcc1a804516e6005c35b820f16ad0116006971e808707dc02187890b0216bc0b3985f2eca5dc402c86ff098e1c141c880452f5a156c0598606808b005c38c9419126e466ccc880170e6648ec939867518c60ae43cf4043802e010c0228c7d041e318a022c0170086011460d820f17ad011600b971f0e6a649cc1f4043802e1c646a78c6f16e6005c39a839b303e1b545ff400d806601ac02287cf0032040429a85b52752560400b87191702010c0068301193e32340778bb2801b318c0068c788087005c6358c9b13822fca019c0330f9e010c0238ad0808700cc0218adb002e13b44d5831b074a0172021c06b153200641c8801700a2054cc27805c8067005c57a804f28322b4449b8733233603e2015c5af02ce0792007c5470119000e00180610091000e00782a100064a6c02f8681008600cc00780610056012c1fd9165218214dc11b8c6880bf017c0198537169900ae94d95f108261044015807700fd017e0018043001e01849f6929b2276017c03383fb22ca57c41498f6480cf33d42dd8aba80bf000c89d8043001e03bc01483951919000e39e87c30d32017c00197110e7a017cb44929b00c263c400985350086003c00c806f00960fec89580ef1e41012e631839927ad000e39e805f2d124a6c03098f1002614d4021800f0032000c0378067046e318c006c0ef18dd000e001873d00be5a24030800f0f861a5c34593ed0032475c78990a3001a1c043b38113009615440ec8435027202da006c01900c23c4c39e800d206a1544984804a801b1cf400c80611e26475c3e190a30d2e1a2c319843524a204e4006817680df3c4c1254067a17e43041fd810680bf0064030873d30e2004c021800f27da017c03489ab14e621b40378a8480bf4a6c03098f10026010c0078a9913560e544dc4043a5360184021801300664fb42c9801900be02d451298f11326475c69090a3276a) (ReplayFast.packedGroup 4 0x154c00e80390256005615380208017002cbe74007873a001a008c083001900162d78011000a625c7d2400594de008c2c080051f4a059c0f481e12b5a02c40d6806d002a0152002cfa50b02059c00c80272f6656b4002832e80333e94bb887050f1200642c086030dfe048c53281670052005406b4029802a02ba00cc5811f4a00d401194bb004e3e940e6954d006a008c2a49221002b0034005cfa5002a002c00c8016803f037400ec2a1000d006635483912e3e037400383a7053a0e8401d400b802e0d8400a8fa507625ca41c887630e32002cbfb91e9011212042e08edc80171d8cb9483910e320b0c39383550d8e00f4354946112be4e5c2c987330e6212045868547023e002a00ac0171f4a002600480832fee004e35495a90ec6569458340098e7a1c9c36797fb0026019432c95a90ec60664c414007802e001c0b98003001a00545898091001200ea003c0030032001cb8f4019813a0056153800c800f00342408015000e1c6c38c8b8e800f00343998007002a05941688019003628a435486c7179a4e9a00dc00d054e2c2200cc00d0d521b1c1538af916662c1200ad7cf000f001c1d38391001a005cbc182a700135b9438c8b02800f000ca68800c8007000c2858fa48007005c7d2800d1d8a24dc93586a9005601ac1d58003000e))) (q (ReplayFast.packedGroup 3 0x1c643b1400997fa51845d94007800e043a001c39706cd00060018009002600040418c2919165334159893723a222045e840018026002400180050002005449b91d1002230e464e82b311022fe200ad4cd010630e2000c01300120004c44808312fd000622386c90026002400186a90efa24fc01c80af0f9e0004486801508c209e4584401595fa09d459e4013802600162a980150036617c002801900a60e1cb8f80dd0ec64f2424087333251006e002812b0032014c15082d702ce154c2c281a10352069c3ce801d00421d74cb384812e3e1d8c476801a804340b483b8f1d00c63eca00ec5850f3a00142424019800a) (q (ReplayFast.packedGroup 2 0x43cc9f4007ab520004354943d000a23fa001c00300030004b8f40038022622449b919b2b520014b878003000e64fc1214003b11224dc8e8919b0d921aa4003939712be4964c4e993f0dde1cbc2c9801f06c25184001800917f22f340a981f7001e151c495811f1e821bfc38587112d8206b44c180248023) (ReplayFast.packedGroup 0 0xd1f4a005c00295a90022622449b919b0006002c000800707ee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36039 : (runProg 6 (evenMask 217) (s36039,get4 s36039 0) p36039).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z232 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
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
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z4049 := (m.poolC true [14, 21] [1] 0 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4211 := (m.poolC true [22, 38] [2] 0 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4235 := (m.poolC true [22, 50] [2] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4527 := (m.poolC true [38, 47] [2] 0 0 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6655 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h24 h30 h32 h46 h64 h78 h86 h87 h96 h103 h106 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u88 := (R u24 Z1182 24)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s36039 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3382,Z7273,(R u1 Z4 1)⟩,⟨(R u1 Z814 1),(R (R Z4573 u106 106) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1789,(R Z5290 u87 87),Z1789,Z1789⟩,⟨Z2501,Z6322,Z2501,Z2501⟩⟩,⟨⟨(R u1 Z181 1),Z3619,(R (R Z7485 u46 46) u64 64),(R u1 Z181 1)⟩,⟨(R u117 Z1069 117),(R Z4958 u15 15),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1972,Z5525,Z1972,Z1972⟩,⟨(R u53 Z2729 53),Z6590,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z464,Z3789,(R (R Z7744 u30 30) u46 46),Z464⟩,⟨Z1337,(R (R (R Z5062 u86 86) u87 87) u103 103),Z1337,Z1337⟩,⟨Z2207,(R Z5737 u103 103),Z2207,Z2207⟩,⟨(R u121 Z2934 121),(R Z6842 u30 30),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z651,(R (R Z4122 u86 86) u87 87),(R (R Z7845 u46 46) u64 64),Z651⟩,⟨Z1497,(R (R Z5179 u86 86) u120 120),Z1497,Z1497⟩,⟨(R u78 Z2378 78),Z6010,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7076,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3430,(R Z7359 u30 30),(R u65 Z28 65)⟩,⟨Z887,(R Z4677 u120 120),Z887,Z887⟩,⟨(R u4 Z1833 4),(R Z5336 u120 120),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2581,Z6378,Z2581,Z2581⟩⟩,⟨⟨(R Z254 u14 14),Z3674,(R Z7553 u46 46),(R Z254 u14 14)⟩,⟨(R u32 (R u24 Z1191 24) 32),(R (R Z4992 u15 15) u106 106),(R u32 (R u24 Z1191 24) 32),(R u32 (R u24 Z1191 24) 32)⟩,⟨Z2033,Z5564,Z2033,Z2033⟩,⟨(R u117 Z2751 117),Z6654,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z540,Z3830,(R (R (R Z7765 u30 30) u46 46) u64 64),Z540⟩,⟨Z1369,(R Z5080 u86 86),Z1369,Z1369⟩,⟨Z2232,(R (R Z5779 u106 106) u120 120),Z2232,Z2232⟩,⟨(R u57 Z2956 57),(R Z6879 u46 46),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u78 Z694 78),(R Z4187 u86 86),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨Z1566,(R Z5215 u87 87),Z1566,Z1566⟩,⟨Z2412,Z6094,Z2412,Z2412⟩,⟨Z3205,(R Z7134 u30 30),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3493,Z7441,(R u4 (R u1 Z90 1) 4)⟩,⟨Z945,(R (R Z4913 u15 15) u86 86),Z945,Z945⟩,⟨Z1871,(R Z5399 u120 120),Z1871,Z1871⟩,⟨Z2634,(R Z6493 u30 30),Z2634,Z2634⟩⟩,⟨⟨(R u4 Z345 4),Z3713,(R Z7617 u64 64),(R u4 Z345 4)⟩,⟨(R u57 Z1254 57),(R (R Z5012 u15 15) u106 106),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R Z2080 u103 103) u120 120),(R Z5664 u106 106),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R (R Z2805 u86 86) u120 120),(R (R Z6698 u46 46) u64 64),(R (R Z2805 u86 86) u120 120),(R (R Z2805 u86 86) u120 120)⟩⟩,⟨⟨(R u68 Z574 68),Z3878,(R (R Z7793 u46 46) u64 64),(R u68 Z574 68)⟩,⟨Z1392,(R (R Z5127 u86 86) u103 103),Z1392,Z1392⟩,⟨(R Z2266 u60 60),(R Z5819 u120 120),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u124 (R u121 Z3028 121) 124),(R Z6967 u46 46),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨Z737,Z4288,Z737,Z737⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),(R Z5250 u87 87),(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨(R Z2449 u103 103),(R Z6166 u64 64),(R Z2449 u103 103),(R Z2449 u103 103)⟩,⟨Z3258,(R Z7172 u64 64),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3563,Z7461,(R u4 Z158 4)⟩,⟨(R u24 (R u4 Z989 4) 24),(R (R Z4932 u15 15) u87 87),(R u24 (R u4 Z989 4) 24),(R u24 (R u4 Z989 4) 24)⟩,⟨Z1947,(R Z5456 u103 103),Z1947,Z1947⟩,⟨Z2689,(R Z6549 u30 30),Z2689,Z2689⟩⟩,⟨⟨(R u1 Z398 1),Z3753,(R Z7719 u46 46),(R u1 Z398 1)⟩,⟨(R Z1311 u30 30),(R Z5037 u15 15),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R Z2157 u46 46),Z5707,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R Z2880 u64 64),(R Z6754 u30 30),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u78 Z626 78),(R Z4064 u15 15),Z7821,(R u78 Z626 78)⟩,⟨Z1447,(R (R Z5155 u86 86) u106 106),Z1447,Z1447⟩,⟨Z2321,(R Z5859 u120 120),Z2321,Z2321⟩,⟨(R u124 Z3091 124),(R Z7023 u46 46),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z753,Z4488,Z753,Z753⟩,⟨Z1734,(R (R Z5270 u87 87) u106 106),Z1734,Z1734⟩,⟨Z2485,(R Z6253 u30 30),Z2485,Z2485⟩,⟨Z3331,Z7242,Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3388,(R Z7282 u64 64),(R u1 Z11 1)⟩,⟨(R u65 Z843 65),Z4600,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1805,(R (R Z5294 u87 87) u120 120),Z1805,Z1805⟩,⟨Z2505,Z6338,Z2505,Z2505⟩⟩,⟨⟨(R u65 Z207 65),Z3633,Z7499,(R u65 Z207 65)⟩,⟨(R u24 Z1088 24),(R Z4965 u15 15),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z1976,(R Z5534 u103 103),Z1976,Z1976⟩,⟨(R u53 Z2736 53),Z6610,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z490 u106 106),Z3795,(R Z7751 u30 30),(R Z490 u106 106)⟩,⟨Z1341,(R (R Z5066 u86 86) u87 87),Z1341,Z1341⟩,⟨Z2215,(R (R Z5749 u103 103) u120 120),Z2215,Z2215⟩,⟨(R u121 Z2939 121),Z6850,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u78 Z682 78),(R Z4141 u86 86),(R (R Z7851 u46 46) u64 64),(R u78 Z682 78)⟩,⟨Z1533,(R (R Z5189 u86 86) u120 120),Z1533,Z1533⟩,⟨Z2388,(R Z6026 u64 64),Z2388,Z2388⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7080,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3446,(R Z7384 u46 46),(R u65 Z32 65)⟩,⟨(R Z911 u86 86),(R Z4715 u120 120),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u4 Z1838 4),(R Z5366 u103 103),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2599,(R Z6398 u64 64),Z2599,Z2599⟩⟩,⟨⟨(R Z302 u15 15),Z3680,(R (R Z7563 u46 46) u64 64),(R Z302 u15 15)⟩,⟨(R u32 (R u24 Z1200 24) 32),(R Z4996 u15 15),(R u32 (R u24 Z1200 24) 32),(R u32 (R u24 Z1200 24) 32)⟩,⟨Z2044,(R Z5573 u120 120),Z2044,Z2044⟩,⟨(R u53 Z2755 53),Z6662,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z545,Z3839,Z7770,Z545⟩,⟨Z1374,(R Z5090 u86 86),Z1374,Z1374⟩,⟨Z2236,Z5789,Z2236,Z2236⟩,⟨(R u121 Z2977 121),Z6895,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u78 Z698 78),(R (R Z4212 u87 87) u103 103),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1592,(R Z5223 u87 87),Z1592,Z1592⟩,⟨(R Z2426 u15 15),Z6114,(R Z2426 u15 15),(R Z2426 u15 15)⟩,⟨Z3209,(R Z7157 u64 64),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3500,(R Z7445 u30 30),(R u68 (R u65 Z116 65) 68)⟩,⟨Z967,(R (R Z4919 u15 15) u86 86),Z967,Z967⟩,⟨(R u53 Z1888 53),(R Z5408 u120 120),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2648,Z6514,Z2648,Z2648⟩⟩,⟨⟨(R u4 Z352 4),Z3726,(R Z7632 u64 64),(R u4 Z352 4)⟩,⟨(R u121 Z1271 121),(R (R Z5020 u15 15) u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2086 57),Z5680,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u53 Z2809 53),(R Z6708 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z586 68),Z3882,Z7801,(R u68 Z586 68)⟩,⟨Z1396,(R Z5133 u86 86),Z1396,Z1396⟩,⟨(R u124 Z2276 124),Z5826,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u121 Z3038 121),(R Z6991 u64 64),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨Z741,(R Z4297 u120 120),Z741,Z741⟩,⟨(R u65 Z1689 65),(R Z5257 u87 87),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2453 u103 103),(R Z6193 u30 30),(R Z2453 u103 103),(R Z2453 u103 103)⟩,⟨Z3263,Z7191,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3574,Z7468,(R u68 Z163 68)⟩,⟨(R u68 Z1006 68),(R (R Z4941 u15 15) u103 103),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1954,(R (R Z5469 u106 106) u120 120),Z1954,Z1954⟩,⟨(R u124 Z2694 124),(R Z6557 u30 30),(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨(R u65 Z422 65),Z3759,(R Z7727 u46 46),(R u65 Z422 65)⟩,⟨Z1317,(R (R Z5043 u15 15) u120 120),Z1317,Z1317⟩,⟨(R Z2161 u46 46),(R (R Z5716 u103 103) u106 106),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z2918 57),Z6787,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u78 Z631 78),(R (R Z4081 u15 15) u106 106),(R (R Z7829 u46 46) u64 64),(R u78 Z631 78)⟩,⟨(R Z1471 u30 30),(R Z5160 u86 86),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2326,Z5958,Z2326,Z2326⟩,⟨(R u124 Z3095 124),(R Z7032 u46 46),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z757,Z4511,Z757,Z757⟩,⟨Z1744,(R (R Z5275 u87 87) u106 106),Z1744,Z1744⟩,⟨Z2489,Z6270,Z2489,Z2489⟩,⟨Z3341,(R Z7247 u64 64),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3415,(R Z7291 u64 64),(R u1 Z15 1)⟩,⟨(R u65 Z854 65),(R Z4633 u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1816 u103 103),(R Z5301 u87 87),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6348 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u65 Z219 65),Z3641,(R Z7522 u30 30),(R u65 Z219 65)⟩,⟨(R u24 Z1135 24),(R Z4970 u15 15),(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨Z1986,(R Z5541 u103 103),Z1986,Z1986⟩,⟨(R u117 Z2740 117),(R Z6626 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z517,Z3801,(R Z7756 u30 30),Z517⟩,⟨Z1348,(R (R Z5071 u86 86) u87 87),Z1348,Z1348⟩,⟨Z2220,(R Z5759 u106 106),Z2220,Z2220⟩,⟨(R u121 Z2944 121),Z6861,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 Z686 78),(R Z4165 u86 86),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1553,(R Z5200 u87 87),Z1553,Z1553⟩,⟨(R Z2395 u106 106),Z6050,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R Z7094 u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3472,(R Z7396 u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z916 u86 86),(R (R (R Z4904 u15 15) u86 86) u87 87),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u68 Z1854 68),(R Z5375 u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2606,Z6418,Z2606,Z2606⟩⟩,⟨⟨(R (R Z330 u87 87) u103 103),Z3689,(R Z7587 u64 64),(R (R Z330 u87 87) u103 103)⟩,⟨(R u57 Z1239 57),(R (R (R Z5002 u15 15) u103 103) u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2053,Z5586,Z2053,Z2053⟩,⟨(R u53 Z2759 53),(R Z6672 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z554 4),Z3861,Z7784,(R u4 Z554 4)⟩,⟨Z1379,(R (R Z5098 u86 86) u120 120),Z1379,Z1379⟩,⟨Z2240,Z5797,Z2240,Z2240⟩,⟨(R u57 Z3010 57),(R Z6916 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u78 Z702 78),(R (R Z4238 u87 87) u120 120),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R (R Z1601 u87 87) u96 96),(R Z5228 u87 87),(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨Z2433,(R Z6130 u30 30),Z2433,Z2433⟩,⟨(R Z3234 u64 64),Z7161,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3506,(R Z7450 u30 30),(R u4 Z146 4)⟩,⟨(R u4 Z973 4),(R (R Z4923 u15 15) u87 87),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1907 117),(R Z5420 u103 103),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2660,(R Z6530 u64 64),Z2660,Z2660⟩⟩,⟨⟨(R u68 Z367 68),Z3732,(R (R Z7696 u30 30) u64 64),(R u68 Z367 68)⟩,⟨(R u121 Z1279 121),(R (R Z5025 u15 15) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2123 121),Z5692,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u53 Z2819 53),Z6725,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z592 68),Z3886,Z7806,(R u68 Z592 68)⟩,⟨Z1422,(R (R (R Z5138 u86 86) u103 103) u106 106),Z1422,Z1422⟩,⟨(R Z2290 u106 106),Z5837,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u124 Z3083 124),(R Z6996 u30 30),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z745,Z4337,Z745,Z745⟩,⟨(R u65 Z1700 65),(R (R Z5261 u87 87) u103 103),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2463,Z6214,Z2463,Z2463⟩,⟨(R u124 Z3302 124),(R Z7198 u46 46),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3589,(R Z7475 u46 46),(R u68 Z170 68)⟩,⟨(R Z1018 u88 88),(R Z4947 u15 15),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z1963,Z5486,Z1963,Z1963⟩,⟨(R Z2715 u120 120),(R (R Z6565 u30 30) u64 64),(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨(R u65 Z430 65),Z3775,(R Z7731 u64 64),(R u65 Z430 65)⟩,⟨Z1325,(R Z5049 u15 15),Z1325,Z1325⟩,⟨Z2191,(R Z5724 u103 103),Z2191,Z2191⟩,⟨(R u57 Z2926 57),(R Z6817 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u78 Z635 78),(R Z4093 u15 15),Z7835,(R u78 Z635 78)⟩,⟨Z1475,(R Z5165 u86 86),Z1475,Z1475⟩,⟨Z2336,Z5978,Z2336,Z2336⟩,⟨(R u124 Z3099 124),Z7038,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R Z4529 u103 103),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R Z1762 u106 106),(R Z5280 u87 87),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2493,(R Z6290 u64 64),Z2493,Z2493⟩,⟨Z3355,(R Z7252 u30 30),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3422,(R Z7306 u64 64),(R u65 Z20 65)⟩,⟨Z877,(R Z4658 u120 120),Z877,Z877⟩,⟨(R u4 Z1825 4),(R (R Z5308 u87 87) u120 120),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6362 u30 30),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z244,Z3647,(R Z7528 u30 30),Z244⟩,⟨(R u24 Z1183 24),(R (R Z4975 u15 15) u120 120),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2001,Z5553,Z2001,Z2001⟩,⟨(R u117 Z2745 117),Z6642,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z531,Z3823,(R Z7760 u30 30),Z531⟩,⟨Z1363,(R Z5076 u86 86),Z1363,Z1363⟩,⟨Z2225,(R Z5768 u106 106),Z2225,Z2225⟩,⟨(R u57 Z2952 57),Z6869,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u78 Z690 78),(R (R Z4175 u86 86) u120 120),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u32 Z1558 32),(R (R Z5211 u87 87) u103 103),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2404,Z6074,Z2404,Z2404⟩,⟨Z3197,(R Z7127 u64 64),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3485,(R Z7422 u64 64),(R u68 (R u65 Z63 65) 68)⟩,⟨Z938,(R (R Z4909 u15 15) u86 86),Z938,Z938⟩,⟨(R u68 Z1862 68),Z5390,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2611,(R Z6434 u46 46),Z2611,Z2611⟩⟩,⟨⟨(R u4 Z335 4),Z3696,(R (R Z7596 u30 30) u64 64),(R u4 Z335 4)⟩,⟨(R u57 Z1248 57),(R (R Z5007 u15 15) u103 103),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2071,(R Z5656 u103 103),Z2071,Z2071⟩,⟨(R u53 Z2763 53),Z6682,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z561 4),Z3874,Z7788,(R u4 Z561 4)⟩,⟨Z1388,(R (R Z5105 u86 86) u106 106),Z1388,Z1388⟩,⟨Z2244,(R Z5812 u120 120),Z2244,Z2244⟩,⟨(R u57 Z3014 57),(R Z6945 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z733,(R Z4273 u106 106),Z733,Z733⟩,⟨(R u32 (R u24 Z1611 24) 32),(R Z5234 u87 87),(R u32 (R u24 Z1611 24) 32),(R u32 (R u24 Z1611 24) 32)⟩,⟨Z2440,Z6150,Z2440,Z2440⟩,⟨Z3245,(R Z7167 u46 46),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3533,(R Z7457 u46 46),(R u4 Z154 4)⟩,⟨(R u24 (R u4 Z982 4) 24),(R (R Z4928 u15 15) u87 87),(R u24 (R u4 Z982 4) 24),(R u24 (R u4 Z982 4) 24)⟩,⟨Z1928,(R Z5444 u106 106),Z1928,Z1928⟩,⟨Z2666,(R Z6541 u30 30),Z2666,Z2666⟩⟩,⟨⟨(R Z384 u88 88),Z3738,Z7703,(R Z384 u88 88)⟩,⟨Z1291,(R Z5030 u15 15),Z1291,Z1291⟩,⟨(R Z2131 u106 106),Z5697,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u117 Z2843 117),(R Z6738 u30 30),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z3958 u120 120),(R Z7812 u46 46),(R (R Z620 u14 14) u15 15)⟩,⟨(R u124 Z1430 124),(R (R Z5147 u86 86) u103 103),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R Z2316 u46 46),Z5845,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u124 Z3087 124),(R Z7005 u46 46),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z749,(R Z4405 u120 120),Z749,Z749⟩,⟨Z1717,(R (R Z5266 u87 87) u103 103),Z1717,Z1717⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6230 u64 64),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3319,(R Z7217 u30 30),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3595,(R Z7479 u46 46),(R u68 Z174 68)⟩,⟨(R u53 Z1032 53),(R Z4952 u15 15),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1967,(R Z5499 u120 120),Z1967,Z1967⟩,⟨(R u53 Z2724 53),Z6570,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z450,Z3783,(R (R Z7737 u30 30) u46 46),Z450⟩,⟨Z1330,(R (R Z5057 u86 86) u87 87),Z1330,Z1330⟩,⟨Z2196,(R Z5732 u103 103),Z2196,Z2196⟩,⟨(R u121 Z2930 121),Z6837,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z640,(R Z4104 u15 15),(R (R Z7839 u46 46) u64 64),Z640⟩,⟨Z1485,(R Z5173 u86 86),Z1485,Z1485⟩,⟨Z2346,Z5994,Z2346,Z2346⟩,⟨(R u124 Z3103 124),(R Z7058 u30 30),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨(R u78 Z797 78),(R Z4556 u106 106),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1770,(R Z5285 u87 87),Z1770,Z1770⟩,⟨Z2497,(R Z6309 u30 30),Z2497,Z2497⟩,⟨Z3373,Z7259,Z3373,Z3373⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3384,(R Z7274 u46 46),(R u1 Z7 1)⟩,⟨(R u1 Z817 1),(R (R Z4576 u106 106) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1790,(R Z5291 u87 87),Z1790,Z1790⟩,⟨Z2502,Z6326,Z2502,Z2502⟩⟩,⟨⟨(R u1 Z186 1),Z3620,Z7486,(R u1 Z186 1)⟩,⟨(R (R Z1070 u86 86) u87 87),(R Z4959 u15 15),(R (R Z1070 u86 86) u87 87),(R (R Z1070 u86 86) u87 87)⟩,⟨Z1973,(R Z5528 u120 120),Z1973,Z1973⟩,⟨(R u53 Z2731 53),Z6594,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R Z466 u14 14),Z3792,(R Z7745 u30 30),(R Z466 u14 14)⟩,⟨Z1338,(R (R (R Z5063 u86 86) u87 87) u106 106),Z1338,Z1338⟩,⟨Z2209,(R (R Z5739 u103 103) u120 120),Z2209,Z2209⟩,⟨(R u121 Z2936 121),(R Z6843 u30 30),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u78 Z679 78),(R (R Z4124 u86 86) u87 87),(R Z7847 u64 64),(R u78 Z679 78)⟩,⟨Z1498,(R (R Z5183 u86 86) u120 120),Z1498,Z1498⟩,⟨Z2382,(R Z6014 u46 46),Z2382,Z2382⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7077,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3441,(R (R Z7361 u30 30) u64 64),(R u65 Z29 65)⟩,⟨Z888,(R Z4693 u120 120),Z888,Z888⟩,⟨(R u4 Z1834 4),(R Z5359 u120 120),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2582,Z6382,Z2582,Z2582⟩⟩,⟨⟨(R u78 Z263 78),Z3675,(R Z7556 u64 64),(R u78 Z263 78)⟩,⟨(R u32 (R u24 Z1193 24) 32),(R Z4993 u15 15),(R u32 (R u24 Z1193 24) 32),(R u32 (R u24 Z1193 24) 32)⟩,⟨Z2036,Z5565,Z2036,Z2036⟩,⟨(R u117 Z2752 117),Z6655,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z541,Z3833,(R Z7766 u30 30),Z541⟩,⟨Z1370,(R Z5081 u86 86),Z1370,Z1370⟩,⟨Z2233,(R (R Z5784 u106 106) u120 120),Z2233,Z2233⟩,⟨(R u124 (R u121 Z2973 121) 124),(R (R Z6880 u46 46) u64 64),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u78 Z695 78),(R Z4195 u87 87),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1568,(R (R Z5218 u87 87) u120 120),Z1568,Z1568⟩,⟨Z2413,(R Z6098 u64 64),Z2413,Z2413⟩,⟨Z3206,(R (R Z7136 u30 30) u64 64),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3495,Z7442,(R u4 (R u1 Z91 1) 4)⟩,⟨Z958,(R (R Z4914 u15 15) u86 86),Z958,Z958⟩,⟨(R u53 Z1874 53),Z5402,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2635,(R Z6494 u30 30),Z2635,Z2635⟩⟩,⟨⟨(R u24 (R u4 Z346 4) 24),Z3715,(R Z7619 u46 46),(R u24 (R u4 Z346 4) 24)⟩,⟨(R u121 Z1265 121),(R (R Z5015 u15 15) u106 106),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2081 u103 103) u120 120),(R (R Z5668 u106 106) u120 120),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨Z2806,(R (R Z6700 u46 46) u64 64),Z2806,Z2806⟩⟩,⟨⟨(R u68 Z577 68),Z3879,(R Z7795 u64 64),(R u68 Z577 68)⟩,⟨Z1393,(R (R Z5128 u86 86) u106 106),Z1393,Z1393⟩,⟨(R Z2267 u60 60),Z5821,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u124 (R u121 Z3029 121) 124),(R Z6970 u64 64),(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨Z738,Z4291,Z738,Z738⟩,⟨Z1659,(R Z5251 u87 87),Z1659,Z1659⟩,⟨Z2450,(R Z6168 u64 64),Z2450,Z2450⟩,⟨Z3259,(R Z7178 u30 30),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3566,Z7462,(R u68 Z160 68)⟩,⟨(R u4 Z990 4),(R (R (R Z4933 u15 15) u87 87) u120 120),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1948 u46 46),(R (R Z5460 u103 103) u120 120),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R Z2690 u60 60),(R Z6550 u30 30),(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨(R u65 Z415 65),Z3756,Z7720,(R u65 Z415 65)⟩,⟨(R Z1313 u30 30),(R (R Z5038 u15 15) u120 120),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R Z2158 u46 46),(R (R Z5708 u103 103) u106 106),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u57 Z2914 57),Z6758,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u78 Z627 78),(R Z4068 u15 15),(R Z7822 u64 64),(R u78 Z627 78)⟩,⟨Z1464,(R (R Z5156 u86 86) u106 106),Z1464,Z1464⟩,⟨Z2322,(R Z5864 u120 120),Z2322,Z2322⟩,⟨(R u124 Z3092 124),(R Z7026 u64 64),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z754,(R Z4497 u120 120),Z754,Z754⟩,⟨Z1735,(R (R Z5271 u87 87) u106 106),Z1735,Z1735⟩,⟨Z2486,(R Z6254 u30 30),Z2486,Z2486⟩,⟨Z3335,(R Z7244 u46 46),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3390,(R Z7286 u64 64),(R u1 Z12 1)⟩,⟨(R u65 Z845 65),(R Z4606 u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1813 u103 103),(R Z5296 u87 87),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2506,Z6342,Z2506,Z2506⟩⟩,⟨⟨(R u65 Z208 65),Z3635,Z7515,(R u65 Z208 65)⟩,⟨(R Z1101 u30 30),(R Z4967 u15 15),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1982,(R Z5535 u103 103),Z1982,Z1982⟩,⟨(R u117 Z2737 117),(R Z6614 u46 46),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z493,Z3797,(R (R Z7753 u30 30) u64 64),Z493⟩,⟨Z1342,(R (R Z5067 u86 86) u87 87),Z1342,Z1342⟩,⟨Z2216,(R Z5755 u106 106),Z2216,Z2216⟩,⟨(R u121 Z2940 121),(R Z6855 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z4149 u86 86) u106 106),(R Z7852 u64 64),(R u78 Z683 78)⟩,⟨(R u78 Z1536 78),(R Z5192 u86 86),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u78 Z2389 78),(R Z6028 u64 64),(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7081 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3469,Z7385,(R u65 Z33 65)⟩,⟨(R Z913 u86 86),(R Z4718 u120 120),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u68 Z1848 68),(R (R Z5369 u103 103) u120 120),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2601,(R Z6409 u30 30),Z2601,Z2601⟩⟩,⟨⟨(R Z303 u15 15),Z3682,(R Z7578 u30 30),(R Z303 u15 15)⟩,⟨(R u32 (R u24 Z1202 24) 32),(R (R Z4998 u15 15) u120 120),(R u32 (R u24 Z1202 24) 32),(R u32 (R u24 Z1202 24) 32)⟩,⟨Z2047,(R Z5577 u120 120),Z2047,Z2047⟩,⟨(R u53 Z2756 53),Z6666,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z546,Z3840,(R Z7781 u64 64),Z546⟩,⟨Z1375,(R (R Z5091 u86 86) u103 103),Z1375,Z1375⟩,⟨Z2237,(R Z5792 u120 120),Z2237,Z2237⟩,⟨(R u121 Z2979 121),(R Z6900 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u78 Z699 78),(R Z4221 u87 87),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1595,(R (R Z5224 u87 87) u103 103),Z1595,Z1595⟩,⟨Z2428,Z6118,Z2428,Z2428⟩,⟨Z3211,Z7158,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3501,(R Z7447 u30 30),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z968 u87 87),(R (R Z4920 u15 15) u86 86),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨(R u53 Z1891 53),(R Z5413 u120 120),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2649,(R Z6518 u46 46),Z2649,Z2649⟩⟩,⟨⟨(R u24 (R u4 Z353 4) 24),Z3727,(R Z7688 u30 30),(R u24 (R u4 Z353 4) 24)⟩,⟨(R u121 Z1274 121),(R Z5021 u15 15),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2089 57),(R Z5683 u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u53 Z2810 53),(R Z6710 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z587 68),Z3883,(R Z7802 u64 64),(R u68 Z587 68)⟩,⟨(R u32 Z1399 32),(R (R Z5134 u86 86) u120 120),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u124 Z2278 124),(R Z5828 u120 120),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u121 Z3039 121),(R Z6992 u30 30),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z742,(R Z4299 u120 120),Z742,Z742⟩,⟨(R u65 Z1692 65),(R (R (R Z5258 u87 87) u103 103) u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2454,(R Z6194 u30 30),Z2454,Z2454⟩,⟨(R u124 Z3291 124),Z7195,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3575,(R Z7470 u46 46),(R u68 Z164 68)⟩,⟨(R u68 Z1010 68),(R (R Z4942 u15 15) u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1959,(R Z5477 u120 120),Z1959,Z1959⟩,⟨(R u124 Z2700 124),(R Z6558 u30 30),(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨(R u65 Z424 65),Z3761,(R Z7728 u46 46),(R u65 Z424 65)⟩,⟨Z1319,(R Z5045 u15 15),Z1319,Z1319⟩,⟨(R Z2162 u46 46),(R Z5717 u103 103),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z2920 57),(R Z6789 u46 46),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u78 Z632 78),(R (R Z4084 u15 15) u106 106),(R Z7831 u64 64),(R u78 Z632 78)⟩,⟨(R Z1472 u30 30),(R (R Z5161 u86 86) u120 120),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2328,Z5966,Z2328,Z2328⟩,⟨(R u124 Z3096 124),(R (R Z7033 u46 46) u64 64),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z758,(R (R Z4513 u103 103) u106 106),Z758,Z758⟩,⟨Z1750,(R (R Z5276 u87 87) u106 106),Z1750,Z1750⟩,⟨Z2490,Z6274,Z2490,Z2490⟩,⟨Z3351,(R Z7248 u30 30),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3417,(R Z7292 u64 64),(R u1 Z16 1)⟩,⟨Z859,Z4648,Z859,Z859⟩,⟨(R Z1817 u103 103),(R Z5302 u87 87),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6350,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨Z225,Z3642,(R Z7523 u30 30),Z225⟩,⟨(R u24 Z1137 24),(R Z4971 u15 15),(R u24 Z1137 24),(R u24 Z1137 24)⟩,⟨Z1990,(R Z5542 u106 106),Z1990,Z1990⟩,⟨(R u117 Z2741 117),Z6630,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z525,Z3803,(R Z7757 u30 30),Z525⟩,⟨Z1349,(R (R Z5072 u86 86) u87 87),Z1349,Z1349⟩,⟨Z2221,(R Z5761 u106 106),Z2221,Z2221⟩,⟨(R u121 Z2945 121),(R Z6862 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u78 Z687 78),(R Z4169 u86 86),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u32 Z1554 32),(R (R Z5204 u87 87) u120 120),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2401,(R Z6061 u30 30),Z2401,Z2401⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),Z7101,(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3475,(R Z7397 u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨Z917,(R (R Z4905 u15 15) u86 86),Z917,Z917⟩,⟨(R u68 Z1857 68),(R (R Z5378 u106 106) u120 120),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2607,Z6422,Z2607,Z2607⟩⟩,⟨⟨(R (R Z332 u87 87) u103 103),Z3690,(R Z7588 u30 30),(R (R Z332 u87 87) u103 103)⟩,⟨(R u57 Z1242 57),(R (R Z5003 u15 15) u103 103),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2055,(R (R Z5653 u103 103) u106 106),Z2055,Z2055⟩,⟨(R u53 Z2760 53),(R Z6673 u46 46),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z555 4),Z3866,Z7785,(R u4 Z555 4)⟩,⟨Z1381,(R Z5101 u86 86),Z1381,Z1381⟩,⟨Z2241,(R Z5798 u120 120),Z2241,Z2241⟩,⟨(R u57 Z3011 57),(R Z6931 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u78 Z703 78),(R (R Z4239 u87 87) u120 120),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R Z1602 u96 96),(R Z5230 u87 87),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2434,Z6134,Z2434,Z2434⟩,⟨(R Z3235 u64 64),(R Z7162 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3527,(R (R Z7452 u30 30) u64 64),(R u4 Z147 4)⟩,⟨(R u24 (R u4 Z976 4) 24),(R (R Z4925 u15 15) u87 87),(R u24 (R u4 Z976 4) 24),(R u24 (R u4 Z976 4) 24)⟩,⟨(R u117 Z1914 117),(R Z5427 u120 120),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2661,(R Z6533 u30 30),Z2661,Z2661⟩⟩,⟨⟨(R u68 Z371 68),Z3733,Z7699,(R u68 Z371 68)⟩,⟨(R u121 Z1280 121),(R Z5027 u15 15),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2125 121),Z5693,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u53 Z2820 53),(R Z6730 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z599,(R Z3934 u106 106),(R Z7807 u64 64),Z599⟩,⟨Z1423,(R (R Z5139 u86 86) u103 103),Z1423,Z1423⟩,⟨Z2295,(R Z5839 u120 120),Z2295,Z2295⟩,⟨(R u124 Z3084 124),(R Z6998 u30 30),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨Z746,(R Z4381 u106 106),Z746,Z746⟩,⟨(R u65 Z1703 65),(R (R Z5262 u87 87) u103 103),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2472,(R Z6218 u46 46),Z2472,Z2472⟩,⟨(R (R Z3314 u96 96) u120 120),Z7200,(R (R Z3314 u96 96) u120 120),(R (R Z3314 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3591,Z7476,(R u68 Z171 68)⟩,⟨Z1023,(R (R Z4948 u15 15) u120 120),Z1023,Z1023⟩,⟨Z1964,(R Z5490 u120 120),Z1964,Z1964⟩,⟨(R u53 Z2721 53),(R (R Z6566 u30 30) u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z431 65),Z3778,(R Z7733 u30 30),(R u65 Z431 65)⟩,⟨Z1326,(R (R Z5052 u15 15) u120 120),Z1326,Z1326⟩,⟨Z2193,(R Z5725 u103 103),Z2193,Z2193⟩,⟨(R u57 Z2927 57),Z6830,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z637,(R Z4095 u15 15),(R Z7836 u64 64),Z637⟩,⟨Z1476,(R (R Z5168 u86 86) u120 120),Z1476,Z1476⟩,⟨Z2342,Z5986,Z2342,Z2342⟩,⟨(R u124 Z3100 124),Z7042,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u78 Z785 78),(R (R Z4538 u103 103) u120 120),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R Z1763 u106 106),(R (R Z5281 u87 87) u120 120),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2494,Z6294,Z2494,Z2494⟩,⟨Z3357,(R (R Z7253 u30 30) u46 46),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3424,(R Z7352 u64 64),(R u65 Z24 65)⟩,⟨Z879,(R Z4660 u120 120),Z879,Z879⟩,⟨(R u4 Z1827 4),(R (R Z5309 u87 87) u120 120),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6366,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R Z249 u14 14),Z3649,(R (R Z7530 u30 30) u64 64),(R Z249 u14 14)⟩,⟨(R u32 (R u24 Z1184 24) 32),(R Z4977 u15 15),(R u32 (R u24 Z1184 24) 32),(R u32 (R u24 Z1184 24) 32)⟩,⟨Z2003,(R Z5555 u120 120),Z2003,Z2003⟩,⟨(R u117 Z2747 117),Z6646,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z532,Z3827,(R Z7761 u30 30),Z532⟩,⟨Z1364,(R (R Z5077 u86 86) u103 103),Z1364,Z1364⟩,⟨Z2226,(R (R Z5770 u106 106) u120 120),Z2226,Z2226⟩,⟨(R u57 Z2953 57),(R Z6870 u46 46),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u78 Z691 78),(R (R Z4176 u86 86) u120 120),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u32 Z1560 32),(R (R Z5212 u87 87) u106 106),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2406,Z6078,Z2406,Z2406⟩,⟨Z3199,(R Z7131 u30 30),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3488,(R Z7434 u30 30),(R u68 (R u65 Z64 65) 68)⟩,⟨Z940,(R (R (R Z4910 u15 15) u86 86) u103 103),Z940,Z940⟩,⟨(R u68 Z1863 68),(R Z5393 u120 120),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2613,Z6438,Z2613,Z2613⟩⟩,⟨⟨(R u4 Z339 4),Z3707,Z7599,(R u4 Z339 4)⟩,⟨(R u57 Z1250 57),(R (R (R Z5008 u15 15) u103 103) u120 120),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z5658 u103 103),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u117 Z2784 117),(R Z6686 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z563 4),Z3875,(R Z7790 u64 64),(R u4 Z563 4)⟩,⟨Z1389,(R Z5106 u86 86),Z1389,Z1389⟩,⟨Z2247,(R Z5813 u120 120),Z2247,Z2247⟩,⟨(R u57 Z3015 57),(R Z6958 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z734,(R Z4275 u106 106),Z734,Z734⟩,⟨(R u32 Z1612 32),(R (R Z5247 u87 87) u103 103),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2443,(R Z6154 u46 46),Z2443,Z2443⟩,⟨Z3246,(R Z7168 u46 46),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3534,Z7458,(R u4 Z155 4)⟩,⟨(R u4 Z984 4),(R (R Z4929 u15 15) u87 87),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1931,(R Z5450 u120 120),Z1931,Z1931⟩,⟨Z2667,(R Z6542 u30 30),Z2667,Z2667⟩⟩,⟨⟨Z387,Z3739,(R Z7704 u64 64),Z387⟩,⟨Z1296,(R (R Z5032 u15 15) u120 120),Z1296,Z1296⟩,⟨Z2145,(R Z5698 u120 120),Z2145,Z2145⟩,⟨Z2865,Z6740,Z2865,Z2865⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R (R Z4049 u15 15) u86 86),(R (R Z7814 u46 46) u64 64),(R (R Z621 u14 14) u15 15)⟩,⟨(R u124 Z1435 124),(R (R Z5148 u86 86) u106 106),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R Z2318 u46 46),(R Z5848 u120 120),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u124 Z3088 124),(R Z7008 u64 64),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z750,Z4419,Z750,Z750⟩,⟨Z1720,(R (R Z5267 u87 87) u103 103),Z1720,Z1720⟩,⟨Z2481,Z6234,Z2481,Z2481⟩,⟨Z3321,Z7220,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z175,Z3596,(R Z7482 u64 64),Z175⟩,⟨(R u53 Z1038 53),(R (R Z4955 u15 15) u103 103),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1968,(R Z5504 u120 120),Z1968,Z1968⟩,⟨(R u53 Z2725 53),Z6578,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z456,Z3784,(R Z7739 u30 30),Z456⟩,⟨Z1331,(R (R Z5058 u86 86) u87 87),Z1331,Z1331⟩,⟨Z2198,(R Z5733 u103 103),Z2198,Z2198⟩,⟨(R u121 Z2931 121),(R Z6838 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z641,(R (R Z4108 u15 15) u120 120),(R Z7841 u64 64),Z641⟩,⟨Z1487,(R (R Z5174 u86 86) u120 120),Z1487,Z1487⟩,⟨Z2347,Z5998,Z2347,Z2347⟩,⟨(R u124 Z3104 124),Z7062,(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨(R u78 Z799 78),(R Z4557 u106 106),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1782,(R Z5286 u87 87),Z1782,Z1782⟩,⟨Z2498,(R Z6310 u30 30),Z2498,Z2498⟩,⟨Z3375,(R Z7264 u64 64),Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3385,(R Z7277 u64 64),(R u1 Z8 1)⟩,⟨Z833,(R Z4585 u106 106),Z833,Z833⟩,⟨Z1791,(R Z5292 u87 87),Z1791,Z1791⟩,⟨Z2503,Z6330,Z2503,Z2503⟩⟩,⟨⟨(R u65 Z202 65),Z3629,(R Z7487 u64 64),(R u65 Z202 65)⟩,⟨(R u24 Z1079 24),(R (R Z4962 u15 15) u120 120),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z1974,Z5531,Z1974,Z1974⟩,⟨(R u53 Z2732 53),Z6602,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u78 Z472 78),Z3793,(R (R Z7747 u30 30) u64 64),(R u78 Z472 78)⟩,⟨Z1339,(R (R Z5064 u86 86) u87 87),Z1339,Z1339⟩,⟨Z2210,(R (R Z5743 u103 103) u120 120),Z2210,Z2210⟩,⟨(R u121 Z2937 121),(R Z6845 u30 30),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4125 u86 86),(R Z7849 u46 46),(R u78 Z680 78)⟩,⟨Z1499,(R Z5186 u86 86),Z1499,Z1499⟩,⟨(R u78 Z2383 78),Z6018,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7078 u46 46),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3443,(R Z7376 u64 64),(R u65 Z30 65)⟩,⟨Z890,(R Z4695 u120 120),Z890,Z890⟩,⟨(R u4 Z1836 4),Z5362,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2585,(R Z6386 u46 46),Z2585,Z2585⟩⟩,⟨⟨(R Z277 u86 86),Z3677,(R Z7561 u46 46),(R Z277 u86 86)⟩,⟨(R u24 Z1195 24),(R Z4994 u15 15),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2038,(R Z5568 u120 120),Z2038,Z2038⟩,⟨Z2753,(R Z6658 u46 46),Z2753,Z2753⟩⟩,⟨⟨Z543,Z3835,(R (R Z7767 u30 30) u64 64),Z543⟩,⟨Z1372,(R (R Z5084 u86 86) u120 120),Z1372,Z1372⟩,⟨Z2234,(R (R Z5785 u106 106) u120 120),Z2234,Z2234⟩,⟨(R u124 (R u121 Z2974 121) 124),(R Z6882 u64 64),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u78 Z696 78),(R (R Z4210 u87 87) u103 103),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1571,(R Z5220 u87 87),Z1571,Z1571⟩,⟨Z2415,(R Z6100 u64 64),Z2415,Z2415⟩,⟨Z3207,(R Z7148 u46 46),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3496,(R Z7443 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z964 u87 87),(R (R Z4916 u15 15) u86 86),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R u53 Z1879 53),(R Z5404 u120 120),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2639,Z6502,Z2639,Z2639⟩⟩,⟨⟨(R u4 Z347 4),Z3719,(R Z7622 u64 64),(R u4 Z347 4)⟩,⟨(R u121 Z1268 121),(R (R (R Z5017 u15 15) u106 106) u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2082 u120 120),(R Z5670 u106 106),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u53 Z2807 53),Z6702,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z580 68),Z3880,(R Z7796 u64 64),(R u68 Z580 68)⟩,⟨Z1394,(R Z5129 u86 86),Z1394,Z1394⟩,⟨(R Z2268 u60 60),Z5822,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u121 Z3036 121),Z6986,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z739,Z4292,Z739,Z739⟩,⟨(R u1 Z1663 1),(R Z5253 u87 87),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2451 u103 103),Z6174,(R Z2451 u103 103),(R Z2451 u103 103)⟩,⟨Z3260,Z7182,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3568,Z7466,(R u68 Z161 68)⟩,⟨(R u68 Z999 68),(R (R Z4935 u15 15) u87 87),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1949 u46 46),(R Z5463 u103 103),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R Z2691 u60 60),(R (R Z6553 u30 30) u46 46),(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨(R u65 Z418 65),Z3757,(R Z7722 u64 64),(R u65 Z418 65)⟩,⟨Z1315,(R Z5040 u15 15),Z1315,Z1315⟩,⟨(R Z2159 u46 46),(R (R Z5710 u103 103) u106 106),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z2916 57),(R Z6763 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u78 Z628 78),(R Z4076 u15 15),(R Z7826 u64 64),(R u78 Z628 78)⟩,⟨(R Z1469 u30 30),(R Z5157 u86 86),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2323,(R Z5871 u120 120),Z2323,Z2323⟩,⟨(R u124 Z3093 124),(R Z7030 u64 64),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z755,(R Z4500 u120 120),Z755,Z755⟩,⟨Z1736,(R (R Z5272 u87 87) u106 106),Z1736,Z1736⟩,⟨Z2487,Z6258,Z2487,Z2487⟩,⟨Z3337,Z7245,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3412,(R Z7288 u46 46),(R u1 Z13 1)⟩,⟨(R u65 Z849 65),(R Z4608 u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1814 u103 103),(R Z5297 u87 87),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6345 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u65 Z212 65),Z3637,(R Z7518 u46 46),(R u65 Z212 65)⟩,⟨(R u24 Z1132 24),(R (R Z4968 u15 15) u103 103),(R u24 Z1132 24),(R u24 Z1132 24)⟩,⟨Z1984,(R (R Z5538 u103 103) u120 120),Z1984,Z1984⟩,⟨(R u117 Z2738 117),Z6618,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z514 u15 15),Z3799,(R Z7754 u30 30),(R Z514 u15 15)⟩,⟨Z1346,(R (R Z5068 u86 86) u87 87),Z1346,Z1346⟩,⟨Z2217,(R Z5756 u106 106),Z2217,Z2217⟩,⟨(R u121 Z2942 121),Z6857,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u78 Z684 78),(R Z4153 u86 86),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u78 Z1545 78),(R (R Z5197 u87 87) u103 103),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u78 Z2390 78),Z6042,(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7085 u30 30),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3470,(R Z7387 u64 64),(R u65 Z34 65)⟩,⟨Z914,(R Z4720 u120 120),Z914,Z914⟩,⟨(R u68 Z1851 68),(R Z5372 u103 103),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2602,(R Z6410 u30 30),Z2602,Z2602⟩⟩,⟨⟨(R Z306 u15 15),Z3683,Z7582,(R Z306 u15 15)⟩,⟨(R u24 Z1205 24),(R Z5000 u15 15),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2050,(R Z5582 u120 120),Z2050,Z2050⟩,⟨(R u53 Z2757 53),(R Z6669 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z548 4),Z3841,Z7782,(R u4 Z548 4)⟩,⟨Z1377,(R (R Z5092 u86 86) u106 106),Z1377,Z1377⟩,⟨Z2238,Z5794,Z2238,Z2238⟩,⟨(R u121 Z2981 121),(R Z6907 u30 30),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u78 Z700 78),(R Z4233 u87 87),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1598,(R (R Z5225 u87 87) u106 106),Z1598,Z1598⟩,⟨Z2430,Z6126,Z2430,Z2430⟩,⟨(R Z3232 u64 64),(R Z7159 u46 46),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3503,(R Z7448 u30 30),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z969 u87 87),(R (R Z4921 u15 15) u87 87),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u117 Z1903 117),(R Z5414 u120 120),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2658,Z6522,Z2658,Z2658⟩⟩,⟨⟨(R u68 Z361 68),Z3729,(R Z7691 u30 30),(R u68 Z361 68)⟩,⟨(R u121 Z1276 121),(R Z5022 u15 15),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2095 57),Z5687,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u53 Z2817 53),Z6716,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z589 68),Z3884,Z7803,(R u68 Z589 68)⟩,⟨(R u32 Z1400 32),(R Z5136 u86 86),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u124 Z2285 124),(R Z5833 u120 120),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u121 Z3040 121),(R Z6993 u30 30),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨Z743,Z4309,Z743,Z743⟩,⟨(R u65 Z1694 65),(R (R Z5259 u87 87) u103 103),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2459,Z6202,Z2459,Z2459⟩,⟨Z3293,Z7196,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3577,Z7472,(R u68 Z168 68)⟩,⟨(R u68 Z1012 68),(R Z4944 u15 15),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1961,Z5481,Z1961,Z1961⟩,⟨(R u124 Z2706 124),(R Z6561 u30 30),(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨(R u65 Z427 65),Z3762,(R (R Z7729 u46 46) u64 64),(R u65 Z427 65)⟩,⟨Z1320,(R Z5046 u15 15),Z1320,Z1320⟩,⟨Z2189,(R Z5718 u103 103),Z2189,Z2189⟩,⟨(R u57 Z2921 57),(R Z6792 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u78 Z633 78),(R Z4088 u15 15),(R Z7832 u64 64),(R u78 Z633 78)⟩,⟨Z1473,(R Z5163 u86 86),Z1473,Z1473⟩,⟨Z2332,Z5970,Z2332,Z2332⟩,⟨(R u124 Z3097 124),(R Z7035 u64 64),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u32 Z777 32),(R Z4517 u103 103),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R Z1760 u106 106),(R Z5277 u87 87),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2491,(R Z6278 u46 46),Z2491,Z2491⟩,⟨Z3352,(R Z7250 u30 30),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3418,Z7301,(R u1 Z17 1)⟩,⟨Z864,Z4651,Z864,Z864⟩,⟨Z1818,(R (R Z5303 u87 87) u120 120),Z1818,Z1818⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6358,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z228,Z3644,(R Z7525 u30 30),Z228⟩,⟨Z1146,(R Z4972 u15 15),Z1146,Z1146⟩,⟨Z1995,(R (R Z5547 u106 106) u120 120),Z1995,Z1995⟩,⟨(R u117 Z2742 117),Z6634,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z526,Z3805,(R (R Z7758 u30 30) u64 64),Z526⟩,⟨Z1358,(R Z5073 u86 86),Z1358,Z1358⟩,⟨Z2222,(R (R Z5764 u106 106) u120 120),Z2222,Z2222⟩,⟨Z2946,Z6863,Z2946,Z2946⟩⟩,⟨⟨(R u78 Z688 78),(R (R Z4173 u86 86) u120 120),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u32 Z1555 32),(R Z5208 u87 87),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2402,(R Z6062 u30 30),Z2402,Z2402⟩,⟨(R (R Z3183 u30 30) u46 46),Z7122,(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3477,Z7412,(R u4 (R u1 Z39 1) 4)⟩,⟨Z919,(R (R Z4906 u15 15) u86 86),Z919,Z919⟩,⟨(R u68 Z1859 68),(R Z5381 u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2608,Z6426,Z2608,Z2608⟩⟩,⟨⟨(R (R Z333 u87 87) u103 103),Z3691,(R Z7591 u30 30),(R (R Z333 u87 87) u103 103)⟩,⟨(R u57 Z1244 57),(R (R Z5004 u15 15) u103 103),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2056,(R Z5654 u103 103),Z2056,Z2056⟩,⟨(R u53 Z2761 53),(R Z6674 u46 46),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z557 4),Z3868,(R Z7786 u64 64),(R u4 Z557 4)⟩,⟨Z1384,(R Z5103 u86 86),Z1384,Z1384⟩,⟨Z2242,Z5801,Z2242,Z2242⟩,⟨(R u57 Z3012 57),Z6940,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u78 Z704 78),(R (R Z4240 u87 87) u120 120),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R (R Z1603 u87 87) u96 96),(R (R Z5231 u87 87) u120 120),(R (R Z1603 u87 87) u96 96),(R (R Z1603 u87 87) u96 96)⟩,⟨Z2437,Z6138,Z2437,Z2437⟩,⟨Z3237,Z7164,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3530,Z7455,(R u4 Z149 4)⟩,⟨(R u4 Z978 4),(R (R (R Z4926 u15 15) u87 87) u103 103),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1917 117),Z5430,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2663,(R Z6537 u30 30),Z2663,Z2663⟩⟩,⟨⟨(R u68 Z373 68),Z3735,(R Z7701 u46 46),(R u68 Z373 68)⟩,⟨Z1282,(R Z5028 u15 15),Z1282,Z1282⟩,⟨(R u121 Z2126 121),(R Z5694 u120 120),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u53 Z2821 53),Z6733,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z618,(R Z3935 u106 106),Z7810,Z618⟩,⟨(R u124 Z1424 124),(R (R Z5141 u86 86) u103 103),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z2310,Z5841,Z2310,Z2310⟩,⟨(R u124 Z3085 124),(R (R Z7000 u30 30) u64 64),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z747,Z4385,Z747,Z747⟩,⟨Z1706,(R (R Z5263 u87 87) u103 103),Z1706,Z1706⟩,⟨(R (R Z2475 u46 46) u64 64),Z6222,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3317,(R Z7201 u64 64),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3593,Z7477,(R u68 Z172 68)⟩,⟨(R u53 Z1027 53),(R Z4950 u15 15),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1965,Z5493,Z1965,Z1965⟩,⟨(R u53 Z2722 53),(R (R Z6567 u30 30) u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z436,Z3780,(R Z7735 u30 30),Z436⟩,⟨Z1328,(R (R Z5053 u15 15) u120 120),Z1328,Z1328⟩,⟨Z2194,(R (R Z5728 u103 103) u120 120),Z2194,Z2194⟩,⟨(R u57 Z2928 57),Z6832,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z638,(R Z4096 u15 15),(R Z7837 u46 46),Z638⟩,⟨Z1479,(R Z5170 u86 86),Z1479,Z1479⟩,⟨Z2344,(R Z5989 u30 30),Z2344,Z2344⟩,⟨(R u124 Z3101 124),(R Z7043 u30 30),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u78 Z786 78),(R Z4552 u103 103),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R Z1764 u106 106),(R Z5283 u87 87),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2495,Z6298,Z2495,Z2495⟩,⟨Z3359,(R Z7254 u30 30),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3425,(R Z7353 u30 30),(R u65 Z26 65)⟩,⟨Z882,Z4671,Z882,Z882⟩,⟨(R u4 Z1828 4),(R Z5312 u87 87),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2560,Z6370,Z2560,Z2560⟩⟩,⟨⟨(R Z250 u14 14),Z3651,Z7533,(R Z250 u14 14)⟩,⟨(R u24 Z1186 24),(R Z4978 u15 15),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2030,Z5559,Z2030,Z2030⟩,⟨(R u117 Z2748 117),(R Z6650 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z535,Z3828,(R (R Z7762 u30 30) u64 64),Z535⟩,⟨Z1367,(R (R Z5078 u86 86) u106 106),Z1367,Z1367⟩,⟨Z2228,(R Z5772 u106 106),Z2228,Z2228⟩,⟨(R u57 Z2954 57),(R Z6873 u64 64),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u78 Z692 78),(R Z4181 u86 86),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u32 Z1562 32),(R Z5213 u87 87),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2407,Z6082,Z2407,Z2407⟩,⟨Z3200,(R Z7132 u30 30),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3489,Z7438,(R u68 (R u65 Z65 65) 68)⟩,⟨Z941,(R (R (R Z4911 u15 15) u86 86) u106 106),Z941,Z941⟩,⟨(R u68 Z1864 68),Z5397,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2622,Z6442,Z2622,Z2622⟩⟩,⟨⟨(R u24 (R u4 Z340 4) 24),Z3710,(R Z7601 u46 46),(R u24 (R u4 Z340 4) 24)⟩,⟨(R u57 Z1251 57),(R (R Z5010 u15 15) u103 103),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2078 u103 103),(R (R Z5659 u103 103) u120 120),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u117 Z2785 117),(R Z6690 u46 46),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z564 4),Z3876,(R Z7791 u46 46),(R u4 Z564 4)⟩,⟨Z1390,(R Z5108 u86 86),Z1390,Z1390⟩,⟨Z2253,Z5817,Z2253,Z2253⟩,⟨(R u124 (R u121 Z3026 121) 124),(R Z6961 u30 30),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨Z735,Z4277,Z735,Z735⟩,⟨(R u32 (R u24 Z1614 24) 32),(R (R Z5248 u87 87) u106 106),(R u32 (R u24 Z1614 24) 32),(R u32 (R u24 Z1614 24) 32)⟩,⟨Z2446,Z6158,Z2446,Z2446⟩,⟨Z3247,(R (R Z7169 u46 46) u64 64),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3538,Z7459,(R u4 Z156 4)⟩,⟨(R u4 Z986 4),(R (R Z4930 u15 15) u87 87),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1937,Z5453,Z1937,Z1937⟩,⟨Z2672,(R Z6545 u30 30),Z2672,Z2672⟩⟩,⟨⟨(R u1 Z389 1),Z3741,(R Z7711 u64 64),(R u1 Z389 1)⟩,⟨Z1302,(R Z5035 u15 15),Z1302,Z1302⟩,⟨Z2151,(R Z5703 u120 120),Z2151,Z2151⟩,⟨(R u24 Z2875 24),Z6742,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R (R Z4052 u15 15) u86 86),(R Z7817 u64 64),(R (R Z622 u14 14) u15 15)⟩,⟨(R u124 Z1436 124),(R (R Z5150 u86 86) u106 106),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R Z2319 u46 46),(R Z5849 u120 120),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u124 Z3089 124),(R Z7015 u64 64),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z751,Z4477,Z751,Z751⟩,⟨Z1723,(R (R Z5268 u87 87) u106 106),Z1723,Z1723⟩,⟨Z2483,Z6238,Z2483,Z2483⟩,⟨Z3323,Z7221,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3613,(R Z7483 u46 46),(R u1 Z176 1)⟩,⟨(R u53 Z1041 53),(R (R Z4956 u15 15) u106 106),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1970,(R Z5505 u120 120),Z1970,Z1970⟩,⟨(R u53 Z2726 53),Z6582,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R Z461 u14 14),Z3786,(R (R Z7740 u30 30) u64 64),(R Z461 u14 14)⟩,⟨Z1335,(R (R Z5059 u86 86) u87 87),Z1335,Z1335⟩,⟨Z2200,(R (R Z5734 u103 103) u120 120),Z2200,Z2200⟩,⟨(R u121 Z2932 121),(R Z6839 u30 30),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z644,(R Z4116 u15 15),(R Z7842 u64 64),Z644⟩,⟨Z1495,(R Z5176 u86 86),Z1495,Z1495⟩,⟨Z2376,Z6002,Z2376,Z2376⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7067 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R Z809 u96 96),(R Z4564 u106 106),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1787,(R Z5287 u87 87),Z1787,Z1787⟩,⟨Z2499,Z6314,Z2499,Z2499⟩,⟨Z3376,(R Z7271 u64 64),Z3376,Z3376⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3386,(R Z7279 u46 46),(R u1 Z9 1)⟩,⟨(R u65 Z840 65),Z4589,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1799,(R Z5293 u87 87),Z1799,Z1799⟩,⟨Z2504,(R Z6334 u46 46),Z2504,Z2504⟩⟩,⟨⟨(R u65 Z206 65),Z3632,(R Z7488 u64 64),(R u65 Z206 65)⟩,⟨Z1082,(R Z4964 u15 15),Z1082,Z1082⟩,⟨Z1975,(R (R Z5532 u103 103) u106 106),Z1975,Z1975⟩,⟨(R u53 Z2735 53),Z6606,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u78 Z478 78),Z3794,(R Z7749 u30 30),(R u78 Z478 78)⟩,⟨Z1340,(R (R Z5065 u86 86) u87 87),Z1340,Z1340⟩,⟨Z2212,(R (R Z5748 u103 103) u120 120),Z2212,Z2212⟩,⟨(R u121 Z2938 121),(R (R Z6847 u30 30) u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u78 Z681 78),(R Z4133 u86 86),(R (R Z7850 u46 46) u64 64),(R u78 Z681 78)⟩,⟨(R u78 Z1532 78),(R (R Z5188 u86 86) u120 120),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u78 Z2384 78),Z6022,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7079,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3445,(R Z7382 u64 64),(R u65 Z31 65)⟩,⟨Z899,(R Z4713 u120 120),Z899,Z899⟩,⟨(R u4 Z1837 4),(R (R Z5363 u103 103) u106 106),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2598,Z6394,Z2598,Z2598⟩⟩,⟨⟨Z281,Z3679,(R Z7562 u46 46),Z281⟩,⟨(R u32 (R u24 Z1197 24) 32),(R Z4995 u15 15),(R u32 (R u24 Z1197 24) 32),(R u32 (R u24 Z1197 24) 32)⟩,⟨Z2042,Z5571,Z2042,Z2042⟩,⟨(R u53 Z2754 53),Z6661,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z544,Z3837,(R (R Z7768 u30 30) u64 64),Z544⟩,⟨Z1373,(R Z5088 u86 86),Z1373,Z1373⟩,⟨Z2235,(R Z5788 u106 106),Z2235,Z2235⟩,⟨(R u124 (R u121 Z2976 121) 124),(R Z6883 u64 64),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R u78 Z697 78),(R (R Z4211 u87 87) u103 103),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨Z1591,(R Z5221 u87 87),Z1591,Z1591⟩,⟨Z2418,Z6110,Z2418,Z2418⟩,⟨Z3208,(R Z7151 u64 64),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3498,(R Z7444 u30 30),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z966 u87 87),(R (R (R Z4917 u15 15) u86 86) u120 120),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u53 Z1885 53),Z5407,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2645,Z6510,Z2645,Z2645⟩⟩,⟨⟨(R u24 (R u4 Z351 4) 24),Z3725,(R (R Z7629 u46 46) u64 64),(R u24 (R u4 Z351 4) 24)⟩,⟨(R u121 Z1270 121),(R (R Z5019 u15 15) u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2083,(R Z5676 u120 120),Z2083,Z2083⟩,⟨(R u53 Z2808 53),(R Z6706 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z581 68),Z3881,Z7797,(R u68 Z581 68)⟩,⟨(R u32 Z1395 32),(R Z5131 u86 86),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u124 Z2274 124),(R Z5824 u120 120),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u121 Z3037 121),(R Z6988 u46 46),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z740,Z4296,Z740,Z740⟩,⟨Z1680,(R (R Z5254 u87 87) u120 120),Z1680,Z1680⟩,⟨(R Z2452 u103 103),Z6182,(R Z2452 u103 103),(R Z2452 u103 103)⟩,⟨Z3261,(R Z7187 u64 64),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3570,(R Z7467 u64 64),(R u68 Z162 68)⟩,⟨(R u68 Z1004 68),(R (R Z4936 u15 15) u87 87),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1952,(R Z5464 u106 106),Z1952,Z1952⟩,⟨(R Z2692 u60 60),(R (R Z6554 u30 30) u46 46),(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨(R u65 Z421 65),Z3758,(R Z7723 u46 46),(R u65 Z421 65)⟩,⟨Z1316,(R Z5041 u15 15),Z1316,Z1316⟩,⟨Z2160,(R (R (R Z5713 u103 103) u106 106) u120 120),Z2160,Z2160⟩,⟨(R u57 Z2917 57),(R Z6778 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u78 Z629 78),(R (R Z4080 u15 15) u103 103),(R Z7827 u46 46),(R u78 Z629 78)⟩,⟨(R Z1470 u30 30),(R Z5158 u86 86),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2325,(R Z5914 u30 30),Z2325,Z2325⟩,⟨(R u124 Z3094 124),(R Z7031 u46 46),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z756,Z4509,Z756,Z756⟩,⟨Z1738,(R (R (R Z5273 u87 87) u106 106) u120 120),Z1738,Z1738⟩,⟨Z2488,Z6262,Z2488,Z2488⟩,⟨Z3339,Z7246,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3413,(R (R Z7289 u46 46) u64 64),(R u1 Z14 1)⟩,⟨(R u65 Z851 65),Z4617,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1815,(R (R Z5299 u87 87) u120 120),Z1815,Z1815⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6346 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u65 Z218 65),Z3639,Z7520,(R u65 Z218 65)⟩,⟨(R u24 Z1134 24),(R (R Z4969 u15 15) u106 106),(R u24 Z1134 24),(R u24 Z1134 24)⟩,⟨Z1985,(R Z5540 u103 103),Z1985,Z1985⟩,⟨(R u117 Z2739 117),Z6622,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R Z515 u15 15),Z3800,(R (R Z7755 u30 30) u46 46),(R Z515 u15 15)⟩,⟨Z1347,(R (R (R Z5069 u86 86) u87 87) u120 120),Z1347,Z1347⟩,⟨Z2219,(R (R Z5757 u106 106) u120 120),Z2219,Z2219⟩,⟨(R u121 Z2943 121),(R Z6859 u46 46),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u78 Z685 78),(R Z4157 u86 86),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R (R Z1548 u86 86) u96 96),(R (R Z5198 u87 87) u106 106),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u78 Z2394 78),Z6046,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨(R (R Z3180 u30 30) u64 64),Z7089,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3471,(R (R Z7394 u46 46) u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z915 u86 86),Z4731,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u68 Z1853 68),(R Z5373 u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2605,Z6414,Z2605,Z2605⟩⟩,⟨⟨(R Z329 u103 103),Z3684,Z7586,(R Z329 u103 103)⟩,⟨Z1235,(R Z5001 u15 15),Z1235,Z1235⟩,⟨Z2052,(R Z5583 u120 120),Z2052,Z2052⟩,⟨(R u53 Z2758 53),(R Z6670 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z551 4),Z3854,(R Z7783 u46 46),(R u4 Z551 4)⟩,⟨Z1378,(R Z5095 u86 86),Z1378,Z1378⟩,⟨Z2239,Z5795,Z2239,Z2239⟩,⟨Z2999,Z6910,Z2999,Z2999⟩⟩,⟨⟨(R u78 Z701 78),(R Z4235 u87 87),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R (R Z1600 u87 87) u96 96),(R Z5226 u87 87),(R (R Z1600 u87 87) u96 96),(R (R Z1600 u87 87) u96 96)⟩,⟨Z2431,(R Z6129 u30 30),Z2431,Z2431⟩,⟨(R Z3233 u64 64),Z7160,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3505,(R (R Z7449 u30 30) u46 46),(R u4 Z145 4)⟩,⟨Z970,(R (R Z4922 u15 15) u87 87),Z970,Z970⟩,⟨(R u117 Z1905 117),Z5417,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2659,Z6526,Z2659,Z2659⟩⟩,⟨⟨(R u68 Z365 68),Z3730,(R Z7695 u30 30),(R u68 Z365 68)⟩,⟨(R u121 Z1277 121),(R Z5024 u15 15),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2121 121),(R Z5689 u120 120),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u53 Z2818 53),(R Z6721 u30 30),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z590 68),Z3885,(R Z7804 u46 46),(R u68 Z590 68)⟩,⟨(R u32 Z1406 32),(R Z5137 u86 86),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u124 Z2287 124),(R Z5834 u120 120),(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u121 Z3041 121),(R Z6995 u30 30),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨Z744,Z4311,Z744,Z744⟩,⟨(R u65 Z1698 65),(R (R Z5260 u87 87) u103 103),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2461,Z6206,Z2461,Z2461⟩,⟨(R u124 Z3296 124),Z7197,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3579,(R Z7473 u64 64),(R u68 Z169 68)⟩,⟨(R u68 Z1016 68),(R Z4945 u15 15),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1962,(R Z5484 u120 120),Z1962,Z1962⟩,⟨(R u124 Z2707 124),(R Z6562 u30 30),(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R u65 Z428 65),Z3763,Z7730,(R u65 Z428 65)⟩,⟨Z1322,(R (R Z5047 u15 15) u120 120),Z1322,Z1322⟩,⟨Z2190,(R (R Z5721 u103 103) u120 120),Z2190,Z2190⟩,⟨(R u57 Z2922 57),(R Z6796 u30 30),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u78 Z634 78),(R Z4092 u15 15),(R Z7833 u46 46),(R u78 Z634 78)⟩,⟨Z1474,(R Z5164 u86 86),Z1474,Z1474⟩,⟨Z2334,Z5974,Z2334,Z2334⟩,⟨(R u124 Z3098 124),(R Z7036 u64 64),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u32 Z778 32),(R Z4527 u103 103),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1761,(R Z5278 u87 87),Z1761,Z1761⟩,⟨Z2492,Z6282,Z2492,Z2492⟩,⟨Z3353,(R Z7251 u30 30),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3420,Z7305,(R u1 Z18 1)⟩,⟨Z865,Z4652,Z865,Z865⟩,⟨(R u4 Z1822 4),(R Z5305 u87 87),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6361 u30 30),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z232,Z3645,(R (R Z7527 u30 30) u46 46),Z232⟩,⟨Z1155,(R Z4973 u15 15),Z1155,Z1155⟩,⟨Z1998,(R Z5549 u106 106),Z1998,Z1998⟩,⟨(R u117 Z2744 117),(R Z6638 u46 46),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z529,Z3806,(R (R Z7759 u30 30) u46 46),Z529⟩,⟨Z1359,(R Z5074 u86 86),Z1359,Z1359⟩,⟨Z2224,(R Z5766 u106 106),Z2224,Z2224⟩,⟨(R u57 Z2951 57),(R Z6868 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u78 Z689 78),(R (R Z4174 u86 86) u120 120),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u32 Z1557 32),(R Z5210 u87 87),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2403,Z6070,Z2403,Z2403⟩,⟨(R (R (R Z3184 u30 30) u46 46) u64 64),(R Z7124 u46 46),(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3481,Z7416,(R u68 (R u65 Z62 65) 68)⟩,⟨Z935,(R (R Z4907 u15 15) u86 86),Z935,Z935⟩,⟨(R u68 Z1860 68),(R Z5386 u120 120),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2610,Z6430,Z2610,Z2610⟩⟩,⟨⟨Z334,Z3692,(R Z7592 u30 30),Z334⟩,⟨(R u57 Z1245 57),(R (R Z5005 u15 15) u103 103),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2067,(R Z5655 u103 103),Z2067,Z2067⟩,⟨(R u53 Z2762 53),Z6678,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z560 4),Z3873,(R Z7787 u46 46),(R u4 Z560 4)⟩,⟨Z1387,(R (R Z5104 u86 86) u103 103),Z1387,Z1387⟩,⟨Z2243,(R Z5803 u120 120),Z2243,Z2243⟩,⟨(R u57 Z3013 57),(R Z6942 u46 46),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z732,Z4256,Z732,Z732⟩,⟨(R (R Z1604 u87 87) u96 96),(R Z5233 u87 87),(R (R Z1604 u87 87) u96 96),(R (R Z1604 u87 87) u96 96)⟩,⟨Z2439,Z6146,Z2439,Z2439⟩,⟨Z3244,(R Z7166 u64 64),Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3531,Z7456,(R u4 Z152 4)⟩,⟨(R u4 Z980 4),(R (R (R Z4927 u15 15) u87 87) u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1924,(R Z5443 u103 103),Z1924,Z1924⟩,⟨Z2665,(R Z6538 u30 30),Z2665,Z2665⟩⟩,⟨⟨(R u68 Z378 68),Z3737,Z7702,(R u68 Z378 68)⟩,⟨Z1288,(R Z5029 u15 15),Z1288,Z1288⟩,⟨(R u121 Z2128 121),Z5696,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u53 Z2822 53),Z6734,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z619,Z3942,(R Z7811 u64 64),Z619⟩,⟨(R u124 Z1429 124),(R (R (R Z5144 u86 86) u103 103) u120 120),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2313,(R Z5843 u120 120),Z2313,Z2313⟩,⟨(R u124 Z3086 124),Z7003,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z748,Z4389,Z748,Z748⟩,⟨Z1712,(R (R (R Z5264 u87 87) u103 103) u120 120),Z1712,Z1712⟩,⟨(R (R Z2477 u46 46) u64 64),Z6226,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3318,Z7209,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3594,(R Z7478 u64 64),(R u68 Z173 68)⟩,⟨(R u53 Z1030 53),(R Z4951 u15 15),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1966,(R Z5495 u120 120),Z1966,Z1966⟩,⟨(R u53 Z2723 53),(R (R Z6568 u30 30) u64 64),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨Z440,Z3782,(R Z7736 u30 30),Z440⟩,⟨Z1329,(R Z5056 u15 15),Z1329,Z1329⟩,⟨Z2195,(R Z5731 u103 103),Z2195,Z2195⟩,⟨(R u57 Z2929 57),Z6833,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z639,(R Z4100 u15 15),(R Z7838 u46 46),Z639⟩,⟨Z1481,(R Z5171 u86 86),Z1481,Z1481⟩,⟨Z2345,(R Z5990 u30 30),Z2345,Z2345⟩,⟨(R u124 Z3102 124),Z7048,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u78 Z788 78),(R Z4553 u106 106),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1765,(R Z5284 u87 87),Z1765,Z1765⟩,⟨Z2496,Z6306,Z2496,Z2496⟩,⟨Z3372,(R (R Z7256 u30 30) u64 64),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3427,(R Z7356 u30 30),(R u65 Z27 65)⟩,⟨Z885,Z4672,Z885,Z885⟩,⟨(R u4 Z1831 4),(R Z5323 u120 120),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2576,Z6374,Z2576,Z2576⟩⟩,⟨⟨Z251,Z3671,(R Z7551 u64 64),Z251⟩,⟨(R u24 Z1189 24),(R (R Z4991 u15 15) u103 103),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2032,(R Z5562 u120 120),Z2032,Z2032⟩,⟨(R u117 Z2749 117),Z6653,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z538,Z3829,(R (R Z7763 u30 30) u46 46),Z538⟩,⟨Z1368,(R Z5079 u86 86),Z1368,Z1368⟩,⟨Z2230,(R (R Z5775 u106 106) u120 120),Z2230,Z2230⟩,⟨(R u57 Z2955 57),(R Z6877 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u78 Z693 78),(R Z4185 u86 86),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1564,(R Z5214 u87 87),Z1564,Z1564⟩,⟨Z2409,(R Z6086 u46 46),Z2409,Z2409⟩,⟨Z3203,(R (R Z7133 u30 30) u46 46),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3491,(R Z7440 u46 46),(R u4 (R u1 Z89 1) 4)⟩,⟨Z942,(R (R Z4912 u15 15) u86 86),Z942,Z942⟩,⟨Z1865,Z5398,Z1865,Z1865⟩,⟨Z2623,(R Z6446 u64 64),Z2623,Z2623⟩⟩,⟨⟨(R u4 Z341 4),Z3712,(R Z7604 u64 64),(R u4 Z341 4)⟩,⟨(R u57 Z1253 57),(R (R Z5011 u15 15) u103 103),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R Z2079 u103 103) u120 120),(R Z5662 u103 103),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u117 Z2787 117),(R Z6694 u46 46),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z566 4),Z3877,(R Z7792 u46 46),(R u4 Z566 4)⟩,⟨Z1391,(R (R Z5111 u86 86) u120 120),Z1391,Z1391⟩,⟨Z2264,Z5818,Z2264,Z2264⟩,⟨(R u124 (R u121 Z3027 121) 124),Z6964,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨Z736,Z4281,Z736,Z736⟩,⟨(R u32 (R u24 Z1623 24) 32),(R Z5249 u87 87),(R u32 (R u24 Z1623 24) 32),(R u32 (R u24 Z1623 24) 32)⟩,⟨(R Z2448 u103 103),Z6162,(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3257,Z7170,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3550,(R Z7460 u64 64),(R u4 Z157 4)⟩,⟨(R u24 (R u4 Z987 4) 24),(R (R Z4931 u15 15) u87 87),(R u24 (R u4 Z987 4) 24),(R u24 (R u4 Z987 4) 24)⟩,⟨(R Z1945 u46 46),(R (R Z5454 u103 103) u106 106),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2673,(R Z6546 u30 30),Z2673,Z2673⟩⟩,⟨⟨(R u1 Z392 1),Z3750,(R Z7714 u46 46),(R u1 Z392 1)⟩,⟨(R Z1310 u30 30),(R Z5036 u15 15),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2156,(R Z5704 u120 120),Z2156,Z2156⟩,⟨(R u24 Z2878 24),(R Z6747 u64 64),(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R Z4060 u15 15),(R Z7819 u46 46),(R (R Z623 u14 14) u15 15)⟩,⟨(R Z1441 u96 96),(R (R (R Z5153 u86 86) u106 106) u120 120),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R Z2320 u46 46),(R Z5858 u120 120),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u124 Z3090 124),(R Z7021 u64 64),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z752,Z4480,Z752,Z752⟩,⟨Z1729,(R (R Z5269 u87 87) u106 106),Z1729,Z1729⟩,⟨Z2484,Z6250,Z2484,Z2484⟩,⟨Z3327,(R Z7238 u30 30),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3614,(R Z7484 u46 46),(R u1 Z180 1)⟩,⟨(R u117 Z1067 117),(R Z4957 u15 15),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1971,(R Z5521 u103 103),Z1971,Z1971⟩,⟨(R u53 Z2728 53),(R Z6586 u46 46),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z462 u14 14),Z3787,(R Z7742 u30 30),(R Z462 u14 14)⟩,⟨Z1336,(R (R Z5061 u86 86) u87 87),Z1336,Z1336⟩,⟨Z2204,(R Z5736 u103 103),Z2204,Z2204⟩,⟨(R u121 Z2933 121),(R Z6840 u30 30),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z645,(R Z4120 u15 15),(R Z7843 u46 46),Z645⟩,⟨Z1496,(R Z5177 u86 86),Z1496,Z1496⟩,⟨Z2377,Z6006,Z2377,Z2377⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7071,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z811,(R Z4567 u106 106),Z811,Z811⟩,⟨Z1788,(R (R Z5288 u87 87) u120 120),Z1788,Z1788⟩,⟨Z2500,Z6318,Z2500,Z2500⟩,⟨Z3380,Z7272,Z3380,Z3380⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36039 ok36039)
