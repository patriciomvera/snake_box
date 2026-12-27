import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1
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
private def s35152 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3457325) (lf 7010609516003201613862) (lf 548869)) (node (lf 774711505958748292) (lf 918828887084269612) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 55530236715075) (lf 9150593984532266614870) (lf 55530236715075) (lf 55530236715075)) (node (lf 123710025179345) (lf 6789122473134578204686) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 1646725) (lf 3408215) (lf 1646725) (lf 1646725)) (node (lf 130304007577765) (lf 139650190983220) (lf 130304007577765) (lf 130304007577765)) (node (lf 100344827885064449117683724) (lf 846759199962005526) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 909387) (lf 7969714097152671875092) (lf 909387) (lf 909387))) (node (node (lf 7674638256168252850316) (lf 837764092583575557) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12550824083) (lf 1144027567264219190) (lf 12550824083) (lf 12550824083)) (node (lf 123709085573265) (lf 1022425980218163268) (lf 123709085573265) (lf 123709085573265)) (node (lf 811059) (lf 8191093041535610290198) (lf 811059) (lf 811059))) (node (node (lf 12550627467) (lf 1008918473160097797) (lf 12550627467) (lf 12550627467)) (node (lf 103916399648923) (lf 9150666026733141884986) (lf 103916399648923) (lf 103916399648923)) (node (lf 66526426882133) (lf 6936714439023520940044) (lf 66526426882133) (lf 66526426882133)) (node (lf 140203773386943) (lf 8191210137324945391642) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1335431) (lf 3424567) (lf 7674692312553558081592) (lf 1335431)) (node (lf 8486322021408760414342) (lf 9297978762848117375020) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 56630687948871) (lf 1144040764222521440) (lf 56630687948871) (lf 56630687948871)) (node (lf 1859747) (lf 8191147080333092323342) (lf 1859747) (lf 1859747))) (node (node (lf 10403045515) (lf 3424613) (lf 10403045515) (lf 10403045515)) (node (lf 11879669903) (lf 1008919572671742004) (lf 11879669903) (lf 11879669903)) (node (lf 13758931085) (lf 1022418281220735008) (lf 13758931085) (lf 13758931085)) (node (lf 1941613) (lf 7010591491709087449108) (lf 1941613) (lf 1941613))) (node (node (lf 3556941843) (lf 139649520541740) (lf 3556941843) (lf 3556941843)) (node (lf 65424767508503) (lf 9298185933928534933558) (lf 65424767508503) (lf 65424767508503)) (node (lf 5704933395) (lf 8190993956846249820172) (lf 5704933395) (lf 5704933395)) (node (lf 8121131109) (lf 7674692293861860409366) (lf 8121131109) (lf 8121131109))) (node (node (lf 2214813719) (lf 117656670355540) (lf 2214813719) (lf 2214813719)) (node (lf 4094074925) (lf 9150548943038434689100) (lf 4094074925) (lf 4094074925)) (node (lf 1008925627905540248) (lf 7674692288364302270476) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3293443) (lf 6789194540624220913696) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1613957) (lf 3178821) (lf 7969885255928744820796) (lf 1613957)) (node (lf 1450153) (lf 8265069181109560524844) (lf 1450153) (lf 1450153)) (node (lf 4899528773) (lf 1144050660901060720) (lf 4899528773) (lf 4899528773)) (node (lf 108203214782563297027211302) (lf 8191246159524894654478) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 774698310208405636) (lf 3482023) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1071953479747289230) (lf 139652338729012) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 122609573945543) (lf 1022431475628900388) (lf 122609573945543) (lf 122609573945543)) (node (lf 15906676941) (lf 7674728321559367811092) (lf 15906676941) (lf 15906676941))) (node (node (lf 819738705199775878) (lf 837769595174993974) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 135801968320663) (lf 9150503897146556252218) (lf 135801968320663) (lf 135801968320663)) (node (lf 48934106587207) (lf 6051207673089068548108) (lf 48934106587207) (lf 48934106587207)) (node (lf 8121147447) (lf 6936696432321592819738) (lf 8121147447) (lf 8121147447))) (node (node (lf 4228046863) (lf 1117010363385823237) (lf 4228046863) (lf 4228046863)) (node (lf 2089151) (lf 9150548944137946316878) (lf 2089151) (lf 2089151)) (node (lf 16913268940) (lf 5903624714399380570126) (lf 16913268940) (lf 16913268940)) (node (lf 3326221) (lf 7231979448788838760480) (lf 3326221) (lf 3326221)))) (node (node (node (lf 204805) (lf 3539277) (lf 8191327255104513048646) (lf 204805)) (node (lf 33538393350181) (lf 9298167914032467279916) (lf 33538393350181) (lf 33538393350181)) (node (lf 1663051) (lf 1022420479036063758) (lf 1663051) (lf 1663051)) (node (lf 16712081637) (lf 6493947549655459119124) (lf 16712081637) (lf 16712081637))) (node (node (lf 2214731789) (lf 3375485) (lf 2214731789) (lf 2214731789)) (node (lf 11879686313) (lf 139654620708916) (lf 11879686313) (lf 11879686313)) (node (lf 8781650092016033906830) (lf 1022421581634715708) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1958119) (lf 7969687076654419230742) (lf 1958119) (lf 1958119))) (node (node (lf 10268893333) (lf 102263507550266) (lf 10268893333) (lf 10268893333)) (node (lf 11511308765289616048152) (lf 9150548933142830039098) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 119311441649815) (lf 6936669403027247153164) (lf 119311441649815) (lf 119311441649815)) (node (lf 13872496543863466033208) (lf 7674638252865355120666) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 11208532131) (lf 139653412601861) (lf 11208532131) (lf 11208532131)) (node (lf 104466222612656) (lf 1035951066443415636) (lf 104466222612656) (lf 104466222612656)) (node (lf 1144037465621446862) (lf 7305586271203111387150) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3440927) (lf 6936768495413189017636) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 155659) (lf 3211569) (lf 7969885243834116915238) (lf 155659)) (node (lf 1026915284316102788) (lf 1008900880973856812) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 55530505183301) (lf 1144039664039788630) (lf 55530505183301) (lf 55530505183301)) (node (lf 15101272225) (lf 7305631307199385174030) (lf 15101272225) (lf 15101272225))) (node (node (lf 1384601) (lf 3539287) (lf 1384601) (lf 1384601)) (node (lf 103915460010125) (lf 1035930175722176564) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027432139) (lf 1022425977131155478) (lf 14027432139) (lf 14027432139)) (node (lf 109412288176133264657432618) (lf 7010501419716539875348) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1812127763) (lf 927836090298646572) (lf 1812127763) (lf 1812127763)) (node (lf 31339638464533) (lf 8265105215404137693238) (lf 31339638464533) (lf 31339638464533)) (node (lf 123709085556881) (lf 1022439174357893188) (lf 123709085556881) (lf 123709085556881)) (node (lf 2007267) (lf 6936768487716607623190) (lf 2007267) (lf 2007267))) (node (node (lf 4093911067) (lf 139651667558405) (lf 4093911067) (lf 4093911067)) (node (lf 855787295844221098) (lf 1144050657277182010) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 66526963769429) (lf 8191093036038052151308) (lf 66526963769429) (lf 66526963769429)) (node (lf 140203706269886) (lf 8191291202118238208026) (lf 140203706269886) (lf 140203706269886)))) (node (node (node (lf 1597579) (lf 3211577) (lf 8191210153817619808312) (lf 1597579)) (node (lf 3825541159) (lf 7896044227642150830124) (lf 3825541159) (lf 3825541159)) (node (lf 98531217821735768159698950) (lf 9298276029010826690656) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 107598678076771388835266596) (lf 7674674275065304383502) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 13624369291) (lf 3359079) (lf 13624369291) (lf 13624369291)) (node (lf 12819243151) (lf 139651801792564) (lf 12819243151) (lf 12819243151)) (node (lf 1695823) (lf 1022424878290599968) (lf 1695823) (lf 1695823)) (node (lf 7584194605) (lf 8191183112428646236180) (lf 7584194605) (lf 7584194605))) (node (node (lf 83418980840614172431630340) (lf 102263507337268) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 93696104730989123407855654) (lf 9150666024534118629430) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1728707) (lf 6051198665889813790732) (lf 1728707) (lf 1728707)) (node (lf 8389566549) (lf 7674701301061115166742) (lf 8389566549) (lf 8389566549))) (node (node (lf 2214780943) (lf 125351037140997) (lf 2214780943) (lf 2214780943)) (node (lf 12685107373) (lf 9150593979034708475980) (lf 12685107373) (lf 12685107373)) (node (lf 1117015867454455960) (lf 7305766414088694906892) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 3514795) (lf 8191147090228696973344) (lf 3514795) (lf 3514795)))) (node (node (node (lf 319495) (lf 3342661) (lf 8191327249606954909756) (lf 319495)) (node (lf 3959775243) (lf 1008900880974118956) (lf 3959775243) (lf 3959775243)) (node (lf 5973286981) (lf 1022398488668962828) (lf 5973286981) (lf 5973286981)) (node (lf 16577781927) (lf 5903633724897170210836) (lf 16577781927) (lf 16577781927))) (node (node (lf 918828891648401540) (lf 3473779) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1450033) (lf 1117015860944044084) (lf 1450033) (lf 1450033)) (node (lf 122609573945487) (lf 1022421580158320678) (lf 122609573945487) (lf 122609573945487)) (node (lf 15906480301) (lf 7969930269934786052116) (lf 15906480301) (lf 15906480301))) (node (node (lf 963870385950048390) (lf 963870384741597238) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9076626847213796245654) (lf 8412643141396086767674) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 48934106488855) (lf 6936651388628737638412) (lf 48934106488855) (lf 48934106488855)) (node (lf 17114800375) (lf 7674566195271317061658) (lf 17114800375) (lf 17114800375))) (node (node (lf 10551816850932691550222) (lf 1035951066443415557) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 17114325175) (lf 1144037464479629390) (lf 17114325175) (lf 17114325175)) (node (lf 6510338127) (lf 7010429358823966933006) (lf 6510338127) (lf 6510338127)) (node (lf 3227925) (lf 8191210140623480274976) (lf 3227925) (lf 3227925)))) (node (node (node (lf 335897) (lf 3490127) (lf 335897) (lf 335897)) (node (lf 90671650296583557193433100) (lf 1144040760732860460) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 13758980291) (lf 1022401787740766228) (lf 13758980291) (lf 13758980291)) (node (lf 16711983273) (lf 7305604288900155785236) (lf 16711983273) (lf 16711983273))) (node (node (lf 5436088337) (lf 3473789) (lf 5436088337) (lf 5436088337)) (node (lf 16174686377) (lf 8264979114614571089974) (lf 16174686377) (lf 16174686377)) (node (lf 62128917192783) (lf 891816086956720188) (lf 62128917192783) (lf 62128917192783)) (node (lf 1974385) (lf 6493974572352735019030) (lf 1974385) (lf 1974385))) (node (node (lf 10805780629) (lf 1035930177802911802) (lf 10805780629) (lf 10805780629)) (node (lf 136901614297257) (lf 8855446063959214129210) (lf 136901614297257) (lf 136901614297257)) (node (lf 122609976533143) (lf 7969687071156861091852) (lf 122609976533143) (lf 122609976533143)) (node (lf 16712114393) (lf 7674674281662374150170) (lf 16712114393) (lf 16712114393))) (node (node (lf 12013887651) (lf 139654083772423) (lf 12013887651) (lf 12013887651)) (node (lf 103366442483872) (lf 139653009899604) (lf 103366442483872) (lf 103366442483872)) (node (lf 53332690018337) (lf 5903651735997144842254) (lf 53332690018337) (lf 53332690018337)) (node (lf 3178789) (lf 6936804524210208047140) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 548899) (lf 3326257) (lf 6936804530807277813808) (lf 548899)) (node (lf 10847144904496058220550) (lf 1135001672419278892) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 97926681115941660810297348) (lf 9298276023513268551766) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1859683) (lf 6789140487533087719438) (lf 1859683) (lf 1859683))) (node (node (lf 1138699) (lf 3277145) (lf 1138699) (lf 1138699)) (node (lf 6936768500368374268044) (lf 139650459451444) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 13758980237) (lf 1022408385213284378) (lf 13758980237) (lf 13758980237)) (node (lf 1941675) (lf 6936723450620822208532) (lf 1941675) (lf 1941675))) (node (node (lf 14161191059) (lf 1008900880973791237) (lf 14161191059) (lf 14161191059)) (node (lf 93091568007182266614972436) (lf 8412724203990356328502) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 8855446076609906966728) (lf 5460875833932270125068) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 2023635) (lf 7010591492808599076886) (lf 2023635) (lf 2023635))) (node (node (lf 2214764557) (lf 1008919575289135182) (lf 2214764557) (lf 2214764557)) (node (lf 855786745484361882) (lf 1008918473160163404) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 123709622509769) (lf 7010555458514021908492) (lf 123709622509769) (lf 123709622509769)) (node (lf 8389533793) (lf 6936714450018637217824) (lf 8389533793) (lf 8389533793)))) (node (node (node (lf 7158066364012550996100) (lf 3359035) (lf 8191291218610912624696) (lf 7158066364012550996100)) (node (lf 11342766245) (lf 9150422824656682041388) (lf 11342766245) (lf 11342766245)) (node (lf 127008023044291) (lf 1144046262049177700) (lf 127008023044291) (lf 127008023044291)) (node (lf 16443547845) (lf 7674692289463813898254) (lf 16443547845) (lf 16443547845))) (node (node (lf 5167489035) (lf 3506535) (lf 5167489035) (lf 5167489035)) (node (lf 11476983951) (lf 126450682986548) (lf 11476983951) (lf 11476983951)) (node (lf 52232104501263) (lf 1022408385884373028) (lf 52232104501263) (lf 52232104501263)) (node (lf 8389501005) (lf 7674692292762348781588) (lf 8389501005) (lf 8389501005))) (node (node (lf 10201768068) (lf 126450682724357) (lf 10201768068) (lf 10201768068)) (node (lf 105015777091751) (lf 1144050657008746550) (lf 105015777091751) (lf 105015777091751)) (node (lf 64327403610133) (lf 6936642381429482881036) (lf 64327403610133) (lf 64327403610133)) (node (lf 7852433461) (lf 8191237156723686408214) (lf 7852433461) (lf 7852433461))) (node (node (lf 6375612431) (lf 136348368306260) (lf 6375612431) (lf 6375612431)) (node (lf 138551150198956) (lf 1144040762880344140) (lf 138551150198956) (lf 138551150198956)) (node (lf 1728667) (lf 7674728317161321299980) (lf 1728667) (lf 1728667)) (node (lf 3227913) (lf 7969822190140798730272) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1368199) (lf 3260743) (lf 8191246185913173721150) (lf 1368199)) (node (lf 12550774955) (lf 139649520140332) (lf 12550774955) (lf 12550774955)) (node (lf 14564270279) (lf 846753702403866636) (lf 14564270279) (lf 14564270279)) (node (lf 16175128805) (lf 6936651393026784149524) (lf 16175128805) (lf 16175128805))) (node (node (lf 13892722831) (lf 3375481) (lf 13892722831) (lf 13892722831)) (node (lf 1369155862660448272) (lf 1117018059967332404) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 122609439662223) (lf 846773493613166640) (lf 122609439662223) (lf 122609439662223)) (node (lf 7584211023) (lf 6125012669280108625942) (lf 7584211023) (lf 7584211023))) (node (node (lf 3825410071) (lf 1116992772072472630) (lf 3825410071) (lf 3825410071)) (node (lf 31339772813353) (lf 1144027567532654650) (lf 31339772813353) (lf 31339772813353)) (node (lf 103367511405016791359471638) (lf 7674521151578461880332) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 17114783975) (lf 7010501423015074758682) (lf 17114783975) (lf 17114783975))) (node (node (lf 270361) (lf 1035953265466703877) (lf 270361) (lf 270361)) (node (lf 12819308721) (lf 1144046260572782670) (lf 12819308721) (lf 12819308721)) (node (lf 17114603743) (lf 5682272792713718054926) (lf 17114603743) (lf 17114603743)) (node (lf 3293463) (lf 7674737335355692335136) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1106053) (lf 3342673) (lf 1106053) (lf 1106053)) (node (lf 97318390292645) (lf 1144050656337657900) (lf 97318390292645) (lf 97318390292645)) (node (lf 1695947) (lf 846758100450377748) (lf 1695947) (lf 1695947)) (node (lf 1117024664420122792) (lf 6051252713483388846100) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 11879456911) (lf 3244417) (lf 11879456911) (lf 11879456911)) (node (lf 3959857203) (lf 7896125297933001785398) (lf 3959857203) (lf 3959857203)) (node (lf 101553310987325458780586000) (lf 972880880249536572) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16175194321) (lf 7231844335302459260950) (lf 16175194321) (lf 16175194321))) (node (node (lf 14563942553) (lf 1135009369739460666) (lf 14563942553) (lf 14563942553)) (node (lf 1116994424628641944) (lf 8486529196882861523002) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 8191327264458147414166) (lf 6493974566855176880140) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1121531563521802424) (lf 7305757414586021543962) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 55528894275619) (lf 139654620815480) (lf 55528894275619) (lf 55528894275619)) (node (lf 13356277955) (lf 1117024657037197396) (lf 13356277955) (lf 13356277955)) (node (lf 6510288977) (lf 7010456380421731205134) (lf 6510288977) (lf 6510288977)) (node (lf 3309861) (lf 7674692301558441803812) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1335429) (lf 3473717) (lf 8191201142220318539824) (lf 1335429)) (node (lf 12282290339) (lf 8264961094718503436332) (lf 12282290339) (lf 12282290339)) (node (lf 1026932878448541828) (lf 1144039664710877280) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 811043) (lf 6936723447322287325198) (lf 811043) (lf 811043))) (node (node (lf 9597722763) (lf 3440993) (lf 9597722763) (lf 9597722763)) (node (lf 8707709974640019669132) (lf 1117004865827602484) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15906513101) (lf 1022421579353014298) (lf 15906513101) (lf 15906513101)) (node (lf 1859787) (lf 6936768486617095995412) (lf 1859787) (lf 1859787))) (node (node (lf 12013756563) (lf 1080958476085460999) (lf 12013756563) (lf 12013756563)) (node (lf 31339772796951) (lf 9298167919530025418806) (lf 31339772796951) (lf 31339772796951)) (node (lf 8855446076609906933904) (lf 6493893502061884063756) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 1728691) (lf 8191183113528157863958) (lf 1728691) (lf 1728691))) (node (node (lf 1279055281669750804) (lf 1117005966212005966) (lf 1279055281669750804) (lf 1279055281669750804)) (node (lf 68723570860085) (lf 139651667624012) (lf 68723570860085) (lf 68723570860085)) (node (lf 136903762043033) (lf 6936804511016068513804) (lf 136903762043033) (lf 136903762043033)) (node (lf 1729450434685173856) (lf 6789149504627947126816) (lf 1729450434685173856) (lf 1729450434685173856)))) (node (node (node (lf 565253) (lf 3506491) (lf 7969849227131725791292) (lf 565253)) (node (lf 11879653541) (lf 7896125292435443646508) (lf 11879653541) (lf 11879653541)) (node (lf 8486466154191170060422) (lf 9298240003512342544486) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9003074083391570215076) (lf 7674701296663068655630) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 5167751181) (lf 3457387) (lf 5167751181) (lf 5167751181)) (node (lf 16040386703) (lf 1008923970718318644) (lf 16040386703) (lf 16040386703)) (node (lf 100949364644899552838074382) (lf 1022420480512458788) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16980517101) (lf 7305766418486741418004) (lf 16980517101) (lf 16980517101))) (node (node (lf 100615582834835) (lf 138546787024901) (lf 100615582834835) (lf 100615582834835)) (node (lf 105015642841239) (lf 8265060181606887161914) (lf 105015642841239) (lf 105015642841239)) (node (lf 102762974708232082422267924) (lf 7969660049559096819724) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 138555110105316) (lf 8191327228716233981974) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 6375563287) (lf 17046757460) (lf 6375563287) (lf 6375563287)) (node (lf 1564859) (lf 1144052857508429900) (lf 1564859) (lf 1564859)) (node (lf 1843405) (lf 8191291194421656813580) (lf 1843405) (lf 1843405)) (node (lf 3178765) (lf 7305757417884556427296) (lf 3178765) (lf 3178765)))) (node (node (node (lf 204807) (lf 3375437) (lf 7674737355146901635140) (lf 204807)) (node (lf 1400971) (lf 1144031964639707180) (lf 1400971) (lf 1400971)) (node (lf 1646789) (lf 1022399588314824718) (lf 1646789) (lf 1646789)) (node (lf 16175128777) (lf 7969669061156398088212) (lf 16175128777) (lf 16175128777))) (node (node (lf 1140973581) (lf 3506553) (lf 1140973581) (lf 1140973581)) (node (lf 16174686381) (lf 1117024657037197364) (lf 16174686381) (lf 16174686381)) (node (lf 8191291231262545068174) (lf 1022420481854636088) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16175194319) (lf 7010456384819777716246) (lf 16175194319) (lf 16175194319))) (node (node (lf 5972893717) (lf 139650191646774) (lf 5972893717) (lf 5972893717)) (node (lf 66524279119897) (lf 1116994970223018042) (lf 66524279119897) (lf 66524279119897)) (node (lf 119311441748119) (lf 6051225687487578062860) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577781943) (lf 8191102050933888303130) (lf 16577781943) (lf 16577781943))) (node (node (lf 15100813457) (lf 1080990361923141637) (lf 15100813457) (lf 15100813457)) (node (lf 12685090977) (lf 1080981565829988436) (lf 12685090977) (lf 12685090977)) (node (lf 14967038159) (lf 6789077437138304417806) (lf 14967038159) (lf 14967038159)) (node (lf 3473693) (lf 8191291205416773091360) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1646727) (lf 3473749) (lf 1646727) (lf 1646727)) (node (lf 95119232770189) (lf 100061195714612) (lf 95119232770189) (lf 95119232770189)) (node (lf 1679437) (lf 972858890016981012) (lf 1679437) (lf 1679437)) (node (lf 1117024664285675688) (lf 6936696429023057936404) (lf 1117024664285675688) (lf 1117024664285675688))) (node (node (lf 14026940557) (lf 94561490010117) (lf 14026940557) (lf 14026940557)) (node (lf 12550856883) (lf 1144026467752575030) (lf 12550856883) (lf 12550856883)) (node (lf 123709085573325) (lf 1022431477373730878) (lf 123709085573325) (lf 123709085573325)) (node (lf 1085498367919390896) (lf 8191075027137100775446) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 221203) (lf 139650460082234) (lf 221203) (lf 221203)) (node (lf 94905178124558541550600218) (lf 8855473085556978401338) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9076798001593970114710) (lf 7231844329804901122060) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 14020088513050675347516) (lf 7231979445490303877146) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 88253503491431971867082756) (lf 139654889177095) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14161600707) (lf 139654889177172) (lf 14161600707) (lf 14161600707)) (node (lf 12986944728738332016672) (lf 7969687072256372719630) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3326247) (lf 8191210142822503530532) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 90119) (lf 3506477) (lf 7674701309857208188966) (lf 90119)) (node (lf 8412490009117514285188) (lf 927836086473228332) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 46734412128323) (lf 9298167937122211463254) (lf 46734412128323) (lf 46734412128323)) (node (lf 123710025179297) (lf 6936696425724523053070) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 1253521) (lf 3424599) (lf 1253521) (lf 1253521)) (node (lf 103915728511117) (lf 918836583665713204) (lf 103915728511117) (lf 103915728511117)) (node (lf 12249124497688531386380) (lf 1022420479572934678) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 909355) (lf 8191075026037589147668) (lf 909355) (lf 909355))) (node (node (lf 1204243) (lf 837764097616855084) (lf 1204243) (lf 1204243)) (node (lf 837769598262853778) (lf 1008906378532257846) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 132505178595473) (lf 1022431477776384068) (lf 132505178595473) (lf 132505178595473)) (node (lf 679987) (lf 6936723451720333836310) (lf 679987) (lf 679987))) (node (node (lf 102264984453258) (lf 1008918473160097799) (lf 102264984453258) (lf 102264984453258)) (node (lf 103916399583387) (lf 9298239979323086733370) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332287348809) (lf 7010501415318493364236) (lf 53332287348809) (lf 53332287348809)) (node (lf 140204243271902) (lf 7674737332057157451802) (lf 140204243271902) (lf 140204243271902)))) (node (node (node (lf 1597575) (lf 3473719) (lf 7969840217733447778360) (lf 1597575)) (node (lf 1384489) (lf 1144014372453400620) (lf 1384489) (lf 1384489)) (node (lf 98530627489893313900199942) (lf 9150666047623862812768) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1876069) (lf 6936804512115580141582) (lf 1876069) (lf 1876069))) (node (node (lf 11476787339) (lf 3457381) (lf 11476787339) (lf 11476787339)) (node (lf 12819243175) (lf 1026933971449659444) (lf 12819243175) (lf 12819243175)) (node (lf 130305886822541) (lf 846764697520144416) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584194661) (lf 7231952420594004721684) (lf 7584194661) (lf 7584194661))) (node (node (lf 3556974613) (lf 139649519812615) (lf 3556974613) (lf 3556974613)) (node (lf 34638307680295) (lf 1144039661892304950) (lf 34638307680295) (lf 34638307680295)) (node (lf 1761491) (lf 5534689831825006821388) (lf 1761491) (lf 1761491)) (node (lf 8121131093) (lf 7969840199041750106134) (lf 8121131093) (lf 8121131093))) (node (node (lf 2214813711) (lf 117656804573268) (lf 2214813711) (lf 2214813711)) (node (lf 68723570810925) (lf 9298122895628379537484) (lf 68723570810925) (lf 68723570810925)) (node (lf 1117015867454570648) (lf 7969840193544191967244) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3326211) (lf 6936768493214165762080) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1105927) (lf 3195205) (lf 8191246184813662093372) (lf 1105927)) (node (lf 1515689) (lf 8412643133699505373228) (lf 1515689) (lf 1515689)) (node (lf 5436416071) (lf 1144052859924349040) (lf 5436416071) (lf 5436416071)) (node (lf 16040911047) (lf 8191291195521168441358) (lf 16040911047) (lf 16040911047))) (node (node (lf 918813498284261508) (lf 3359091) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1071961176731369614) (lf 1026943867054456884) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 131405666967751) (lf 1022435873675477028) (lf 131405666967751) (lf 131405666967751)) (node (lf 15906676909) (lf 8191237155624174780436) (lf 15906676909) (lf 15906676909))) (node (node (lf 963853893275631750) (lf 927841587722567734) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 7010591510958326464662) (lf 1144026468021010490) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48934106587159) (lf 6124994649384040972300) (lf 48934106587159) (lf 48934106587159)) (node (lf 7986798679) (lf 7010483408616565243930) (lf 7986798679) (lf 7986798679))) (node (node (lf 6375530511) (lf 1117010364258517078) (lf 6375530511) (lf 6375530511)) (node (lf 12819325111) (lf 1144031966921408590) (lf 12819325111) (lf 12819325111)) (node (lf 1826911) (lf 6493920524759159963662) (lf 1826911) (lf 1826911)) (node (lf 3162383) (lf 7305766425083811184672) (lf 3162383) (lf 3162383)))) (node (node (node (lf 335877) (lf 3408207) (lf 8191327260602071187536) (lf 335877)) (node (lf 26941055082509) (lf 1144037462197927980) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302231115) (lf 1022424877082640398) (lf 5302231115) (lf 5302231115)) (node (lf 16175112393) (lf 6789095454835348815892) (lf 16175112393) (lf 16175112393))) (node (node (lf 3288473613) (lf 3391869) (lf 3288473613) (lf 3288473613)) (node (lf 11879686289) (lf 139654889177140) (lf 11879686289) (lf 11879686289)) (node (lf 1712209) (lf 855787291548303420) (lf 1712209) (lf 1712209)) (node (lf 17114718415) (lf 8191048005539336503318) (lf 17114718415) (lf 17114718415))) (node (node (lf 10805780631) (lf 963872583764852794) (lf 10805780631) (lf 10805780631)) (node (lf 12416639145) (lf 1144031965579231290) (lf 12416639145) (lf 12416639145)) (node (lf 135804250415255) (lf 7010456379322219577356) (lf 135804250415255) (lf 135804250415255)) (node (lf 16712130777) (lf 8191147086930162090010) (lf 16712130777) (lf 16712130777))) (node (node (lf 11476967587) (lf 139653412872294) (lf 11476967587) (lf 11476967587)) (node (lf 104466222612640) (lf 1080987063388209236) (lf 104466222612640) (lf 104466222612640)) (node (lf 1843297) (lf 7674521152677973508110) (lf 1843297) (lf 1843297)) (node (lf 3473695) (lf 7010555471708161441828) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 286731) (lf 3244337) (lf 8191246172719034187814) (lf 286731)) (node (lf 1368103) (lf 1026915279751774252) (lf 1368103) (lf 1368103)) (node (lf 55531042086981) (lf 9150666042126304673878) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101206689) (lf 7674566188674247294990) (lf 15101206689) (lf 15101206689))) (node (node (lf 1646745) (lf 3178841) (lf 1646745) (lf 1646745)) (node (lf 130304812884133) (lf 1080966172666970164) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912724082829) (lf 1022439171270885398) (lf 114912724082829) (lf 114912724082829)) (node (lf 1958125) (lf 7231862348601457147924) (lf 1958125) (lf 1958125))) (node (node (lf 10134659219) (lf 94563637493765) (lf 10134659219) (lf 10134659219)) (node (lf 33538661720085) (lf 8412679167994082541622) (lf 33538661720085) (lf 33538661720085)) (node (lf 132505178579089) (lf 1022431477910601798) (lf 132505178579089) (lf 132505178579089)) (node (lf 2007251) (lf 7010555464011580047382) (lf 2007251) (lf 2007251))) (node (node (lf 1812111373) (lf 139651668025420) (lf 1812111373) (lf 1812111373)) (node (lf 855787295844221082) (lf 1144052856300470330) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 103971162662587912732344344) (lf 7010510422517748121612) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1148553160883421374) (lf 8191327230915257237530) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 1335443) (lf 3227961) (lf 7674737348549831868472) (lf 1335443)) (node (lf 3288670245) (lf 8264979109117012951084) (lf 3288670245) (lf 3288670245)) (node (lf 118211393167559) (lf 1144050659827318880) (lf 118211393167559) (lf 118211393167559)) (node (lf 16443613413) (lf 8191183109130111352846) (lf 16443613413) (lf 16443613413))) (node (node (lf 7453250302387237781643) (lf 3408231) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16040583345) (lf 117653516222516) (lf 16040583345) (lf 16040583345)) (node (lf 52232238784583) (lf 1022425977802244128) (lf 52232238784583) (lf 52232238784583)) (node (lf 8389501029) (lf 7010609506107596963860) (lf 8389501029) (lf 8389501029))) (node (node (lf 83572884127876) (lf 112155286732805) (lf 83572884127876) (lf 83572884127876)) (node (lf 93696104730989123407855638) (lf 9298239977124063477814) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728659) (lf 6124985642184786214924) (lf 1728659) (lf 1728659)) (node (lf 8389566517) (lf 7969849206241004863510) (lf 8389566517) (lf 8389566517))) (node (node (lf 4228128791) (lf 126450682986501) (lf 4228128791) (lf 4228128791)) (node (lf 16980091067) (lf 1144037464345411660) (lf 16980091067) (lf 16980091067)) (node (lf 1827027) (lf 7674701295563557027852) (lf 1827027) (lf 1827027)) (node (lf 3383707) (lf 6936804522011184791584) (lf 3383707) (lf 3383707)))) (node (node (node (lf 581639) (lf 3162439) (lf 7969876249829001691198) (lf 581639)) (node (lf 10994520700901422022666) (lf 1026915279752036396) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 5973352521) (lf 1022401787203895308) (lf 5973352521) (lf 5973352521)) (node (lf 15503777959) (lf 6051207677487115059220) (lf 15503777959) (lf 15503777959))) (node (node (lf 1171471) (lf 3506547) (lf 1171471) (lf 1171471)) (node (lf 1369121227708629008) (lf 1135030259721961524) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 113813078204559) (lf 1022424878693253158) (lf 113813078204559) (lf 113813078204559)) (node (lf 9298240007367613317292) (lf 8191291198819703324692) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1253401) (lf 1035927978779656246) (lf 1253401) (lf 1253401)) (node (lf 9076653869361651826838) (lf 8486430117691059191866) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 52232641372183) (lf 7010438364923710062604) (lf 52232641372183) (lf 52232641372183)) (node (lf 16712130791) (lf 7969714100451206758426) (lf 16712130791) (lf 16712130791))) (node (node (lf 10551960982613844508694) (lf 139653010202720) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 12819341497) (lf 1144039663502917710) (lf 12819341497) (lf 12819341497)) (node (lf 6376054863) (lf 7674512145478718750734) (lf 6376054863) (lf 6376054863)) (node (lf 3326229) (lf 7305793446681575456800) (lf 3326229) (lf 3326229)))) (node (node (node (lf 598041) (lf 3211601) (lf 598041) (lf 598041)) (node (lf 90673421238059478307651596) (lf 9150666019036560490540) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1679563) (lf 1022405086275698708) (lf 1679563) (lf 1679563)) (node (lf 16712081609) (lf 7674539170375017906196) (lf 16712081609) (lf 16712081609))) (node (node (lf 5436219409) (lf 3506557) (lf 5436219409) (lf 5436219409)) (node (lf 16174686353) (lf 8412553067204515938358) (lf 16174686353) (lf 16174686353)) (node (lf 62127843418185) (lf 1022425979681292348) (lf 62127843418185) (lf 62127843418185)) (node (lf 7584210993) (lf 6789122477532624715798) (lf 7584210993) (lf 7584210993))) (node (node (lf 12416393365) (lf 1080966172666970117) (lf 12416393365) (lf 12416393365)) (node (lf 136901614297241) (lf 9150593969139103825978) (lf 136901614297241) (lf 136901614297241)) (node (lf 135804653068439) (lf 8191048000041778364428) (lf 135804653068439) (lf 135804653068439)) (node (lf 16712114361) (lf 8191183115727181119514) (lf 16712114361) (lf 16712114361))) (node (node (lf 8338730055520019054755) (lf 139654083960944) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1597507) (lf 1080989262411497556) (lf 1597507) (lf 1597507)) (node (lf 6510338129) (lf 6493947546356924235790) (lf 6510338129) (lf 6510338129)) (node (lf 3195173) (lf 7010591500505180471332) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375413) (lf 7010609521500759752752) (lf 77978150488493595035746308)) (node (lf 88859811120682653817520134) (lf 139649519878188) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 918844288368394372) (lf 1144050659156230230) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 827491) (lf 6936714440123032567822) (lf 827491) (lf 827491))) (node (node (lf 1006739467) (lf 3293529) (lf 1006739467) (lf 1006739467)) (node (lf 8707709976289488486564) (lf 112155823800372) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14027432133) (lf 1022418280818081818) (lf 14027432133) (lf 14027432133)) (node (lf 1958115) (lf 7010510426915794632724) (lf 1958115) (lf 1958115))) (node (node (lf 10403111059) (lf 1026915279751708677) (lf 10403111059) (lf 10403111059)) (node (lf 93091568025196665124454420) (lf 8486511180285328752694) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 8265082710607389065360) (lf 5534662810227242549260) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2023603) (lf 7305739397988488773654) (lf 2023603) (lf 2023603))) (node (node (lf 4093911061) (lf 1035941170838618117) (lf 4093911061) (lf 4093911061)) (node (lf 1548349) (lf 1080976068271833164) (lf 1548349) (lf 1548349)) (node (lf 136904298930391) (lf 7674638245168773726220) (lf 136904298930391) (lf 136904298930391)) (node (lf 8121098337) (lf 7010501426313609642016) (lf 8121098337) (lf 8121098337)))) (node (node (node (lf 106501) (lf 3391803) (lf 8191327247407931654200) (lf 106501)) (node (lf 11879653543) (lf 9297996777246626889772) (lf 11879653543) (lf 11879653543)) (node (lf 127008023109831) (lf 1144050660095754340) (lf 127008023109831) (lf 127008023109831)) (node (lf 16443547813) (lf 7969840194643703595022) (lf 16443547813) (lf 16443547813))) (node (node (lf 42334217674763) (lf 3539303) (lf 42334217674763) (lf 42334217674763)) (node (lf 12819193999) (lf 131948912214068) (lf 12819193999) (lf 12819193999)) (node (lf 100949364644900102929465414) (lf 1022413883442593828) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8389500973) (lf 7969840197942238478356) (lf 8389500973) (lf 8389500973))) (node (node (lf 1237015) (lf 136347495333893) (lf 1237015) (lf 1237015)) (node (lf 105015777091735) (lf 1144052856032034870) (lf 105015777091735) (lf 105015777091735)) (node (lf 12544308436063486623812) (lf 7010429357724455305228) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 16980582645) (lf 7969885235038023893014) (lf 16980582645) (lf 16980582645))) (node (node (lf 6375858209) (lf 138546787287045) (lf 6375858209) (lf 6375858209)) (node (lf 1564735) (lf 9150666036628746534988) (lf 1564735) (lf 1564735)) (node (lf 1663131) (lf 8191237151226128269324) (lf 1663131) (lf 1663131)) (node (lf 3260681) (lf 8191183119025716002848) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1630343) (lf 3293511) (lf 7969930293024530235454) (lf 1630343)) (node (lf 11611234443) (lf 8265105209906579554348) (lf 11611234443) (lf 11611234443)) (node (lf 1646791) (lf 1022420478901846028) (lf 1646791) (lf 1646791)) (node (lf 16711999717) (lf 7010438369321756573716) (lf 16711999717) (lf 16711999717))) (node (node (lf 13892706443) (lf 3408249) (lf 13892706443) (lf 13892706443)) (node (lf 11216124826914660876304) (lf 139653278367796) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 131405532684431) (lf 1022420481317765168) (lf 131405532684431) (lf 131405532684431)) (node (lf 7449927759) (lf 6493947550754970746902) (lf 7449927759) (lf 7449927759))) (node (node (lf 5972893719) (lf 1135007170581987382) (lf 5972893719) (lf 5972893719)) (node (lf 66524279136309) (lf 1008908577555513402) (lf 66524279136309) (lf 66524279136309)) (node (lf 103367511432038939215052822) (lf 7969669056758351577100) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 17114783959) (lf 6789149501329412243482) (lf 17114783959) (lf 17114783959))) (node (node (lf 270353) (lf 139653278367749) (lf 270353) (lf 270353)) (node (lf 12819308705) (lf 1144050658619359310) (lf 12819308705) (lf 12819308705)) (node (lf 123710025162959) (lf 5903633721598635327502) (lf 123710025162959) (lf 123710025162959)) (node (lf 3326231) (lf 7969885240535582031904) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1187975) (lf 3375445) (lf 1187975) (lf 1187975)) (node (lf 103915728511147) (lf 1144052855360946220) (lf 103915728511147) (lf 103915728511147)) (node (lf 13893197963) (lf 1022420479438716948) (lf 13893197963) (lf 13893197963)) (node (lf 1080990369708572840) (lf 6125039689778361270292) (lf 1080990369708572840) (lf 1080990369708572840))) (node (node (lf 14026940559) (lf 3277185) (lf 14026940559) (lf 14026940559)) (node (lf 3557187619) (lf 8265060179407863906358) (lf 3557187619) (lf 3557187619)) (node (lf 101553901350691461298487312) (lf 1022435875286089788) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 16175177937) (lf 7305631311597431685142) (lf 16175177937) (lf 16175177937))) (node (node (lf 14564139161) (lf 139650459451397) (lf 14564139161) (lf 14564139161)) (node (lf 1531963) (lf 8855464078357723643962) (lf 1531963) (lf 1531963)) (node (lf 9076798002144061571222) (lf 6789122472035066576908) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1024123) (lf 7674692296060883664922) (lf 1024123) (lf 1024123))) (node (node (lf 29140078370853) (lf 139654620831864) (lf 29140078370853) (lf 29140078370853)) (node (lf 13624713411) (lf 139654083772500) (lf 13624713411) (lf 13624713411)) (node (lf 53332287299617) (lf 7231817309306648477710) (lf 53332287299617) (lf 53332287299617)) (node (lf 3162407) (lf 7969840206738331500580) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1597573) (lf 3506485) (lf 7969849220534656024624) (lf 1597573)) (node (lf 15503515811) (lf 8412535047308448284716) (lf 15503515811) (lf 15503515811)) (node (lf 1026932878649892996) (lf 8855473106447699329120) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1876195) (lf 6936768483318561112078) (lf 1876195) (lf 1876195))) (node (node (lf 10403029131) (lf 3473761) (lf 10403029131) (lf 10403029131)) (node (lf 8707709976289488437388) (lf 139651667558452) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14027432077) (lf 1022424877887946778) (lf 14027432077) (lf 14027432077)) (node (lf 1859755) (lf 7010555462912068419604) (lf 1859755) (lf 1859755))) (node (node (lf 14161240211) (lf 1116987273641295877) (lf 14161240211) (lf 14161240211)) (node (lf 34638441930791) (lf 1144037462869016630) (lf 34638441930791) (lf 34638441930791)) (node (lf 8855446076609772716176) (lf 6936615359831718608908) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1108019663920054450) (lf 7010609507207108591638) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1279055281669750796) (lf 139651801792517) (lf 1279055281669750796) (lf 1279055281669750796)) (node (lf 4094124077) (lf 8265105227498765598796) (lf 4094124077) (lf 4094124077)) (node (lf 136904298930377) (lf 7010591487311040937996) (lf 136904298930377) (lf 136904298930377)) (node (lf 3162371) (lf 6936723457217891975200) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1155205) (lf 3522875) (lf 8191210156016643063868) (lf 1155205)) (node (lf 12416524453) (lf 8486421102795223040044) (lf 12416524453) (lf 12416524453)) (node (lf 8486466157489772093574) (lf 1144046262183395430) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1892455) (lf 7969849201842958352398) (lf 1892455) (lf 1892455))) (node (node (lf 81000834017446539126980612) (lf 3506539) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16040583311) (lf 1026938369496236084) (lf 16040583311) (lf 16040583311)) (node (lf 114912858300615) (lf 1022421580024102948) (lf 114912858300615) (lf 114912858300615)) (node (lf 16175177933) (lf 7674701299961603538964) (lf 16175177933) (lf 16175177933))) (node (node (lf 118207768879251) (lf 17046077445) (lf 118207768879251) (lf 118207768879251)) (node (lf 100617327796375) (lf 8412634134196832010298) (lf 100617327796375) (lf 100617327796375)) (node (lf 12544308434414017740820) (lf 8191020978444014092300) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2023543) (lf 6125039693076896153626) (lf 2023543) (lf 2023543))) (node (node (lf 4228079631) (lf 1008923973335646294) (lf 4228079631) (lf 4228079631)) (node (lf 17114325179) (lf 963883575726997582) (lf 17114325179) (lf 17114325179)) (node (lf 2072801) (lf 8191327223218675843084) (lf 2072801) (lf 2072801)) (node (lf 3195149) (lf 7674692299359418548256) (lf 3195149) (lf 3195149)))) (node (node (node (lf 335879) (lf 3440973) (lf 8191291225207982391364) (lf 335879)) (node (lf 12550758563) (lf 8412724198492798189612) (lf 12550758563) (lf 12550758563)) (node (lf 14564335817) (lf 1022401787338113038) (lf 14564335817) (lf 14564335817)) (node (lf 16175128745) (lf 8191029990041315360788) (lf 16175128745) (lf 16175128745))) (node (node (lf 2214731791) (lf 3539321) (lf 2214731791) (lf 2214731791)) (node (lf 1450153) (lf 1135039055815114804) (lf 1450153) (lf 1450153)) (node (lf 8781587041621250719886) (lf 1022421581366280248) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1974511) (lf 7231817313704694988822) (lf 1974511) (lf 1974511))) (node (node (lf 3825475609) (lf 918836583665713157) (lf 3825475609) (lf 3825475609)) (node (lf 11511025036863824265240) (lf 139650459664442) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 122610110881991) (lf 6125012663782550487052) (lf 122610110881991) (lf 122610110881991)) (node (lf 16577650871) (lf 6936768489915630878746) (lf 16577650871) (lf 16577650871))) (node (node (lf 123156108083344) (lf 1117019159478976517) (lf 123156108083344) (lf 123156108083344)) (node (lf 12685025441) (lf 1135024762163740756) (lf 12685025441) (lf 12685025441)) (node (lf 17114587351) (lf 6936651389728249266190) (lf 17114587351) (lf 17114587351)) (node (lf 3490077) (lf 8191327234213792120864) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1187973) (lf 3490133) (lf 1187973) (lf 1187973)) (node (lf 103915460059277) (lf 1008906378532012084) (lf 103915460059277) (lf 103915460059277)) (node (lf 44535388872717) (lf 972858891627593748) (lf 44535388872717) (lf 44535388872717)) (node (lf 893027) (lf 7010483405318030360596) (lf 893027) (lf 893027))) (node (node (lf 11879587985) (lf 94566925893676) (lf 11879587985) (lf 11879587985)) (node (lf 12282388643) (lf 7896134305132256542774) (lf 12282388643) (lf 12282388643)) (node (lf 132505178595533) (lf 972881979761164350) (lf 132505178595533) (lf 132505178595533)) (node (lf 958547) (lf 6789140491931134230550) (lf 958547) (lf 958547))) (node (node (lf 221195) (lf 927853682484691020) (lf 221195) (lf 221195)) (node (lf 94905178115550791936065562) (lf 9150620990736868098106) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1777753) (lf 7674566187574735667212) (lf 1777753) (lf 1777753)) (node (lf 16980549821) (lf 7305766421785276301338) (lf 16980549821) (lf 16980549821))) (node (node (lf 88255274378863047984037892) (lf 139654889267324) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8338874188302428700867) (lf 8412724221582542372950) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101321433) (lf 8191048001141289992206) (lf 15101321433) (lf 15101321433)) (node (lf 3244331) (lf 7674737337554715590692) (lf 3244331) (lf 3244331)))))) (node (node (node (node (node (lf 155655) (lf 3522861) (lf 8191210143922015158310) (lf 155655)) (node (lf 1026913085091496068) (lf 94563637559340) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 55530505150531) (lf 1144037465016500310) (lf 55530505150531) (lf 55530505150531)) (node (lf 123710025113761) (lf 7010483402019495477262) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 1384593) (lf 3473751) (lf 1384593) (lf 1384593)) (node (lf 130304812916909) (lf 1008908577555300404) (lf 130304812916909) (lf 130304812916909)) (node (lf 12249124496039062568972) (lf 1022421579084578838) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 811051) (lf 6493992585651732906004) (lf 811051) (lf 811051))) (node (node (lf 1543675923) (lf 918828887084204037) (lf 1543675923) (lf 1543675923)) (node (lf 33538930286629) (lf 1080963973643927606) (lf 33538930286629) (lf 33538930286629)) (node (lf 132505178579145) (lf 1022435875822960708) (lf 132505178579145) (lf 132505178579145)) (node (lf 111830139851395718072385586) (lf 7674593214670058078230) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 2214813717) (lf 1035940071326973957) (lf 2214813717) (lf 2214813717)) (node (lf 105015911276699) (lf 1144046259230605370) (lf 105015911276699) (lf 105015911276699)) (node (lf 66526963769431) (lf 7231862344203410636812) (lf 66526963769431) (lf 66526963769431)) (node (lf 140204243271870) (lf 8191246166121964421146) (lf 140204243271870) (lf 140204243271870)))) (node (node (node (lf 1204363) (lf 3522871) (lf 8191201146618365050936) (lf 1204363)) (node (lf 2751782949) (lf 7527109346167288709164) (lf 2751782949) (lf 2751782949)) (node (lf 98531217785703672605851654) (lf 9298240000213807661152) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13134604257418382426180) (lf 7010591488410552565774) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 13624270987) (lf 3506533) (lf 13624270987) (lf 13624270987)) (node (lf 11879637135) (lf 1080977167783411764) (lf 11879637135) (lf 11879637135)) (node (lf 15906480269) (lf 1022420480244023328) (lf 15906480269) (lf 15906480269)) (node (lf 8389533805) (lf 7674674278363839266836) (lf 8389533805) (lf 8389533805))) (node (node (lf 5704458261) (lf 139649520558124) (lf 5704458261) (lf 5704458261)) (node (lf 30239992635415) (lf 8855473083357955145782) (lf 30239992635415) (lf 30239992635415)) (node (lf 14430134467) (lf 5682263784414951669772) (lf 14430134467) (lf 14430134467)) (node (lf 8121131061) (lf 8191201127926667378710) (lf 8121131061) (lf 8121131061))) (node (node (lf 4228128795) (lf 123151745449989) (lf 4228128795) (lf 4228128795)) (node (lf 8389107765) (lf 1144031966787190860) (lf 8389107765) (lf 8389107765)) (node (lf 1117012018962432152) (lf 8191201122429109239820) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 3416479) (lf 7010555469509138186272) (lf 3416479) (lf 3416479)))) (node (node (node (lf 122887) (lf 3227973) (lf 7969930291925018607676) (lf 122887)) (node (lf 1400875) (lf 1144027566593130540) (lf 1400875) (lf 1400875)) (node (lf 5973286983) (lf 1144052860461219960) (lf 5973286983) (lf 5973286983)) (node (lf 16040911015) (lf 8191327224318187470862) (lf 16040911015) (lf 16040911015))) (node (node (lf 7527046280383705464964) (lf 3391859) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1071961176731336846) (lf 1035951066443415604) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 114912858267791) (lf 846767996055027750) (lf 114912858267791) (lf 114912858267791)) (node (lf 16980484301) (lf 7674737328758622568468) (lf 16980484301) (lf 16980484301))) (node (node (lf 7896026202252887867526) (lf 100064484294710) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9076653869361651925158) (lf 7896134307331279798330) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 52232775721031) (lf 6493929530858903093260) (lf 52232775721031) (lf 52232775721031)) (node (lf 7986798647) (lf 7231844337501482516506) (lf 7986798647) (lf 7986798647))) (node (node (lf 6375858199) (lf 139652338728965) (lf 6375858199) (lf 6375858199)) (node (lf 140200551866551) (lf 9150593980134220103758) (lf 140200551866551) (lf 140200551866551)) (node (lf 53332690001999) (lf 6789068429939049660430) (lf 53332690001999) (lf 53332690001999)) (node (lf 3244303) (lf 7674701306558673305632) (lf 3244303) (lf 3244303)))) (node (node (node (lf 598021) (lf 3440975) (lf 598021) (lf 598021)) (node (lf 33538393350157) (lf 8486529189186280128556) (lf 33538393350157) (lf 33538393350157)) (node (lf 12175202411205714526218) (lf 1022425976594284558) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 16175112361) (lf 6936669407425293664276) (lf 16175112361) (lf 16175112361))) (node (node (lf 5435957261) (lf 3416479) (lf 5435957261) (lf 5435957261)) (node (lf 16174686381) (lf 7527109351664846848054) (lf 16174686381) (lf 16174686381)) (node (lf 53331750412365) (lf 882808887701962812) (lf 53331750412365) (lf 53331750412365)) (node (lf 2089199) (lf 6051252714582900473878) (lf 2089199) (lf 2089199))) (node (node (lf 12416393367) (lf 1008908577555300357) (lf 12416393367) (lf 12416393367)) (node (lf 12416639129) (lf 8412724206189379584058) (lf 12416639129) (lf 12416639129)) (node (lf 122609976631447) (lf 7305604284502109274124) (lf 122609976631447) (lf 122609976631447)) (node (lf 16712130745) (lf 6936804518712649908250) (lf 16712130745) (lf 16712130745))) (node (node (lf 12013838499) (lf 139654083772421) (lf 12013838499) (lf 12013838499)) (node (lf 104466222547104) (lf 1117015860944044116) (lf 104466222547104) (lf 104466222547104)) (node (lf 53332690018385) (lf 7969669057857863204878) (lf 53332690018385) (lf 53332690018385)) (node (lf 3490079) (lf 7969786163542802956324) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 548875) (lf 3260721) (lf 8191291208715307974694) (lf 548875)) (node (lf 56628540153895) (lf 1080958476085526572) (lf 56628540153895) (lf 56628540153895)) (node (lf 97926090784102505085681668) (lf 9298239994716249522262) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123709622460577) (lf 7969714093854136991758) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 1646761) (lf 3211609) (lf 1646761) (lf 1646761)) (node (lf 130303739076749) (lf 1116994970222805044) (lf 130303739076749) (lf 130303739076749)) (node (lf 13758980293) (lf 1022405086678351898) (lf 13758980293) (lf 13758980293)) (node (lf 1941731) (lf 7674584206371291693076) (lf 1941731) (lf 1941731))) (node (node (lf 10403094675) (lf 94563637493767) (lf 10403094675) (lf 10403094675)) (node (lf 93091568025198314593337380) (lf 8855401025763917086774) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 132506252353737) (lf 1022435875957178438) (lf 132506252353737) (lf 132506252353737)) (node (lf 2007219) (lf 8191147084731138834454) (lf 2007219) (lf 2007219))) (node (node (lf 4093861909) (lf 139651668041804) (lf 4093861909) (lf 4093861909)) (node (lf 855787295844155546) (lf 1144027568740614220) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 103972048137830297584074776) (lf 8191102043237306908684) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 8389599345) (lf 6493992592248802672672) (lf 8389599345) (lf 8389599345)))) (node (node (node (lf 1597587) (lf 3277113) (lf 7969885253729721565240) (lf 1597587)) (node (lf 3825541157) (lf 8486340038001930223660) (lf 3825541157) (lf 3825541157)) (node (lf 118211393151171) (lf 1144052858850607200) (lf 118211393151171) (lf 118211393151171)) (node (lf 15906676933) (lf 7010609502809062080526) (lf 15906676933) (lf 15906676933))) (node (node (lf 1155085) (lf 3424615) (lf 1155085) (lf 1155085)) (node (lf 16040468623) (lf 123151745450036) (lf 16040468623) (lf 16040468623)) (node (lf 44535523106831) (lf 1022431475360464928) (lf 44535523106831) (lf 44535523106831)) (node (lf 7315693645) (lf 7231970434992514236436) (lf 7315693645) (lf 7315693645))) (node (node (lf 83572884127876) (lf 5637570565) (lf 83572884127876) (lf 83572884127876)) (node (lf 93696104730988573316399126) (lf 1144046258962169910) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 48933972369429) (lf 6493920523659648335884) (lf 48933972369429) (lf 48933972369429)) (node (lf 7852564565) (lf 8191210135125922136086) (lf 7852564565) (lf 7852564565))) (node (node (lf 6375612439) (lf 131948912214021) (lf 6375612439) (lf 6375612439)) (node (lf 139100906021037) (lf 8855464088253328293964) (lf 139100906021037) (lf 139100906021037)) (node (lf 1827019) (lf 7969849200743446724620) (lf 1827019) (lf 1827019)) (node (lf 3178761) (lf 7010591498306157215776) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1171591) (lf 3211591) (lf 7674737351848366751806) (lf 1171591)) (node (lf 1417387) (lf 1080958476085788716) (lf 1417387) (lf 1417387)) (node (lf 13490512069) (lf 1022405085738827788) (lf 13490512069) (lf 13490512069)) (node (lf 131407143297191) (lf 6124994653782087483412) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 5301723147) (lf 3539315) (lf 5301723147) (lf 5301723147)) (node (lf 11216124826914660876304) (lf 139653009899572) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 122609439694991) (lf 1022425978204897318) (lf 122609439694991) (lf 122609439694991)) (node (lf 1957999) (lf 8191327227616722354196) (lf 1957999) (lf 1957999))) (node (node (lf 1677910037) (lf 1080963975053443126) (lf 1677910037) (lf 1677910037)) (node (lf 9076653868811560468630) (lf 8855364999165921312826) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103367511432038939215151174) (lf 7231799293808627335180) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16712130775) (lf 8191075029336124031002) (lf 16712130775) (lf 16712130775))) (node (node (lf 10551960982613441822734) (lf 139653009899527) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 12819341489) (lf 9150666037728258162766) (lf 12819341489) (lf 12819341489)) (node (lf 15101321431) (lf 7969660050658608447502) (lf 15101321431) (lf 15101321431)) (node (lf 3162391) (lf 7674728328156437577760) (lf 3162391) (lf 3162391)))) (node (node (node (lf 598057) (lf 3244369) (lf 598057) (lf 598057)) (node (lf 90673421238057828838834188) (lf 9298239971626505338924) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 13758980235) (lf 1022407285298987028) (lf 13758980235) (lf 13758980235)) (node (lf 16712081577) (lf 7969687075554907602964) (lf 16712081577) (lf 16712081577))) (node (node (lf 9731956877) (lf 3539325) (lf 9731956877) (lf 9731956877)) (node (lf 1466419) (lf 8486340043499488362550) (lf 1466419) (lf 1466419)) (node (lf 62128917192781) (lf 936852083230507068) (lf 62128917192781) (lf 62128917192781)) (node (lf 7583965233) (lf 6936696430122569564182) (lf 7583965233) (lf 7583965233))) (node (node (lf 14563877013) (lf 1116994971229945914) (lf 14563877013) (lf 14563877013)) (node (lf 16711622825) (lf 9298167921729048674362) (lf 16711622825) (lf 16711622825)) (node (lf 135804116066455) (lf 6051252709085342334988) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905641107641) (lf 7010609509406131847194) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1351717) (lf 1135043453861691397) (lf 1351717) (lf 1351717)) (node (lf 4765294659) (lf 1117018059967332436) (lf 4765294659) (lf 4765294659)) (node (lf 53332689952801) (lf 6789095451536813932558) (lf 53332689952801) (lf 53332689952801)) (node (lf 3227941) (lf 7674674287159932289060) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1138821) (lf 3391797) (lf 7674692308155511570480) (lf 1138821)) (node (lf 10847144912192639614982) (lf 6863008545114027376684) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8412634141899923931268) (lf 1144052858179518550) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 843875) (lf 7010501416418004992014) (lf 843875) (lf 843875))) (node (node (lf 1812045835) (lf 3342681) (lf 1812045835) (lf 1812045835)) (node (lf 8707655931444491223180) (lf 963882476215304244) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130306155323589) (lf 846761398985261082) (lf 130306155323589) (lf 130306155323589)) (node (lf 1958091) (lf 8191102047635353419796) (lf 1958091) (lf 1958091))) (node (node (lf 12013723795) (lf 1035922479140667397) (lf 12013723795) (lf 12013723795)) (node (lf 93091568025198314593222676) (lf 8855446061760190873654) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8855378520966094717072) (lf 5682236762817187397644) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1859795) (lf 7674674279463350894614) (lf 1859795) (lf 1859795))) (node (node (lf 4093911053) (lf 1080977169192976462) (lf 4093911053) (lf 4093911053)) (node (lf 33539064504365) (lf 1117004865827668044) (lf 33539064504365) (lf 33539064504365)) (node (lf 123709622509721) (lf 7969786150348663422988) (lf 123709622509721) (lf 123709622509721)) (node (lf 1729450434685173856) (lf 7674584212968361459744) (lf 1729450434685173856) (lf 1729450434685173856)))) (node (node (node (lf 172037) (lf 3440955) (lf 7231979464182001549372) (lf 172037)) (node (lf 12416524455) (lf 1144016571476688940) (lf 12416524455) (lf 12416524455)) (node (lf 7896134315035445444742) (lf 1144052859119042660) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15369543845) (lf 8191201123528620867598) (lf 15369543845) (lf 15369543845))) (node (node (lf 3020038157) (lf 3359083) (lf 3020038157) (lf 3020038157)) (node (lf 12819161231) (lf 136347495596084) (lf 12819161231) (lf 12819161231)) (node (lf 100949364581849158054887438) (lf 1022418281489170468) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 7315497005) (lf 8191201126827155750932) (lf 7315497005) (lf 7315497005))) (node (node (lf 5838921751) (lf 136348368306228) (lf 5838921751) (lf 5838921751)) (node (lf 101717107859607) (lf 7600977394952135344186) (lf 101717107859607) (lf 101717107859607)) (node (lf 12544182333624451366932) (lf 7231790286609372577804) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16712114405) (lf 8191246163922941165590) (lf 16712114405) (lf 16712114405))) (node (node (lf 1812127759) (lf 17046339589) (lf 1812127759) (lf 1812127759)) (node (lf 4228341815) (lf 1144046260438564940) (lf 4228341815) (lf 4228341815)) (node (lf 14966939803) (lf 8191246158425383026700) (lf 14966939803) (lf 14966939803)) (node (lf 3293449) (lf 7010609512704666730528) (lf 3293449) (lf 3293449)))) (node (node (node (lf 57349) (lf 3342663) (lf 8191291221909447508030) (lf 57349)) (node (lf 1400995) (lf 8412679162496524402732) (lf 1400995) (lf 1400995)) (node (lf 14027399365) (lf 1022424876948422668) (lf 14027399365) (lf 14027399365)) (node (lf 15504023721) (lf 7305586274501646270484) (lf 15504023721) (lf 15504023721))) (node (node (lf 927820697673220230) (lf 3449251) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1450157) (lf 1117019159478976564) (lf 1450157) (lf 1450157)) (node (lf 131406606491791) (lf 1022424879364341808) (lf 131406606491791) (lf 131406606491791)) (node (lf 16175194343) (lf 6789095455934860443670) (lf 16175194343) (lf 16175194343))) (node (node (lf 2214797333) (lf 139650190983173) (lf 2214797333) (lf 2214797333)) (node (lf 66524279136297) (lf 1035930175722389562) (lf 66524279136297) (lf 66524279136297)) (node (lf 103367511432038389123694614) (lf 8191029985643268849676) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 17114783927) (lf 6936723453919357091866) (lf 17114783927) (lf 17114783927))) (node (node (lf 794657) (lf 139653278638180) (lf 794657) (lf 794657)) (node (lf 12819243169) (lf 1144052857642647630) (lf 12819243169) (lf 12819243169)) (node (lf 140202833862871) (lf 6124994650483552600078) (lf 140202833862871) (lf 140202833862871)) (node (lf 3375389) (lf 8191246169420499304480) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1253511) (lf 3391829) (lf 1253511) (lf 1253511)) (node (lf 97318390292621) (lf 837769590141796404) (lf 97318390292621) (lf 97318390292621)) (node (lf 1663171) (lf 1022421578950361108) (lf 1663171) (lf 1663171)) (node (lf 1117019166727536808) (lf 6493974571253223391252) (lf 1117019166727536808) (lf 1117019166727536808))) (node (node (lf 10805715085) (lf 3342721) (lf 10805715085) (lf 10805715085)) (node (lf 3557187603) (lf 8855355989767643299894) (lf 3557187603) (lf 3557187603)) (node (lf 101553901350691461298454544) (lf 999902478013808700) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 132507057660081) (lf 7674566193072293806102) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 7969822190145161576596) (lf 139650460065850) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 94905178124558541550665770) (lf 9150611983537613340730) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9076770979996205891734) (lf 6936696424625011425292) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1007675) (lf 7969840201240773361690) (lf 1007675) (lf 1007675))) (node (node (lf 55528894308389) (lf 139654889177093) (lf 55528894308389) (lf 55528894308389)) (node (lf 14161584323) (lf 1135043453861691476) (lf 14161584323) (lf 14161584323)) (node (lf 6510288929) (lf 7305604285601620901902) (lf 6510288929) (lf 6510288929)) (node (lf 3211559) (lf 8191201135623248773156) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1138823) (lf 3522869) (lf 8191210149419573297200) (lf 1138823)) (node (lf 127005875298467) (lf 8855256905078282829868) (lf 127005875298467) (lf 127005875298467)) (node (lf 1630279) (lf 9150621011627589025888) (lf 1630279) (lf 1630279)) (node (lf 1892579) (lf 7010555459613533536270) (lf 1892579) (lf 1892579))) (node (node (lf 11476770955) (lf 3514795) (lf 11476770955) (lf 11476770955)) (node (lf 11879669927) (lf 113255335444532) (lf 11879669927) (lf 11879669927)) (node (lf 130306155323533) (lf 1022407286104293408) (lf 130306155323533) (lf 130306155323533)) (node (lf 1663147) (lf 8191147083631627206676) (lf 1663147) (lf 1663147))) (node (node (lf 7748434236364146507923) (lf 1116987273641295879) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638441930775) (lf 8855464076158700388406) (lf 34638441930775) (lf 34638441930775)) (node (lf 5839167571) (lf 7010402336126691033100) (lf 5839167571) (lf 5839167571)) (node (lf 2007157) (lf 7231970436092025864214) (lf 2007157) (lf 2007157))) (node (node (lf 1279055281267048460) (lf 139651802243150) (lf 1279055281267048460) (lf 1279055281267048460)) (node (lf 68723570860077) (lf 8412679180088710447180) (lf 68723570860077) (lf 68723570860077)) (node (lf 136904298930329) (lf 8191183108030599725068) (lf 136904298930329) (lf 136904298930329)) (node (lf 3195139) (lf 7010510433512864399392) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1220741) (lf 3350935) (lf 7969876248729490063420) (lf 1220741)) (node (lf 1384613) (lf 8855355984270085161004) (lf 1384613) (lf 1384613)) (node (lf 8486466157489704943750) (lf 1144052859253260390) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13208400242012121219142) (lf 8191210130727875624974) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 112711552835723) (lf 3285391) (lf 112711552835723) (lf 112711552835723)) (node (lf 855780697633505422) (lf 1117010363385823284) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 122609573945547) (lf 1022424878559035428) (lf 122609573945547) (lf 122609573945547)) (node (lf 16175177901) (lf 7969849205141493235732) (lf 16175177901) (lf 16175177901))) (node (node (lf 118209782161559) (lf 17046741044) (lf 118209782161559) (lf 118209782161559)) (node (lf 105015642742935) (lf 8486421110491804434490) (lf 105015642742935) (lf 105015642742935)) (node (lf 12544308436063486509076) (lf 5682272791614206427148) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 8121147495) (lf 6493974574551758274586) (lf 8121147495) (lf 8121147495))) (node (node (lf 6375563279) (lf 1035945568885194757) (lf 6375563279) (lf 6375563279)) (node (lf 1564855) (lf 1008919572671791182) (lf 1564855) (lf 1564855)) (node (lf 2072781) (lf 5534689832924518449166) (lf 2072781) (lf 2072781)) (node (lf 3244301) (lf 7969840204539308245024) (lf 3244301) (lf 3244301)))) (node (node (node (lf 598023) (lf 3457357) (lf 8191327254005001420868) (lf 598023)) (node (lf 12550758539) (lf 8855446056262632734764) (lf 12550758539) (lf 12550758539)) (node (lf 1712329) (lf 1022405085873045518) (lf 1712329) (lf 1712329)) (node (lf 16711999689) (lf 5903651739295679725588) (lf 16711999689) (lf 16711999689))) (node (node (lf 3288473615) (lf 3187075) (lf 3288473615) (lf 3288473615)) (node (lf 1450129) (lf 139654083772468) (lf 1450129) (lf 1450129)) (node (lf 8781650092566125297806) (lf 1022424879901212728) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 17114718439) (lf 7305604289999667413014) (lf 17114718439) (lf 17114718439))) (node (node (lf 5972959257) (lf 927843786745823290) (lf 5972959257) (lf 5972959257)) (node (lf 94300641405253634983526424) (lf 8265105217603160948794) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 122610110881943) (lf 6493947545257412608012) (lf 122610110881943) (lf 122610110881943)) (node (lf 2039929) (lf 7010555466210603302938) (lf 2039929) (lf 2039929))) (node (node (lf 1335331) (lf 1117019160351539302) (lf 1335331) (lf 1335331)) (node (lf 12416589985) (lf 139652338729044) (lf 12416589985) (lf 12416589985)) (node (lf 17114587343) (lf 7010438366023221690382) (lf 17114587343) (lf 17114587343)) (node (lf 3522845) (lf 6789149506826970382372) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1253509) (lf 3539285) (lf 1253509) (lf 1253509)) (node (lf 103915728511141) (lf 1116992771199516724) (lf 103915728511141) (lf 103915728511141)) (node (lf 12249124497688531386436) (lf 1022401787874983958) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 893003) (lf 7231844334202947633172) (lf 893003) (lf 893003))) (node (node (lf 14027071633) (lf 94567060111404) (lf 14027071633) (lf 14027071633)) (node (lf 12282388627) (lf 8265069186607118663734) (lf 12282388627) (lf 12282388627)) (node (lf 123709085573321) (lf 1022435875420307518) (lf 123709085573321) (lf 123709085573321)) (node (lf 958515) (lf 6936714444521079078934) (lf 958515) (lf 958515))) (node (node (lf 483355) (lf 112155823800325) (lf 483355) (lf 483355)) (node (lf 94905178124557991190806554) (lf 9298194943326812946490) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 53332287348821) (lf 7969714092754625363980) (lf 53332287348821) (lf 53332287348821)) (node (lf 16980484285) (lf 7674701303260138422298) (lf 16980484285) (lf 16980484285))) (node (node (lf 88255274414891845003001860) (lf 819749693805723692) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1613893) (lf 8486511197877514797142) (lf 1613893) (lf 1613893)) (node (lf 15101321425) (lf 6051252710184853962766) (lf 15101321425) (lf 15101321425)) (node (lf 3375405) (lf 6936804525309719674918) (lf 3375405) (lf 3375405)))))) (node (node (node (node (node (lf 286727) (lf 3178801) (lf 8191237165519779430438) (lf 286727)) (node (lf 1026915284114751620) (lf 963864884029063212) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 46734412161093) (lf 8855464093750886432854) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101272273) (lf 7231844330904412749838) (lf 15101272273) (lf 15101272273))) (node (node (lf 1646737) (lf 3490135) (lf 1646737) (lf 1646737)) (node (lf 130304007577741) (lf 1026922976333217844) (lf 130304007577741) (lf 130304007577741)) (node (lf 12249124497688531337228) (lf 1022424877619511318) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 614443) (lf 6936714443421567451156) (lf 614443) (lf 614443))) (node (node (lf 1812111379) (lf 918828891043889196) (lf 1812111379) (lf 1812111379)) (node (lf 33538930286613) (lf 139650191228982) (lf 33538930286613) (lf 33538930286613)) (node (lf 132506252353741) (lf 972885279906660420) (lf 132506252353741) (lf 132506252353741)) (node (lf 2023669) (lf 8191102048734865047574) (lf 2023669) (lf 2023669))) (node (node (lf 2214813709) (lf 1117004865827602437) (lf 2214813709) (lf 2214813709)) (node (lf 105015911211163) (lf 9298276008120105762874) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332287332425) (lf 7969732107153134878732) (lf 53332287332425) (lf 53332287332425)) (node (lf 140204243140798) (lf 7969930273233320935450) (lf 140204243140798) (lf 140204243140798)))) (node (node (node (lf 1335435) (lf 3178809) (lf 7674701319752812838968) (lf 1335435)) (node (lf 3288670247) (lf 7600896322462261133356) (lf 3288670247) (lf 3288670247)) (node (lf 98531217821732469624815622) (lf 1144046261780742240) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13134604257418382426148) (lf 7305739393590442262542) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 11476885643) (lf 3539301) (lf 11476885643) (lf 11476885643)) (node (lf 16040468647) (lf 1117005965339246644) (lf 16040468647) (lf 16040468647)) (node (lf 8707800064226900869260) (lf 1022421579755667488) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7584194637) (lf 7969822183543728963604) (lf 7584194637) (lf 7584194637))) (node (node (lf 5704687637) (lf 102258474123269) (lf 5704687637) (lf 5704687637)) (node (lf 34638307581975) (lf 1144040761403949110) (lf 34638307581975) (lf 34638307581975)) (node (lf 14430134419) (lf 5903624713299868942348) (lf 14430134419) (lf 14430134419)) (node (lf 8389566565) (lf 7305766419586253045782) (lf 8389566565) (lf 8389566565))) (node (node (lf 6375612443) (lf 123154228576340) (lf 6375612443) (lf 6375612443)) (node (lf 8389107757) (lf 8855446073854818779212) (lf 8389107757) (lf 8389107757)) (node (lf 9150593986187843141784) (lf 7231979437793722482700) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 3449251) (lf 7674638256163890004000) (lf 3449251) (lf 3449251)))) (node (node (node (lf 188423) (lf 3293509) (lf 8191291220809935880252) (lf 188423)) (node (lf 3959791659) (lf 963864884029325356) (lf 3959791659) (lf 3959791659)) (node (lf 5436416069) (lf 124807858315334) (lf 5436416069) (lf 5436416069)) (node (lf 16577781959) (lf 5682272796012252938260) (lf 16577781959) (lf 16577781959))) (node (node (lf 918828891447050372) (lf 3424627) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1071961176328683662) (lf 1080987063388209204) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 131406606508239) (lf 1022420480646676518) (lf 131406606508239) (lf 131406606508239)) (node (lf 16980484269) (lf 8191246162823429537812) (lf 16980484269) (lf 16980484269))) (node (node (lf 963870386017198214) (lf 100064618512438) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 9076653869361651925142) (lf 8265069188806141919290) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52232775720983) (lf 6789077436038792790028) (lf 52232775720983) (lf 52232775720983)) (node (lf 7986667575) (lf 7305631313796454940698) (lf 7986667575) (lf 7986667575))) (node (node (lf 6375858191) (lf 139652339130454) (lf 6375858191) (lf 6375858191)) (node (lf 17114325179) (lf 9298167932724164952142) (lf 17114325179) (lf 17114325179)) (node (lf 6510338135) (lf 6936642382528994508814) (lf 6510338135) (lf 6510338135)) (node (lf 3195157) (lf 7969849211738563002400) (lf 3195157) (lf 3195157)))) (node (node (node (lf 598033) (lf 3457359) (lf 598033) (lf 598033)) (node (lf 33538124849165) (lf 1144039661221216300) (lf 33538124849165) (lf 33538124849165)) (node (lf 13893214411) (lf 675621314609987604) (lf 13893214411) (lf 13893214411)) (node (lf 16711983305) (lf 7010456383720266088468) (lf 16711983305) (lf 16711983305))) (node (node (lf 3288604689) (lf 3441021) (lf 3288604689) (lf 3288604689)) (node (lf 132503030833297) (lf 837769591886659638) (lf 132503030833297) (lf 132503030833297)) (node (lf 62127843434573) (lf 1022424880169648188) (lf 62127843434573) (lf 62127843434573)) (node (lf 1958095) (lf 6125039690877872898070) (lf 1958095) (lf 1958095))) (node (node (lf 14563877015) (lf 1026922976333217797) (lf 14563877015) (lf 14563877015)) (node (lf 16711622839) (lf 8486511182484352008250) (lf 16711622839) (lf 16711622839)) (node (lf 118211661586583) (lf 7674539165976971395084) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905775325369) (lf 7010591495007622332442) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 11476983971) (lf 139654083944560) (lf 11476983971) (lf 11476983971)) (node (lf 104465954111648) (lf 1135030259721961556) (lf 104465954111648) (lf 104465954111648)) (node (lf 6510338137) (lf 8191029986742780477454) (lf 6510338137) (lf 6510338137)) (node (lf 3522847) (lf 8191147092427720228900) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 286739) (lf 3309873) (lf 8191327237512327004198) (lf 286739)) (node (lf 10846928731713944436742) (lf 1116987273641361452) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 97926681079912863791333380) (lf 1144046261109653590) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1013431976446263456) (lf 8191075022739054264334) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 7379454317793767374980) (lf 3227993) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 130304812884109) (lf 1135009369000722484) (lf 130304812884109) (lf 130304812884109)) (node (lf 112713566560397) (lf 1022407285701640218) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941707) (lf 6789149498030877360148) (lf 1941707) (lf 1941707))) (node (node (lf 12013707411) (lf 94567060373548) (lf 12013707411) (lf 12013707411)) (node (lf 93091568025198314593337364) (lf 1144031965310795830) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 132506252353681) (lf 1022435876628267088) (lf 132506252353681) (lf 132506252353681)) (node (lf 2023651) (lf 6936804516513626652694) (lf 2023651) (lf 2023651))) (node (node (lf 4093861901) (lf 963883579015348302) (lf 4093861901) (lf 4093861901)) (node (lf 846779546229620890) (lf 963882476215369804) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 103972048137830297449857048) (lf 6936768482219049484300) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 8389599329) (lf 6789140497428692369440) (lf 8389599329) (lf 8389599329)))) (node (node (node (lf 1597603) (lf 3309881) (lf 8191246182614638837816) (lf 1597603)) (node (lf 3825606697) (lf 8855274919476792344620) (lf 3825606697) (lf 3825606697)) (node (lf 127007486173379) (lf 1144040764490956900) (lf 127007486173379) (lf 127007486173379)) (node (lf 15906676901) (lf 7305757407988951777294) (lf 15906676901) (lf 15906676901))) (node (node (lf 1140957195) (lf 3457383) (lf 1140957195) (lf 1140957195)) (node (lf 12819194023) (lf 125351037141044) (lf 12819194023) (lf 12819194023)) (node (lf 52232238784527) (lf 1022435873407041568) (lf 52232238784527) (lf 52232238784527)) (node (lf 7315693613) (lf 7305757411287486660628) (lf 7315693613) (lf 7315693613))) (node (node (lf 10000416900) (lf 123151745187845) (lf 10000416900) (lf 10000416900)) (node (lf 101717107957911) (lf 9298276005921082507318) (lf 101717107957911) (lf 101717107957911)) (node (lf 48933972254741) (lf 6789068428839538032652) (lf 48933972254741) (lf 48933972254741)) (node (lf 7852564533) (lf 7969876227838769135638) (lf 7852564533) (lf 7852564533))) (node (node (lf 4228128783) (lf 136347495596037) (lf 4228128783) (lf 4228128783)) (node (lf 16980091053) (lf 1144039663368699980) (lf 16980091053) (lf 16980091053)) (node (lf 1826971) (lf 8191210129628363997196) (lf 1826971) (lf 1826971)) (node (lf 3211529) (lf 7674674284960909033504) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1237127) (lf 3227975) (lf 7969885257028256448574) (lf 1237127)) (node (lf 11611234467) (lf 1116987273641623596) (lf 11611234467) (lf 11611234467)) (node (lf 14027399367) (lf 1022407284762116108) (lf 14027399367) (lf 14027399367)) (node (lf 9076870067985174806694) (lf 6789077440436839301140) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 9961593089371192508422) (lf 3252619) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1369155862660481040) (lf 1080989262411497524) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 131406606491847) (lf 1022418282294476848) (lf 131406606491847) (lf 131406606491847)) (node (lf 7584211047) (lf 5903651740395191353366) (lf 7584211047) (lf 7584211047))) (node (node (lf 2214797335) (lf 1116992771199516677) (lf 2214797335) (lf 2214797335)) (node (lf 1515577) (lf 9150512904345811009594) (lf 1515577) (lf 1515577)) (node (lf 103367511432038939215151126) (lf 7305586270103599759372) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712130743) (lf 6936714446720102334490) (lf 16712130743) (lf 16712130743))) (node (node (lf 1318945) (lf 139653010219104) (lf 1318945) (lf 1318945)) (node (lf 12819341473) (lf 9298239990318203011150) (lf 12819341473) (lf 12819341473)) (node (lf 15101321423) (lf 8191020979543525720078) (lf 15101321423) (lf 15101321423)) (node (lf 3211543) (lf 8191237162221244547104) (lf 3211543) (lf 3211543)))) (node (node (node (lf 79791760605869320014184452) (lf 3260753) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 90673421238059478307602444) (lf 1144046258291081260) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 13893198019) (lf 1022418280415428628) (lf 13893198019) (lf 13893198019)) (node (lf 1117024664420122824) (lf 8191048004439824875540) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 10805715087) (lf 3383707) (lf 10805715087) (lf 10805715087)) (node (lf 3691421747) (lf 1144016572147777590) (lf 3691421747) (lf 3691421747)) (node (lf 101553901350691461298487368) (lf 1022431477239513148) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 13577312605488510795824) (lf 7010483406417541988374) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 12416458905) (lf 1135009369000722437) (lf 12416458905) (lf 12416458905)) (node (lf 16711622809) (lf 1144037463137452090) (lf 16711622809) (lf 16711622809)) (node (lf 9076798002144061571270) (lf 6125039685380314759180) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16711884985) (lf 7231970438291049119770) (lf 16711884985) (lf 16711884985))) (node (node (lf 29140078338083) (lf 139654620708869) (lf 29140078338083) (lf 29140078338083)) (node (lf 5570601027) (lf 139653278367828) (lf 5570601027) (lf 5570601027)) (node (lf 6510338081) (lf 6936669404126758780942) (lf 6510338081) (lf 6510338081)) (node (lf 3260709) (lf 7010609514903689986084) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1204357) (lf 3424565) (lf 7969840213335401267248) (lf 1204357)) (node (lf 12282306727) (lf 7527091331768779194412) (lf 12282306727) (lf 12282306727)) (node (lf 1026930679425286276) (lf 8855464099248444571744) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 811075) (lf 8191093037137563779086) (lf 811075) (lf 811075))) (node (node (lf 1812062219) (lf 3318163) (lf 1812062219) (lf 1812062219)) (node (lf 8707709976289488486540) (lf 1008918473160097844) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912724033677) (lf 1022420479841370138) (lf 114912724033677) (lf 114912724033677)) (node (lf 1958059) (lf 6789194534027151147028) (lf 1958059) (lf 1958059))) (node (node (lf 14161207443) (lf 1080958476085460997) (lf 14161207443) (lf 14161207443)) (node (lf 1499191) (lf 9150593966940080570422) (lf 1499191) (lf 1499191)) (node (lf 8855446076609906966672) (lf 5903597691702104670220) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1859763) (lf 7969822184643240591382) (lf 1859763) (lf 1859763))) (node (node (lf 4093812749) (lf 1080977169327194190) (lf 4093812749) (lf 4093812749)) (node (lf 4094124085) (lf 1135019264605585484) (lf 4094124085) (lf 4094124085)) (node (lf 136903762043081) (lf 8191147079233580695564) (lf 136903762043081) (lf 136903762043081)) (node (lf 211114554949728) (lf 8191093047033168429088) (lf 211114554949728) (lf 211114554949728)))) (node (node (node (lf 303109) (lf 3473723) (lf 7305766440476973973564) (lf 303109)) (node (lf 1384615) (lf 918828887621337132) (lf 1384615) (lf 1384615)) (node (lf 8486430125394151096454) (lf 9150666050922397696102) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 134706081079461) (lf 7305766415188206534670) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 5167521805) (lf 3391851) (lf 5167521805) (lf 5167521805)) (node (lf 16040583335) (lf 17046339636) (lf 16040583335) (lf 16040583335)) (node (lf 100949364644900102929465358) (lf 846766896543399972) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175177957) (lf 7231979442191768993812) (lf 16175177957) (lf 16175177957))) (node (node (lf 84023517546404981246148614) (lf 136348502523956) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 135802102669463) (lf 7896125300132025040954) (lf 135802102669463) (lf 135802102669463)) (node (lf 12544308436063486623764) (lf 7674512144379207122956) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 16980549861) (lf 8191291199919214952470) (lf 16980549861) (lf 16980549861))) (node (node (lf 4228079639) (lf 17046741076) (lf 4228079639) (lf 4228079639)) (node (lf 12819325111) (lf 1144050658485141580) (lf 12819325111) (lf 12819325111)) (node (lf 122059885199514) (lf 7969930265536739541004) (lf 122059885199514) (lf 122059885199514)) (node (lf 3326217) (lf 7231970441589584003104) (lf 3326217) (lf 3326217)))) (node (node (node (lf 139271) (lf 3342667) (lf 8191327250706466537534) (lf 139271)) (node (lf 1532075) (lf 9150548925446248644652) (lf 1532075) (lf 1532075)) (node (lf 14564270277) (lf 972854491970469900) (lf 14564270277) (lf 14564270277)) (node (lf 16712081639) (lf 7674521155976508391444) (lf 16712081639) (lf 16712081639))) (node (node (lf 1187857) (lf 3473785) (lf 1187857) (lf 1187857)) (node (lf 11879686289) (lf 139653412601908) (lf 11879686289) (lf 11879686289)) (node (lf 8781650092566125297862) (lf 846777891659677752) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 17114734831) (lf 6936669408524805292054) (lf 17114734831) (lf 17114734831))) (node (node (lf 3825410069) (lf 139650191630390) (lf 3825410069) (lf 3825410069)) (node (lf 66524279119913) (lf 1080966172667183162) (lf 66524279119913) (lf 66524279119913)) (node (lf 119311441748167) (lf 5903651734897633214476) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577781975) (lf 7010510430214329516058) (lf 16577781975) (lf 16577781975))) (node (node (lf 15100813465) (lf 139653278654564) (lf 15100813465) (lf 15100813465)) (node (lf 12685090993) (lf 1008923970718318676) (lf 12685090993) (lf 12685090993)) (node (lf 140202833862863) (lf 6493929531958414721038) (lf 140202833862863) (lf 140202833862863)) (node (lf 3440925) (lf 7969930276531855818784) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1384583) (lf 3424597) (lf 1384583) (lf 1384583)) (node (lf 103915460059301) (lf 918834384642424884) (lf 103915460059301) (lf 103915460059301)) (node (lf 1663115) (lf 1022424877485293588) (lf 1663115) (lf 1663115)) (node (lf 1117024664419893416) (lf 6789122476433113088020) (lf 1117024664419893416) (lf 1117024664419893416))) (node (node (lf 11879456909) (lf 17046757381) (lf 11879456909) (lf 11879456909)) (node (lf 3959873587) (lf 9150503894947532996662) (lf 3959873587) (lf 3959873587)) (node (lf 101553901350691461164236816) (lf 1022424880303865918) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16174948529) (lf 7969714098252183502870) (lf 16174948529) (lf 16174948529))) (node (node (lf 1269787) (lf 139650459451399) (lf 1269787) (lf 1269787)) (node (lf 94905178124558541550665754) (lf 1144039662160740410) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9076798002144061472918) (lf 7010483400919983849484) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2072701) (lf 8191201130125690634266) (lf 2072701) (lf 2072701))) (node (node (lf 55528894341157) (lf 139654889250940) (lf 55528894341157) (lf 55528894341157)) (node (lf 13624729795) (lf 139654620708948) (lf 13624729795) (lf 13624729795)) (node (lf 6510223393) (lf 7674539167076483022862) (lf 6510223393) (lf 6510223393)) (node (lf 3309863) (lf 7969849213937586257956) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1204359) (lf 3359031) (lf 7010609525898806263864) (lf 1204359)) (node (lf 15503646887) (lf 9150404810258172526636) (lf 15503646887) (lf 15503646887)) (node (lf 56630151028807) (lf 9298194964217533874272) (lf 56630151028807) (lf 56630151028807)) (node (lf 1859779) (lf 7674638246268285353998) (lf 1859779) (lf 1859779))) (node (node (lf 13624254603) (lf 3375461) (lf 13624254603) (lf 13624254603)) (node (lf 12819243179) (lf 963883575726948404) (lf 12819243179) (lf 12819243179)) (node (lf 15906480325) (lf 1022413883174158368) (lf 15906480325) (lf 15906480325)) (node (lf 1071986468854513834) (lf 6936804515414115024916) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 1220629) (lf 139649519812613) (lf 1220629) (lf 1220629)) (node (lf 31339772698647) (lf 9150611981338590085174) (lf 31339772698647) (lf 31339772698647)) (node (lf 5704933443) (lf 7674485122781442850828) (lf 5704933443) (lf 5704933443)) (node (lf 8389599349) (lf 7305757412386998288406) (lf 8389599349) (lf 8389599349))) (node (node (lf 1279055281669701644) (lf 139651802259534) (lf 1279055281669701644) (lf 1279055281669701644)) (node (lf 8389107771) (lf 8855401037858544992332) (lf 8389107771) (lf 8389107771)) (node (lf 1117015867454570696) (lf 7010609501709550452748) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3227907) (lf 8191102054232423186464) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1351813) (lf 3547567) (lf 8191237177614407335996) (lf 1351813)) (node (lf 12416589993) (lf 1144026467081486380) (lf 12416589993) (lf 12416589993)) (node (lf 1646665) (lf 9298276037806919712880) (lf 1646665) (lf 1646665)) (node (lf 13208400242012121219110) (lf 7674737325460087685134) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 112711552868493) (lf 3457393) (lf 112711552868493) (lf 112711552868493)) (node (lf 1071961176731369638) (lf 1135024762163740724) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 114912858300559) (lf 1022425978070679588) (lf 114912858300559) (lf 114912858300559)) (node (lf 16980484325) (lf 8191210134026410508308) (lf 16980484325) (lf 16980484325))) (node (node (lf 118209782145171) (lf 17046077447) (lf 118209782145171) (lf 118209782145171)) (node (lf 135802505322647) (lf 8855355991966666555450) (lf 135802505322647) (lf 135802505322647)) (node (lf 1761367) (lf 5903633720499123699724) (lf 1761367) (lf 1761367)) (node (lf 8121147479) (lf 6789122479731647971354) (lf 8121147479) (lf 8121147479))) (node (node (lf 6375858203) (lf 1080981567373705302) (lf 6375858203) (lf 6375858203)) (node (lf 17114325175) (lf 139651801841742) (lf 17114325175) (lf 17114325175)) (node (lf 16980385997) (lf 5682263785514463297550) (lf 16980385997) (lf 16980385997)) (node (lf 3293453) (lf 8191201133424225517600) (lf 3293453) (lf 3293453)))) (node (node (node (lf 139269) (lf 3490125) (lf 8191291226307494019142) (lf 139269)) (node (lf 1417261) (lf 9150593961442522431532) (lf 1417261) (lf 1417261)) (node (lf 1777865) (lf 846754801915494414) (lf 1777865) (lf 1777865)) (node (lf 16711999657) (lf 6125012668180596998164) (lf 16711999657) (lf 16711999657))) (node (node (lf 5435957263) (lf 3219847) (lf 5435957263) (lf 5435957263)) (node (lf 1974449) (lf 1135043453861691444) (lf 1974449) (lf 1974449)) (node (lf 8781650092566125265038) (lf 855787289937690684) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040911055) (lf 7674539171474529533974) (lf 16040911055) (lf 16040911055))) (node (node (lf 5973155865) (lf 102260219002885) (lf 5973155865) (lf 5973155865)) (node (lf 11511308765289750265880) (lf 8486466146488078221370) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 135804250415303) (lf 6789095450437302304780) (lf 135804250415303) (lf 135804250415303)) (node (lf 8120901689) (lf 7305703371390492999706) (lf 8120901689) (lf 8120901689))) (node (node (lf 2617548835) (lf 1135033558256893957) (lf 2617548835) (lf 2617548835)) (node (lf 855787295642878112) (lf 1026943867054456916) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 140202699579599) (lf 7231799294908138962958) (lf 140202699579599) (lf 140202699579599)) (node (lf 3408159) (lf 6789194542823244169252) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1384581) (lf 3359063) (lf 1384581) (lf 1384581)) (node (lf 97318390243469) (lf 1135007169977434164) (lf 97318390243469) (lf 97318390243469)) (node (lf 12248998395249496195084) (lf 1022405086409916438) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 892971) (lf 7674566191972782178324) (lf 892971) (lf 892971))) (node (node (lf 14027202705) (lf 819749699241558060) (lf 14027202705) (lf 14027202705)) (node (lf 12550824099) (lf 8855364996966898057270) (lf 12550824099) (lf 12550824099)) (node (lf 132506252353743) (lf 891820485003231300) (lf 132506252353743) (lf 132506252353743)) (node (lf 974931) (lf 7010501420816051503126) (lf 974931) (lf 974931))) (node (node (lf 12550627475) (lf 963882479503720524) (lf 12550627475) (lf 12550627475)) (node (lf 105016045559963) (lf 1144040761672384570) (lf 105016045559963) (lf 105016045559963)) (node (lf 48934106603593) (lf 8191075021639542636556) (lf 48934106603593) (lf 48934106603593)) (node (lf 139104597409980) (lf 7969849208440028119066) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 88255274414894044227608580) (lf 837764092583641132) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 42336097181763) (lf 8855446079352376918102) (lf 42336097181763) (lf 42336097181763)) (node (lf 15101321377) (lf 6493974567954688507918) (lf 15101321377) (lf 15101321377)) (node (lf 3440941) (lf 7674674288259443916838) (lf 3440941) (lf 3440941)))))))
set_option maxRecDepth 524288 in
private def p35152 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dc23e6c8dd0f9945ce2ce808ea2c305bc8b043258da61d1489d88ab064a231647288c50e0945c62a4898e8f8f237c3e3448188c612028b7c399145545b65098399146945ae168835f1056202a8b4c50f011d459e02680510581459686b82be94ff0bc417b8a7e9043235441048c78e5e221646a88c70e09205647288148f8723743e1454d8e861534442863c8f77237c3dd516382e2458607d808e91f70e741cc88faa2bf03f4047515d839e0fa28adc6f707d1456643985368f671fac3d7458f8b1e01bc3d98890a2ab45543d8515789ee223e4479155919e21b28a9c7c50fdb233c3f6515193aa275c047514f81e6023a8a6c173011d452e16f83e685d30bac174808ea237091c1ce8378a2130b64883c6db05852b661a68345022605940a14ad5845607e2553c6e522112a363a886dd0f090cb63a3832c9107446c3c247a991aa220a338c671151a2b843d486910d160eec3c288bb8e26218e2d783908d131b44273868910c612ca338d10715be1ae435f8ae10d1619c43c187510cdd21a607f808e8ce32b848838adf0d8e283c12386bf15a2184c3628a990d722b643ba86a1229617442ed85dd15922af455384e508c61a2445d889d10d219c456a483b907e20ea8a5c6cf15ab2b548a3c7512151441e8838a0f0d7a2b648a3879115c217445645147a28e2b828a4c2d5057d450e16a82c2915f230445751078eea0e7488388ef11c22b848a18ad90f222b242e891478d1645161e08788a2871a8435b8ad10e4e1de2883c39d10622b84123868b228229f43aa9106a2831dd417b83b506e944fe28b88e0a1df1854877513d81e20352196c135065944ee210863ca2730ee489bc3890e1a1dfa89ac6b90efd422e35a80b9211544ce05c840b090944c617c83b7072144b622c808e916f1ecc037482b919e20aa431c8b711ca218a417c897105d1ff632586748f571eac3fe511d8dae445a88dc7130711445636d86f8917322e434450ff8dae1e0a3d4c3b90f5124de35e8471222524d636d82be8f5324d449b911d21fe16ec56f911b0752283c359838307020e4c3b9818102fe43f40bb91150b7216c42d98ab51532031c39480b90ef236bc47587a90fb6066c0d581af1aaa3484896808301e203cc8698d971b721c6c376873915b244be35b86db0d3d44b649b80d50dce1e2457050ffa1fe097423b85b722571c6489350ff926a24dc47190ff224f0ee41c850ff8d3a096c83448e38e320bfc18090ff0b6d1e963d288e2a20b095c882512584ae1a7a890c46d0d3d447689083ab223942260c08477211244aa88ed121224a4474893512b84ba06041c75129810e022c0ed51278efe1c3483951258d16445c57051238866419a890cadf159244743c88ad915c2447e36b8788a23b0eec57050c78db2431a88dc25707121c4c57086e50f15446608981488b4715f42a7459f8b3e022c2d15115a22a2b842e1911787761e2288ad115157a2b8437185cb154d445657085c30ea615de1dd87868ae315dc3888570a2271b6434f511188e611bc01846418c2a1902887c61d0dbe10cc3ab864ea21b1d4c3c1510b9b5e065c81d5109878e1e12883c3c90f0922d63d588b50d1144161dc838ca207194486b5101815205fc87fc475006111b62368469006143f630f8621006143ee474885d9182217287cc6a909ce43de23180b9090543d612b82c2a1e7186c36190c6a1e30ebc85250ef88421902442c8af11822212876c3b7071143ae0b38140a1d314742a650e78a4615e2872cfa51e1606847ae50e381de03c41f350e18dc2088286fc6e1215943761af806f105a1ece45e87b2a1b70bf438d8117068d43661f88436a1af00fc11881e10409030601d828301814356088810f0e35434e0a0875b0285027e04f82590d3d04c601e8130a0cf1d6483350d18e261c642b750cfa19e3f4c2218fd6a19f11142258fd0a19b00f40b5808ea17f192c22990be8c9b1874326869ea19707841004fcd83c2080a1fbc05307ee119c21a4fcb9f96110c2208fcc9f973f442238fcaa1931b0435d8672a18f094434f50bf80a242fa862c22f06b516d62da869e825704340b5812aa187093436490c188d61a7a85fc221005e10e285ec44f0982146285dc05308a6023a85cc3710ca6081285bc10d025542d685880c30d920a4a859c37f030542c601d80c0a15f20243f5c8df0fd542ae02890aaa15b08c402881e1044142ae1108019011d212e46e884a90671d2485447df86fa073441988e50fbd42a637283c10f09429e0fb83a10f4d429635f87370efd428e1b6836f011d428622e808ea13f427c3bc88e10f5620c446183750d0a1c1284fc67b0cfe427638283752137231c46a8834a133042c09747a788161cb405c86130c5222843d390978ffe216c83a86870909425604185a0a127217c34487a91175424637384e0a11f148c83885b7211b11d421b451791de20c2288c511010e145a845c4e508c6120a844c7190b6d41a683485b6a10f10b4018508584a20ea41c650758d6a41d2841c1270a6d42063ad871aa0ff0e840fb907d824e3a1a83dc5230bb241e623885b6a0ef23944195075817209b2839c257071141c623885230b6d41be17b837aa0db0fc42268735082d41ae05c819aa0d314a42958030a0cf1874370821f0c9d41963aa878a8ce317142318421096519be337808d0ce1) (ReplayFast.packedGroup 6 0x432e35690caa3cb44640ba91e3821a04ba8f0c6b32331477e41985e0a3bb1d34044859922361dc28edc0a12279474605080d495ff2bfc8e851d98226060a27cc4f908ce135a8ebc7490f052bfe57f85d11659475616e82db011d2bfe57f91d0a3a71b9488651d1965a473e1e091cd8dca1e228e5c6e50f0541ae0ea906a95ff2bfc59651c78c4a47062998b2590f6229257fc5dd15fe2cb2586c39322092bfe5928aff0da62c548e391c9161a10844198b290b0a47042a651c98ea642a28e3c5c30b8e17245968b0d236a2bfa8e2c3ab214946fe362877ea36b1b8c88651ad8dc6175c3c151a1845e43728cfc239041146561208672a31f0b8c170808ea317044c0a051798f5e203c169513b8ae215bc2938140a2371cd433950cb8816189285cc0fb03b542d61208676a1671d2484fc6e30f05136634a84d8a11f0fc421c506f8f361e8a56cc72f23290c9630a832495ab012c8df468988c61a2247ac23b21711f7e3ba87de91df1dcc84f48e585ae46d22a6c6150a99237e8c58ad891bb00fc86548d5807642d2467c74322752336029908e8f4f1ad43d344bd891212f2465c711233d23260c9918e91871af48d048c185f245e245fc74d235922f63ba911a917300dc56a48a9813642ca1bcc77506f1189630986248c7b185431e41fb806e07ea0fec03703f907e601b81f8881f00e4207440d80721032208c039082102ee01980ba826f011c09b4129806a04a2067c045019d0846024821084270124109420f8092083a10ac049042907fe01b81fe913b1dd4837442580961092213c04b084d108e02584228853012c214487591ca21d23dac8ef0f6921fe47788a890df23bc43f481f91de207a3f7c8bd0fdd203645e880c90a322f4437484f917a21423cfc8cf0f3d211646788448f93233c3e4483f919e213a412c83f1049207641f881c900b20fc40247e7907e1f9a3eec83f0fb9221e44e888690f7227443d485f913a217a3f2c89d0fc91f6e44e87da9143230445c4897918222fa40bc8d5102d21de46a8876907b23544504465907a1192424c83d1091225641e889490e320f44384857907a23d242ac83d10a9203e44b880e8fef225c3fb47f1912e1fc23cec8df0f39210e46f88428f3723743cd47f391ba1fca382c8cd0e091fee46587048f6f232438247b591861c12232c85708c9092e3fd824a80df1edc03747af8f6a01ba3d6c7af00dd1e8e3d6806e80271e8c00947a18f42004a3cfc79f00251e763ce8012a387102c356872d090a02b414c81ed0c5118fe30a863e86eb1dd41ba437d8eea0df21bbc77506ed0dee3ba837a8c4f184c31346298c2618a2853c6b5214d4236029908c8977014c25d44b7809a12da875c04f21d544f6026913ca35713ec8d548fb8d7623ea884c24d2211445e3729116a1a7013c86950e180a24382060c0f70181436602990d8a233013c88c4fcd84623f32095c03d025542fe11b90bea16f00f485b422180a2088221cc053087110f6029843c886f014c21b443580a610d221dc0530875080e01f8202818f00ec06340c38076030a0f5c62103d50fee30f83fa825f00f4097464f8c3a193a84cc03d2131050e0278142828b013c0a24149809e05220a3c04f028d035602680d4818b00ec06240c980760322096c03d025905060278140840300fc1004209807e0822102c03f0409081e01f8206882b010420a44138082104a20cc0410831105e02084168837010420d46398c3618e225fc04d097d460e35e9182a0db010483651c18a3a2c123cdc79b002546fe075844309e90296052869e87f310e430f83f90e3546f669f8e4903163b3a8ddc71b023a46da8dcc5250a4e00c2822d0451f7617c47de50458bee17d482251b78d361a6405590fc897b12f42fe8512897f03cc25f84b6a36b093407980f9058242b414a44bb8976423225bc0a501a90dae23184e5096d0da61b58368a3671d342b9870b0ee146c63b5876902e945ce2cd9172a35f059c0b28770a35b16642ba51ab8db2119c26e436986d2023a8d4cf971d060c247d951a78b3646962d7860ea34738f482a84ad20a1462e027805106993bc66f48d1703163702494ce071de206d47a249039bf6373c0c58d2091f71b6427d86f88ef31b6428186f880e3020403f8071002a01ec03e918b0db60b7c37c8657120623ec419918b0cc224a44ea88330e4e184c3598773127a07dc31388a111aa239c3bc49299066460c490490385be1b6c12b83b905860afc855836707ce076c27f80d491f700ec01f8393234223ec49483a312054686172829a9063055c86e47ab8f5620c28cfc70b0ab21dc28cec72723371aac8ccc7730ef1465e3a488aca32b184c44f8626900323044004f3b83163232739cf3d1cea062c6b84d6f9e7635bc0c58e729ea73d4c74781851f3109ce139869ea3271b6427f86f890cf23044334da7807a00ec0208eb71f8206446d35191a31e35d40c58f40a31f06140c88d60a31b155c38d518b906627da8c4c3030e35461e30681daa30b0c34451c8a3118220628c1c03b007e0b641268294a3031a5c37c517f9c020c246e0509ba1361c128bec1f7197145ee15082a9072145e61b383b7068922b636b878490cb22b446a8864a2ab230445147b1919e1ec403744f589ea455403747b380de1ecc0fc517791422354473517582ca023a8b0d16322c2)) (q (ReplayFast.packedGroup 6 0x329c2218fc30aae157c2ad83f108663f2497d90c90cee1c6c36c91ab0d3e028c0f48031023206e47a147d1a62e3f0429f81671dde05b473d810502e63eb4035806d087e4c647e284431f860fc486c84170c96188c31a8f9d1f260c7c0ef8309026e07f43f887d0a63316540b98083087e4c6298dc1c31c094c5e2ca859902e6020c044843f0882111c7e18fc5262e4c669888518a62f10cc27d8676a62b10fc98a93131f894c5621f8443088e3f0c21684131f814c4e28d93118dee0f9a857c43f0836104c3118029215e097c13180c51aed42be033806d03fe42bc169530f8126033a986c49b09423f142238fc0a6173f2430384931f8211047e184c51c0a4c2c0b39306a61738147e4843f26121682982c6070a32020c07980ff1c0a3f2498293098ac24c1e0e18eeea60b169c981c76f07cd4c062238fc508923f1c30384411f8610fc2ad84c12602425428c530188823f0c21f84471f8a13042248fc70ab610ec30392ff8cae167a97cc43f0952110c2258fc31f8e0fc421a855b1f9212bc97c8e04a5fb04b473d52f9994e110c7e1844b1f8e10fc1f884350aae436432392fb0e36190c325805300824be47a180a1023200c412a913d057d4bee3188416a5f3110c7e1844b1f8e10fc1f884350ab63f242b081b91ddd4bde04c80ed01a94bd638b870f06914bce04e92f181f2030a977c23904094bb63a78344a25b010489652eb8c6a106a974c5230ae54b9e396872f0e422ad2972c0dd01b63e9a971c0e901be37fa279c035007200dc74544ef89de019c27952e1a5c22b843988bf6a5c31c8c3928ab6a37346e42b952df8e261c642b9508f889a423a960c1df03f14af613f8202880708bc8bc41ef8b5e100c0f7508185f2420290cc16d0261100e1d59104862b05c42d0808703b507be2d792c1257a16e42e785cd03dd0bce0d2819c83e702e40cf41ef988627944f48bf3176a2f4460787290a3a1ac4231910507260ea48cc8add14de23a447388eb024e486405c885d100221dc40b87db033a100c20384830a6e067c0bd817901d205740f7879d0f5a07cc137822f062907be17981ef06254b763298c3aa5b70c041c752d98b5e441295ec5af2582310c61392bd181e44141d48add14de1cac93788e710ee2fcc841c57d21054b5e28e8536a5ab03d406452d182c6051a95ed2c1184e310c2d785d9220a0e4c1d48add14de1cac93788e911ce217443b8817257a2fcc09392d115fe4b4e12b9130a5a30bbc1878313069e0d4c0f681f7188230c43a686c10e6a18e43b883fd0af614f2967c6df043a193a966c6df0d3d4b2e31c81ed20e94b2607680c8a58f06d470252c5902e0c3a961c127061d4b062d792b8a4ff15f428e85a30e62049c93f52bf8e8643ba95ecbb517a2422c53752bb87564ada93bc72924ed4ae61e38257154e1c4c1c852b785f20edc1c552b5874e4782959c51d0a9d478639491e0a483095c1c84bf1878e49025eccbf117b216246054bf18b0a15f45f843ad8d8e0eb43bf52b1843e0d32957c11302854ab6177832a969b04d41954b3f969a139459f43c58eaa0f143c252ab81720672954c2f90e354a9e0f683fd0c714a9636392a3875e1dfa876c2f921d94a863869220a53f049c56e529d875641ce17c83b720e54a6e0fb872f0c4d48c61d49230a5330d9c1f152438e6a18e2441c3bb0756490c441877ea52f1d54854529586ce1ccc3b852938e7a2212948c67f06f54a3e1268296a51b0934161528b849a1a7a51ec6b114794a262058628a50f0e0438d5285a2221a7a941c80b10560d82940c7570e35489e36f9226a4df1cac359926ea4ff14dc43a8880a4fb0264018527b8e96193a93cc3b905aa0f92905c72b241549de35891988a9f04d42c0854ea4ab0bdc92a52758b0214ca939c7470e82302a938c161028128f63598a3ca4df0e8c8cc526d8c2a1d14442526b874a2b72934c78f1881499e1da8b84a4cb31043c78c26a4c709741c65261893e1a7a8a0c247073a450292fc1a1034a3caa92ec71f0e522fc292dc7b511c1496617b832ca4af023404485a8a49b49345b4515d85920d3c8ae45a38a3a168a92ac2ef1515494e34e8296a4a30bdc1bb524f82ce051a926c78f1701492e07a84a6a493492456d8397170549261d2839f1515491e40e8704a48b021404481da91071a2c3488882a4871c1c38687850d2e0e22920c6e504ae220a91fc0830a3548f60be83769e733ce40d48e44a4770a2c34f523982c60502296c52d110948de3618638a46b091c1bc52338dce1a7a918c251071148be04e90b0a45b05bc047522b91d648a63ed819aa44f10cc26b522587ea104a911c7510dba1e0a910c3b920e521b641f886ca43f102c356872d0a3a471a57fcaff1659487623e885b107a189290dc1e50401486609383a50a76485e8cc887b11d548561f88434a4271ab42be872d0a3a102c299847d10ba21e2838c2370cf12bfe8a38afe8857022c2919071085616442b785712423044c869520f88e2483637384d6a4170e948cc520981161d342cb842b2275481e206884900dd4816399920388be1dc2900c11323ff05940a050838a3a420a8fec5010c1d47ee0ec90a2a3f3090c33951f7848619da8fac2c3058a095411051f3901e1eba8f8c16b025947be08c91ed8606009c0c151eb83ee2b628f4d0d50259479e3d7880f05a1) (q (ReplayFast.packedGroup 6 0xffc984931487ff3f240048fa503fe03fc7e284471f8203c470284431f864c4c7e3846709ba190c984908e83ff00247d293131f8e10fc0ff8fc10882111c7e18fc50dee0ffc2008519217a4c2a200c5b907ff07fc7e080091f4a111c7e286f726263f1c21f86070a3507fe0048fa5001a01040ff8fc508863f0c12090ba83ff4c4c7e3800d087e181c249841b264616a2004c43f001235dc0ff8fc308823f042218fc5092e03e4164800d0826008c1ff912c83ff00246bb93131f8e13bc2ad85611f923bbc20081fe8a1322bc3db41ff801235dc006803b03fd13be16493131f8e003421f93030b491006076931a87d71fcc10841ffa176090c16483e6801300247c9843f03fe3f04975932107e23f0c221931883ff00247c9823d007e0b249898fc7001a11042238fc31f8a42ec0798e05260611047e193131f8e003421f81ff0b490b3608c871a83ff4c4c7e3855b0ac24c1c7e440678c660812004c0091cf6003409840098012098c006843f03fe3e740ef82cd1f82369c2008e050126019c85d808f1f86008c221931c80cf4c4c7e3800d00ce01b421f824307d63eb47e2830925f207e48a980ce88034c4c7e3800d087e013489683eb1f8a110c7e183f1082e19a427743eb8c0e124c2d4866d0a350b3600482c926263f1c006843f0882111c9808fc31f8a181c1668e05098a4c141f590bb07ff090c1f343eb803610dc32b85a8859b00240ff8f9d03be098c033806500ba01b404982cd117207ec090840108121e7c3de80ba83ff4c4c7e3800d087e014411b808f0036369c220844726023f0c7e28fc90c9610e421b8561098a004698d8eee801715840a14009801639ec0048fc1088e3f140798e05012611047e1808504c64c4c7e3800d00ce10fc0ff840901761ef43df87b90fda203c008800f020a22e477783090ac23eb43b785a483ff00247e084471f8a03cc702809304c6019c032805d00da07fc0fd83eb0fd21fb4081879b0f7a0ffc05d41ff801639ec0048fc1088e3f140798e0508823f0c042826326263f1c006806d087e077c7ce864b059a07fc1848fad0ede16a42878676859b111c7e284411f864c4c7e3806700da10fc3f487eb0f86202498782cd09521ba4980930487d7111c7e2826300ce01b40fd87ed0f7a02ec1ff932a801700247e084471f8a03cc0058e04802311047e1806700ca0174036843f0c4610043cd81df1f3a192c33986e90599002e006812d0216043477781b51e8500260428263001a01b421f80110012002c04980951c0a3d0c0798fc508863f0c1f884170c4607ec3f487eb0f9a20a485b93131f8e01ac0368e7b07d64ca4277c43f07e2104c9898fc7001a16e42d443eba6263f1c006806b087e0c247d6876f06e2169418b853f0ac204dc7774337866e0cbc38d40118022098c9898fc7001a01ac033806d087e105c20d802d07e211e47e180bb08861ef47e2882b0a1216a43ae876f1f5a0d8418492fc80230214131806700da188c31883eb08f202ec3de87c10fda21c40fd81dd001e00440ef8f9d0f8a178c2848fc525f21bb427747c5a6263f1c006843f194e4c7c2d08eef0ab24cb21f5c43f08260fc47e183eb088638140798fc487d710fc311841307e23f0c1fa83eb005e00b43188085015a0b249898fc7001a019c65380cb02024c9c777932b03be3e7499686010a1e3f2425893310b4a19dc29f863b085220fc3e280cea663164c3b18145265f0cec38d532d8b4216a42b186530e360cec110532b84c64c4c7e3800d00d6019402e806d087e07ec3f487eb0f3620a40968e7b0242181c2d493298eba1dbc1b08faca64f188c131806d264e07ec3f4800d00ca017421f8413005a0fac096879b020a39ea993c2c9015a032c080808526263f1c0ee800f0022077c7ce931f0c024c9a98fd3131f8e0034035806d087e16842d4853f0eba1dbc329931f1f5a0884413831706bd4c9e0e18fc8a64318d420b531da61a3f12989c4491f8211147e183f108963f1421f930d8926104a3e8c09b018500360068fc708923f042228fc307e210fc3e88412a15f435409747d1801a3f1c2248fc108964c62006c06d087e059c0b9816d1dde3eb473d87d1215e00347e28443088e3f0c7e0908f085e192c31d8f9d063e105c31186351f260c240ef81fd04261fcc3f4400d8c0e00340b98083087e4c3498950c9863e077c109400d82da059c77790af09521f4473d810502e63eb40418089087e43247e184411f824c74209841b25d600bc3118f9306120fac990800d0a963f2430093258b3e4c8e330851a801b212c006931f0c7610a2990cd7700da10fc3f481ff04c6181c7d286f70a354c7e035806500ba1f343cd813703be0c5c98f400d80d601b4005800d03fa1fa442587cd085204dc31d8317063e4c7e1108f9ca63b43247e1844109263f0297fc3f1211e194c20b50c989824322857c7d1087e4c547e290af1f8211047e1843b263a020c97f86070a314bfe28392fea63b05cc04193110a2942be3e893151f8a05b473d81731f5a020c21f931d0a2a1ba437b92eb1f4a3e4c18490aea63b1f4498c9315887e110c2238fc3242a3f023e8c173010610fc2ca87d1262a144c7e28443088e3f0c7e0931787e2104a3e8d3171f821f4498cc4931f894326262931b1f911f463e88467262e3f042cc81671dde01d403e8089087e) (ReplayFast.packedGroup 6 0x418c2569060a8af10842a65409888e0fb42559408a8ab05941998140a8a722dc448858ca8a3104ca0a83f309ad513e04680890b41513624b80c4859b046c166544b81b2363a13cc2790d3d504e2559412a893077c10754478686030aa22c451011d510e21284a925ed510607e943f8c16076aa0ccf5b28323a62a1ec44f098a10d2a1dc17307d150e63748510a79303e49e4543782e203d4a1ac60903b550ce1848360a863131406a542f8c1205c42d4429b88be50b2148c2910d220a6aa16c17127d1191632286db0ced50ae31a86748c9319241105429804a42c2a13c1730ede0dc2a12c64b0441508e22c8416a843114c21c541f81ea1284061541d82e61dbc22f85a4a83703d40615419830a3e8aa0bc0f5216150561f8844d0825504e2218422a823090c047540fa63a050a19fc339067e1c6aa06c4510869502e04c80ed018550262a58422a80f042c0a15405847a42eaa01c24307d1500604d88d4a7ff005400e808ea7fb020c04385a8a7f7116c07e8512882b0fcc20a4641918a22ac32053f988b613042ad8434a7ef1284209520780960fb490353f5848619d29f9c50122e54c8622d81670aba168246ec459264108c611888dca7e300a420953ef812611ec05d42e78d7a0b9a9f6c167255d4fae07690b0a7d300ec07a808e881b11041f68423081a46d6421884c8bbf1b8c3c544cb8bbe46d2156c4cb09a61a7a150c2a1055a1a7a137c0890116192c33b426984d219fc137508d88a6192c84653e78bfe076a9f2c63321ad4f8e0438085082e00bc10253e18aca045c0a153df822643aa9eec16d02594f6e2688434a12b021c84a484f89a24742000c84f116e00042115215889a134490a50a181fe42829ecc039089222da986c455261923264648d25031234c29ebc73704094a8e363870925454f56149829901ee030a9e9c0a121f94f46027805125e94f3e15292ec98df31b465a8cd9061631ba960c30b25814f3601f803b05314f2e30d862125dd31b69e58c73060a31b29e5c307061232e2436c3ed10d94f2624d80c2a78f00e401b8cbc8f67077c3d953c5a78a064c0c48c68a78b31cc0c28c96a78700d401c8c76a7834ebc14953bf82e611442d453bd9952061464d53bb8dd247e29dcc16902614ede1bb93b583324ece3ed883890db151443653b181b222da9d7c61b0c424e629d6c51710254eae01280c2991f324c647830918d14ea607391789a1f117c33a4cad9a1e32b29d3c61b0c424e9611e8204a38f1ab420591c6a747132497b42e785ce1be2657c61b0c3e105a656ccad0be232ba687c5f50bee343a9d0c16b02614e7e30d861d00f201dc339539d84420afa3e0c0f90f8147ce8f982caa73703e428953998476081217acca1193a0c24635412182420bd41875397895a2b529cac61b0c3a4e4e04580890ce54e4622e86f7271f03fc28c47fd88a61ff2436c44b0bca12ac211886d09e143163d7882f21894e36345869105854e2e4278890a713059c2b08144a70f059c2b084510b491ff611b87fca70b0fc420b538388e213722b6c5670ada1c6a997c2350441434e869932f02814e0607b90b0a6ff0bfc12d8388a6fb3254628818b030e31c49838ca2a6f708f431c53799e9e36040c58e86a6ef1b2414c52638302498a9bac16d216d4dce3908624a6e303f407f83e4a6df36947fa82632031492e07e924aa6db383c77c81c11f91238e38c88e2a6d71a7412d825d20d14da60eb81d926cf19ac9afc66d011d12ee2c9874d26be143c28690a30ee21c2c32b84bb0add4d7e34a868f0c1e1be40eb935ea6cb08ec10453638e660eb29b0c74f068d4d7e33582e8919f1854467535d8e6644d29adc16302854d663a98786a6af04d477c535582ca051a471c5b708ee238a9a9c5230add4d4621987570add4d3e3a792a8a69b1b0c14b534b81360e329a4c3ab21d94d1e23884d6a68b1eec40453438dae44329a0c5930ee14a563a79294a67f175c859533d890a4cee42f88a4a67308f4104533788b2106a99ac34f0af61dc2999c24706e94cc62e6856ea65b19b4038808ea657144428d80f309c14ca628c865708754c9e08a81172645461e07e9186a6471da43b1871a827700ac012813b2371435686a9306a63f0c240fc43f7887210d41fb92cca63b045c08a871aa637026407690b101864bdc24ec4670dce127298cc6e1057d4c56015816304320502005c16700154c4e0828128a61f1a2c34a84a6a4f719cc93d8678a6171294248869ea6130bfc12d838ea60f05a4096530582ca08d419a8370a60300cc07287a2a5fb190c2698436a5f3191c2af8438a2a705bc077912ca11f117428d8da78de61bc434f48b98ede0ffc41fc6b70ce9137e30386f889b3136426f47e98096011c79a47cd8dba1e2a1f5c3eb0fd11f1607f851a8f83126c28d47bf8dca0aa43c447b988a610ea277c4ef0b12161452344ef949e15f452b449d8d924a2a245c1710b4d100604680850a310ffe3b7867686971a3c34e82928687122c24e869e83ff0d2c3898342801b05640828549026d002621f80091f4a07fc07f8fc50886111c7e18fc107e2104c0048fa503fe03fc7e280f11c0a110c7e193131f8e00342fd83fe801b00247d281ff01fe3f142218fc326263f1c006843f0802156c2d0440180123e940ff80ff1f8a03c470284431f864c4c7e383ff9f92)))) (q (q (ReplayFast.packedGroup 6 0x60aa8fc1b11c3954761fa84590825430635d90c0aa371f6c0ce426b81721ad4135551988c61212a8bce9b1eba062c6c855158b023052a89c6b51141544677b81c31c19543e7018eed03863efaa86c11328a9542e2558ad4a91f542ca478f24aa1706b40d48e34a95b52b47d98eeb03863802a56d4ad1e3206c46ec55099c923a0c0e18dc0aa0f35fc68b81c31a7d54160c68f3eaa07068478855018362375aa7fc257071953f69b588e3071d128e38885b6891f123c251869ea9f71d342b951c3a2aa21748e154f9813e030aa7bc7b5113d53d607b80c8a9e7534ca6a8412a9e300b409754ef857e4e2c15e54ed82ce050a958c21f263140ce3ac92b0a05b40cc78b854b2059086e10d933903d553ae14b940b057953a614b940b2519539ea0a845326f553962c08ac0a9c703548fa54e18c361a7c238846b08ee11d4a6e841329bf08c431c54dd857e44f416354dba1a253668758578a9af1cdc35f94d521694dee9bd8676a9ab1164a694641a6d6238c1c845558e8e185421086410ff60c9c4438554a9a718e49bd8200a9a3026c06354cf8486114c33c54cd85ca532e35e86f8a993087ca5d834d068a00b4a63c1650285474e2ea91d2a98b1aac3938626a9871b642e784dca9831ae445687070efd52fe3a48784a97b093435e869ea977419c9bbc4530869431e35e8471218d4bbe364937725de0a5aa5cc0b9074236029a5c0c7013a4d2aa5bc6c704a244da8b4c50d22d152d6178839724794cce1788395266552ce397883722aa189aa4ec2412939190630a8640a65b19ac996532588be4c92903c441240d000602580008a9f1d1c2a743f980a60fe2344c6a70d1123d601f88f4827701f409d52b38e8e4aca8eec08b23b9457e027915e8c8b08dc32253ef81be4fba960c2252581454e1219152a63f08b498f48b988be22e21ffc24307fd4bfe22c92fea4f30ea493c442b8b9e10aa934c79124d152c622b85a4a85708f4a15548988a6522278ec23d1e394be622992f88aaf11742ab4067847a019aa03c161280d4c863009320a84f090ca135425846e50929fbc45727ed4fee30693faa6e71a8c9b952fd88a64bf2467c6d3119d4b3e3ac92cea57b08e495e52e581be4b92971c0eb25c528f63528a3c91831d3c46053eb81324faaa57c169216d4e162269384995f115c65747cd8ea21f3286cc44d21b13f3601f8fcca95b06a40d68e2aa51f0b6494754ab8e9243faa54c7590c9d529e22f85a8a29b08fc8a654a584720802a51c2410cf1528622580eb0f45527e07c80c8a93b0ba433b542b88b250aaa4ac6e725ed4e2e37391d0884715142f284232716162a211c5450956108aa45c04702a61ec20fdc1df03f5029612c82b9014952263258436a72303cc26491d0a6531a3c26e52eb88b24baa78ec63504090a6e07b945c83d30a6c0f48f1d088e3c842248f232652183477686011e4a03cca47429b83d23c742238f2108923c8c994860d1dda1804792829b1dae1104a448f1ea6534ca414d8ed703d23c742248f2308823c7c2238f21087e16a42cf808302e2156ca458eeca65307a478e84411e3e112479184471e4210fca4a939101061664994539183d23c742248f23292a1dbc2238f2127220fa4a4dc0fd03b552560f48f1d08823c7c2238f21098213147928ddb292a06c4776549981f2126c3e8549583d23c742238f2101fa1124791918782e2076a24ac171230d0a6e0f48f1d08923c8c641829b1ca21254a4a87690ec64352a4ac43f03d23c742248f23053639440b694950b5112560f48f1d08823c7c2248f23053639440b68495007a42ec1209402a92b07a478e84491e46111c3038f20a91b1ba428a429b83d23c742248f23088e3c84303829a892b07a478e8447291a3c8214dc49503d23c742248f2302e2110478f8053292a0a6ca4bc18b1a9152560f48f1d08923c8c2238f21087e062c6a485a90cda1f0224ac1851dd907a60f48f1f08863c842228f230c0e1252a48c68b0d2e0a4aa47c1b11bb50fce1f98412892b07a478f84431e4210fca4784950c5a106aa47c43f291e106c3189490a9271d342bc54918efe1702a47c1e91e3e110c2498f20a89b03e4a2650a184824282a46c0fd01e63bb40d18dda815302a4053869ea9173c94a44c1b11bb613148e852fb81fa146a0f4d48703d14be632184c3086d155e37b90b483d3505421f83f127ee0fc421f8f2108963c8c97d92f9291601046a4848d093e4e14a4681e925fe50bca448eec83d3112c791843f25f2014c64185570ab61c6c792948f1dda06c46ed81e9059a069c76b548f9ca23bf4a1786090ede198433491611e1e3c2418485eb0dda2b1a0f4c05325fa1a7c0f480a3006152362258f23190605b48f4548b87e22372a44c18703223b5c72893751e461124222844b1e3a3c7c790948787e24c32a42c4c9290703cc28954818db2119ca3fc6bb0d3d51f6834947b82fe00c28afc16322bd51e63a988aca8ef1aec23382a1235511f6231847ca4b7482c177925aa8eb1c2c3888770858b15c43a688cb0add0af61628697057951ce30a86cf116951c612682d5271a0a5aa2dc74f28b551be1de83469c8b39142a48e40a8db1b9c26d546b85f20edc918546985f20edca2d54678d461892a32c0ef23a1518e16f9106a8c31c341a3545f81ea517604d90b0a8b70d9c1a354599c8a) (ReplayFast.packedGroup 6 0xd2c58d95fd2c0630b2b02d40b0529580e17b872324ca0e7c0be8377107623b495a919914c61ac43558bab183211ac30d94bcac0311ac2e055ff873e23baafecb6d2bfa2d9c5b7958d16ba14742c0878d16d2447c2e185dd168e515e3699456abfb2a345b755f3857a08dc8fa55eb88ba144a932c75d0f1a4992aebc5dd239d573e85682be99f71b6437c4bfd8eba167c30a8cfb0b022ff2a89c2f114f54aee8f1812f06020e2a94ec775048e118ca8950f18eae10cc9a893df0af12fee542888315992b1617288fa8bbf05a40ed434ba53a573c1a58ac511061d545ae851d0b020efc2ef8787151a1e145a385c325762d9a562cb6f28d6575a1a5d29d17f6184c391877506960ecc1df8c05159a52d428e873f05e2426a1a5c34b17f6188c37495cf0eba2b141788127072e57f48784ac5a53a2ae4566851d0b021d542ef8787151a1e1455085c3158a4aee3669456a53b2fec31195cf253a562c5b78acd26924aeca3583ab024e096c8f195e714c54a761a58bfb2b9e562c5668127072e0bc4878c7230b7a2eac9b9840b2bd52feeae7875d253a51ac1d790f116ca57cc2cf8bfb0b0230641df87550f0e2b0c2d7839702fa3dd2af9d0f11832562e3ad83bf2b1543c694e90f12b9d568604d941aaacf0bc4189529dab9e559cad0929d16c9578e1d59220ab43573cad092972baf1d742cf95cf159a2dbc5318c05024e0e8495d83ab0b02478c75955a18d7e1cdc30d95e10b7a5682ab3d567252e3062ab3d5d70726573c35f87370eea0dcc39195f32b424a5c5318acd17563014123812705e214742c0873f0a6e57748ac88730766559aad0c61b0eb6148c38d82fb29e611d4a9095a1159a049caf155fd877e57ee546866eabf3049c17895f783ee4a6c4518312abeb28ac8538b38abe716f4ae755eb914a229c43d881d2bd54eb6178824703ee0dec9d68312abe30b7c47d55efa2aa432aaf3c20718af07dc1d08e868697315cae787232bce188cad9834b075e298c2de959e8697188c2de8bab2b3e0d2c53155ed85be4452af5c53d0ebe0c3aaf4d3b30339577605c87230a6e21e443e887b10021f7446c826b033e0b240e783e7069e1d8262bd5cf2bba0ebc1d58c572bcf4a5c6134c57ab9e1d74ad986b918322dbc56687370eea049c17885bd2bc6167c602858118ae579639f915898af298c5d580b90c2a315c61086d52b4d578e5318bab0172186c5b7875b0a461c6c17e82fb025e53cc01480c7030605f469255e18a464202aeed5dd2b9d577e0548182a2b31c8c28e85810f6a4562aeed0a5183256cc60b55db90a220b2aecc6af29674ccc0fb94b2abaf4294ae755d586f6574e28b889eab9f573c94b8c2caba306c471655cf877a573c94b8b6f0f1a51ac531875d24ca0e9c5668127256a23ac3ed89cb139e095c96986db02ee06040bf819d21fa02e48608baaab9f1e343ae92972b9e499284eccfb2139573e1cf817d0e460b7c36d8acd05e2049cae7837b048a19fc34182bf2562482c1058c2111d21cf4457863eab9f20d441c88170fb60c3c0cc834f039e0f9aae6c39d2b464782aa6c5372a9a0c3aae5c2df0579572634b8296ab83049cae055c78d7a0a52ae2c2190689570e38c953908ea16daae0c8e710ee14daadfc1b3033156f635e8296ab770b5414b92f7251954ee30a953aa77f15cc9df8578a18b08bc86255b9849a0b5495855b7a9aa19daadac0ef01a956ce3aa83bf115956a6ad48a96ab63435c160553985f654e2ad7d2f7058156b634e847508ee4f3401855ab8d2a5682ad4cac709ce2a82ad3d49f29ea1be2ad2c5db2685568e89f88bcaafb0bdc959851d2afa2202ad0c5230bb616daacfcbab1832429c56645df8bba177aabbc17720f54cf63818374a5133e9478581a91c390d2e356840b0d721b6c16c9577049a11841a5829703da02b499e9288ab3b034415e557d8eea41dcabe559b8c361cdc95455998db6430a892c6db2249565e04980d9017552f636d94bcab2b114c2b855938e1615e2a3bd47711f556460c0817f21f9563e39b8638ab1b1d4cac5c5db0f0d562637290c2ab0f177484f55858e121dfaac1d3ad296956062ed910caaff0e0c34f557d8e022312abdc4fb08ce129aabcc1971aad54b6a53845f2a5955de36392a3251555d622b841aa127424c23e55738e6e1afc31c5571808200fc31c51c18e46102c8e09372aa531474a94556fa9ba086488052938c2a4a4aab6c81d11d955ae04f80c6aad3021433a55678a2e1c02ab2c6990e3523be17b872911dd558e39487730a3a54aa380c6850e020dd2477c51d11dd55862c9955f8e9a4ba2a69c73529a55576205847caab7049c49e55598dce1372477c74711dd555e02880530c9d555634e8294aaa71b3c39e863eaaa300d401c853aaa571854a95554f81064eaa3d0c7f70f414626016802f2311553643d881aaa97139c23e5549859a060aaa3c4af1c35551645788ceaa871abc31245338a66550643d87faaa7f148c38d553d8b9a4d4aa9dc6d3116954e617e8030aa6f05dc1bd52758a3a49d2a9ac6e708e21a7a9b9c40b26e554ce10f8344aa631d6410f8348a99f533c833552f811654b60448678a9d30934a7594e921be0a4aa95c743110954a62c08536aa4f17441e4552588ae104aa91c68f0d3a0a62832c03f00760a421e4c6e507924192a90c029005a)) (q (ReplayFast.packedGroup 6 0x1e3c2dc834a957f58ecb1e830f0b7a472455f83b502fa0754b19563dac6a58ee2de8ae2ac671474b1981350b8e22243f381caaafb0ed439187412af945063599140ac730e5453956278116589ab1bc6d7299958d62e891ceac67171c2a75631876a0df2ab8c6bf2ae158be05c8a44ac5b05f4b1293b3a76641aa3d5c7ab20e958ae0418512a5e30ebc9785629a25250baab6d56d1625424e2319092ac4f020c28a562585ee0ed491e50d18ea61c6c2bc90d102ce588e98e8140a68717549a155fd8eae57f25edc58517b5588636c84daa68b4d14165561f8c3a1b8486152858db24a12b0ec4710b9e16dab0dc72105ee0d4c0fb9333072a23bc41a5619a54e41d2450c775048e1aa445052f1a26a1c242de92f1297922e612188b8a5e31af4172869d0d2a11dc14b92f129994bce35e92f2ac2f0e6c1cb8a0ca5e70b94148949125e558561268292a5e70a4c97994ccac271b9c9465611849a1b6c16c82beac1f141cad5560d8d3a0b02b05c25f07610fae0ef83eb03f9580e2dd8aacabfb10cc2bc55fb89fe57b2ac1d58329ab1c8c17b94d4abeb56dc1f455dd849a0b02914d229107156de042808306e156ae35d95ec84e309c4140869eab3f1adcaf65569849a419435e86db2bda0a4c8b3823d22d154a61f482a307c5544e16f83e88a67184c2058532a69b09449a654e98eae15ca294c17d03390d2e29483c1061e0d2c58d52ad86a64ab2a70d5ab2b012c4e3918b12861f14a41dc852907661c8c1e08b6f05ee0c3c56652818c3a4a02187c353072e049cac1830ea9af145ca5a4b65abea2d92a6ac353296f049c1cb830ea8f314744425373872e2b2a962c2f706f9470600f92c48947177423884a32b0d45061ce9141183744fc8cc4afd8c2a3082477c817061914a61a5852911de2bf458c888316352c5605c8d3095fb23bc294834b18361e3458a9479161214742c0947916122bf488e4c1b869623bc58d4a7b8e4654a2477c529238223bc4418a7b15960d4c39182ef0726049c187881d11b61d04ac68c030b021d8253dc8ef14f61f34294911d0ee61d043c6958d183529ee47785dd0bb61dcc29487410eba095c3729373154e1c4c1c8878d14f6306e56382ef183529ee12b8a7b05be0b0c8e880872ad14dce54688eea2871b948a152c580ea04b28e0c52917e223be29488ef075652dc29488ef07561d74910870d226a46fcacf873707564dfc35f94d504ae4414a7086e129ae1914adb808529dd2c4e1a982ef074a4b0a579c42d07f523be477852914f649946164ab9860205fc1c54a7b84ae186c35b82df0db6449416184bf0df123be3918c2d18322b34355835305de0e94093854d8a9a482a44ec16f03b5153696288e68a5322741a588ef16362a34589873d0a9a5634584851d0b0214a439b90a5254a16f41c98a1915e6577453d4529913a0d2c4778b1b2b1a2c2428e8529162a2a34589873d0c2a15343ba87231622544c3da889f26e616f4579489d91de15348e08737113a4294ac68393254a0bdc3918ab906a6049c18788130a2e0ed4a5a4ab985ee1d041da8ab89837306c5ff94e9158d227647791c10e6e1d042a6889d180a14742c090a5254a16f41c98a63159a2eacaeec247024e577244ec8ef238214a461387370a9a0bdc39190a5254a16f41c98a63159a2eac1238353024e0c3c40c881310ba145c87c960b113953a6093861522b147063ae8529238257ec60c51c191de16f4a7495fd23822a343ae85290cdd47066028bab0a3a16048e054e9abfa153417b88ef06961c8cac68c190d4653a42de8bab26e6227c452851710be580c5318247073643e41bd960baaee2f22b01c6c7213953a61c983af14c653a456655fd8a521d74afd8c26a503148c94054e9824e57da84ec2d529d12fee35795f68a531d741a588ef2c122fecafe96030e6e1ae436d960b0cc614a4a70825529e52ae63ae859f0eea1c8c55c8a090a3a1604123909cac171cdc35c82df0db61be4af98663097e5214a7085b704aa5484a79560391de1d745fd9602ac130ebc17283e507c205bcb03c24306e1580e35c82df0db61be422e867527ea49141f34bfb869623bc5468b1b0e821534391875d17f6301428e85bd0ca22eac17b87751832580630987b5113e432aacfd59f14c557f62de88eeaa9b00ac0c14bfb8d720b7c36a86f90cb62fec35c86590daa0b7c37c90f10b7a144a5fdc08301fa0dc41f3454d96de2a345b38bfb16d247245ae91cf0b02147436785c30a9a10842ee8b4697f723bc5b7834b15d21c8ca60947907262d745fd851d0b020d4c17781272a99234e4698760a3371c1c89a50f18a461764878907a91df23bcafe834b2c02466c1da8b19161214742c096030f1a2c52b01d11f15fb2a342e185dd1626515c57e45558da615528cdc34b163658046168c0524ca147417b87410eea1c8cb038c212a56239cb01861b073e466c60c56078eea1874b0188e7110a184c3288c18ac070e7c95a919914c61ac4acc8baaac0356341a583b51635307e98e814897fb148c5e3d6010b6d23be1a5875d2bfa580cac6859f11de2c6458485810f1a2c5488f85af02fa3dfa477d58d151a2ff43ba87230e820bdc4778c03183e147446288ab239e17744678bc691df0bdcac687230f1a0e7c4778bff115a1c3c0be8377107623b495a919914a61ac4ac48b9aac07) (q (ReplayFast.packedGroup 6 0x10f45b59533167a2f9245dc74311755596ab285b6aa6710f4a998b6a8cfb0874a5444878b86473a23fc4870cfa11fab33c61d0c3619d2b32c8e922aa4a6ab31c5111a6d4afe6158ac9107210f45b592bf2969594621e8b6b05e22b22a99d5331855568eb2b8ac8a57f10f4a998b6aa29309348a4443d887a4ae4615522b85fe096c1c850ef813e0302611cd9b030e3eb221ec3b908791556915926e887b30ac21e85af223910f6ac68c010dca095c61185552b46297c56483a1257e2c5c88c81351e3610f416182bf27d608c487752bf910630a412b92bf079217745e250ef98021554ad18a5f162e446409a8d4b1e1630761318efe887b563460086e504ae06042aa82db151a594494b8c1d178a537458b91190842088409a8f27005e10f245dc6d321dd15565648c2b0aaa575c5e245558766095c2aa88ad117644722aac3b32cc630a412b8c23257e2c5c177872b0ee62a9c3a98751180230742e585550a3a2f9295fd5a314be0be489892bf256a2f9295fc6d111d222bcb32820b2b1a087c60092bf183959963aa958d11bd598e4418c2aacb31cc40938312a5b704bc8f192daacaf1ac490551498dca4522ad1c3a92b45594625186e30bba0dfc3c45643824e39e2ad1cc2b077648c43898251071a16bc8e55533876a4a5c58b54d9a5ae30ac2be8c1296fb184c5be41f984560b2c40587ed0f62001c0fc54c383aa17e2947c6bd251d4e1e596830f1709236e5c588db16654cc636c84d6a5af16241a552cf885a135a959c70b0e0e4cc2913c4712985484e0ea819ea0cf15f496b50338bfe16da608d5fd0866489c967813f22212dfe2978eaa96fb102c35684e521251fbe3f7882c96f71c2c38394d90add2de60c0947c96e315f46084b67826a1f7a5afc0ff0a292d560be837a9697432c8bb9198967b4ad40be95a295db1b6c8604a89878222b2516c70d0e0e54ca468d033270e419a43ec5ff29f91cfe01a80390a79154635d91248a9f2c8c1878b76883721f45be841b16f21e34b2c44dd8116050a20dc87d16fa106c5b884dd16ce1e3c2a744dd89ba106c5b88b5510fa2df4394855116be2dfc3308b7b0e7e1604ad98aed256621bc468876106a62a2226ed64316ce13745af8551a6862dfa2a7c66116f51376b218b670b86106c5b8853f0b962dfc26e8b4a883721f45be8b552cae2dec3c78b6716fe4d0cad986d716be2bb428e873f0b0204d420d94cd145a2cf42a785510b86172c20e934716952cf643e8b7d16aa22043d292b48837595c5bd8b5510fa2df45bf878f16ce4d0c5af85810c46181c2fe84ff0a0e14345a58b3d0836172c205905c9a0f216c41e90ca90fb16f459e887d16e2341c5bd873316aa4a94b288a88a2b3139423192129a0f2d5459e887d16e2102c30985bb16ce1d742c4879316f22dfc36b95b31512560499b8aed024e2d7c2cf8d070e8e0bbc8ac487d967a16ec5b38b550d7e1cdcb2b8b7b0b121e4c5bc8b7f10fa1b5c28e958116bd590e2e485c71696590c5af566181424762b2fc451087159760508182acb70b94ade565996f6595e4198b7ea8231174a08487d95121cc4093853710fa1f743bf92a5072628b405c96570bee067ab2bc0b90d6a429c398812716e214dc965c87910ba2004243848307fa1a1c9655655a12a58f2b29c3670e9e1dc2b28d0a71459593e1d79134ac9b0954a9a564389962dfa3dfc45d23f1137632886b70db213fc8c987bf09b2137423794208f6708943d9563f8b621c6ab19c27d046158560a381410e9a4c72b02c76d0ab21c6ab00c283053556e6180839084d30b24134509781721ad484b4423888a108a477d26f074607dc47788e6a467095c91955838db6093416c9605058155f62a1876087d708941f554c389fe530a09dc075027555ee1de95b8aac31734ab054d58d7655ea865c72d21954a6e357929aa2a701348a943ff88be0ffa978c1e52731496e395925aa30b0b54b0a4abf810a19e2505c6af253607dc8c2430f957e0c3c3c78a0a957f0c3c1cf87232c66593255dc40b2bda138c23e933b219528368e785d12c850c3e18788db157e28342e885c0941b473c46d4a0bac6a0d2a187c8db0b760c3c50686d72b02282c8528393075e4bc4ac18abaa5e3560cabe8a069417236c2dd8a0d0dae56041878a0b2b060e6c55dd62d25e1282e46d85bb061e283436b8abf266e1d74ac0859f0e820bdc50595830b124bc4abe8abb140e102c1d7903ca5e32afcabe8a9494171ae436b95810b761dd41c98397226a1c1cac3963f14162804b008a06941b236c2dd830f141a53543a992f0a9ab0e6cb1694d4ac031474b0054d58f262afcabe8b9e941b16ec187879325e21c1c952958314194bc685488dbaca2593c18785892ca64bc4b23964d2c5a4bc4391874114260d4ca6a881d11b61d82b29c30f0b121e4c55f8bb52ca65954b168a6eacab2afc5da8723254a2b7439b812729aa30c440d840b10f614f2b29c39715b959462dd964fab062b8ab26cabf2b062a6aabec5c72af958ce3589632ac971ac41cf9633a33258cc47056498c26426cb125647872e0e6c509564584460842b21c6d721520f0416f95ed0ea257ccb20c45d290958fe17294cd08ba4e6c4618297049e019ab00c7232c0158f622d8512ac771e1c3c487070d161dfa55fd583157d58ce28b9624ab070ed4ac14abf957e) (ReplayFast.packedGroup 6 0x2edc1878b4299771c249018cbb226a49a4121836721025112934d20319761c24346870f0d26501416f86f924d2420494a91af09be0ef4a4d83e6a4d31c3c38b823724d1578e0ea85bb14c5575e22f959a9e773cec634c191030e31a2ad1c2432101566e1209666997732ec12192030d1a0d9c84095eca88b1a4c34683d70df14f468b6944515c545b68b6918387460e745484505810e14140614c9fa306248264ecc4d193e098c64e4c5b98fa316c0d48c8c9e773cec6354cbba4060b7c1de959b27a2480c3878717068e0d140b186930c361a3430e86f908ba03f411b932d0ce931d665d8cdb061231d2acdd58524055646349868d0df156161de914aaa67187430f8561087145f61d1917caa571c3c38b834705464bd2a8dd44514e60e5465c54db83aa30b2a3cc68d2b095156a4c9564a88b30d40fb8a72a80b1c3c38b946ea7a71e345fb454199de33cc3b985e3194a03a40ae919928a6239c2a0952aa77f186c30e9389810e0214339534189da298a994c66f0e1e49ce3849272a57f1c3c38b82a9054a0d1294fc1f714dd4a4630e861b0cde1c3c38483e924e71dc422f9194a4070ef430e861b0cde0d9c3878717240549c608993d2a4d30ef41a25203a4060d12932c0ef0585480e387861b0c3a1c2433782372405496622f8672a407480c33952358dbe10cca545229877a0f9a904d3fd22d7116c28c4c01980207228a7c34b17cd424694f8bf296f32de4490508793e227dc3c789caa1031174b33507f95c2049c5fb4c4195c6049c5fc4c3f95c61e3457043ff8cee0ffc615c45d0c1d30a66158c29039130ae60092650f26310a614d269188930061a58be8979b116c8b485a8978b116c8a74b7b8d164ca25bcc07d00f600f401f8081127a454483f89b6947b28f48e78978932f1d4c2918996865711c419546e38dc6119c2704a3d8bf601d403c85a9106625e244dc89b0bf11b7636e87512aad1ea601f94048e3b11449c48561005a10d2243c487179a1c743d48c43181e171c61447a99886279c4f585230b8628f439987a905f24d3c5bc8c00947b28f42918b7b2b362f125bcc61f0c421a645bc4bc5978a30c2614c5bb184d2f165f98add0b7a2ed4853946b14dd2dee1968a3d13d6279c29185c315fe1ea4386873715ba2fcc618812706a60eac2de94fd176a05fc8f190a708162dec537941524623a8c2dd9455277d1ea651e89e713d6148c2e185bb184e17245e8907b02fe060487e87a90e3528f638995e28e3b2f34243871c932f013c0298578932b265c4ca80308f530bfc8438c368e3b1dcc2e189eb13ce1c7460785c70b96309c5e88bf30a3a2b743d4936b29fa58742dc9131075214ac51e8aff029204bc3a38135024e319c92d47a98e3a303c2e38add17e614743948c2702ee478c1d281270f5251ac5378bc511d61f6c0ce80b9162716e45da47a9874a1dcc57f91190e8e04d47288c67075216e451e925a8e3b49ac6148c270b922f4483d817f13d6279c0c090fd0b8605dc0ea871d21e22bfc5f9872915ba0bbc09381990fae1f7440b88ed16264b0c18991e123321ea41a781ed14de1a8490491dd04a20ea48c782928e3b148ca35908124d629bc38e8bc515ba23ac3ed8199024e2fca614c9e713d6170c2dc8bb518522b741d2965717e623ac09387db18562bfc1db946b0c8229bc0bb92aa98572b74b2b88e7102e23a48aa8b130f521cd48658c309853279c4f585c3185630a261bc71329b530ae29183b7210256443204c298b722ed457f8bf30e522b741d2965705de239c40b8b1325861ea41a78c0b8e9a4d02600c5230e9a55925e6c48717092ece39486b116952e0616a829496d71d6c17d871a96cf030c06486bd013d2ca618f821294d7042c93848bb80a65112411c0ef0fc756dc1ef432d98821f8c196911717011f8e19681ef17011ea65b585c70b92310460584cb17990cb61968c408d070e6c05c9229180114ce11793a889731cb4299437d85ee2d9a1b5c22f22d50cb6aeb86e52b02302c94b8b2905ee0ed45e6836b04160cb441188af1176451c61b436b979a0dac065817d16d61b94ac08c0b0b8e4a5c594813524e60bdc1da83c1151a0b1c61b824508420df441a88390f521f942a985f503950dae5e68b6b0dca560460585c7252e2ca409a83b518521a0c343824714d605f40e687e310ce0dac25c8bb30842587c61b4c2996d61b94ac08c0b0b8e4a5c59487df826a0bdc1da817d0fbd30061cd92348baf175c8e74b6b96d607225f2d29124152f1635983a723312ea616a83b096d716ec61f85b917661ac492e8b6b17020e7c8cc88e10a2e5894594952718812dae0f791cf18812c5eb2b81270172546c4754ac98baa1e1a52fc3b524b11a160c88d9e887b068c71e432b8dc61382164c2f1024e57a41bd41c9aa6630acb348685087a2dac0be966b106a208441b88010dca4afc3f292972b022c5c60082f70e8e04d4196832b04160d3c16481cb0392170c2e580cb24462f149c1847109464244a90844f08710b26ad18c29039e0f048a483e714be0b242de826b17511a16b3588350dca10f45b587750d0a594494b9581162e30045648be50e8e1cc4a3c566b887a2dac94b9625162d59a621e8b6b072e2b22ad1d5a3162e4a5c61555a3887a2dac1cf9625107623b4b348a5f1856568cac4870f2151568ead18ba8acd3))))) (q (q (q (ReplayFast.packedGroup 6 0x1e3459641618c3618740b0819b05be19ba0cdc161041a0b7c0bcc70f0c36187493941618d361a4c65d893f197620441dc817903360ec40b0417982c205e412583ef0d361a3414a940b25ee2b1456e87910b722b321f7c39319761a4c34d861b0c3a07b485682bf07722a4456994c52ba65892125c17903362b8a0bdcc7f036a31720bcccbb0d261a6c49f81610336282c42b87c907261a6c308861b0d1a18741dc8b8b083625dc4b98b7707621dcc39587450d56097c0bd81792332496c47488e122aa189c31281ed03e20fbc14a879f0026502c97b824b08f223ec254846528e62e12505ccbb1021215e34d869322ce083465d8857213224fc6278c99056a282a627c03d0c42187c050810d0061215e42b8cbb0d261a6c49fc3230581215e3e493a703360584106869b0d1a31d4647837f07622e041e7940b0b720bd40ea8b6e8f931a6c349819b02c20e4c1068cbb0c361a341b987c9076220441e793a706462e04160940b25ee2b149ca813105ea536c395817d24a220ec476919910571a943558c3090231a4c34d8c4e8f9332ec1b9819b02c20ec4349869b0d1a4e9c1918b81058216e4a0547978c361874337419b905608340b08cdb079e328430d92a30c42081c0cd83cd07560bbc30e87c90eba19bc1068cb5199e08ac07387770dd20b44408885703aa1e5a0cdc20d1056336c0b083ab033520ae49f882b041a32ec38786930d36186c30e8c53240a0c8c15f82df2329314e1068cbb0d261a6c57089e3189f0c8c15f493f8c424a8c30d82071056083465d8c752132321418f8323199120ae0b083ab02c2066c17783530f930e4c1e683cf0c424a8c30d8207041a32ec38786930d361c2419182c127d61f2453887712432578c17a47c98c3632743e48b770e5e1abc0fb95f70322313a3e4c61b2bb207542dd8c18864718743108c6c83370584951839319761a4c34d861d0c422a4450982f7048e0f341e78375107205f43ed87c9015a4fac0cd82c103aa0884566808506451f269518a130c42186c1038c9d03aa1efe2dd8acc82c31c243468c7d19c21dfc3df8c89190632ec6488cd302c2039c06e80e3194a3184629816325a24bdc0a0811320f505861068cd902c232246418c9119a608bc5718a910e1e1c243e4880b05a21ba43768c3f0f224a4467787710c1a2b323e4c20d19b23244669822f197629ac6398157127e24ec41587c90f620d8421f875d061e599c094808902060502648c20d07aa0b7c9484c89841a336465d861d0c420c7c6638c6d846e08820b0c20d197618743108161198e088415a90ad011231846378c6d190606d485b8c9698db042c0a04161841a336465d861b0c420c7c6418c89028202240b0820518d932261068cd902164e9c6364c7d8e2e51e49108c6598ca2b8c1cf8a9098cb0e941cb8b8a988f45b45c5963915c5282e6488c7d063e324a4f1ccdb0ebe566c22f8cfc91e333643af959b08be33ca46dc8db17f11efe38b92208f67022c04683708f2b2fe49e98bf2864b1a4c34d83d706491a8e30e8621265d15062a49452864716fc064420d8c3a32ec310824304421a4c34d820d06460c961e582be8647083493493a70c36187419291f908ba282c34d868d0e121dfc14983230a82334c6778cb90dda150e618929f15b9150630d93d122da330465986ed18850c8e34d871707120e3c1e991a6841b0c949cf93bf04864e548969269274e4f1c30d861d23f2114c22e843f14161dbc3ae8cbb0c4208841a7869b0e2e1a3438483d107ba0f5c1c4877f0a8608346588cc705aa4f42106c7090d1a1dfc38b869b071232ec30d861d009208345918b2716662a0457786a30e4e0bc41cc8cb919d608942a0420d8e121a343bf861b0c3a1e546178c3515a60834352872b06451e56384868d0efe1e54397872715c51e5635187090d1a1dfc3ca820d06451e5630e8c3d15ae0bbc47782d514d10c8e02487090d1a1dfc38b869b07121b3c3a28795064618f46858d0d197e32ac67588ab02ba03a48c187a524161eca3cac61b15c62e2c16a951a86471c5c34d838906460b548b643238092338419185408a871c24346877f1976186c30e8c3b13d230c45968add24aa310c5c2872f07321aac6638ceb041a1502192ca0b0bc649a43b7875d0c3a32ec310824304421a3438486e9195a1efc192836f05d65114a02432599761c3c34986990e2a186c30e804f009a014c47b895913ae278c26d8575133e271c2108c471a1633346328d0d1912112c10680df0a86522c19288f10e4e1e52656ca0b0d261a3493486f90a1e187465d86210486088434d870922ce0afc1b783cb2809282e50583b30c3632b460c869b0d1a0f441e583b9274e2b345b782932bb2298a505c6930d36187465d86210486088415f8cad1636186c60c834f0e2e1a3438483d705aa2b343bf838914c60bbc3978c2d22da282a3dfc61b0c3a1efa656d2690ede187465d862104860884349869b0c361a34384836f19860f441e583d322ce0b043bf8cad01e6117499691f89987187465d862104860884349869b0c360afc66187bf85be1efaa02c77f26594586121870f0c36187438491f922c25642661d269274e1dbc34d87170c361a343848cad07b20f743bf8389052650149e88cc10be2330aa02ccf30be233ba934c61d0c36090c65d867501160dc2901caf91732) (ReplayFast.packedGroup 6 0xf3c3c2479f87a60b0a351c6930c361a3430e866f2b361be2198c163255d047e07e9186801b003463b90990d46326c08f8331195217fc68481b9190d1a8e1988ca9001a52bc63b424b809a49f208fc00d18ee0cc46548169023e16bc64d81db01ea03bc1258c63036a321a313c0f503b50cc60068c7721320cc22abc49b0b810cc6643800d18ee06840d48c9b0662318a285c3cb0f090fbe08590fc86bf0b949f5435d8936527a198c04d189d047e0068c77023e32a419894af19350cc638787150e2e1c240bb9564849705a401e804f021646dc107c0ef03b5047e684811f034e326a106c58b25ae163208fc00d18ee00f40d681b1190e318c0279270801b047c006820d07ce047c654819319ce4ef41ae8c55115216bc089824a823f0cc41ae8c5501ea08340068cdd023e1c3c30d86210e1249140ed820f02c605c46658c8725ea34143b88205063e1d7c1af435d8322065c6548ce7079e0034106819119520d743d29245041f1a4c34d861d0c42088410783bd24c90d760c88ca90663083466a800d19ba1c3c349868d0e12182c3048d031a0a1dc437c86ed0ebe0cb2107c70f0e2e076c0b1946e841b083462a8191032e142c654420d801a337430e862101ee0d741078ccb054608cc110833119ee54ac1f781631a0608340ed435d99524ef40c9960119cd0cc6198800d19ba4f2c65e83090d46055c01a861d0c4201441198221062e54ac2ab88b7105a0d722abc0f700761c3c30e8709087e189c0478d03235e155a198c049008a0cc2351c00d19ba08bc1168cd5279632f21f7c00d19ba03ac06f83ee86630cc46314627887e112c221879f1a090fbe66a8c63041e0cc61528cca849734240d68c86801b00341258ca8801b003407e83d319ee2274106c70f0d261814106424b849600340c8949918a9092e64d824b03163152125cc9b04960634313424b9952326c12581a318c5092e6548c9b001a4e8c0d38d08801b00343f580350662332c02483ef0496335411387b11952055468186ed0d46479a3d8c24b06620f4c3d2c6930d360afa313c3d919cd092e313824b18c606bc4bb424b87ba32a43d2824b104d1e961988ccb001a1fac9d78cbd18aa1e941eb8ce68f4b099c96043ef9a06186c31080eb01be039466a8c6318aa092c95e83ef19ce32f412f92c086631a8c681833101d6037c66a82a518c51a8e21f88f086630cc43518335190e05343d280350f62202c408893f19a90cc6351833119ee0cd464387cf19aa0a943e447cf84564ebc65e400d8d261a6c3e788570d460cd41988811062e321c67b82c3029a04140e281ab036e04dc6848ca9193614fc077884f1a020034a0e8d0491e3186c30e89e31a05215e42b8cf711e20f4466a48f190ae33dc47880e7141523c6665822710ae33dc0248809006a23c453e87ac91e3186c30e843f11e129f60aa8a0b87a632a24f1c44b1a0a1dbc9fa497787a233da49fc0eb0dda0b4242bc8570d261a6c1d982be91e34eec168485787ba0f5c65488278326339a408c23f0c3a188411082a3066a0a9467b8c870f93070463147a58092011c6658335190d189e1ee8ca886bf32f463b830914f9083e107835e88cb042c983420f841e0c5c18f8a6b190d083e1a7870f0c36187438493cb041e0c7c6438465087e566c8ca87710dee54cc68184431a0111969e5820f063633dc3138ca90f4a31dc65e830902ae4f0c1148049116e20b423283608f4b036c1548c628f3f54cc6804627a796083c18d83d519ed083e63b8157045232f40ef8309041e1fcc413835a86bf08a49e58cbd03be083c3f9882706be32a4313879f18ee055c1ad479fa79632f41af8ca90c4e08a40ef820f0fe6209c84c8c8702a20d76232835c86bf056c65e81df0452083c3f9882708ca0d7a313d3cb197a0c14285c3db19cd11963ae959b08be1d7c68243ef81324e02125c099018108361d9878b02c105ee1b386a282f305ec0d081a318b105860b083b3041a32ec0bc419b809a014416341798d261a6c30d861d06460afc16f932882c332ec30d8161164605e40cd83ef049605840bc819b07de0e4c106870f0e121dc465d861d164e186c59186930d1a2ccc35587270c4e1be42328af90a1622ac3d2919888cb32ec30d8b2316661c9c35584648a17256427d850b16024cb44678599161d189e65d861b02c22c8c39386ab02f2066c1f783930e1e1c2410687710c3a2c9c34986990c3e2cb431387911636164c58794210bf6466426b88e92a8a2c02313ccbb0c0e18463c88b1a87df1c3c384820d0ee2117c65d89590c362c8c34d868d0c3a1dfc1f48b3302e20fbc308867287df1a4c34686f901fa4cb20cdc1791976186c0b08b230d261a6c346870907de1dfc599819b0df24204308c23d0526288c8be8a8087df32ec0b0861103360fbc5994611872632ec30d816116462cc439081790d261a3437c83ef16661aac3c78b1b0a0e2be4232cb4b160d0fbe65d861b02c22c8c125d2a30756288c54095d915dd05e60b0820d1976092c1e6817913c62cc20bcc16104960f6c1e68ca71976255c4ac820d0e1e1c243b881790dee09041758cf922e617dc58d424b9976255c4ac820d0e1e186c310870904961dc40bc82410cd60b94175808f040605b46378a80849732ec384868d0efe2ccc1068b3111e2066c1728a2307462a020cdccbb1662)) (q (ReplayFast.packedGroup 6 0x155655b8bf924de23a442e83a31732097c38c897517d202e487c8bbf2c3a173c0bb8381070a53442aa8da50366367a4bac79117f125a65cc8ab704be16ec35f86b90efa2fa45f7820717e60e8405c81f709da3604a4f8ff092c71b2412980bd052919261a086488df7096406980aa8a7b13b42738b468a6b14f437d853492c3095c15f495d8d8e0a4414b81e304090a8e1a382a30691255e00a804f22e9254ea7a83e485331a2c34b829892a334640c88dc2929b34f40d48d1492971a7425349498f2225163c7832c928706bc0e08ee8928306440c28d5c927b1ae437c49238db213fc2e793468f570e6c0fb87ab2665248674d8d9103223e9248cc30b0612366246fc7332549231e0938a7a90170b7c052c3bd0149202639686af2bf11fb63a58672878b1ad489941f98d7257b2040c2c300ff438415e407da5a60be4891821f0eb2237a03dc6b70c7101c610f919480b7184c463405784ca3f9a02ace811afa062c7a54041837a06d477c403f9c1e06e46e9403d9f1e0c2c7d540199e864b1c7774015802a20cc00c403b8b8e4d5a00cc01900760154490403b936e015c4ea893d214e16f44c5401b8d920a5200cc9f7136e24f4398803b007e0e9400c8921193e09344f386a505aa0a5436186c913aa2d2c4c5401993ee26dc49e83a5024e005403e807b007a00ec00c804100fe020412f92b511d223ac8aa885d0fb6006c4f3879113964a6c8a894d30d221b044c580b921f20674698899d02ee0ec4895961c8037198403889d50d76429c4c54015878a00544ba893d05e2006c4f889b700b627dc3f68c9f03f11fb600a89b713e20f1400d8975127a0bc4b05805b927a0e4c3918057075e2754aad8bfb1241006e00a83c512ea006c03f805b124227c44db803d0076556c5bc8d3100ae02e44fb908713161e34b0789e68baf34c473c81871cc905160ad8ea680370e4c02d893d072a248200ac3c5002a006a00bc75325d1005600b80150305006e1e2801b12c258d44d3807d010216a494b8945076a05148e489a0828b4a5c03e8017028225144d88585026a0f04795401b80360514b1a81c8828b006c94b807d01020d2c8e985a5028a0c3c2eb85bb12a5175e94b86e500f6005403f878d129a0f042eb82df151a538a0a2c07d002e051401e803b1282258c2c081351cb2354c0c58ee080374a5c03e80810bc616a400d84a30fda202418789431016451c4a5480b8b8a14742c49456901314742c4895d0b8a0f04546945712d11fb63f691c912c51fb694b830f2392252200dd29712a201f403d8017003601fc04083c121522a343a990ab13ba10e40a289c30afa128c4cc842120123ccc193904e878f108487443c58fda0f141e382570dca01f403d807f01022a343c490ab058e01ec00a85dd01a90f1637283c48fdb26dc3f6907307264b4c0bb8257269251ac4fb89212ab6478447587db033a066405c898b0b7207544e547ed92ae27c44db893d06a60bbc03f807d06e21c8c01e88092ab63aa43f6803d007634bc03e807b1d3e4f9c40547ed87260eac1d487ed13ed202e0ca8e769013255c4f889b7127a0d4c03f807d06e20ee401e80170282556c75081c51c9d1fb649086b30a991fa69c695ec8f771cb48e3478b843e1dbc0ff41f98f1a279a02ec2f10e621ac402e40bb82fa56fca5a40a586ce0f9a02ec39918360dda02dc2d520c9015e39b957080ab0ebc12686c72799010e028804d0d3a1a541634007846e114c3258672800701146f380031aaa03b400340038006097c0228de700923c1c1528f0d04c608c478040078006097c0228de7013242c2001c05d014a01146f380031aaa03b404c828f03f20312001c05d008a379c0248f07054a3c3405280070006015c02d82cb101620243f687bb0176010c72d81911df20f6478c931f1e020a2c11840438fd21e2c23c80491e0e015410b821f043201146f38043007a246479b80f3098a023c289843708761654014875b237124663c5847908f64c5c798478b889e113479b847b1e61017602a80451bce3c94839805d1aaa065c0c78e5b1dc60434b2e405d80923c1c0228de7054a3c3402e940b03f3012478380451bce0a9478680a50d221a2c64583430d921aec79b86ed1231017605280451bce0124783825f04c209947808d551f9a1b049644055808a379c0248f07054a02943488c5d215a1e2c02a829101da026446a40558f16012478380451bce0ad479680a5051e355402a8ef9034a3b8c0508c550752060a02ac78b04be01247838c5d215a3c040228de7054a3c3402a805700b201741ec81f91e320c249dc8e5a8f1701247838c5d215a3c040228de7054a3c343c5826327d635523c5c0451bce012478382b5014a1a2c3f489230f161d4c85f4c5d80923c1c32587e8814b01146f380491e0e1fa464580a505620ae4068908d0d3d02960228de700923c1c3f48c8b0562029415680d498b300cc02293b098ab06440c38e5b021a3b8a629c275245d313e38786930f060582125c03b0c42187c1254ac582d24f9a53ec2d50535204622e88109417110c45b400d801a186c30f9422819f12a406749e3848644b21f7c04f07dd25de39795f6927f2f8c3c68be691e3090c86648a9879e4bb242bc5f10391209e0b181da9023186c30e86f723291f3e28e853a8f931ba433947b18df219ba3d2c70f0d26) (q (ReplayFast.packedGroup 6 0x199c3678039006a15ec2ce859319b233dc4da89c50e52147429c874310f222bc31f863d041610743738ce701a25834a3646819066274c33089e4890b1cd42c9874d0ee2199c334836706de1a04029848519951a063a685932275121667091fc80cb164c031405f80be27048e989ee80bf16ec4f6805f0b72261a02fc9af0e5224c443b88e72cae24ca000c26d0b762184356805f13da1c9c79a88a510f6000449889ae80031ab42dd89ed1e6a229443d885f113e21fc39385e3006600e44d784851fce1a0400040638e9a54f202fc86104da24544a786ad1e6a229442f883d11ce21ec44f887f0e4e178c0198039090a3f9c34080012cae24b2000c05f00c201940318039006a1cfc29d858d0dfe00024a7c8330e4e1ab479a88a510f626d4498c039006a1f3a000c891000218f248ac5bb1235218648a8860923720cc4fa49158b7220cc4c448a786ce0f82430c9870b7627b43558f35114e20743938861122a246a1ccc037006a0e64ab3491580720034ac489ee90c316ec4f68933006e00d41d1831305de253c94b89ee84db278413689df006600e401a85bb139224c41c9891513b616f43a489852b0e264c272847f10c21f74909491584da277c2dd89bd130a24544d58039006a4b5c29a491584da277c4988393006e00e443b9097075e24524dec26d0b7a277a498c26d13be16ec4e48f3313b624c44ec86b90dae42943bf85bd2b0227444d58707130a26f4ac3915913253cce13689df0b76272439985bd0e921dfc85289852b0e1a2c4e889932b0226ac8ac89bc926309b44ef85bb0f262722314c4ed08fd120601b80390e5e18a220dc877102e5544381831287df45dc79a426d84da27243c783ee84db09b44ec878d07df276c41989e084db24c41f78f3304da264c24083a70835402636d94cc9fcf00cc01c95189e6724c442d883d10ee3cd44e889e1006a4d0c33089bd13b629ec4d543ef92620fba240c0330072138c2838481130924c635889850a0e1acc20dc9152c6e27821f7c03907de23a4473915510ee3cd44e8866113b627849a189bd197626aa1f7d1990e5226aa136c9ab04da26143588f33006e00e401a87292332239c43b88170a761c0c189893084db0fbc4ec86d90072003413686b321862452136c9ab0e520fbc4ec86d90072003486082451e6600cc01b8035233223a447388e1100221dc28b826d0a761f3c48a8703137a431c83d953708353cd601b80390e4e18a2799c3a512613cc62ee90b287df1e343c889db13924cfc4f04015802a0fba5e2c01517893c1e00a9160979b00545e64ea7802a4d9a45dc0151175190600a864098230054608487d802a21f26aec01526d1345600a92849a1b0054a7e4d0b802a54e2684c0152b85341600a91689a0700548af4d01802a51f267ec015229933e600a949c99ef00549f94cf3802a4daa677c015214133ae00a935e8977005425d48e3802a238a673c01523a9338600a91fa99bb00548dd4cdb802a463a1b4c01506d1336600a917285d300541744cd5802a4442669c015220111b600a846c999f005487e4ccd802a41a2665c015217500c600a8030811f00540474cc98e261dc2663c227045e3ffa60fc7150e221c2c60f4cc3a7ae1dfa434c01508b621a21bec3b506f9208e078882299831d34b024a0b8096282a3d5c2470f5524fe1a5893e986f1c6461b4cbf8d5a5572477c72b11dd32f635e958292ef1abc4bb4b47814e2d1a5b5c62116d532ee39192749973237cb044c998e623262649c39519251bee07994308c9308dc324447388e61bea03ec3c300f932d61129448802f176c00b4ac98ea62b22579c52515e50cae2ee832a99670f048a44c8987823222001c0470005265e2ed899699630ef416d821705792aee3968aba995b1cb4af74cab849a56ea654c24d29d5329e3b9925a941b4a5c5064ca185b255a210dc2550435327e3ac94c8993b42549924c9b873658b264cc2f1296d325e39892c299271cbc9d64c918d1e56b2647c039240d322e353954a991309348a14c87802a117c120916287f3192c1fc4c85866a47fa505c0e91415320e954954898ff0e7cb12434d869a0d1408b94c698fb1cc48414c77802a060434a84712add31d63c889fa98e71a2c34882c098df1b6caf682df0d22459a631c22723e53186029804f0a461d342ba4c5d80a6013c62ac5232925306e79a84ad1e6d2fee0d781ab1bcd2de6029804d16973f6470784ad1fa92d1e00a825b28f50d7e47d84fb08ce1b6430f861d001a50841fe84db06be53524fbc01511f6090427d86d908ce46ac26b947701e2114c85d87090e2a1c3cb338599235e15ca4f8c6572159279e19c871a89ab1354266869e85170a2c13b82ac93bb157492749d582ca4f8419b8141028e15ac98e49cb802a436c89049c38132506a4dbc015214526c625f80d50a32144c05186db28fd269e00a941086b7055c184835a8cfb08ec38d80670c6619e49fa86d50cf9268601980d90f45267604380850ced219631e88650965266600a9475048648b24c5cebf1b92070c7294975806a00cc693496985aa4a3415e90df292120165f786c583ee1cbc35782f1048e0e5494d95f7113e229c28b880506f6062c13645558aaa1b1435d85b917f2262c5f9455585fe25a45fc89750aaa2fca4c5c79117d125d655b926f11d2455435b929b17dd) (ReplayFast.packedGroup 6 0x2456330935d075624544198b76922b4d741d58915122f20cc54849159236245c48a491b85de246c9ae83ab0726237c498812712ed24c651a8749295617442de85db2b0e28ac5128a2922b2289a497c833146924b657282ef150524ae57782ef1521245e33686b9122e4a52493c83316b5247e15984bf0d3d245e1de8916923720cc9ae83ab16b5242e35c83b312164a54336891788be0d9caf6880b01fa340c0b881ff00a23a9a48ad35d07562b9c53a88df142a198457590a70b7a2b92485c3b3232e4d741d588df121628d45488b5b0cc22ddc85389138b7a2d0a485c3b3232e4d741c988df076a288c5408b07024e0bc44854911a14e16f457c490b8cc225dc591490586ce07fc02882df2bda202c753877927f524064fb835f28ed12ee29185cd097616da3c5c1ff0f1608dc33948b19fde407c1848eaa8d0b1a1475545a38b46299a443c50f0a1a26dc98845a3a392168c8a38a648b47295494b8a1b239e177452185d114b61d1c2e188cf1162221c2d18a4a87770eec56448f987fa102c31c8c188d8b30641d688df16de1b1453148f79d6a0c247fa487f94de4d0451f4555931a27ac27689ce8a7339ec0ca8d32878714e41f043ad91060f0c1d68a5111060eac12b83b92442155489b43ad87560eb2270d46b11ed0f0e2de888307560f0c27090a5175d13862708127078616f42dd8883075621fc8e28c1918664d7446f87330efe30c4533869109da02e41d092db1a62527c75848f78772427243fc3c310fe0eac950487f875644d42dd834b110647143c98c308787188c2de85bb09c2220c0b083ab024e21fc5d588f7147e0f0c47c870d0e260bfc85795e691f328fc1d081f70c46075447c825b040e315c9dc8f9091f34b6c1c785af1d6923de2de88830b7621fc5d5946b11be2edc3c98bb5077232e243fc3ab10fe0eb6910870d075921fe20584e1214e049c31185bb11060eac43f935d14e24b5c29a88a1995a21e243fc8830b76298c27081270b7a05841d58a6f09da2284399887f0e260bfc99b90af040e3ab47608e8b293e0c1469a8ea3032a39f407e889c914329bc3c98a7090ff220c1d585bb14c613840b087330efe1a449a4838f144616c438d873b0e9a29642e3813524fd138643f83ab1106138456e487f91061efc441887f26c61e4c570487f90fe228427683ab214a220c5098ad3114b02e42058d0708fd22864418ab690ff220c430c5bd15350f0e31185c3075616f412f9089018e220c1d081f70786081ca5c898d1a1a05fc097907d17310f0e1d582ff244101f637082570786087c969807d29ba0284163485f811648fa40fc79115b920563c78c1290074b9c568873117d91ffe04f94468f6f00cc07188b68f4303bc427473f82a611142a4820c89ef1bb407584f68d1318542108688843b148c2ec821d21e11bfe34786950922027ca0d4379848e228441b83788087095c96983c3008631da340c61b0e6a1c6a31fc03502aa039c3d145a3826a168a314c25707720b0a2e9c44f098a520a29cc7330ee2321c1f1452987562a2a270c2570d7244e2240c87310261cc40938c99266a14da219c2e90df1087691a8237043a10cc3ac86df2aae30442b795fd027e059c66a8bc509c111a602487a119690e6605c885d1002586423f426d95820bc446f8a59048e0e54136883916a909b652c8ac1072a2f7409385bd174a02e43ed852884d311a41fd4063800212041c980630752246c134826d0d4a1acc4898661122d09b61cc892f0e56482c473826d13490e661cc87dd11da482c8cc872912590e6601980352425018e240839300c60e64493872b0a72482c473826d12bd14e635586a512ce19844b543998902018c1c9817d006600d40ce87d7102e0e64419893a80c70e4c0198037006a25bc49c82f102fa06743eb881700c60c4a1ccc72b073112061c988df075616f42e98393006e00e44d2897d121624b44af90970d6a091c41e848120ea26a4401885f0a7219844d645d391be00dc01c85d312b6249c480873104da425a2e9c8df006e00e401a86290e620bc41368313103621ec29a885b0fae00cc01c8035033e18fc48885d3120918fe01a80330fae067c01b8039212e17d44c04629806600dc01c8035125623e44979097048e21dc83a853510061f6c42f819f0ba717cc23f4539806600e431444858fb6229220dc7490ee10fbe07c85148623026c0c1426d806e00d420d42698d560fbc8ce405f8e5a519a000c5bb00be000448d40638e6226ca000c05f00021a04031883313a5018e13686cf0e6a20cc134899b136a1ca401c803500c622ac4578875102a0c444aa83670e9e1dc42bd85930a7214744e243118e521dcc30a87450e7e1edc188851d18162712031c8cf138a164c3a6877106ce25543a2863d083a018a134c8330cd2199c13686cf0dfe1cd401c803504d222ac4598875104a174c4da87710e521d3431f4269807200d41348873136a1ca42e784850c7f1f3c4e24311806e00d41a7893b0e560c42134c6e70e6a09b440f85170ba61dc4134874d0e9e1ffc4e289550e7e558c4da45d38dce23dc136834f06ce0dbc67089b712762554673850101a20bbc3a2860f23ea174c1d98b4d138909a63b887130e761d3c31f8955041609a463f897284d300cc01b83b904ae488491882bf072609a448f473f85de24ea37fc8f70cd2)))) (q (q (ReplayFast.packedGroup 6 0x2e448b839b04d62b34b0187490816561cad486fc84d71ccc0cf83ad04d602e43bf83c3122e0e6c34584ed0dfa102c55b94bf077e1e9e64d8a788dfb091c23f885b10b220f428b83750dfa550a135c3ad033e429400788df15162accb0b87a70a86003c39985bb033e09ac1d68a8b0efe1a2ca5f83bf19362bfa135cac7214e2f8a0cfc3ad0e660f0c85291bf001e237c4028acf16e623fc5d68beb048e4ccc05c8127106e20d441c8801102e1f6c1358c9922ba067a402d0a5100a20cc56948058e6616ec1e190a5237e07c44198b77100a30641ca93330172049c41b88351072217443b87db21f224ca48ac51d2a821f3a488c8331425243e12392c4921b0f0c39991bf11be07c4500490b832e065474149078a0213f404748fd8e5a1cc45694057a6de015c13082671b2d015e02b8d888d0b442c75f45398a7235dc7da81971cf514e634281930a711fb62fb85f520c51abe348868b05820f4416343c596ca2d4a1e1c733237e16ec1d986af0efe42941e183c51572498c99b869107121c649bf836f06da1a3c0cd82dd0062332c1fd45039b4a3ad40c88fbe878b0ecc399877f0d1652fc85291bf11be0f145488b4316ee2d6c8538a34878b1ccc1d983c511be1dfc34594bf214a23f41da85031446244454043c38766429400783e301f644a40ed924500ea1fb41e14905a07e3ad4297904891ff168c1d08ace91fb0dcc312489f8a7a2cfc5b4453d8a7a2ce42748b348d5f16ec3574745838a3b5a357c3b307c20f94399877f271a03bc44e46ad84c6368a312cab714a220145ad4623875a2e12281c3ad16ee0ed4591440996360ed45b7419b8d221a2c0cd43c5a14a003c94a874f06ce48141e1804f0f150ca601c80370066361217ac2f5208e17bc7dd42f58bd617dc7df42d38462082416d82be83eb1c4c91041f180c607d41d681f10e960b4cac38b4285a7194c9998517078a246a0f8c1f105e207d41698f3117610b4e00782d300c60bd40fa88332bb21aa49998835102e21dc1ca8733175e1afc2818ba50e9a0ca457c84092529140e63e8b9886534ccc41a8821102e21dc28b83950e6647ac5d786bf214a199c1948771081315ec5cc81272cb24a9c29a4329931a1d141a783cb07ae26dc194820b2b3910160f28638878b1abc8f542f590662eaa0fac1f510662e320fac06303e2003c0fa82d390662ed20fad333106a205c43b8517072a0bc439986a903ea1d348f58833175e1afc5cc8127193259641a781ed0ee218e42bd83fd0a6907d63549333106e22bc28b91eb10662e945d788cf0ca62ec20f8c3ad10662d0a031c8df106628fa007c8df0e664d744858915127216f4007806303e207d4aec8a3e83eb2a6c0f8c749232e0f2c3b84063801e4a5449c891512164d741c9873300c607c40fa83cb0ee21d241238a8105ee0dd441b8cad156d07d68cb80630b762b348cb81f100c6003c94a891519362a020f8c06326ba237c0f883cb232e284a0f8c8df00c6003c39987710e92284a031c939122a242c9ae83930d72018c09184e32bd9018e48589151272576446f893114a1003e49c86571216003c48a81f103ea018c123857b26ba0e4c1698a9d195a1eec41b933c85a7118c1698ab121964cec1e242d388c61abc12387752a76227c42c90cb2116580a0fac8df0d7224e42de800f1402280c3568abb140907c60f8883722aa24e448589152bb216f446f8833147e432c52841f1921652d448a41218b92171c5e1400f801e0d9ca1340b79f5a3e4c1848e7a801f19ac2bd8939122a242c9ae83930cda1d8c0fc84e30a06181c05b86ad001e07c40fa872d2196102c3dd889f243a1c0c09041f583aa2ab20f8c939122a242c9ae83932bb2048c46f81d51491048e39782f10d5a432c205889f243a048628b868706e902de2de89390c2624543ba890b0cae237c399806305e2576439789071476023c2cc8a37147214743a187b50901018e2de89311535003e0fc85030d724d742de88df0db2569c90c89390c462454485800f00c6576405b88fd02e24cdc4b7840b1cf902de69383cf1a65018e00781f90a0619b435c866b26ba48642de890b11be018c1e781711a063a8475389051ca6014447f831f1d25018e00781f90a061bdc49c862311be4ce433686b926ba16f436c95a70cd648643ae865700c61ba473a8d271ce208ac07182d3101e4cdc73e840b0812243448787af0296023a007c1f91272188c46f93390d724d742de86d92b4e486448a890b0eba195c031839312d60f3c007897305ea1cbcaec82f10d5a11c434f824506ea20dc41a851722aa205c56c90cb0c4a0c240f881f5121a10142048121016202dc091906e91fb3a9c05c88fc92e715ec4b790cb0f76227c381851703160dda4b7c0b91409003e6b98d6d02ae08b4184836110521f1c3f5896f0252003c0838683263d25be311840b266e35e24b5c5030dee19b436c866b07ce05c46818ea7120a0134af9496792ce17d42fb905292cf3f1c2f88fc492bf00b4017830292b706446ce495582ae057c766494f9dc606a46fd493b9f923cb40d08f809273198446f85a3122a242c9ae83930b7a246c2dd80b912622b4c60c8bef2666049c41b88351072217443b87db211624ce63e819d179655dc60449318b761ccc2de935d0e92465c36b95a52b0e0f2c1e687712caa24f248dc833175d) (ReplayFast.packedGroup 6 0x9ac4198a2314b20bc4398851d0e8e1c144098c988e0b1dd43da86130b8b18542d1865314d109ae13583c390661cb412381f1033e0d9c1a7839307862a0464c82f111450f0e39681f10eea067c1a7805f07260bdc1e1865311fa17145608ad30a3a1d1cb244689906a58922e2cc99103621ec2e28c7d0b761b122e2cc09214e16f45d243c38e5a0bdc0f88775033e0f5c1e5836706da0d3c02f83c31932206c40e887b0b7609b4398851d0e8e31f457e87048787091c56087bf15ae1dd41e18aa90dce47d406585c70fbd0f0e2e2868910c107c646f83c30e5a0d9c2dd85bd03e22a4c3d38aac83e31ccc2de85bb0e5a091c0cf877d07560e4c46f880103e24ccc41b8833073318945f484ed073120061b3872d076a20cc58347ab9cce3d0c0c88d628e5b067c1d589271066067c1d58a9106ce0d3c02f819f07560e4c5b1892b192e206c43d8c7d0b762dba181c027060507c60f88a928e031bb48f346fd82ae056c72445f985e20bdc540447f8316061c73d440581e2023a1e2c1b71df1017e02f819f075617e41e2958d16b50f161e28247080a017c0cf839302fa11fc83587d50a2e0dec1788833156d11fe02f85bb08fd0f1602f83c48bf3017c46f83c3033e0eac02f8405124e0ecc2fc86cd82fa075434145f9833e0eac02f874d0e660f2c3b88593124e2ab4123819f072610141d99333106e200483a81ed0f561d3439983cb0ee2164c902847900be0eac5ef861b0d7e18e4a9f8413077a257a202c5bb080a16f402f81f1076656345cc453d90662e62294c04f00a207fa181c025060511fe4198be8880b20cc55b805f8b7a17e437e85f90a7a16f402f819f001e237c20293370e021cb4205852901721b3423f907b0bb253442f58db28d9b216c41e95428a5314a427688a48a53178c288840b001a14a455280b90eea091c2728b7d1b621b34063877d013d101629e85f90bc616f402f874d033e0eac00788df0e66186c35f8667215e148ca9f8405252a2dac2bd94f329a600a423a83fd1906031c83d85b70a22170c42c8aa509ca201242cc4ed100b02e423f8d671a6e21740c2889a8e0317e402f819f07560e4c0078a870e02132c5694701848e1dd456786b5154643e4368846310b2145c45a87010766563456945f9833e0e4c29e85f905e2201402f487f85e2201612381270e5d17e63a68733100a049c29e85f90b7a017c0cf83ab001e21fc29e85e30b7a067c1d581f1076656345a1487f824e178c8538b7309da2ddc26585db0a222d242e48eca8bf314f42f185bd0e9a067c1d5800f11be1ccc30d86bf0cce42bc291953f080a4a545b5857b147a53cca6980292a420ff4684907b0a6a170c2ae889f0a2221dc72b8e6b113206842fc453d8b7a017c3a6819f0756003c46f873310fe16ec59c8a8516d22d9405c81270c361afc33390af0a4654fc2028b6b29e600a4a9080c720f614f4b31487f8b7621fa486c24711ff0bc45aa48a39026228628b8b5490ff067c45085bd152e017c43f86a9048e1dd43a68393001e1ccc4518ac30c261cb4205800d2a7e0bb447f907b02ee5754a3348ff952e2a84ad486d12125228e291819f114216f43a683ab11be1ccc35f86670d021014ac58acc9143049c178805f048e16f40cf839302fa2d5441c87db033a02e40f883b32b1a2eaa43fc5bd00be1d340cf83ab001e237c3998ac7174e429c60b861b0d7e199ca9f84052b16309a40cc051046e023a402d21927421dc2397c1d502fa4ed45aa4485824e07540be93b52c49017e2de880511be017c4198a6280bf067c402874d0e5e1ccc99b826b00c6049c46f85a30816003485788190726003c02f8485076656345374485833e1ccc205800d215e0e4c75b83cf1cfa17dc091405f881613b476085110bb241ec761817700be17bc24281989033067c1d588df125d201640288df0e5e168c135874d033e0eac1c987330b7e164c3b8834f07962b2440c8a15144a0bbc86588a3192d206664c881922aa432c51f480591be1cbc2d1880510f24554865887e900b09ac09388df0e5e168c94a857b100a21fe2de8062900b102c29a477fa48e5962397c5bd00c61afc3a686670c3609ac0cf83ab001e237c39985bb0a4654fc20292952b162dac2bd94d329e60ff40118029190641ec68485c3024e14d443c887710ba2264397887f29851cbe52e8c8b148110164af94f308261012135c8df1221067e46f87330efe1a2c0cf826b0e5e5604509472f8b76067c48688df214a168c1358a051412281c2be921e84d709ac0cf83c591be0f0e4198a5084d709ac46f90a5033e168c39785bb121a102c09383c5100a0f0c38188a10a7520162dd819f121a237c85285a30eea0eb440243c3878a049c39985bb033e243446f90a50b46102c135872f0c261dfc34691bf075a20141cb83c30e761d2448a8a58900b28a451a91590e92561c51343c5824e1ccc2dd819f121a237c85285a308161dfc346868b237e1d34ac09337215e3ab41cb83ad146909ae46f90a5033e168c39985bb121a1dfc34691bf1492102c13583ad078909ae52481270b461cbc309877505e20e5c13583c3a66e42bc756426b8e761d3448a8a52833f067c13583c30e661dfc35094b30786067c13587330b7646fc0f890a7075a249a135c733237e09ac37ec833153509ae1d6819f0e6616ec1e191bf001e)) (q (ReplayFast.packedGroup 6 0x23e602388f8850b02341424a758096011c7794805810e020c2d2428581121692139c28504e51f7e0b983708baf20142eb87df2af23972534c9411cc1299e6af81911cc5299679e8f451e7e3d1c1178c8e94b73cec6268c691892061462544058482101252cc0270409295613a82870d3d294e75881851ee529463479252949702148e849878d1657224b7c96f130d290e228843a84ef09dc91d4a41831635ea51dc7cd0dca0f24ae74a3782024ffa515c6130c2a30ba103c1e3040d28a637282c0944f3f8480883091d31289601380a32739286e37291f4942b3c3c80f83271ff909e61468278940f1a3caaa4a019efa41540de8e38807b00f47388e77060a39e24f6ca0113da3ac41848ff093df27bc73f4a039fb2382c2588fd0940327b418383051d1927de05b91a9038e45fc6fe49ef9f5e0c247ca49ed9fda3a94185902093c300d401c80331a6926064c089e091f3012c47c4987930e39240a88e7693cf279c0d281a11e15279e7ae81ab1da52606073898093c3260407580e31af5277e01a8037006634a24edc1ab1d7d27667248e7b038237024e9c9d3204e3ca418f900293a7274c78a831b1e09274e18e83271ffd1efe18e83271f3100663df801892ef25dc70549d1845e089c7cc49cb823a333a4e4c61f231127160db8f40935b011c4d649c19be606a476d49bd836237424afc4b120551eee073895e803300643dd8de903823b3a4dac31b1dcd245648a895e936706840d581ad1f0125be0aa896e935f08ac1178f8e922b03ac48a49ad809201146ea49ab8fd607f24cdc047133526a60288233011d26964d28efb06163c3a01ec03d060e0c247c849a5860e0c2477e4985930a3d740e08ed2930b06ec0da8f0a8fdb17bc3f6491b930a246a4cdc0451ba50516236814493273b840d58f7e9313359c6d581bb1a3d261e0ab8155029a3baa202c04d080926164c281a3034236f24c2ce49036a37023dfc7bb0f7e06bc0d58dd081b303640728e1e9303260407080e91b2526066b880e51f4d24ce4998dff01b235c24bec97d1302039406f8d16930335ec06c8e0a92fb038407480db1a3d25de77a81c31fb125ce0d481ad1c4125be0ad814f1c9d25ae02680ed011d257e97292e31c3d228622a88a0927337fc77481c31f5124ce07080db1a3124c622f85a6924f249c4fd492f8f1a1e440e448a181f22282493c78d13e5245e73f8e6b0346372a37ec22f122e054437e48a582aa229248dcdbf1cba06a47234917a5060b2a48ac0dd1c151136029844d011d24466fb88fd83523b7a47cc0451bc1237e06e80e31a2d04de0828136919306c40d48e5a916b06a46aa48a582b2053477b48a3829e057472c48a1a7fe513244fc5690291226e0e48949165d22663748c28894f1a3434c84a690c335f40c78f4a90b70c1c1858fea90b3178c614483d845a50ca40ec5fd0932217a409c2d529e920162eb8195119120067018f41036a3bb23efc18d031e349a2ebd1910bad1efe76c8f43035237c23ddc7bb037606940db8dd28f7700640d181a11bb91ed62ac89e6808300fc02081a1034e379a01fc7b5008200fa3dacde91d9e070c7a647a79a32370c0c58dea8f173b54727818b1a8d1cb668f8dcb031637da382d24507d11b16337845321b24dea354c6e50f091a260b780fd134d188e12685c58c361b0c34f453b809a2f12240c1e3040111b60ac815d02be39da20ac6990d26136a1f9c0a1014e0b0a1e1c4a10fa10dee07f86f704db117428a426b83c20a9c02884590c6a3f34138846d082907c698e935a833f05c42d0404183460102007c833001d018e6f58f3d03523b4a02fce571cfe06a46e5400f833e0eac1c988df0e6609ac1bd800f0e62049c031805f0b7a28d45a186a9214e02e45bb86bf0b762dbc83384ed2595017e0cf83ab00c6017c5b140638b76017c136800f06f6067c1c9873300c60f0c1f98c210e8607c21f9c6530d8907c628e82f10eea049c398861503e21ed460c881310e61afcb2c85bd03da2eac47c853a8787018c123837b001e0bc4093819f07261cba031c37b0a3a003c1788775024e1cc446f8a630afa419c43985bd00c60f0c3a18a690ca61eec2d143c38f6a12e42e241f18c260bc43ba874329ee4a6a007c8df033e0eac0078a911502218450985bb19362b32007c7bf0bc64a540f8874f240a017c2d0816702e21ccc007939500ea237c1de878b07ce07fc35f8231053a0864153863913960fcc34f437b86f62ada1ccc60907cd0dee0cf83ab16b6237c1bd8a51160e16f42dd8b9919362fa21bdc8df14a21ccc94a82f104d6017c0cf83ab0726237c31286bf048e117c90c85bd0b762e6464e8be9212a168405c839909da03240b888371a6e35ec0c2837a84d7003c5f9800f15ba003c46f8a6f001e09ac59683c3048e1ccc0078623024e0bc402f819f0726237c94a874f24321a2428e88a109011a2622f8c070b7a16ec5cf8c9d0b4242545ff80b902e2032469b85f71a4d188e1e182f1033e0e4c00788df024e25dc53743c3801e188a135c00f0c46003c56e800f00be303c46f800f033e0e4c1d5925517e629bc848826b1876194c4bb8c3084d71474398877524da1a220f8c05f001e0d3c39681f110660f0c1358adc8787003c0f8883317e509ae64c881b10f6303c2dd8c7d184d07c63968367069e017c46f81f10786) (q (ReplayFast.packedGroup 6 0x1f1625784ab1c11156e10787c5239222642cb804d0ab622623e2c20f079a56343e2859711311f1610783cd07b61f142ae89638b5e00623e2c20f079a4d644b1429f853e0aac34f44cb8dd2083c22d87c50b7a083c374845b271e132c4b1c899135e156e2cc8ce6894f06f4702424b88b650ba107c20f0d26092c2d7910d02c1092e374820f195e1c24346861d169a003c2e09219041e32bc37487090d1a18745a6800f277e461c2ad8bfd0e2a1c5c08e8963094e092c0bc496388be4e7c38787c1178629922adc6e9041e32bc384868d0c3a315c5a644ed89da302a107c55b02e2529c107874d0ed2003c2e0852308d64a1c8c38c4d2a420ec4364896311ba492a107c55b02e2529c007820e8e5b3df46d5818b1d75083e2ad8171294e48645fe820f0aba526c62483cf0e5a1bb44c2c98518111cb63968ab315f23b7a2adc9bd0ab6117c37494a72a5a02240b386770eae28dc2e085af0c732f7c31c49cb83920d2c5c849bd8ab6117ca53816727fa26f44e58a37082641ec01480d5163128de22f855b0dd2529c04486770eae16f485488989397156ca5386e908be022433b87572a5a538444c86398ef61df41d78c5b0c7126f62ad94a70dd2117c04486772a5a4ff49048ac90996443c360849311321dec1d794de934340ac76283091ff51ed61f68441084d156e56387690ede16643a6845f0dd2272c51b8499137a19cc2ad85af189a02a432187b48ab7315c22f8599146e272c37489bd0ce618ec29d921909261f043b7853f1252018c01f855b123625bc49c8ef1237a06d47a38d571e7e11041f6822f1342212c21349bd8e9a1da451b84990dd21dbc2cc8401137a16bc62680a909861ed63da8c54937b28dc374907b0801253e4a78df503523b724a7c1a30342378201fc041007e253c0d689bc946f1da42cc874d08be31d451b8c5708be31d42cc8c6912d62442634cc750e9a1da490c859908be31a263ac74d0ed208f463a855918ee31349438963191716f41d84c7798ae31d63a68769243231d463b87bb122131de04d8c4c98eb1d343b4921918ea16bc62680a112661bb402f4c75a43229e25f7c467096d272e3b4876f0b321d344e587b58f6a0f9a4e5c6c10ed21d345f789cb0b5e313401480a925f2439a4e5c00f0dd2117c5f787c10cd2166429d88df0d821da4249863908f21dbc3a6875d17fa018c90c8c5b0ab6246c12f893913963bc48de8127036a1bf479f4939830a24e251bcc4d013628da5f7c6690ed216643a6845f0a464864634896b17de2442634ca3714f1316e90d953e98af15742ac800f178d28de62680a1146d31361668183070254fa625c79320fd083e2cc820e989303d48c34bc389922f0a61dc93f039130be6858346983b3e240d290548f6b4c743da8140869b1c641a6492ba91e543a0a2c155028901060bb804090b31ba442c483d82ae20f22fcc5f91255268602289a086b708b41ad4c17844a4322608c14d26252da607a8b68966b046459a4137829a04da579c1690c4d228e0aa88a283f708940fd446f88de2bca5c0c04918c50ffe12183fe90cb09345c046d38da621922a6c72b0a99302e5e484e71755302670e8dd7036e37aa603c37f07cd18463088b3292874a244a18dd7035637fa5ffcc1d1a952fbe38d82cd16692fb69a7961497d72fac80e4ab9813e2ae25f5d51f1f492f7e91294150af12f2e07e8518978b1c1cac94bc381e645aa5d3cd3f04c63b925becd7704c63e4a55ccab9216126be63a89ce891f26bc7c6822d1f4100361fe800d05760acc2474b738d161a4415f49159a4a24546af48d5a10a48bc1c84831806a20c20f3c02703ce23525b5d085245e0e325b4d3ab260d2d960e19046969b117c9bd866e9577117c85a4a93a6e62db24b9cabb239d25363ef83e681b3038c06c493983222532499c9731271237e46f893292e725cca808f0c94cf299c0c381851a5d29e652086ed128129065208e6b15263d22520ca411526061c69b4a41948239fa02fc05f12ee06445a64a2794f2289a5aac4810d3d2d366a881a91a3d2d260138c6c967f0ea48f64b3985fe00c259ac09b0702060a551caa31f89286e546929714352c6658c8018965f0f0400c4b19879a244255cc6c904f61a7a4a0c9411ce529e653c8e97060a3a12532c7090e2e1c5466e417982f2316a4e5c96f237a3bc40da8a64922b0c246ac48df81ce237a3ddc04d263602644e542978d920a5a234c7bb1229077e0ef846891fb2ae458c81a311f92c666fb81a11bc52bf65598edf1bee2be60e08f7c95672be45598de295f306ec0da8f2895d72db4573c793170d2b6670d8f5b036a3c2244dc92f16321ba444d4ad79066167a44dc79311352b0e1e68018958313341504abb906617442cf49c181860a3c04f4929925227040d181a11bbd24460318ac315762b044884ad199b60ec2567c28329e92b2622d851a958f003c2e04ac38dda018a560c1a303421bb46f14abb8dda2ae2031c0631576068c0d08dd6957737fc0da8ee895733bd470581b51e912ace0db8e389563197c0474aa59f8a3bd40db8f48954736ac0c88eba818b026c062494b8d22252a550ccaf24c12a76161938d129529a625b85b6928329a44a081871a592a5e80c8fa3035a3c22549c1850322359a12ec25d0061272e38b871513952a1e1278ccc94f3289c18583071fbd) (ReplayFast.packedGroup 6 0x3bee225858c9deb113c28c4b8181ba2e02779ceb306123fca772d19b21fd3b8682485491e493b6e7bb8eb503163692629c0f718a64c2a769c1591ca13a6674c8d8f03163d6a5aad339047a1b045aa43c78e860f1a40ac815182932e61cf8cb89d9f2b8c3c78ae0951f178c61483ad170a1e4c5c44a11946628445474a3387420e5c1d28a329d773aec1d383a514253b162a2854b1e45207e40f8ae29d83031c06495a70052009c04380850daa53cc33a4b27a12229ea3fdc7430e8e2c9a33dc8eb0e56482c33d87fa8eff1cc41d0877e9d772b8c1d08a729d6f1b8416147e385c61f8a3bfc61303ee1dfa508c397073628425c7cb8f061e2bc2751cbd3177e0c3c5804e7d85e239f274bc65b011d3a36aa288e89d17410c82085471e3d3a1687c8a709cfb049caf24e73987e1a949054db997a21e345e94d7387c62b441f34ca7a29e0722533c747194d1b4e21086d283c7593c95183af25e6078c49b45098a3a1422485ca671215097612e86f8994b4f1465248f7873e1a9439491988ecf1d9c1f347ab91ee409223fc7ab08fe35dc0c28d32921739dc6b9818b1e7d140e6dc8ecb03223f6217fc503121635fc0c98d3a84b7096c17f81ea9c8f40a4796831f200938ee7b18d9703163a7270fd0550dda407270bcf6d1d56062c6cf4d999b323a7c0c58f649383385c4e080c89c2f129455c4db18d1e1a5423594f892773d040dc8eec878b0f1449d4c2f8a8e15147794bf59baa3d0c0e28ece8a5314a46174bdb9146229474041e383c6019a5b8ce0b1cf509be229826f103116265ed858916e12f6e5ed8bf49b1300d40198d309b0308ec1004aab9b622aaa55ec08b0106146248ccd311232360255ace49036e3972552cd8915492aae5c78589174115f655585890afa2af2555caab0b0a2ad2705cdc1037639724c9c9931e963f1c0db8ef69b97372c7058f2b036a38ea705c1b7037637923f6c7ed1c15291e5238587036e379a6e1c5f51b853836311824d22c91fb63f68dde9c171fb47ed85eb1fad37e6539878f14e119963328663011d36566ca8e00998f08ac1178cc704623fb26b8cd711f8e35c47a581bb1c19372e6fc8f7f03823b8237ac4bf0dea0a826c3c5f51b95291e0dd85868433026410c8030878b361c1e245879c7a3e040da8f2c8b07161c2c18a469c131d3c3b8870d069137f60a9815902be393a4d1c6fb005250f24a3c947026a268a21ecdfd034a10f26fecf81035e37ea6c3cd8713663b8c0d98ed89beb1dac3b2871a9bbf17c42f38fd89bab06e40df8eee9b97179c7a64dc38be23d226d8c5850afa2e526cacf3f03763eb26c9c115067205226c4cd89034a06847944d899efa06ac76f4d87834a06847964d85834606846ed4a8788e22a1c62d4993a4be264a6b8cd711efe068c71d4d798bee3e1a6b8c1a5035e37e26b6c8c91b9d359e128965a916b35fc45a8d209ab338f479681a91f910f7e1dc82d524420f7c1488a51130e188c9784bc9980a172c5e44a6194c20e941d38a0895272a4c1cf83a51509355e3b88735266d298653083a115952db63a79468873b0e745b683a322dd0e765658a85073a28225b6ca61072a2db269fc27f233d34d60a98d3484f309e41a1c0f90686527a69ac15f1dd534260ad814f1e2d1ab66848ff30d5a405a1a1d22f06850f161e28f4c9a5b0a6c1f24d299c2e3c040d48f9698d331a41964c498dce188a55fc087157d13b62768c489a4b288c1da8a349a3f499c57f4d19843e07fa684cd091b2a099c7f24d0984ca09846c34d0796c62f74587830f182533de0a88ef699c31ca4393872b155d337612b83b928c5236e46d8c44999f0d941b1808e99730e9c4ff4cb584c63e42657d4d917ba16142be8bf68973147425c4cad89da309a64ec08b2c55093e127803099370434aef4c8f9d7e40a41848ff898ef383c0e08ef898eb03ccb1e4c69a70e2fca62dc6bd2225315e1878bf298ab3e0475f818b1b5d313674e81911b2d2f965f28e831afe062c7a64c49976a13945e84c0b8db224f2604cdb91d96062c7c44be597ca39bc0c38d3a97cb06440c28d6a84bb1b54687411d823a48ac12e839097872fdc3c78bf8936303cc4d84b918dae532a5a6c6db2be52c6676a8ded03523cfa4edc9db1cb514ee35d853a95f34efc8c34ac7809a014c26c44cb8b2e16642658ac705d2013462e83db0b5e013c5614ac79066132c2cc8597041e27ac6734ab3809e0062532cb7d1f4928de34786950df1202e34a8477140e4f2437c470389121be229dd30f0df1132e419800f0b82132c35d87030b3219b436d83b92bda14ec87a47038996003c1d885990cae1b6c12691670e063a9a3eac0272a991c0e35e86db2bda526c40588e48997132c563467f85de325a2a1c3b32969132e007820f072615ec6218bf30e52132c1d4909115ba29bc93788e710ee205c29a853707fa1c0c18981ed0a861b0492144cb841e2e140be800f18860e4c8488add0996073c31cc2f103321f543ee851711da2f92265c39305e2003c6218c270ede0f9c265867f0e5d132e1d9920b29ae2382107c20f09961c3c34983cd0f0a058211cc2392435156e3c98baa8997156c31c877d041e0f6c2ae84cb0b5e16b41508b18937b12dc1504639937a083c374855b001e0b6c22f94a71576528c0b387570c7126f62de855a89db13b460584e91719)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x349cb1480451e563cec22591e69a4f371c68d818b1bdd33ee4e886cd0b5e078c05e85ad1422526c0b88f3b248a284474c8d2f0ebe07246fc8ecf1e3e0824240861b225d274694786cd83c60f3c1d885ad13a117d664e949a8a771be40fcc6d50ce9078e2d781f90bb202f40f185d70a7630a41d785bd0b3e300402a8c4b155617d427780b91a4d14ee05e81e31216175c0fc85d90a760ec42de83e70b3e0ecc02a875f039213bc555857d0bea02e43668f151a4d14ee2eb83af0a7613ec2e0453b8d7a33ea0f1c1e30a760fa467bccf7076114ee29d81e383f2398427d949f03c6155a730c1f90db224f41f494cb076107e62d781f88a7740041f444eda0120ec20fcc0bd03f214ec61485bd0a2213b45204d358936144229dc1f907d214ec1d78cf78efa16f43bd80c7019200a40138087010a53cc33c453b985207e61f383e9017a33dc2d681f90a761ae42de877b193a529c64e890b0b5a17840a280550ebe07242fa83bd1282296c37486db123e1a7c46f82af06d634ac18f91bd0ad6588a29dca5b297a0ec20fcccf707d207e41d885c10a76533267bc3e919ee34262ab83af06b933de1f49009197b0ec435c85bd0ef63b024e8c6bd0db658446cc8864881b506469a818903263982194c52f081902f68f193b9197a02f484c83e919ee1c140978131243200b4015808b0112104c10083290ef61df4a79952e8653052c044808b07ce1ba435c958f0cea1b5437c9485193a237c19184c1055e300403181d511f20ca44e8904123cd33de65e85c082bb05746848cf71f614106494844108923f4a7f4c22f04563fa265eccbd1fcb16f46144cbd91f617847f29099277204bc09892190b7a0fa4016810f01160ec482086510e724a02282c1d510010c8e30e8471259902f68278c291e7a2bcc1f4828f04f60a241f380bd077a1b6caf68cbd0646027c2828937273502f679e961f0262022405e504f8b7a04bcaa78130a087043418840bda13211ac05e812f026248649e485ab005a022c82085d90872599c98d9620a08310dc2f085750e1e566281fcdcb0be22bf26b4c20f12e5283e07d85de90c3283c4308195031235a2815c3d5079a175a200c401157a0dc2575d02b113624bc1da8aeaa0572bfc1da924d17052a3e68f84090f262a3c1da8b30a04f132400c5023930a1bb457e478b8f1606dc0e08dec8e0b0ebc3828feca04349141e78a1aa0370f941df87812b6e48bc064930b0e1232948df8a10a02f03d444e501187820f82801c3c107cd40061d78c289fff00940974d999c1a08c2697cd2f1b313ff615984d49ff70ed454549998e9a15c42b980532b2a26627fbc8bb0ae53fd695186c72922027a7f9cebf03223f227a9c74d1ea53bee22591571df53fc6256888e9897312c8484feda14a25726cecd9d1ed6062c7544feb9d42366c0c58f669e171b6c17484de9cef39dc7854fa3a132478c90c813101163cc27a3c6f908a61b5421b4f038ebe1632734c6650e7128567818a151e360c7c80049af935e27aa6dbcccb058935967d18be488db4e342364d5b9aca39a40c88f4680ab356c02a4d798bee17d46db81871af13f9e3c688da9fcb1c2c3888715215d3f863a694750ae93f7e0c88dba8a771b5429d4fd18b2646ca7e6c4cb236514ee7d9853a9f8f2ccc598878f16353ece34891809f5f1b645bd86f89f57344c0dd8d3c9f4f36b480d82631fed3b76af58a369cab39540c28edc8a771af429d942b05293e8e2f785e700a93d4e2d885729abf03dc7a94d2f9a5e063c0cb8e629a5f34bc0c68d5e9e07285418e831b1e053e6607b94f525462d9a7a9cc5329f13cf6098812f010650a23ffc0f90ffd3cc629185710ae61d5c4664e8f9c9e3a3c1938ea09cef39dc0c9950492b7256c7544f2b82be055c7594ef581ba03ac7184e75845e39d2761c5ed0bca01526d9c5710ae61d5c21b48a59b66064476148a391462292751c1911ca535be34c8db08fc71f443f194d09a5734ac6b74e8784f60a3c34f4e718e0e1c2c2b9446d849a11b414a4e5f86962f8a724c55f2319280e01a80371ce11f163e28a0297b703cc77a48a5914a2f6c0a98e488c9b127c24682ad0c9a4362137c26f0c9626726adcd5b1a72061c7364d5b832206146b44d2b9ab634ac0c38e5e9ab706440c28d5a9ceb089c7a94d359cea3cf265cce6b14a511b694690df057905160a2846d1f3128ce01a80371d0d28465088a33197105760ae8d34941f3ef47958f74940b3cc477649ff9d462d424fec9ff140a283c18789fc953b4c3c54e4ef5898a3bd27d0c0f7055653e27cccfb102ae056c7404f97888a112482c4f95a1be43d2447c44b09e2223c77d4cad995a3ef27c7c5990b2e023a7c6c047008a376a7a4cfb51eda06147554ab18cba2ac279dcf751b46062c7594f358896111c81e4e198092011470c4a5394a63eea4dac9b51dd53cce72894971dad3cc672881911a913cae0c38da29d1336847b981871f7532d66ba8cb51f4539de73181891ced216e42d8e89060a3a82758cf731d62062c6d04f1f9232098c9bc4e75831a39d26bdc18f1af5079e0f081e69de73bcc8114f17847a080273fc23521c132b675981911b4513b62768cac9cd739fc0c481931cd539fe7a4818d1cfd3c560938b5892b7256c7d94f0b9eca3a7c0c28faa9e0b371c0c28dee827704c409792190275) (ReplayFast.packedGroup 6 0x180c384870f0ee2322c2e7946507ba1a4c34d879e99171a6438a9032989701e4039851a9877044c1884c2381ee314c5b3470580c6122c494822f0e0a00e48f34bff9b82065c68b4bd993f61e3c4f94b198d261a3458c4b9180f201dcb334b19ab461be2575ca71159302e45db4ab5a21e4c6405195b49557191c3374a8f88d63b7253ec6510cf129d6a10865b1995133626686d909920a8437c451189921442381c6bb0e061a7a507c44b1f2d274634b86911935226e44d8afe938b124c2e0494f92521124220894f1fa51c160ad87049263203416848ad8f1e2e2242fc6ed0819032606494f52be920fe7eb8f87030a3b221d5d085269501ee1d587170b5e01ec34d91268f671ecc18e831b1a863b440c38ee68f67162418f8d8b1f3a061c7ab43ab8b5e01ec1d591048947261c1488a5121e608121d5c7b300f60eac2518c288f6716bc95c807a8efb112c8bc44a3894616bc882807a8e0b05440af8ef68bef17dc0db81ab1e7d17de77581a51da916267778d4b030e3b622becc231ecd141602580471caa29d2251c07b075616b42a885c089172c642458e01036a3baa245c1a303423762200c0fd21790d9624c84892afd07e62008705138a3bb205ecfad063e3e7204cc027003a00941298d1480f701ec04c8a0f06ca14140fc8f3d017a486425185bd02624e8442f83e309160f0460044a381320d9403d8a0f017a30a49d083c107c5122e43090451af2370c2f88d7a86cb026484c807b07ae0f341ed81f90a0a0ec4098812f2432009416f85bd10be0064152913d03fe128c6008a8f12cd07e68f18099813201ec1ed83d5248a44a405e848b248a44a42be409980f6026405f81f906ca16242ee8d350bb61414a7a85bd0b3e28448228c3a8b1301ec04c80bf03f20d942828fe529e9141616a807a86cb0b94a7a835d0b7a1aec65c8a11194a357c36b8c0117863b3c2fb964283f301ec04c8a7d017f16bc2eb409980f60b541d880990b7a2b3a04cc07b05aa0ec41eb85af121616f405e80bf0bb617742cf8511013102fe05e807b05aa0ec42d7877d0b7a16b41e6847f14b6300462582dd054202fc52085f71c1502fe6008511159217646578054817b0b7c03d409980aa215c520407b817a01ec80b93a1017a01ec2d780992b6e02fc9f580c9216200948ff8c8b0b7a284480d8505180102fe05f81f9017902fe03d80992b6e02f405f85ad049a0d942de86c701860a4c013823b19850d96614824d0d7a4f04a5e40bf875e30a405e83af00f60f2c04c87b32b6e16bc2ab94cb048652544ab8018813302fc05e80990bba4bdc3aa85db077a01ec1b285af07ca1e141d886930ef6503c00c40bf813202f42ee92f72b66176c1de807b06ca16bc1f283af126202fc4978d710b12329a05fc9d11ae1026605e8099017e0ef467b83e4817f02f404c83bd017d1e967828e02817f32f41f2409981320ef480083e4813b0c9498d82bc813301ec05e83bd013216ac1b2836307ca532c1d794450db21784a53809d017e170204ec75b199615d40278e69066d02669e4809d0132441a3c5ced7035237ba382c1ab034a3b5a200cfb51e3606847b640bd80f64e8405e87050bba176c03d85af0802491489483d3091510064a0840114821bb42cf89d100a9100694b84008e0b01ec05e8705248a44a41ec857d8afa30a2382c0bd0b5e01ec9d08a5b0bae30a41e585bd0ef611fc60089d518961c1452085f715691c168138510817b01ec05e889d07a603f40f1c0ef0fd102f603d93a1017a16bc2eb83b10efa57b403d85af14b6175c05e83b10ef627542de83cb08ba521400c40bd80f64e842d78a5b0b5a52f203dc1e300f602f438292d50782322c1f0470580f602f40fcc5dd25ee322203dc0bd03c644a403d924503f2122e546867683f31c1405e85dd03c644a403d8bcb0bb6122c92281f9079e15f450893b915551c1605e85dd03c601ec2ed81f907821b9489487051796122c3c2875527722bac3c5407b817a1b5c0f19129248a17742d68b9107c22a3445687a5107e1c1ca4d8c9d0b7a124c33a83b104ee01ea5c8c3c101792aae6978f3b10ae3ac24e8c32d17b2397a48ac49b273520fe36b8b91127a0ec20fcc0bd03f2404233cc83f0df107e605e85dd03c6519481041e3a00602f60f181f9017a245489492450afb429433c40bd8b5e07e40f180bd079e15f448a83af13a216f496a49d18b561decb149129248a1a8c33b878b151e1d6468c871b104e0cec07782bc8f171e2c4e8491583f230a22bed1291fca4bea0fcc1e303f215f448a95ab25a924560fc81e30afa4022366ce2d1e3606d47b6457d81ea076c03a9129248a34241ae93c909361af40138025013a4e6c68a82930c3608120fcc1e322524914366857d0b7a44d41f090a50b5a1c1c384891503f224f248ad2452252526c07e8c9d0db213048478675055e193a2bec6cd0d72078c1e7857d2bd90dae3af815f06d51e2e7f588570e5915f636687050b5e078c8949245017a340ca4d80fd02e216b42de8c9d290a1764840908f0902372c4c28bff0f161d7c0e484ef155615f405c8915036e3eaa5ffcfeb0ebe07242778aab17fe02e46b18cfb836a34724e8cf7f1b5a062c75e46cd8b5e078c05e86cd1a5e27445088cfb1d62349c07791871e76215e3af88569a4f284474c8eb101d634bc1178d890dd2)) (q (ReplayFast.packedGroup 6 0x35b4a84497d802a03c44de485f87a20f2c42f8cb892772c1462b8b5691fb4264098812f23c6020c012852b20f2035401f463d8d9e18f247ac8f52a2206c40d68de491eb3ce47ed488791fa0aa455246af8d5e0bfa3f1d07f176e4aac53843df87720ea43f183de8f3f11c4aac4403802a1e7a155c2b717c9000600082ab0805218649d81a7035a3b5a201c8870c1e173c2e685d10b5e100a382c2a507cd100e84c8131025e4e840458083029600b401284350186035447c897d11fa253c24589290072100c430875f065a1a6e5db84e717a5100e00c83b1079a097c031891108050aae15580008c370f1430d8bf513663b622c4c3c517ea26cc0d98588887b3b8c6aa81871df10aae30785cf0ba216ac2d790992ac2221c84c8131025e4e840458089010600b4012843501aa030c47c88f50e0a0f8ca9483e907660b541558a1124f63a24329843d181e2bfc5f98c432bfe2e1221ec43d0d3605f45df8a452b9a2f52382cac30e0923d684c812f274204c4087874f0d0254c49c948878c1e173c380469b89ce2ee42738b99174a28fc34d8bb08e0316bc84c8131025e020c012810f01aa1c0488283cd2481000600088138b9a183a408cb892c4a2cc23d8cbb71d0a2f4a357c1b3038e1ec219fc015067e1ce4315870f0bae1abcab547c58ba2183a3d8cbff1c051e7e6ac931b09e51e5e4ed8e828c6702e469c44a7956e5394570443d96a2139c5a1430183662fd2143c22f23e5027604e8287037e06cc0e38de8850f027421e8f4d0376383a04ec09d050e129c7a14287834e06c46f8409d887a3f22000c0010c1e174400a85af013a02fca0592d906021c24634801903ca53d41438fa086030ef440983e4813b16bc18083b1013a31a416a8a7903cb502c3848910813b005418083b104be16b42d7957b05aa0ef4126866f133a0f9c2e286c3199e114c04e88650c66275445180190a0a0ae40f2409da816027498280188e2f3114a8a8bf8860316bc1d492d30e2a0f34a7a83d700aa242c3af825707220c040a48019054a1ecc598471583de29e4a0587148e1f005419f81130e7218acaef46af802a16dc347869d08ea11dc6d893d51a162afc319871a856f502c384803e8003000415b860e89e73fcc6d74303802a16c494342b78b5e17442eb85af00aa290422582b7028a0a342d78a41056e242c4f0830307ce49045d443038b5e2904815898112821bb411781ef0762097c4f49178856f0d9c1e583d708fe250437681ef1a3d0a363868cc883cb26044f089411a5601545078c628003000430780152816103434885af0b5617342e781e5056e0fa41b3876b0eca37d435189c90606228c06386af051a522427988f911fa018c488894f2492137c1158e131f2206a477e440d850e53d215bc5af28161c5a0f2c0150b9a1a2c347940b159e3a1c4e080c7010600940a183b10b5e1c02000d40b0c1e16bc2d585cd0b5a1c3c15b879700020f8c15583e880030054307869728161d741b38df50d460dbc18188a30186031c9ea80f704be079486f88f5000232e420686ed24921e9479a8b811eaa068c7cd47978d2e16bc38bc38d071e1c343898d930ee20f4438042b78b5a1c3c2d7940b159e1c5c1f383bd056e1c244d6870588d223f44948911088e1c123c2cb7717662d6a38bd40b07961a8c00c47158e121c02387c015251655aa384c1472a9e0522380c91103dd1a8e00a876b13a91a6e74692b48d33170c3e246939fa23f3210cc04d04311a360bb8a468c43178c657448d891a2a8230fc119167d18766ae88868c37069c6ea459785ee58c21efc3a907bd142e2cb9594869b1c441a644e18752359a11cc27d0471137e075870085a728948fa4207840e0b4a1afcb7319510c961d484e083bf00dc0ef416193962e543c78b96802b00540b08b90802b313c00a832482f303fc0bc432582c201ea0bcc45b19f9005600a8811002a17f430581610d361a3430e850d1632599c11e8179052a0fa400a85fd0b761a6438a83b10c4216da0bcc70f0e2a1c5c3849454802b00540b095d7002a1a4c34684df0c3900562dd80150bfe313a00ac01502c21a8c055c08b026100568d283250c1e16bc0b0835f0c36142c1eb860f002a1a8c043808b025a173c01280d502f1005634c869b002a29ac95f80aa8c3b05843cb461b8f3e183a1afc60f0b5e1a6c38b850b05060d7a285c1610d26186c346861d0f61132e3049186882b164c265435f87620f341c8417b8ad2051a0b0c17b082a05840b8949b082a05840b8817b21721a4c34686f902c210540bd8af882c3105490c835f0d2605821afc79f02f6142c349835f02c3475c0b0435f86be486420a435f8f3e10540bd835f099616bc192435f882a05ec349861b0d1a1874a2792590df21c3c349861f06be17842d78785079a0c9230fcf990b81105638787090ee24e8438787090ee2105430f808700e603f4783461f82f61c3c384889d0ee1105620a8c4e825314bc094441582f610543cf850b8aae4a8c1ae44158b5e003c384870f0ee205ec2e084150bb6058220ac32514b61c3c349850b0c3a187ca10817b0bc210541af87bb272a0d9c0a346218d32188430f81811a0105ee0bd8c4e98d716e4ad0479f8b5e296a0bdc7090e1e17ec3b893a10b5e1e7c0bd8325994a4f14646818d18d505ee384870f0bf61dc40bd83248f3f) (q (ReplayFast.packedGroup 6 0x121c3af87b085a311745af85152b6e301a020c001064601041b3837b2451010600083230bfa18c42fe845d17fe1d741f78b5f0a2a020c06b80f3028e23d401f85b12a4242dc209843511460104632892b0762187c5ab404191f22784020893307d20f9ca568393076608bc168872b07621f1412f85cb23e611244528fce85a308bc1b086fd105a20349ec88b705a215fc22286eb17322efc5ad8cff08c60de2318c82b2232117428a8c4f0b621d945ab876b06060e149b84323800217f4191850109fa18c4667862d077a0f9c5d483e28c5b51ac1db87151d76190447388eb02ee21dc3ed87e30f1a18b2318c0010bfa0c8c27e86310ff619fe6348bff1fce137e5fb8b8909be2cc2318c34f0e2a239c43b88170c621e3461f8bf716620e9433f47fb8ff620ae1dc86408ff7446460391e302ea339a191c50109fa26dc146947520f21fec3a791e30ee21a04191952118461b7c55891b102722cfcabd86ca86470edc19183e28ff705dc27e8501136e1dcc88c8c4f17fe478c63285f902ea241c6b98ab10cd20ecc3fd8ce1105628ac8cc88e711c2221428b851d06ee2d6a627d1e302ea33bc603cc0707d1308e14694750e9e1a0421c939307fa20647044323a8d60edc1c186cb07ce0c8c8ca4bff97ba303c5878b630b6b23dc89f8c7e887b0adc15594070879005600a85b486cb00541b24bf5802a3ff204cc01501312fb600a8da68fff00543ff4703802a1c0a4e8c01513a12d5600a8b5497630054abf4b91802a3922326c0150c992e0600a8c5296ef00546af4b67802a3a1a4e0c01513812a1e00a8a8696af00546fa46f5802a1bd25a8c0152c992bb600a8aec94ab005452a4343802a0d0a49bc015126d2d2600a8c5a84f3005413c4b3f802a577a14fc015053d2ae600a8ab8964f00549434b19802a2fb2586c015281d09ce00a8272958300545604b05802a55aa13bc01504ed247e00a891e83e300540f8426b802a09aa37fc0150dfd275600a89d48517005414544d5802a1352580c0152465154600a855084e3005413849b1802a26c233ec0150cf90cde00a833695f300546414acf802a2d9a561c01521dd0a8600a82a0956f0054a9f4aa9802a5852550c015198129ee00a963e94b700548684a53802a42ba523c0152249291600a95e0944b0054acc40a9802a02a224ec0150939276e00a953493970054a5e49c9802a520204fc015013d0b3600a82cc855b0054156456d802a15b24dec015263926a600a90d292a7005498d4887802a43521fbc01507ed21ce00a932690df0054991485f802a436a34fc0150d3d1c6e00a871a907f196c6824813a1f6120a3e2cb01171a592c5a8471f85f20edc667875b07ce0d141a3813d13511c567398709976a595c56e470183223482357c1911b511a6e1f684268c630cb4316cbf3164e303a307c71f0e522fda000c5b90001137e1da95fe89b70d9c16a83e683cb005436c86910d3a0792000c7c50001133615b809d0b1205240a380250106035223ad40b0e110f1e1d4946b07be44121d5c029005e11d46664275838a2812063c6af0a71000606380012b3e4cda0f2c4cd09b5031e30780c70b9e173413a85af03ca310c5c58bb90e2e2f540be84e71f0d079600080c709be173c2d585cd04ea16bc6218b8b177230545998bd503ca05f409a84e721323b7a13ac001018e183c2e785af0b9a07bc13a870117722f5438b84e7107d09d60f784df078e1c5413a83ab07ae141612b828d072109d642f83cd20560a34a7a8275071d031e063860e87fb044c90893530285031e063800107fa17342e785050c5a0ff4352878d17ee1a6c5e98b89176e11f487d88f68c5b0cb492e8bf3176a2e1460786b1073e485c65d45058002031c1e385ab0b9a16bc00084df03ca2fcc5c28c0f15fe347caff41e58002137c22c933725d6104c318862d03c9137e1b3874f1aad079601689c909be05243b2817519b635cc48881e505660a5226fc3b10bae53d40f240c78002183c2d785cf03de137c3808459082600a43c6869b1cd6290452983a9018d137e00a85cf0b5616bc2e684df078e116499b84130c6200a4016934f02921c5489e8b991236049c54d44df8b9e16ac2d785cd002a07bc1e38459266e104c3188029005a4d3c0a48715110e44f4273891b177e049c55443c788b253c420942a38f1a2eda000c7c510260002064ca71074e3112000c2a30002183c2d785cf0b5a0322176c0550ebe242a064c015297a03245868a1081930bb41d884df078e0ef406444dfa742544a1e3c953017d0c3645e8a2285db170c1768bd5182a311438b89b317f2310453d865110e630f443783c685db4b841dc89cb05be57b466e86db04ae4b4c15f83e70d421adca058391217e4c141a789bd00aa29044f0894105da141450788a311ce129c26f881704560c324e5d099274204bc00c83e7004a44f2064c0c9017d1ad68ce89bd0b461ad45d749bda332467438f8c328e131c2400c49b3977230d45398ae3214e2fe2151c0150002183c2d694bd137a0ec430785af0cae26cc3a7836725320a341f494f52056426415149b385be1b6c7d983e913664e8405f49bd8c1e16bc969865713790eae95d83ab0bad26f616f82570db60ee415f922b18d926ce00a940b1846031c5a482c0935b0c5c09a91191df118f639e863c82d700540b591e89303) (ReplayFast.packedGroup 6 0xf7e35886ab17590f1630f8a7a86f73384352919911c2145c2fc923d056d0da65e885cb181d0d2609c877707620cfe3b783e886471c341a24301878a0c0430d4313827216742cd82e90ede0f9c1dc81390b3a166c17486070ede0fa43bb84ec80633354967803085a31adc32891930cc633e215bc78516850aae80489cb097e4422151c74125590a664ea8770840b2ee41518bb483db24ec196417594ee0c3c54c414185e2049c9db41398b760002091ce8b1d8a3b82000c0010bfa473c02040a58f1a2e7a020c1390a46048c00085fd00821d6c2b99353089e029428783130e3e0322052c44f0bfa16e4052851516be03cc0a080c9086e0ef49b8957b0761050613a83b7180e4c1415e40a5889e04f42fe8fa30eb6148c2dc850120f6130c38f8ccf014a0cfc6b94041808204e42918123188a00042fe8b3311b605d40a0850f1f462b8c1a981ed0b6e19046868d6f0796242a0f6c37919b9050600085fd0082048c09c817511b62ccc62285b92c4e3e8c571835303da462c0a086411a1a00941e593c9121507b6291857105a2113c1bc85152b6e0a620bac8db188a13f427f907b043a05d490090b5180d05d62b884c523ee0a6209cc041182a048c38b8c45000217f409c8bf915c623f46208e811d9a31e463d81b31cfa3af41db8b8a82731c5c60a8c4516662fe457188fd18820bbc63c8c7b2bc9048e02085b917720004271812309fe0aac5ea8c150cae172c2318c3d0e861b4a091c0410b722ee45fc80010bfa138c09c85230e9a0194ab08ae302ea0d9c09e828d19de1a0400383e707d230d446083b30726048c5c5417580ca113cab0852303da589c28a83ef16be2aa48c58141010a1cd42db802b040a281c4d94139808216e45dc8bf9182a04e43a7836715c631043b887310e6a30d420590cb164a1f3a09cc041182a16e400085fd166604d409c8bd52c4e172c0a3843d1df2526485b81748273305459981350e8e2fe428e84fd0a0226dca3a90792232313c5c58ae314fe478c6208775076a1cc4a5a8c6721350326a9083aa8083000402081390a0e0aac291850d0a1e17f4271860f056e0eac79885b70626426423084bf1ade01542eb83930192480c04e86b10796466448588e10ebe145c40840c98bae190427083cb12161d7c0648bf6856f000402081390a0e0aac30784ff0bfa138c2d9837919ba54841899203056e27fa189c52309fe14343ad93530ae610dc09e883e856f1ac40bb89cb22da466447488e110ba145c87b8d25146a494451140c9976e1ac40648aeb102649da155c4ff0a1a143c4db86570976019421b86f7180e548209cc13900020104286850f199e561213accf3226105d66aa81911cb504e609c80010082141c27f85fd02ea4e8413a935506460aac26683cb1a190aaea4c85b306f2138475d892b07062fb213ad355055652641bc82ff11ea0f2c2538d590f2e049c5838bdd026a26b40d78de682eb05d413a8313056e23f4176432384ea27fc2e58b0f17ba0c3c5b14313a2320de414cc8f50ebe52b213acc130b962f4a0bac17511fa0aaa0bad49922320de447a94ad0ebe304c59884df026a13845758d54827301040ba80010a1a143c1b48ea70a0e1bc456786f30dee51d4146874f0ee20c5c37485fd0c3a456c1db891f0762237c09c85b710164f947049099121625041b580548273478c59f813904e90a5615d891e82eb0104000850709fe143428785fd136e33ac30e865728ea10ec37b86f30de219848ad9337123e2b3c0ba869d07720ec4aee89f1052905d62db8bed07f644645a389d102e901062dc804083db5584291935100ba41e2052c13d0e3e333c568870f07cd0176089918b23fe4772020c041000217f405281ed06262ed45e88463065a1ac45f989e513d2138c14c875b1f461c5456e909126a623a447383a5089e217440b851507de2d7c23e848301e6101c05c8a6f28d62e140be805d0c7232640d781d112a20d5c9d4431383da148c27e850120f20a643ad871f199e4d4c2b984c3027a1c3c6b94299865a2fcc59687152ada2b720f6cbf3176a148c27195610e9a1c24474832310ba589c5e88cbf18621cd43408771065e2aa2052c78d000217f402080a5176e138c1a48bd308c61b440f6875b0e2a41fc570935311d223ac1d2841d10ce1f6c25984b5036206f40cc41ed97ee2cc40f685b5171107b65988bb717a6118c5fb860f0d4a138c38a907f15c223a447383a505de217440b83130f6232fc24181ed0752094461980ad2a460a642e24349800217f402080a50f1a148c27e850108e241e4a4c83490eb61c7c9a985730faa54842618113027a0ef467383f300610d260bb8bf7176e183c598834911ce238447588170a2e1f6c63f8b8920fe2b841d28bb305de1f8c6198313075243cc0f6829886932fdc5db927711ee03241ef8b88814b019422795610a460c8cb13851507de2d7c04280f3014a42640a0918b155200ac2eb85b7013a1cd41028a0707720ec2191c065089e5584291850126a241e426289b723ba462c6588906808316e402042d18b6e12fc01f4275869205d440c426d8a7209d417f4041800217f4191804105a218b41de826d013a12fca0580f30b6e162428a852b09b909b6a9094bb133a09b21bcc0f323a10b4633f837305a2343432082b707520f2c38a88fd121623a4155805510ba)))) (q (q (ReplayFast.packedGroup 6 0x155402f44bb809e013401f801f003a060c1b980512382017c06384870976139c4cf471580e601d4a1a470f933e172c4e340518e1e01443058c6e8e1f01d403981db00a11bf6029804f1faa3be47ed8b7922e10b1e09680c7803e00740c1804d009e22d44c082ff03220dfc9b640779fb63f7c766405180ee007c00e8051030611ac2a84051809a01dc039801f003a060c06180510b5e47040638383058d1b760d68e0480a31b7403b801f003a060c028804d009e1bf41bf8925074e0bb62d7892a80ef1b7403b82ed139e1c26027804d007e1734039801d004601e42fd85b92382104c061891b1252015449c852f128e46f2176c6dd00a21ddc5ec82ed00a201dc36e89590dfa249433089d70e4e45041dc897885db01345594077809a013c1de801880a3013466e807500e6007c00e807700a21bf416f86db077a42c40c1870912e228f449e800f12da04b41b8943f05d91c2602883bd0dba27ec4ac800f13e60c3c4dc46fd849a0b6436d91668de3014c02790511e5a152482b437b8db60dea028c051009a572a163c051009a1b6c16344bd8db612f236ed5b30dae1b74026807705be0f048fa46eb96ae581a371c5230e9a1a0236fc1191672060a369c04d00a62b1c3718c4a8da32e0c35acadb072a29b2358c1b11b8d026635e8099150d19c69f2871a897b1af480489cb0cae239422e84bc83cb4e140f244d589aa2b7c2dd807b239e2b8226ac4d52c6a2b8226ac1c9129207243bb86711d9e1b5cad983c1239e57b416f8a8d08ba1434af943df8bfe0f7a149c6e50782322412682d51956135451d82928d5706fc0dc8f1a8cff3d940dc8f0e8c531b9c314465f9f020f3c7a6409f813e11ca318c0ef0bbd18b67b38f11036a389230ecbb1167d0fce01f909907e5186e7a68f77032606547378d6b2132183e4a9803e8bf301ec8e745dd801e12ca2dac1132471131e22e8083097a2fb455e881d098e1a7a2c4c10b23e115fe225815f0f5d143e9fe84152129133e32184cf0f71143626489b08a131d343b8906d0589141e148898714a23832280c45d10310f1ea9083c7281913f69e4835d0f82245427cc6bd013113b61218cca895b13b47159031095a40ba276c4ed1c4e12ac71444ed895e257a1f7c3ef2059138e60d8de689c307640eb808e85cf143c17344df89be164c6ae813889bf164c63044678d76119c36c88fb013e29549c044dd86ce013c0288e08899b1b9c37090d889871d4432744bb8b2625ca25ac7ed096712cc0e4440d96ee2e0420644b386960a8a253d1af161900062ff85fb00011186151859317ed101e4de814885472fa41518b531066220c5f3807b223a24bc5f142a3955a2fa48e4840717c656cc5818bd7076a101c5f195b3160604d425a8a49266620d441088330546072221ec7511511101e4198407087a0ed4581440783920bc43ba90a92392473c94b873b0ea22f5c5818be10c2a101c46785dd177910f60e486e9087624fa052c0a5174616ec21e40a5974a11840528a95097628e42538b37174a12cc3a4875517422bc41da961b173a1adc50644bb974a12d61e082aa896742a45d244a7974a10f42538b9f0ba24472253c4a70f1a2e82253c833174911f666e95ed097e291a21ec43d17462e6c5d2878f08c320cc5d0443d974a003c5d08883166e2e3c21dc00f00f60f22219cd05086510d630a87430a12233a203c8af11ae22cc41288ab0e4a0d4c151957d1189100e35c95ed0bfa473a1fdc6b92b660b7c1e091cf2bda59045a6425385ca230ca488ace849f094c12743f387e63a0c6e081bd1cb90fce1f98dcf034639ba1f9c1b1034e36fa1f7c5490a8e40ba174c5910b2a0ba21bdcfb305810c36186837b07920f7e2fd8138878f4e0c26c86df2cbd0f1637384f886f704e42fd830d06261ddc1e285b90c5a0c4c1868139078a0a1430385fb01920dec1e3879f2976117c33b43c7900a02848e88d0b077a2344b2f920e86f70c4c1868139100a17ec1bd8167028600ac012852b199a587425b83bd01390f1609c830d283a56121bdc3bd06010d264308f771e4a06847df430d862604e41bd85b90bf60c3414291cf078e0ee43ef864107c605dc1c9860f0d4a466447587db0f1a1f8a186c139061a16e42fd91cf0af60d245f94235846a53ba1bdc30d02720c4c2fd91cf18d22ffc3c684de861b04e41898285061a0b7c1dc894c861b04e418985b90c0e17ec16f95ed2012473c35b9203283a45b41f386b50f0a0ecc470817d0a2e49441864349981e2ed41a48adc862704e42cd859d06260d9c1b4cce724510d2628e833f8e525704b2b4313827217ec189859d0b360ee4673864107ca1d9c1f3876d06050c4e09c8313076616742cd8ce726050c4e18981390b26493c2fd833f24461d2c3038bff06d20c049ba84030b72172c1a486df270602840c1876905990da609c85fb0b3a166c2c9860719ce197c66c92230cbe1d2c1b495210b620f141bd8100878b1b841e24369a49e00fc068896b24320da21e2c2b501a25034327437b862204644374349977e1ca43e2433f827216742cd8ce70b720c4c09c85930bf60324a92965f06920dec1c9833e86f7164c30385fb10660f14907837a878b0ecc981437ba4320dec39a92370ede1d8c1f483c505120da65f2894114821bb41b4437b86f6338457f83df233223845c2851718fd) (ReplayFast.packedGroup 6 0x10541ec83db0ee21cd43b38569104e340c07a82a30eb214fc2e08479024a16340938acc8b1b3af473681bb1b990496151858d024a057c7318dc503763a822c6c0d70b1a1e9ca8b81bb1ebe3fc47b0458d81ae1ddc3b689890f0a16342228f83037638fa3c2c03301ae224c41787b1045e1e141b08a0f088a4f8c4d047b19ed2062c7524785912208bc4e688b68eef1cb43b6c6ed1df51d9e259800f0aca0f643a684150ee251d41ed875d0a7e372c2ba84030b8237f423c87670802195c5a64767930a2bf481180eb1df51596259800f225249143ac82a30aca17043b380f5202e169c2508b6b1b961db43c2877708111e165bf90348ecf1d643b3889d230e1db470b877708120a341c54777851a4d823b6c00f0ed91d9e007875901f61d9c3b6ca93210a29823b3ce17114e441420445658966003c8949245104e340c07a80fb0b822a7441380fb01ea035c89492451a06058c259800f0aca1cd420b802d114e48e22b2c55d0aca1d343ae89d5137a2c6455489a91a5e2a4c18b8e191b123ac474c8f2b1e76112c8d04759906612ca3aac18100390bf63ac82fd0e35014e02981388ea3182c09c42d985b20934ae347438eb2533c68c91232a5e28b442f81428e47003c5c44721903e2b3238fd66524dd0d160ff921106891bde39187250e422aba320c75300f643fa29ec5930271066e0c0819a887b06347df44038e0e51821fdcf43031a39ea0b0cb9902c220cc5ca878d0f2614f45cb416182c22e4c21e8b9908060fea29ec5bb054505860b096351731058629e8160887b2e4c21e8b988867196436a871f010a10ca287c3c129810bae3448fb2846720843f042178a4617342db8607146d078e163867880e32db446083670e9e0edc17c807103c60f9c119864128ea023c37b8681043e4e4a0f1c0fd02c61402038c367076e01c410b81d901f60f842878367042e078c3a782f928ea1a0403e9388842f078c5b6807111820d9c3a782f925a6085c413833100a6232c3b88681000e4aca0f1c3b716da01c437e882705d6078a038c07106ce0edc1f18b6d0e86105443981428e870d9c1db83e7118201c43a18b6d0e9e0be4a3a8681000e4b4c2d783fc8e870bac271407191820d9c1db83e716da1d3c04591af0e6a5614038464182ce190229ac1270a691b7ea7693ed0a565872233c3b905aa25a44a9850683cb272427d846703ca252a00ec01d0dbd026600e809887bf00741ef44e1803a1382000c01d0001093e00e824e8063007401842d1803a0b4239dc01d1e150da600e836885d3007417440c9803a0322020c01d00810c4e00e8312886700742194139803a04e213ac01d04e90c3600e830c875700741d54179803a05e2344c01d0d111cc600e8ab08e4f00747c7471f803a3a5a332c01d0cc91c5600e8cce823b007408e470f803a2b42384c01d120d1bf600e8d5c8de300744f146d3803a2d1a320c01d10d1169e00e942c8b4300746434555803a269a28cc01d11e1145600e8bcc89c7007475344dd803a190225dc01d10f90f1600e8d0c864b007464842c7803a34120cdc01d1a0104b600e8cfc818f00749f440bd803a33ca047c01d19dd01e600e88e280eb00748964073803a339a029c01d19b1014600e8cd2809f0074666404d803a023a011c01d136d008601087bf017900864da8eee803f465c03d911e803b007403a80730046076c026804f018e0ee400c401d80460144010801d001e26ba00ec01f003a060c026807500e6008c0ed80528043008c03d8020804701e40118021018e17ec2dd84bb09ba1c22063c5af004101e62e8802080a7013c59740238bfe0086029802300422b1c03a8073009a013c0ed803f23825264063405380460084563805300e600741e280c3238201e430580c680f30084563804d009e182c01f40238042014c026832b00a6013c0968571138e00840118ac70c1604b4029804d009e23d461785450a8e06c46f040238042014c027812d0ae2014436989c70b8e273a010c053009e04b42b8805100ea01cc03c802103b61464011819b0fda26ea0cdc5cb0b8e2642011c07300f20144010851900ea076c029804f025a15c437e81d51376138c4c8402180ea01cc00f801d009a013c2dc80c30aaa0084163803e804316e403c805100e614542aa85a709c625ec00e80c3025a007c026804f00421a3437880231dc635540c180b91212066c1924023825a014c02681c11c89008603985a70aaa00742dc80c3025a014c026804f079e048c010818f1aaa06d469040218b4e155403983d50046008400e801f00a201e42dc851509c626541dc81831f121bb47b144e3825a014c00f801d009a013ca2c84e30a9239040da81c11f0a168437845a78aaa01e402880730b721454029804f025a15c400f801d009a25fc4c789bf09c6139c72181b503823e248d185a18772060a2aac053009e04b42b891cf0e1d0e3e1c783d3051912ee028892713d504b6096807500f216a462e85a0825b16e438a812d132e25ca096c075003e04b42aa801f003a013c026803f03060dcc25d80730186014406385bb124e121a2aac04d0976014403a807300a601e428d85a709b2265c2aa44bb897631744b9898c8977014425d8ac70c0e312a25dc71518ba007403980c300a201d403c8515097616822aac07900a201cc28a804f009a0074061801f27ba)) (q (ReplayFast.packedGroup 6 0x8b41178cb719a2117c40c82d7046101ae0308229044a01ac66b8cb70eb615642b0832f1542117c33e406b8452507466b4061a13231c401a8167062e016430c861502a2331402482130fe601ac651819500c2317c06d87a3087e16940e88ced088e110c67292ff19d1074699081b119e901860ca83170c3218540a88cc504261fd4024909918e200d430b93ed192a041c3ce809500c1065618b86190c2a054466282130ff2215430b853f0aba04fc2b08cf519d2504c2148ced095212c462f92f706f24df2035c3170c3218540a88cc504261fe442a861700d614fc2ae856119ea33a4a09842908be33b425484b10c1a26c462f406b862e186430a8151198a084c3fa8049213231c401a861706623254083806a82a30cec1a08151194606540e8870b03e10746304886f0b3d06560a88ca306764264638803500b2185c30a853f0ac233a4025819519ca1104213884b0f46035c26541958ab2115c437942e82a3059c19e8cdf02a206949578c9482a315740d98cf4829f08a41168cc5196e0cec1a086708217089c2d08cd080b30164651814f19020554638815b0b12335a02cc0590216335c0ab815118e229ac640410ba74231c40ac810b19e10626034879a8217509c02cc05919e205640a98c7121323202035c79d00d3025c04a8c5f00c3254c628405980b232040a6921918e1016618b806100b201a430c86170c2a062462f806b0206044c0858c9518e2025c0ab879d19ae1fd419a8213198901ae18b806b00d2186430b861526b6002c29f8ce9084e214c3fb821303a1062603580690c2e1854077819526b6002c29f8ce9084e214c3fb818903a3331419a8cd72132055c638419580d601a40a586190c2e1854012810b01aa31c4254815719ae0cd466282110ff2215421284ed19d1062630c86150421049681d8f1b038638b2060c0c1024a06b40d88d4b12a63772092cd5912a636ba060cfc91dde35dc0e189531c0902d681481c31c4901fe05a93b900fe030476c80b522524914259875d1cce06244a980f5202e169c2b48f671b9604946b781951ef61cfc2a48893161220bc18f883d1eae3d4486f827928da477a0cac0f512a615a409290171ade133c20689c107c1062603f80c11db2399c0a68035008e02d489484b30eba358c0cb8f6d07b20f6c7b38f5d045e038c0c480ef230e3dfc0c78f7b03263d5c18f90dd089611247be8f790926174a0c9d0bf284a192c349802f09a210da0c7c14d006a011c0c7418980fe358c05a8e67032e3db41ed8f5d01c60f647b3822f01823b640a68035008e12cc3ae8569024a0af40c481711b9642fc7bd818f888a15020c4c07f01823b6405a8e671ac6065c7b683db07b23d9c15e8569024a37c47ae822f029a00d4a4d872d20464e5c85f8f7a818312cc05a800f2252491484c92d102c648e40ed80c709b502d603f84b30eba3d0c0e981d1016a4264733847f032600d44a98f491be20274022812513ba11d49aa8147029235c423584a10112020c01580251ef22704060852f089243847ae8e750b1d02d67a181d103a61d7418080191db2254c6b1847f006606547b693a10afa062405a843f0a1a4864552844b13250626117822d0452279c7a896331ead02d602390dd026a514c90c899280ff01fc293847f14d6063c05a93a11f5902d6293807f08fe15ac5358019031e35dc13e800909661d740c481f90e6600cc777804702fa054405a8f93045a14448728a6523e5144600c917b054a18b213ec0e301ca3e947e286f50a22132424c897c816b3bbc0a88d770066006423f921913261d9c3b680e3016a3e94b19827d0f6628623b6c009008e514c29f8549026204bc7e1808b005a4f6a3b3c22f04523e94b198f9c8e6711fc386871314a5063e0d081871a9506260c781891aed18b63d98ae88a4f01fc259800f0b0e426496881632472076c26dc52701de136c5e34587a2521d7431680ef0bbe076c44e91870b0e052c62a850d0e5a1ccc023876d1a66366c6d68035031a112c70b83db1b2208bc075876710611db60238033031e062c0728e171d7a3a841ed844b1d3646841178767826a514a399ce530316352a316c58d031618b49dc8e528c5b06d49dc8dc88b1b33ec6a5407f82fa254c2c6807f248a44a407a80c702c615a4092862d16d61b345ae8ae9031a04d4729462d80fe03d42598953248a44a406381630ad216340928d6f202e18b40a585a707b60a344c288d5045e2d744b28ae909fa270409a8afd2046133c6ee93971e4d01fe4a9858d013a00640c98125028e05247a484750112020c0158025018211ac252807f157116365358af30031161e0dc8e530316254c6a5456b94d60c042ef80ef0ad3161c282c505037a06e46ee45059be2070c76c43fb824e0a8a14cc5050811049609280190aba35c426d84b30532003c1fd81a5035e36fc15185c10a5e12846f943fb801e00642ae8d7116e20a8c29785c109423d140dd8e068533049425984db003215746b8856b07f62dc414c82a30b8214bc2508fc087f70fec0c281a31b910fee09284b309b600642ae8d710ad6399c1fd82998e660a621fdc2a30b8214bc2508f7883270fec0c481931ccd15966ca81a5035e37b226dc1250bae01ec3ac847f001e00642ae85650762136c204456584ae0e4438689d505190496922912909661d743a6800f0aca) (q (ReplayFast.packedGroup 6 0x1b465140af80d2185c30980db19da116c0738ca302e21834057840f08f24bec2d4935d0b8102be06d8ced08b6039c651817101fa0134111921918e211040578ce90fea1a243d487eb19ae04f465b40e781b601b467640db80d2185c3098447081e11e423d8c51286e328c0308c81281601aa03ac1a1192901b60308c81034206a40d68c9518be4e4467a406980720184640884710821fdc0348ca300ea10fc0368449088e11046788ced19d2036c63880d701e601aa06dc0611902011c30c8617020a1e6c0d480910df6317a06bc0611902186430a816d0a32206466b8b29198901d60348ca3109200e40308c81008e01640d481ab18be337c1548cd101ce01bc11382b5198901ae0d48c5e80d3211c3fb8039015e01a403a8cf10a5e31c40b490b700d6325203ac8470fee02bc42287bd109200e40308c81008e016403a8ced01b6035c07d80ef01ea01bc6688c5f18a2042c11593ef198a32dc12f823081b701d46768171108e1fdc0578841109600e40308c810c2e185406d8ce928121ed42128cf50a7e12a43018ad70bc1036e42480611902011c02c84511176088c03780df01d6317c2028cd080eb05c442387f71082212c0308c810c2a03f422d860d033e14fc3da8ce90d12206403a40af80c2320430a8449088e11046788ced19d205c407e85010d1201d63d48cc519ae305c65b4069908621ac420884b0072018464080470c32185c30a806918e204143cd809100ea325406d8c51012602c40578c5f28ca03bc254842519d2213c37d8cf519da13c42f185e5230e33c206dc06910921f2c0308c8118e2185c01c8841008e1864082879b182201d464a805912a6517c62f80db02de335c1848cb704fe334411780dd00dd036e03a8c95012f31ac313407598e201840bb818b012e31443dd8c5e80d3210401c80611902011c30c8617260e040c086879b00d23252035c84100c2320402386190c2e04240c4406180d601842328c7080c3018403580db19ea058c03a8ce500b21854968853f01e2213444687b519d2158467884490a5e162c2f185e5293633b2078c06100d616d464a810700ea339401c86190c2e184c421815119e21584674804b08821e742078097012a11e462f89c318a1036e035816300ea3394030861502f629ac96889dd19d231c429f8cf1088a1a6c8da80da80d7328c030806b029e33c2035c06b00c229ac638807519ca0164224852f01b6210c446858b030a14fc07f406b80c229ac638806b01e233b2035c0610be617b40358cf080eb018407b9239004a01d464a8a6b18e2062c09fd41f18a103de03a8c9500c229ac6388185194501d60308a6b18e200d403a8cd1027e33b407580590b6a48049ef91191946335c678853f0be608bc22580f7112622443f88a0b116e04f46748049196e33140f09424829f4f7c4ee8c95034e33d209fc14f19460184535813e829f115403081631a0603f4535814f0de2335a0a7cc710c2a184c11e8501196e331418483ea827f03c463840ffa232325207bc57b00b204e410640f1832206146289499192901d603a8ca3213231c40c8818518a2325407b83c280eb03ec0b180e880d7277467a406180d6331409f81650666337c0a78ce500c2088c1138cd100ea03ec07881d11945018684c8c71006a053c672813f02ca01ac662804900c233c418b80590c32185c30a82130ff21fcc3fb8855032a08ec0fc8cd101fe33b422593010f5e314406b80df089a317ca218ce881ff115407f895683f304fc0ca823b062e186430a806b198a084c3f9909918e200d40a78ce50666337c024806119e20164a508ced08aa340c4ab8ca301e607460d78c5e832b0c5c30c861500d6331410987f50fd6053c672813f02ca01846788613196e07ec12f8195089633b4047824319a222841318c50832b0c5c30c861500d63314109813f21321fdc6388035029e33940b2804900b21ebc06b86f0829f053c0308cf1089201ac66283170c32185406d88470fee085209fc06b198a018467883170c32185466b822904261fd4421909918e204fc67281518892036a09fc31719ae01ac66282290c32185410987f5213231c43f5813d196e116431a8f1d005e105a09ec6190c260c240fe40e9848201d206dc6170c2614bc208406b866a335c1a0833b062e1864309806b03a20d0419d870b027a03a406d8cd100d608dc19a8cd700c233c418b80590096111409f8ced01d6054467283f511ba32dc84c803718e20c24862413f88ba340c65180e702a23394249951c827b036c668806b046e018467880590c2e185429f856719d2012c22284271096426463880350c7e52846518ced08ba340a06dc0db027e04f40478ced03f2159c2928ce9032a037c0728c5f043231420fcc06b066a335c1a0833b062e186430981d081b701ac19a8cd706820cec18b86190c26036c0e8c71b27ca426465b8c71061207f43f5882906b5036e1a0833b0e16045c06d819501d333a422983f881b70d0406d8ced01d207c465140db846e11746818ca301b60a9462f419580c233c4222804b00d60cd466b80590c32184c0a88ce504d632dc84c803718e21eb418489aa82a3018467884450096016430b8613007201bc42484110a5e053e84c8c7080d70cd466b814f045a08bc08b8cb719a207841538231064a09c2030c16700c201ac662833519ae) (ReplayFast.packedGroup 6 0x76c0b1936101cb184457f40b380da0f6c61490a501f654bc0ed400d801a05a406b400d81660f6c006806d05be2fc41d68c2881670f7407683db2442003616f806d07aa44a4059800d0eba42d45468c2881670f6c852800f2945003607d806d03b6058c8c382d501ca02cc1ed83dd07aa03c44198a11001a407c6718a1520723c6c0668321063202c47f78a13152220f4123882906ea1f1c41a80e9182103c607d806d03b6058c16a80e507b60f741ea84d5142202c40668a1481d314c429640e78b42106a072c0e7062e0f6c1ee83d501d20ed40788f0f0b6a4b4488280e481e304cc0e08a15054a388a074c0e7016603a418582d5062e0f6c1ee83b501e242941d680e525a2467c4d2832703823f741528e1081e30b5416f806d07b603c46148bf1073a252457386d081e30b541ed83dd1066311c91080ed8b420a32074c3db05be01b407680e9159a0ed45f88a8481db2b745f88ffa81d31e4c3c884d5001e20cc57140e7816601b41ed82df01ce0c1c0748bf1075a1c82074c0b301ce0c1c16f806d01d220cc26a83b5150a1e4c54540e98166039c18383b51521039e18b83db01ce16d49689105076a0392073c3db05aa02cc0ab831d07ba0f5450a81e9054a376c0668efd045a039ca2f8d4918b220b441e875f0b423c8a073c1bb1dad039603682df2392102468f80df8f221e4c3918b8a81b71c445e340b38166058c06bc06d2171033616a823081670f541ee83db019a031406d83d507ba3a8414e806d07b603ec8c38ebd0ebe02cc06f828d0712035a06fc07b0392179c75f40b3a14a003c86b80b281b70f541ee83db019a031403680fb01be393c06d9187214a003c72c90d70ebe392c18284d481bf0f541ee83db019a0314036831d01b6003c03d81c51d51036e03680fb230e0a741ed83dd07aa035c1c4828d05be2fc461440d785aa2842066ce9f1d560c7472840c59d1e0314749831f1ca5031618e831b1c9902ce26a80b190b622c2057c707064502ae1ef963a812336bc68e81c31a95023e38c87131fee30da036c5bb277201b407d82db03ae023c07485a105aa0f6c1ee83d52c6a075c66583df012202ac05781bf037a385c9f58e2c815f3d947b98e651eea3dbc7b88f2b0a5e0fb421140ab9eee40ec76d81bb27d638d204ac0951e4a3ddc0db903a812b1aac3a28f6c81230f7c0eb83fd241e15c40918bdd28ca24140928075838a071c6ed406d85aa0f6c5088bf11d7501ae035839f0d6901ae51783a7170501a63768d1e80c302ac28640598e9a10543b840378992181489489b0805b044c642400d801a01a4672845509264fc4006806919ca115403a806d1946124c97d86e901fa144c254805919e2036c0308c81005a31c40828037008e186430b8615283e31440358ce908522134429879d101e041c62f84c90dea15c466880a501c602cc167406b801a13040358cf480eb0034036860b1945016602c807518be01a4672800d08aa01b44d8860d19450166006807518be03cc02c8ce900c232040348ce508aa186430b86150952132467a854b0852214c3fb81ad038a328c66f8171056a0134b228cc480eb00340308c81038633d4300806d023e328a02cc061190200340348ce507e24fe467a805900d233941f8800d27f233d40358061190206e41bc8c9480d70184640800d098a01660e18c5e805b4864006806919ca0184640805919e2036ca43930d19d200b422280af260e212c651888b0342325409c820d0b5e03c201bc06919ca003401b8cb70066314424b92ea80271d2c3ab85a4801b003462880750122328c0098cf126ea0644638400d80ea01ac0488ca3002633c40348ce500c2320407681ab035a4bdc66f8cf5001a2fd406286c32ae901ae0488ca300c201ac64040758122328c0308075190102460348ce5002633c422b8171012232540588c51019a317c077804d012a062c63840cd80c206d464040958c2e18640308c810122325408480b118a200cc02380950f3a1fd40348ce5002633c422b80850446035a058c013286e33c2048c01319e201846408609230e03bc62f85af038633d2009c061190203dc6518013020a04240858c70802703dc651813d19da112c0308c81008e186430b80db012232540098c5f01be070c67a85f10206222c448879b10a2033404984f118a211e4ad0401399da03dc65180db0122325400985e501cd004e67680f71946036c0488c9500b2053c638895318a2519425480e5027a112c0348ce500c2320402386190c2e04fc3e9801300de04dc058888f06aa03fa09fc44b00d233940308c8110e2215427880af08f250546744091827a018464081b719be112c0348ce500c2320402380590c32185c1e98cd70be23c0c445879b0122025409f414f80c23204a578c95037206d467a8c5f01de2b1209ec061190200d40198c7118a2254c62f81b50215036e0308c810a8e036c67a8c5f036a16bc64a40db80c232042a380db19e9042ea578c94820f01a46728091012604fa081c0590bfe083207fd15319ad03de0308c81034206b464a80e78b5e33d206dc06919ca0184640853f0a92485467440af8c2e18542a4842680d3018464086170c2601a40578cf1089205442078c7108f2036c676847b18a2502c5b48c5f0352328a06dc069015e33c40a88c7101ce05a406d40f18bd233d2073d44101b7))))) (q (q (q (ReplayFast.packedGroup 6 0x2246a880eb089608bc0b48d23006a052c1b0882d000a22dc0248d42820f012c02480451a9e350c689823105165192045c17102c605bc6a380891aa2354c10a800f10ad00160b18d450112354407581711aa6112c0b78d47045e05a4691803500de34f40a5808b105220b43e388b7009601140028d4f1a26041ca3287a109a60ac46a6864d28a108560b881631aa602246a8844b02de351c6a2822f02d2348c0a585f10ebe0a8c2e0812708f20d84aed84f68113058c0b88d5302d2348c0378d3d03ae085400780890b5e35542f382a2842b058c0eb816f02e2354c0378d3d1a8e1d7c0e485e70b5e3552106c6e91579022629785c109263532037c16302d201bc06581bb036a16340448d22831b112ca2985cb09e901be0b1806f02d2348c0c68d55037e02246a5418d82de058c0378d4703ae344c0b88d5302d2348c0bb808b0a1a35440448d4b10ae17c4146936110660a62044c3cf031a3522037c17702de05a40dc81b70112089c006806f1b360f3c697406f836e05c40378dad079e08ea037c1b702c605a40378d110b1a0f3c0c68d1a80df06dc0bb816302d2090c1e7806f1a6200dc69b88570be2003c5308215152501be0a5820d00de06346c7803701d63682106c44b031a00dc6d0406f831a00d40238d8f006e08bc3af8da100de20c42f88895026a0832121c177006e36ac42b85f10b0d08ee0b481711a7206346d142279b5e05a469d83cf031a3692044c08901161382112c4af095638da110c2fb2b890866b178b8c818f14140e281c7037e374204bc40305f901d670d86ed1c6100060008097018e0f4c006807505d6441a0f3c3d9214a1ae42dd8087113901d61ec822703ce01d20d0c605293501d60fc83d907a6003428380c7044e068410c822506e20f2400094af07b20f4c00682210faa16ec6c08074844b1c2426c40759422084c03a8e2d0d0a12c481b407594220af419a879500ea015c75a8223824e284a110c22706e20f64839421987b2086444e41a1834213b40ec822707b2079c10cd5b7079230a48528abe834313b40ec81a100f5079e1b3822083430d9c1ec82270441031e00083d912a603bca32821903b61b9c1b187090b66173c11140018342254c00683d3057a068407a8227044a031c1ec83d316d600340f3823b06e24a5c632800084770d9c32e932e80030f641e99017260a000404a4235857a525415f4225844e0f6485281a1202e03d42df822514b2030a0d0c22703420f64110422786c6089a112c3d9001a08942df92d51fea030a113c36d2c0d08960d0800f2c0d06861ec83d3001a0d8c95b8235047606847f680ab044a0764113422587b242941b38abf113902ae055843a83434a5c11d83d9046a068495b836707a630a40ec93a128e2089211dc36304760b1ca4d423b801a06841e987e8846b06841ec92b706ce0f4c0068507057a284410f90a528821fa433741a187b24adc1b3836307a6003407781db252e08d42838a11214a08ecada8259256219bc16381a0847728443848c0b0e8619ba11ac23b07b24adc1e9800d0a0e08d211dc3d906c603bc0ed83d3001a0b1c7d985ff126a0cd404a423581de089e9d0822587b2076c0068e992882132c2ff86f109da3ac479d8edb01d61bb45c28a6f02fa35847b78f71017221b2110c219220a00341e9850706e208941138a1b001e510450895ed277201a210cc3d3001a088412b822906e2089c10c82bc8453021411a4221aa421f5400683d3045222748949245293603bcadb8225057a003c11090e10e963adc59f82cd0e6a105c4a585c0845b17448e64229848607643ea800d07a60dc411382bd0e620882113c00d07a603bc113822929de028412b81830232046c375422986e203bc0ed86fd001a0f4c2838833001e44145089441274201a674c8e1700d23ac2113c0ef044a0ae415889db096e1a7a112c371001a0f4c9c680ef03b61a3c34594410bfe088cada873105a5088e66584d6843300341e9937f0442095c75b80ef0cba0132108c21104a20864111822501ea50041dc937f01ee4e643338022844b0e3c1c64223a20a084407a82512802088ca35816f04760dc2111c3b901ed0866a1b8210842b0a44984823d0945084e6dc8bd484230a449a6825121ae0a5c1dc835e83fb54244648dbd035a2602087c12b23e2043c1c541fb8b6618720c2c61b07e6061421e41f987be01ea0e8c07b1ac906aea57812b180d069e07193452b2d068635c9114816b02d4788419f801e583c26f8609062617eca55857b0cc22ee45fc8c15243e30d20cacf210dda3c220c4c7150a5105ee1d480f682cb075c0ec866482b316ac027415192fa00fa043c087010a03f407d853a829f102403f412980e20d9c00783bd025204fe1de82aa827b04f406e944a827b386c0718d1a826f04dc82a85e720a504de2f885eb20ad04ce1cb814082530ec407b41258bfa131a08fc13307dd02a69a1864080a301440cd409f8152027a085c3951219042633082d0820f056409441058c0a1002081c6f7100503fe303875081ef0f8400683e281e32ad415e40ed8cc229f2074c7271b6d039e3ae8fe681af1dcc33d40b3872e18e2006c2df001901b64568b8a801b0f541ed806d001a02cc06b9297113601ecb1d40d787aa0f740598a8d01ce1cd49c980d68167003403680fb07ba0f54059800f01da) (ReplayFast.packedGroup 6 0x140c3ca85950b22004c317824a84a3028402f424b987e509c09389ef035a395a009c7390cde41c494080130c9e10c400e409ba9a2026c06186c3157d039e0a885cd043a1ba409c85b92b42090c2b8941525be148c2b98e710d1656042dd86912ac208143ca800d03b2075c13787a9155648dc0f58c3f024e31cc00694af28ca10b45b98051079e284458a80e6843b090cab086e90b9a16e4291821d29d239c42b9857129ce2aaa10ec60901fe05442e6813926ea090cab086e90b7216ec10e940b0136030c0fe899d244630fc0938794843b17340a8813926ea090cab086e904960874128805f0dda2aec49942518b661ba490782ad05420ffc15983e6849705442e685b30b7604e42c882432ac216e4291824b0ea6488c2bc84370aee0322125d3750dd2084c10284e700be474455f899d0dc21a7c311825705660ec4411415184861734291961d0b6e03fc347824b02724864307815114f1092e2e685230b6e1a3c374961d0486558430494e91ce21b142b842438b76148c2e682232c3a090c2db847702c6003491c8115049600acada86090d2a1a740ec82510c920b02128d13b156e114c66587390caa2332125c1630b9a019422988cd03b21cc2121c5b90dd216ec29182232c3a538407f8a6b0a7a0814374824309ce084a121c6e91482254c3ca8c3f024e245a111c5b527be04e210ac5d514b505d66ca85651ece068c712411f823e40b478c85451e25056622f8c2a828317dc7b395031f5904be5f5812f038e06cc6ff412f9c4206bc7d440e7825e29c400780e6825f0cb45268a2f061e287207cd103215a1c5433190d68157003c61440a986ce480204bcb3f070e16cc34f408d811603da043c3bd01ed003e2dd85dd015211e400785e301560b7c03d8087011a302c51b80970fda568496a85b70e16593a04bd3fd0b3e1f442918214811b0d749e484fd01f20ebc129964f004e02349eb4087815202ac0a0877b075e003c2f1807b05be1ae40ba8479075a07cc064812f2c520f6489483cf248a104c1118625010e4b5c0ed81630a76144c36c867502b216c459f80970a9e102c82e904b038a3cba0acc4711b9616dc0698b5102b1088e0548479075a03248948413248a55cc11884811269079e07e8bed08e257aa097c5e300f6032423c81e729e600ac3ea812f17ca07442f593fd08be167c520907b0a25079e2f1807b08f2189496b81e727fa495c22f825d0b3e144c10e8d0e83cf075447e8d7d1d0202e4111414181560b7c35c85e302ea0eb40f9800f214a090c0a081e7248a500a0f3c95d04121894b2392d70d5a28d20a0c00f0bc602ac35c82df214a090c054807b02ea0eb40a080b90496073c0f3924501ee25741d98625142605c451a424b87d24e8417f85e71959090e92b825d2c5250ec28a41419b4a17ac2f785e71b4235d41258da28157178c0ba80a908f20eb40f9800f028202ac5c28a6f075e429403d909115ba30c45f980c9072e102c96b817d08323dbc81e93751d5905060f98793028105869dc88fc828302a405c8175075a2e141cd824717e62b740be82c881571e4c0f940a9875a050412185bd03e602a459d8a83214a0e4c055892d15ca0d4c0b08c97103621ec46391c9014902a605483af072607cc0b0830f015629dc50b82f1024e091c39785bb069502aea93843a815307cc8528161061e02a41df80aa848716f42dd8bab02c205045d78737048642949528a9b072621fc51f4243875a244a0a0c3ad0282244c0bac5bb001e17e20a0c1410b7a05d42dd81f3001e12cc21d824282eb16f4ad981f3001e143c0b08393075e0c3c0ba8809142d05062de85bb04a205f454d8397175607540b081270282324c1d982ab147d09462de8bb503e616ec2ad424382c20c3c3c98af484772d44239815883e716f42dd800f039208ec0f983af254a4294383807b075a2d645a080c916ea075420c840b0486427c5c44243968207245a784e50b92416c2fa8fce83e7090c00784d5074201ec0e4823b075a2d645a080c9024e429c0ea81f316ea1f643eb86bf0e6e53cc42e88770faa422c63e8b4f20f62d82121c00f04760eb4518423b801e090c2dd81c904a242941d7807b0475094600785e304a205845db843b09aa2bdc1cb848484a3178c1218775001e09442d18a4f14e210ec50f82f7239213bc52b87470971094600783af0d8e09441498bf684a3003c1d784d5024e0e5c17885e300f61b1c0be81d50e5e05040cc82450d0e0ecc3ec963b238630ca121c243001e0e6c26a85bb02fa042c9d981c88487091c0b0839b001e13542dd82f1024e1cbc0e4423ba39e29c2011c50b0045089e15e85010fd1036e06d8786813f1b9c04f4215951e16da0b8c17d028102a61138b2102e22c2c10a8b1d001e02a2113c22716221e3c58f8833164505c65918171164208ec419878f163d05c60078b1f042a2c7411d85c716461b5c2c285e30a7e075403d8ee50f120f3c0b8423b9622089e10a8b1d16461b5c2e89144842b2c8c10a8b210f1a20cc58f4215801e2c7c3c985bb162105c62cf8fda82df30747ec4107a722028437d8570811705bc000408981ba0a1a002c00d02d2058c691803502de351c0b88d5300de34f40a58d45045e02246a880eb0116178c1ef8d550dda1d7c0028307061235246a08107031900160b881631aa605bc6a3875f1a8a)) (q (ReplayFast.packedGroup 6 0x2f3a124c00f17a9090e0078bb88477003c6214237801e29ca112c00f1705088e0078c38843b003c1d84215801e2b8a109c00f0b8108460078a6c840b003c36541f5801e1ce20a9c1531e460534759415382a63b4a0f9d37f0fa907ae0098c6883c70d9cb2983bd080501f637e807c83bf20cc0094189801e30b42e38c148307060c0c48d9104c2360a0c4c26704ca3f8a0c1cfef2026098c6cf4181801e04d4599417f8be204b67c58ecd031636ea061c4f913921de4061412182422f22084c0410d3e2cfc12c8255009d040e238823a82031764aaf40b9849e48ba047d1a3044a38e4258904c810f2f045dd8b45061e2bea042c013065901f60cf8138808300ac012804080a3114c32582370c8a19e2020c2cd009d004e00981f300a2473c2e8804080a3004c0f98c450d4a01440e784d5074a482c47587db010a05dc03e4085802613540f9889900a2073c6228085171205f483f80b2810b12ec1e7808680fb41fc0cc406987520212028c01303e622641ef801303e61ba46228859113204e4028806908c2005c2dc827528d6081426a817714e23aec58b406983e60c346224051802607cc44c8c4502720c3400981f3188a2e241cf8859113211842c8859511ee239c47088170a2e20441b4834f19321352009c06900a2003c3c686e900fa0c5c3a08013182a2b8c39283530f2a1c5c4698ae310ea231a043c3df09b9021609c800d042101f600780690dd21e543c68085187a2ccc03e957b00d21e340078ae317162ccc53983b1021620d440b8c99069e021a03ec78d001e01a4599808500fa30f2042c0690f1a003c59980510dd218ec0428b8b076e51ac5398ebb1882023c2e68a450eb616e409d84dd0e720814a6880b91a6634ec69885b3133a18ac0e38bb127163442047c069001e1e3438b8c1518821ba43ca8ae30e4a51ac53983b70e7a0144463887910f622bc46c88cf2aa61d845ea820b069e173c2dc81ff09ba0814a6890990dbe18ca042c0690f1a003c59983730c760144042808f0b9e03242e780ff01c35084907408f8b9e0ef483d875b085603fca90879f2cc202840688188810b01a43c6800f06e61b3c30a89f913ea0144374821302fa021441b8835107221744578897102e1f6c31e841f0b722b8c63282050f2a310435384e708c64a7464c86ef090606641ab835901c247ca042c00f00d21ba4028878d042605f43ba8373010a09245718c650e4a0bc4a5a808f0b9a16e47d182050f2a310427380e9036606643ec87d7115e205c94995532cb2147c29081de81d303fc765408f8e4a003c03486e904261e3460a84350f29021600780690f1a0dcc5718c6511fd01ae03983e480d358d4028c793096501062fc8898802f02142e680510082088c00b80690ae255840098139001a07640eb83cf01fe31a422988191f6653ba034c051044602142e6857100d204e407b81d903ae13b2034c051010a04e4111821d0b7601041d9805102ee021400985b90272088c0e781d72ac203fc63481652bda32843508a11020601a4577806b2332238428b94b5117a27f2035cbb90d062882034c06924a220ec476919911b501a615b88da80a3010404280130b9a148cb0e85b70b7603fc09c86ff0d1e1a7434a94e1001a07640eb81510df20144528806b18d21d3409d806907a60b0411b80e880d3003403440518b9a148c2db8695010a04e4006961d02a21a741e782c2808302142e683bb0b76014426e83c5079e0102028c5cd010a088c2b883bb0b76010400680ff08a604047d9808f00a210b4a328cdc820302141dd85cd0b7601040ec81d7044615c407f800d2ac2114c40c85b9282a148c2b98e7129d205fc0c08aab26f61a2c348808f00625194160408f8b9a4b7c2b881d703b220643d481ea810b0214009808f2432060a047d3750212158c2e680850776004c304812d011e0402096c08503ea042604285910b26004c2919219030604245938ab7070a03dc30495b7025a0f920c1c3730b9a16e429185b709ba0f1407f86090d1e1a541e683a9146e2c142438be482030dcc24381008213173411180850e1a48641dd8373002618240478487244204061bf90910f2d023e1749427180d02162c885cd0a4603240428753235a488ca70843727be2f1410a40858b9a03242ca85910b26148c04281e305d2085c1118579011e10dc2dd8109244e1ce4050801d156d023e2e681e305d2085c11180850b2a164c2dc84330ca21ae435e873929a20b3455b80ff0c12060c050865b0202023a0f1c593002631a2042c59300261d5c0428c690b2a1644174860907d222e439d40858abe1d5c2ca85910b26004c121824b079a31a449182170db6078c04291d101fe08dc1bd424b8b2a164403983988487157c3ab85950b22164c00983cb07ae090c68f8923042e1b6c5a68a4b03c5090e9d083d90796157c2b1859300261734128824b048509461ec83cb0b9a02b4060424b88fe13cc30385b3154631a499884ab13fd090e7e186af1d710876304801682a303bca328a6881cf06b4751409b9e223eb40d690288027054412195610b9a16e410e868b0d1e16ec07f80e70b22026c0098b7b28a2135c050846f003a2e44315873881371ba404d4013843a16ec12195610d161ba4ac082130b9a1ba4121956102a208742dd80ff0d165604073860926ea16e410284e704a2) (q (ReplayFast.packedGroup 6 0x26c2025c28712a6084c23c852b04f2012c180940729da2f9423f8055037e06cc72e807701b617242e3849313463d141948d5a80ef1c4438584a70965012e1098287005a254c23587110e160124109868b0d761b24143871104f20ecc06283cb0f0602aca3a921914822f9453c85eb0312121c52e8b3d17e5012615d81088063009447e402d89320a52012c631295e4c1c01281112c3a56d2005c00b009200b415a803121c60352024c00b00624bdc01480a12912000c0258db500f23e12016c0490af6002c01892f7000600b419a8c850056009408a82b1056a4cbc06a95b507221f34079813902de01dc20485f31bbd01de6d78f81030e3f22024c00b0062000c024833d067601dc84c80a30ac2327c52140a380963b1c025803125ee36d40c581911f0a51947ea40778006426401892f700ed012601892f70006012c53580490e3a01de03b94650259012653590611d8e36d49ef818b1f09002e0258049201600c40b6800b2b6a00a4051800d25fa0afa005c00b0092066a005c0491f3e05b4802803125ee3634025900b0006095c0b382bf099a401c0d28f5902260de4005900d261e04e480785f302e9059e024816d200a00c48ed816682db0ee4024816d033700c497b8d8d0006066cb308f58833701240c38f9e82db00c400195b5004a0ef491c4167834a3d6203cd09903163b1a018c003009642644a9803101e6131407f88271d8e36d40c88fd4806311c4906800302ce41ec03c82a5047205b4050811309a600c498a83e680f305b40cd816720f60284001811308e20124025900b09a61314216803100f21b4c0f9825b0ada0ab413b8637040d08e60b6819b02ce41ec05080030226148c2388049009600b48ff83372016134c262842d00621b4c0f9825b055a09dc31b93648337059c83d96610005059e001819b02cd07de06283e6833705b4001819b06820cd484c895303ee0cc438241f7a0f21c2c0f88be4833705b423880490006426474a834d12a616dc6c6833103223e7a0b6c00302da059c1db800302da059c19e8003280e012474a89532cc236340c58f5882eb11ec4c1416d800641ec1dc966082cf446460f9078829f09d411b81f70429050638683e7051a016418a40c5810a031206fcb6f019b037c5c240af85862b32042c085015e0f5c1e6800d00f6452c038814f054a03944a980cd0d2216bc1c8870d0e26016420387b30281053e04280af07ae0f34006914b00e203942d78175003242644ee828d07221a4434b829d158634ac18d847e819b2b044be40c585aa0872042c0af010a1d7403d408585be20cc04240afa39e0b7c0cd83d7079a003406680c5015602bc9f68241255d02be3a7809d094e0a9405740c583360334062800d183e446492781470fda41e455e40cd818a066c1eb83cd001a02ac180803b03fe4d84146823926ea0c8c15294ad03fa27dc18485ef1a5100ee072833303aa3be401d81890f22303a062c2df029e066c1eb83cd001a03140a18147255e045404e93cf015503160a783cd001a0c04b0080c5216e033406084f301ce3bbc15282d6819b053c00683cd060202ac85b80c507ae0c8c066807126c20c3c14940cd87ae0f3400680cd08120ea415281fd13ee06cc13940c5801a0f341809601029e0f5c85b81ff01ca008418280c509e6256c0c8831d1aa9053e1eb83cd001a053c0b3816d05be0a8c1af830506b61e5a1afc14f02ce05b416f800d05460a940fe835b824e0c8a182c1ff01ca031401081b303220302139c2a5046252b41848d28829f0b7c05583d7051a00340cd814f23ca09061eb800d079a452cb298735145a4e4a0a7c00d079a0f5c04e93cf001a0f3404e917b029d066e16f80ab0a460f5c1e6800d22961d3420a80590ade1cd422982410ce6001c3218431060a11ac13c827316aa087412d819a86b30c5430484152c510d5e2048d1f01ca0ed406f4355991e0c8a1a5d20f02410cce0728135181e1e4412c43158c120c52197ced7063e3d5203cc75500f1065e0068e9d1e1a38846cb8197203207041e7901c81f703f407d432783ae29d2192c18703163e6c9dc8e908647038456640fb81f603bc7d740438086291a190c0170a46489cafd907b0eb6028435b81f515f10b7607b808b07c90b66126893705b2289480486610db631d4ad840d185ba0344314431989c204e216dc2db154d0c3e22f828c861720046c2878a860f03bc4cc43058426003409c42fda82a1d6c2b8845717bd038656e87910429032606480e085cf0d9c1de821d01ed072e09a85c703950b967c98eff0352385207cc6bd05ca464c12686db230a4a3c17380f92b5d0bee0e7830c85ef4804adc91fe85d3174488b42dbac6a1d242fc42d98db61af412690090ffe0b620c0c18104b10b5e0e186dc85a735540e08d2081b729047618be4801f003c06d42d1801e1e52036c00f00d9039600780e4859f003c4e242cd801e3f1a164c00f0aad0b1e0078c648587003c76742c1801e284215ec00f1d750ae60078814856f003c6fc42a7801e0e72150c00f17850a6600786108527003c387428b801e2a4a143c00f178d09f60078c4084f3003c5fe4275801e30d2138c00f170d09be0078c2484d7003c5fc4267801e2b2a132c00f185909860078c0284bb003c6224259801e305212ac00f1879094e0078c0c84a3003c595424b801e) (ReplayFast.packedGroup 6 0x7540be80b28147025c03580b915fe028ca358add14de0e8c93788e711d621dc3ed8add00ca42440ea8c7d0332303c0bb80ba8173028c04b8487017201946078747026a49fc07040b9812e01ac03280b915ba42440ea82ef017605dc0cc87d70fba205c47683b9192e47841a7817b14dd02ee03285e303de09e205cc09724d601aa051c097019a019204bc09710660cb204bc0650f1e01aa020c06b00822512032c09700c901ce1b383bd00e60f9a04bd6350109019656e8065181e1474042806b012e0cb42c0833f1625025e04b8add024e01ac0328c0f0a3a0214394807115fe1d1c17780d710f614dc2bd80a300d229ba051c06b0a3a0bbc3a387730d661dfc5338c310c2a4b7204bcb8515ba42440358065010a05f417d80b280cb028c3ad8097010a01ac2e685b902762b748488bb5074a595c47088eb0a2e1f6c05c8eb500ca0214035832d077a3afc05d860901163b343af8ea8817703a4b2b88eb0fb6239c43b83a51d0604e42bd853508f60bca05cc06b074a02ec24340658b26594c39a8367051a019409c80071151029e1f4802b01ed028e00b8084812f474c0424087a8d60ea423340858eb2309a020c3bf008101e6419807a80d708ec8e4806b047501de9f6813880d701ac94b825080d7094c18b823b2c6a09bc2e382db2c6a09bc1128833065a2bfc1298585047605f409a874700d6154c20e83b50dca01dc1088247121e0df441a80cb10420cac52f824b04161084261822280ef0ed409a8c891966032c10581cd0466297a035c5c7076a04d4440888920ee1f9c4128597121e073452f82450422032c10582d51451016e80a95472031015e02d80571c6a06bc81d405b9f6a380c0e38fbe80af06ccae8403d856e298a015c02b07820b7c1dc83bd03d500ae03c808500ae016c16f83c1079a0f44006832300ee42642eb8e7705521e9401e802b077a051a01ec03d00d6068c1848e6480ef021402d83cd001a01da042c05b079a003415482ed00ae0ef488c4079801a01ce09c859d0b3601ca02bc05b079a003402b807705520bb203bc2a90615015e1e6800d2132015c29e85d704261294248829e80af0f4446590990e9a016c16f83c1079a00341548057076e0ce43ea91d918761a04053853d064602fc10982ff00ee4bbc8cf4077807a24640c886b080af044c15483d1213214fc02d82df0eba0f041e6800d00ae14f484c8a3321d6051419180e5007a3bcc0e981d50546049c74f8dc706a201140d894530f56111444f8eae80af0f4416f805d0ca6044c1e6800d1a7e467c14080bf00ae025a035ce1303463d3a015c2df07a209fca528d3f077a00ac32991dd0291016e16a83b90581016609c84b480af44649ef805d0c860b1202ac2590f223012027c1f701ed01264ea805880831d24354402f805e1d341ab8523000200ec06284150aea010402c83e70e6a009c00380f080831d342918001007610542ba80c506de022c09885af003207bc4a98bdb14f100eea7f80f7021e022c05f92791a5900063a692e90a1610542cc80f7000201aa017c83301ca0c8c01183b5005e1e443528c050e8e0bbc39587730546482c28e88e700b649b460c8653184100be19180e5184e303c24383330e8e49fc5f940239066008a013c3d92252491488d8058804701041ab82570646099411d80e5004609242748027001a022c894924501ee05045e583910b6a52bca3289d301023e5475b802f04aa19cc21b86e31342108412c402784ca008c12485c903aa095c11d8027018a0f9c17b80490076083caaf404984ca08ec12484e90b5617843a6820f0aea16bc5528bdb0031009ea7f85af1f7d008e13281d501a2012493c823700460214a7f80f728ba04ac05f8026804711c437380d104ae0f9c15f862905ee36644a9804f06661764011404f974e3ba2024c0d106460994072918703b6058c0808189066609643a3927f04d501061b380f7018a0f9c0a0835928b64bb4b2981630e6a087c9c481da804f3efc17a85e702f23ef2007c5cb04b1002e0079129001a01041e9828704f2084c3858711075614ac0138315110e1dc4005804909fa015c0274049a48a44a4006804900aa02ac7d986d50e05015633b86db0cf1013e1608eda8093488c87f86768017002c13c8315050e1c2c02083d30e221dc42598027110e003c29583ab042644a400680490936129407a80b907ee13642e385c902420efc043404980ae0b042f38f3a80170a1c013821304f20104005804880830104007d129079e0f641ac807703b6177c0b18279050e084c38c871128ea009c00783470966013c4a9805500f205fc60440798b8e341a03bc279010601dc0a18117050d01de03b8711050d01de077835907b20f3c3c3828728ea12cc027c6211b95010613c8027050e1c2c38881f1062a084c235804107560034027807701fa03d402b8095207e0a9a03bc89d01ed015e1278296809f009c388870b03e211ac0068953001601dc4c382c1012901260778bef0e221c2c024400b92a603bc8948055099618c45f7868b0d921b0424f89e10015009e1e283cf09b9002e89487112396009c00583b909b9009e1d5871909ae034c21c821b009d002e07781db02964914006889d0c6256d409080271b3a002c71d8c09025a080c075822f089647cc10e805680ef1c44385869f017a042202ac4990206)))) (q (q (ReplayFast.packedGroup 6 0xf7c062821d001600a40f8802714f100a622e850c804f3ffc0988083006e0352012c00b00b200947a08fbf02fa0f7c0a280270bae426490c830b00c24112013c00b00b200947a0817d1f7e0f7c0a2807b12a60c2c053836713ba02148224025801601640ea80250bae254c0c287a507be068c059826707f63992012c00b00b2426490c8349027201ec03280a68017003402c80270052022c0128045037a070c7b28f5b1dae08bc06e909902c63994a20803502ae3dcc25785eb0dda13d4225800b1ee9009602c8027005200940458e231c3637bc11781b91bb642640b18dc7288200d40ab818b1dea01d47188d1b0bd603d40b3950b099638bc71980510ebe38640c6402780520094013808b043a0f3c0068359018e42640b1944100aa025403e8e1d037e37aa04acdf7037e38e203ec6ed0229015602281bd038e3d9c7ae8f7f026e399c500822f01ba1d7c0af80350dda0632014c025004e022c0e7805900523dac7bb8dfb043a011412f800d06b2197c7b18f8b038208bc06e8ee3059642640b1880f1cde510401a857f1f1100a60128027011601640be80291c6a409402281b51e4a42640b18edb1d6a0034a2080f5006a055c80c8ef5208e132c0ed822f0dda412403e81650ebe112c5ba84d504e21c7c8bc4029804a009c045821d079e097c00683590d1a42640b19441005206ec4818e211c8603d4376821e805338f470f9029203a415c75f8a01008a255411780dd006a1df2012c0950052009c02c895300aa009476d4095801a025401480ef0996022c02c895300aa00946c48f3b1a5e3a642f3875f02be08bc0e484d50c1607340b28eb1034a03ac0c693391e3e247204ac02901de132c013808b00b2254c0b380d701b6058c0b4830700aa025479d8edb0cfe3ccc15a85e70372151c704832f06322c2202ac21d079e081a014c0ef0996009c045801328ea41e40a8400b804e1824005402787be01ec014821d0292009c01bc49d0425009e41985e1004e587c109402980f644a4922800d0116016401b809d020a12540d080fd0336340c264816900aa584c36680291e6607040db8dee80ab20cc1de8fe101be0a6402a817d026a3b5a04ec03700f620cc006805901be05f47ad86ed1ee500a641381db001a4e344199129282e48bc014809f1d6e178421b85ab117d00de01b806f81ca084a01bc07b021e491402c81490412022c07b80f1225200340ad8037092a06841a18d0315b2052c0b4813d1e7636246978f8d1fd204941b591e7055e07a4197831f064a01ba02cc3930582016407481eb02761a7434a8a510ffe061a02cc1df058d014e0b08053050e09e438587110a56027401f94ed094e12cc0e8808500b102764a9804b0bad014e0b0809d12a6175c07f821d02d607ac17082e300a6004a0b5ca7903e102760b0803f013a00ac09c83f302d60c3492783c904f905ae303853d0a46158400b82170b6e0cf453c86951ade52a40b540998166075410e82390b86172400580c51b0e1e443c78f4b013208945e94239843a02cc11c80b3043a07547a685ad0f2204ea11cc7910291083e2d9813a821704a410740b38eb22dbc1458acd0166042c41d88ed096646740878c1881670a2c56686a505e205f4151812711ee02cc2a688e1039e0d3c28b8543009d05163ac8b6e827f0514109410bac4a042c58d813f14c5079e29e8012829309340f8814903cd08160f58c6d040908ce2408231040908b6374835480830c84020404380860102114c3270081009e374802681f703ec02040df8dd2037a113c6e906ad089616c804080471ba4011402f8dd200ba09fc13f008103e607c80408187030c02041e783ce0102028c051008101f603e804084470bac0204221a296010210fc227008102ae37480aa833f067c0204129825201020b2c1650081086e374832283cb07940204217842e010200fc01f0081026604c8040842357ec020420f897a0102105c47d0081081e1558040840b24d4020420386f6010202ec6e900b907ce998804083e3402402041058dd204120f7c703008107b633c804081db03b402041eb85be01020e9cf47008107367d98040834b56f4020419b8dd22f2a0ccccdd0081064e5768040830f28dc020417f969201020bdc6e925f505e6af8804082eb1bf4020416f924601020b6c551008105ae374899c800f1ba4003416789c601020add5ed008105265128040828b24040204143a44e010209dc9cb008104b6374932a822f195c0204115a2120102088c6e90ced043e33080408213196c02041038cb20102080c6f3008103c636d804081d31af402040e58d760102070c6b70081036e336804081af19ac02040d38dd2146a068c4fb0081033627f804081971ba410240bb85be02ea05fc071002d02f641e87ef263d02ee0098040817308fc11440658ed60192051c1c505ad007e116801e812f03fc167408581fe0b22039c453032501ae0ad853280bb017488c40658eca05aa020c07300820c5c032806b010a58d40f6408580ca01ac03982e905a101ae039806b00ca252415140739066025a020c04115fe019403983c917e501ce03285db17e501060328aff008201cca9382d080e701c41b3874f00e60ef4110860903b200343b881e328ea0b9c0338331206635bc5034041810a01940208bf2812f2fcc032c0a3012e01ac0328add2122) (ReplayFast.packedGroup 6 0x543ae800b0faa004400d9245005a001c0a4820128be0b041e7800d295e022c01480371232289c47980e31fd224c200ac011000e006c005802d02920b041de83c10766073c0bb82cd0072494441c87e5002a072c6004015802a001c00d83c1057202cc13040158022001c00d800b005a0ef403d80150b6a49140789129001a54842918031092a36cc06882128073001c00d83c100da0512018c1ed01da07d4940402d800e004400d802d062a148c1e083bd002a21bc055402d800e006c1e0802d01660992016c01b000e00441e0821b0766037ca5a88390fca0ef414c800b0b6a022c0099475039e05dc3c881cb04b216bca7d402788ba16e4a46401b8022003400580110b72568407f80070b6616bc30483b3295e022c0e787d502ee006c9079465079e075c0ec83bd07fa005c01682c1049a009a016cd89027a054c09180a5005a2a7c5dd8133168900b647c805b095a08bc016819500ea139c5b2402d8406479c21f88188037002c00885b92b4203fc00385af2a420f3c0eb81d9077a005c11487a919964ddca1082910caa1e7c06582b30559001e00580112a42003400d821d06b216bc2d9802d03b216e407f95a1040e0934a7780310072519462480068073584ca44403183ae00341fe920d28ca11b40f18012805b006c10e8213093a0044894801b043a00b40cd8148805b002c008801b043a084c36485af06b200340459521005a0cc4089816318760ff40fd930f03a61424009402d80160044a3282132252491400d8359043a00343ea8149049a587c04081e30221006e04680118022006c1f2800b0022006c018802d05aa0b02016c0572cba59844a9810d04d9006e00585af003500a60598266804f261c14885c52749006e00d800b0022029ca868029004e24ac01682f4804f002c014820f0581006e0058011014e5434014801b004e24ac07c828a803700ac0058011014e5434014801b025654843ea82c11e2e2a5c4958a3312a60bfc5028047035a35d473c8f91196a038c0a6822b22f200b47dd81cd0896542c2238fbd1f723edc0b9942725fa123417e94b0805b040414a401b8016004405380290252006a014c00b0022029c0098367003700542d88b56802b47bc0054011801600e4024804b00620044014802d0072004c0228011079600c402580c5002a087400587d50036037c10d879107660e4c0b8826a803735a48eb841b04261a5c00d404580520044018804b009200e400581d5005b02cc1338013005a0114132401b80ce006a022d223077e0172016c3fb03f900a600883cb0062012c0628049007200540059661005a0754059802900261a4c0228833031101160228c4c805b00e40168012808b1bb4281402d80620044005965d023604641d9804b00720e4c43780290fda0514059826702e20a8a014c45d01e600b40694011809600e400585b10022597408c802903ed004600a804b018a0124022803109e6002c01c805100a60042028c1b11b92064468e40458062012c0248039002a087412f800b00a2015402281af0e02373a022c0c5025e237c4ba80111afe383c741804512b602a40094045808a024c0ab822f0112069c165847909d6201c28187c3019e50e202ac04b00a2002c01c8025018a014e00980a907cd0146018800b2cc200e4025965d0232004c8e6945b044d012e01c813900961674009404b8016087409c85af0b620564025886f0ede0da430f404b802600e2024d1e300150046008802518ed004600884f28073002c107821c806f02cc3cc402781d20a540f840158016548410e8c3b12a609ecb00828f208600541e5896f004e0a242478a030b5e266c12f8933293225dc37680c308d2074c8bc90cf27ee3f2a013c21d001658044a98c3b004e06c40d48031126616cca4c8f370dda04ea018c5af0015009e0ea80150796002c10e828f2c0209ec4a98c3b208654842d7896f126607f4a568035045e16cca4c8027035a378c376817f03a6542c6f0402784be000c72186ed02fe074c03584431c8100560058953187602b400a8963018200945fd40158016254c61d960107ce250c188811b043a0a2459a904304be1f5450189d9004e037400a899b00120b94777822b029a45e4014cb5700250056b0083e7051e09ec59a8014804f58041f3828f04f62cd47028015804a31dc00a8115046a004ca2d8e7e804b028c0d981c71ba5002e005805307be009c04285c3004a08740f885c3004a01ec10e80270506002c2d6895316ce244435183e707661e042e18025004e02b402c80df043605f41788377013220e43ed819d024e09aa013c00b004e175c10e80290016014a014c5c307be00c40144027a132002c02c9219027200dc013830b007e006410e80c500f60f2c12f88df00c6122c0ae810b045e244404b84c1125223e44a7803923e5009e00592190272426402c80270b86012c4304037801600dc01385c300a500de00592190272426402c830b007e0874062807b0216244410681308063009400580270062246c49c91bd1de206d403c809904f900c6109802500f600c4024873509120874364961f10ca04ec22e823d0f9100c6012807b043a00c42538749093a1782018c00b004a01ec062821d0e6a00c441981e50bc100c635183e7093a178410683bf028d009e005802700622f92013c027004900a6062816a804f)) (q (ReplayFast.packedGroup 6 0xe04580f70022014400681ab00020b6c78b85af28be277c7a9803700063cb48148ebf1b5e323c82b8ff9045a40740a6822f04c6038c8bc85831411002600b83e50022005c00780050032003c00a800f002e06ac4a9800f0036004c00b875d000224842d780c109e600cc07180e700123bbc73d8047005a002c04d822f23421edc010882d046202dc1b0400b86de1bb400580568037007c00b800f000a08849008015007205b410940158b5e005200bc01f018a003c00082d504ae0a6c96d8538802702ec00b83e5001e005c603801f00f6006c4a9800f0706005c0098087000a000416d920102560304279803d01ce02e41198a648037005c00f800f000a01ec00a8019a402301a00bc00f000a16d400f800105b6005c07795b7295e006200bc00f000a16d4009801f00020b6c00b838307b252bc922912900f60064a32803929de03c410581010055006603d80b513160b34057812706a60a840e440178026007c01280f6801f003c1ef8044801f011403d801903d6006c00c8001000a01fc842800f002e088200cc019018a441200cc04500f642140008019001e022c922912929361254082817b1a0605a4a3a828d092609a408e40198002001403f804500f6006400dc08b01ee05049204019809e005ea138966801f01141ae847f2132018400c4005a5a600145b683b728d6000416d801f00f6003c006945f295e022c0ff907304620d6401e8fa7015e00a4647400f800a2db4009801f076e013c0f5800516da007c03d83b7002a254c00080c128d60b6c1b1812b09e62484073803d04662df2002c071000a0cc4007801d06b2058c1db8001293601ec09b84b2801f51ac1db82f9000a058c0458345046252bca2f800d00020b6c0c180b11425001600f8071000a0edc83980c512c24c140274005802603c2000c00100e2004c000801f00de010a000c005001a000412b83b3001e0bdc00b804e801f0014000800f002f003418980ba801f001416a81eb05b60ecc00982bd005d0016007802306b2022c00f9129248a0ecc12b801b00220b6c013807b002e0114077946527d6076ca7786e7002600e40bc802b020e012c01e82cd015e00c409a811f000a0d4c564403185723012015c1ed0c9607ca013c2570766003c011808b02820e4400d801f07260b6c013802b005e0662015c03128c9009e007802304ae0ecc04580348047003c1c9801f0766095c02782f7069e004400082db004600bc07881ef0425008e16d803d00260b34057820b01c20bbc4778c330f1e3062007c3b305b9000600f83b305b600ac10a8087046e0e84013825d0046095c02782f7000248ac01781170409000616d802b004e09741d98023009e0dbc000803b0b560e04375400185b600ac10a8087046e0e84013825d00460ecc0078045009e02a41b68001031200bc0f5810f046606040a78f00804700fc00782db0056021c11b82150742022c013825d076603dc1ac94750062054401181988063022c07b82570036003c8948045001a1b9c238862912c201cc09f8031241d00fe16d808b004e097400682570766023401ac14110c500ae01382db00e20972013c75d00261d7404382db04ae07e411b81930486085415e800f008a09940bb906b0fb2455442e908b0492276c070929b04e900960f58223113a43b4adb401f87be003a00ec5cd001d005e0098198801f005c0078045000e0074a328198802f003c00e85e3002e004c3ae80451066075c0ec8315000e01a4045945d004e1cc42dc87b9008a52bc18a833128ca0ee4006801f004a071c0e28048804b00340cb82d30dda331c06c8ecb20c6417c0c78f36803f023c10c8090802f004c05f8006801f003c29e800f03ce003c00b8007148a07d40708042801f58d400f8045003a04e401292f726ea0c3400782fe804b001c0228381003a007c09c91d10b6221bc402401f8082005401f801f027216c40098007070a21ba00fc041002a010401f801f003a178c01589330b7203fc09c830d033e4dd4a0e800f100a07f44b794ad180e1f4401a822f078e014c02f8191004a2b547ea404180ee011200ec055002605bc066805900aa173c10880410d22038400e813901f6016c00687fd009a53bc1dc80c880b700740eb8138803b01642d88055028602840b782110082038414281f51a1e191c217801d0e3501662e7804480ab173c02280550a7a01643b48763000e507418180a680b3015409c40579e5206b47e24055800e01542c9831480ab05d42e785b908e207640eb806901fe4834665866901962c02026c10902060132029d507116a06b40d88d12803f0f0400f40258d322d2a00ac025002901461ac808c8097131422789b08093378c3768dd6801f003c1244045808a137400340458772001a01cc4bf030d00de2e19475024241e41468331001a44a409f800716da048423885c324420ee43738961217e0d2c018c365025900b60aa814d1ddd009601280a31bba06c47774015802a3562014c5e70965006e2da95b9247100565fd8c7680230ea4003400b81e61552003c02d000e004400d83cf248a002ca57808b0faa05241e083bd0582080401480311502001c008801b0782002c0168149011652bc1e782c10faa49141008015005200c4548810f076605dc928883b11da2b4c8ce8214806316bc3d585eb0bce27b424a8ef28053) (q (ReplayFast.packedGroup 1 0x16d4922808b00a203dc0d5828d0022517c00181dd0016078410486e3021e00dc2d78e470531002e3ae85af1ea600dc8148ebf1b5e3fe480e82630179) (ReplayFast.packedGroup 0 0x70772001400082db001e007c0098009001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35152 : (runProg 6 (evenMask 217) (s35152,get4 s35152 0) p35152).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z230 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z601 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2604 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5927 := (m.poolC false [34] [48, 60] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6101 := (m.poolC false [9, 10] [48] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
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
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6535 := (m.poolC false [29, 30] [60] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6601 := (m.poolC false [33, 34] [48] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6611 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h14 h15 h63 h64 h78 h79 h87 h90 h96 h106 h109 h110 h116
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u23 := (R u87 Z1129 87)
  have u32 := (R u96 Z1606 96)
  have u45 := (R u109 Z2295 109)
  have u46 := (R u110 Z2348 110)
  have u52 := (R u116 Z2666 116)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s35152 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3531,Z7588,(R u1 Z7 1)⟩,⟨(R Z911 u90 90),(R Z5076 u90 90),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1715,Z5799,Z1715,Z1715⟩,⟨Z2485,Z6935,Z2485,Z2485⟩⟩,⟨⟨(R u68 Z167 68),Z3718,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1115,(R (R Z5326 u63 63) u90 90),Z1115,Z1115⟩,⟨Z1947,Z6193,Z1947,Z1947⟩,⟨(R u53 Z2728 53),Z7077,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z384,Z4133,Z384,Z384⟩,⟨(R u121 Z1280 121),(R Z5463 u63 63),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2065,Z6602,Z2065,Z2065⟩,⟨(R u57 Z2927 57),Z7212,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u109 Z645 109),Z4485,(R u109 Z645 109),(R u109 Z645 109)⟩,⟨Z1479,Z5581,Z1479,Z1479⟩,⟨Z2245,Z6796,Z2245,Z2245⟩,⟨Z3257,Z7367,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3575,Z7691,(R u65 Z26 65)⟩,⟨Z967,Z5100,Z967,Z967⟩,⟨Z1782,(R Z5846 u63 63),Z1782,Z1782⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6979,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u65 Z212 65),Z3778,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u87 Z1158 87),(R Z5366 u90 90),(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨(R u110 Z1968 110),Z6306,(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨Z2753,Z7119,Z2753,Z2753⟩⟩,⟨⟨(R u14 Z446 14),(R Z4186 u63 63),(R u14 Z446 14),(R u14 Z446 14)⟩,⟨Z1351,Z5497,Z1351,Z1351⟩,⟨(R u57 Z2093 57),Z6728,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2948 57),Z7251,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u15 Z706 15),(R Z4554 u106 106),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u14 Z1517 14),Z5677,(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨(R Z2290 u106 106),Z6842,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3325,Z7423,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3632,Z7749,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u116 (R u68 Z1015 68) 116),Z5141,(R u116 (R u68 Z1015 68) 116),(R u116 (R u68 Z1015 68) 116)⟩,⟨(R u4 Z1822 4),(R Z5870 u63 63),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2639,Z7019,Z2639,Z2639⟩⟩,⟨⟨(R Z275 u78 78),Z3830,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u87 Z1178 87),(R (R Z5389 u63 63) u90 90),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2008,Z6378,Z2008,Z2008⟩,⟨(R u117 Z2785 117),Z7146,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R Z540 u79 79),Z4314,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1387,Z5529,Z1387,Z1387⟩,⟨Z2191,Z6750,Z2191,Z2191⟩,⟨(R u57 Z3003 57),Z7297,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u15 Z722 15),Z4609,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u96 (R u87 Z1588 87) 96),Z5722,(R u96 (R u87 Z1588 87) 96),(R u96 (R u87 Z1588 87) 96)⟩,⟨(R u110 (R (R Z2400 u78 78) u106 106) 110),Z6886,(R u110 (R (R Z2400 u78 78) u106 106) 110),(R u110 (R (R Z2400 u78 78) u106 106) 110)⟩,⟨Z3380,Z7453,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3679,Z7824,(R u4 Z149 4)⟩,⟨Z1087,Z5176,Z1087,Z1087⟩,⟨Z1871,Z6062,Z1871,Z1871⟩,⟨(R u116 Z2703 116),Z7056,(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨(R u4 Z345 4),Z3873,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u96 Z1219 96),(R (R Z5416 u63 63) u90 90),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2029,Z6534,Z2029,Z2029⟩,⟨(R u117 (R u87 Z2845 87) 117),Z7183,(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4382 u106 106),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1420 u32 32),Z5556,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2224,Z6769,Z2224,Z2224⟩,⟨(R Z3076 u52 52),Z7337,(R Z3076 u52 52),(R Z3076 u52 52)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4705 u63 63),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R u96 Z1654 96) u128 128),(R Z5769 u106 106),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R Z2452 u79 79),Z6910,(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨Z3463,Z7502,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3546,Z7613,(R u1 Z12 1)⟩,⟨(R Z916 u90 90),(R Z5081 u90 90),(R Z916 u90 90),(R Z916 u90 90)⟩,⟨Z1724,(R Z5806 u63 63),Z1724,Z1724⟩,⟨(R u110 Z2493 110),Z6939,(R u110 Z2493 110),(R u110 Z2493 110)⟩⟩,⟨⟨(R u68 Z171 68),Z3724,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1119,(R Z5335 u90 90),Z1119,Z1119⟩,⟨(R u110 Z1952 110),Z6206,(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨(R u53 Z2736 53),Z7086,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u1 Z398 1),Z4148,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1302,Z5474,Z1302,Z1302⟩,⟨Z2071,Z6618,Z2071,Z2071⟩,⟨(R u121 Z2932 121),Z7228,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u14 Z655 14),(R Z4509 u63 63),(R u14 Z655 14),(R u14 Z655 14)⟩,⟨(R Z1495 u125 125),(R Z5585 u63 63),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2254,Z6803,Z2254,Z2254⟩,⟨(R (R Z3261 u125 125) u128 128),Z7385,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3582,Z7702,(R u65 Z30 65)⟩,⟨(R u4 Z978 4),Z5106,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1791,Z5850,Z1791,Z1791⟩,⟨Z2585,Z6986,Z2585,Z2585⟩⟩,⟨⟨(R u65 Z219 65),Z3784,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u87 Z1163 87),(R (R Z5372 u63 63) u90 90),(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z1977,Z6318,Z1977,Z1977⟩,⟨(R u53 Z2757 53),Z7125,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z464,(R Z4258 u90 90),Z464,Z464⟩,⟨Z1363,Z5503,Z1363,Z1363⟩,⟨(R u121 (R u109 Z2126 109) 121),Z6734,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u57 Z2952 57),Z7259,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u15 Z710 15),(R Z4565 u106 106),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u96 Z1528 96),Z5690,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R Z2294 u106 106),Z6849,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3337,Z7431,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3641,Z7760,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1043 53),(R Z5150 u106 106),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u4 Z1833 4),Z5958,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u116 Z2648 116),Z7038,(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨(R Z280 u78 78),Z3839,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1182,(R Z5400 u90 90),Z1182,Z1182⟩,⟨Z2012,Z6414,Z2012,Z2012⟩,⟨(R u117 Z2789 117),Z7158,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R Z545 u79 79),Z4334,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1391,Z5536,Z1391,Z1391⟩,⟨Z2198,Z6754,Z2198,Z2198⟩,⟨(R u121 Z3026 121),Z7301,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u15 Z726 15),Z4653,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u87 Z1597 87),(R Z5737 u63 63),(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨(R u15 Z2410 15),Z6892,(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨Z3415,Z7458,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3686,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1097,(R Z5186 u63 63),Z1097,Z1097⟩,⟨(R u117 Z1903 117),Z6106,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u116 Z2707 116),Z7061,(R u116 Z2707 116),(R u116 Z2707 116)⟩⟩,⟨⟨(R u4 Z352 4),Z3877,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u96 Z1226 96),Z5424,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2038,Z6541,Z2038,Z2038⟩,⟨Z2859,Z7190,Z2859,Z2859⟩⟩,⟨⟨(R u68 Z583 68),Z4402,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1429,Z5568,Z1429,Z1429⟩,⟨Z2233,Z6774,Z2233,Z2233⟩,⟨(R u116 Z3092 116),Z7347,(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨(R u65 Z854 65),(R Z4719 u63 63),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R u96 Z1658 96) u128 128),(R (R Z5773 u63 63) u106 106),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2461,Z6917,Z2461,Z2461⟩,⟨Z3488,Z7512,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3551,Z7633,(R u1 Z17 1)⟩,⟨(R Z940 u23 23),(R Z5086 u90 90),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z1736,Z5814,Z1736,Z1736⟩,⟨Z2507,Z6948,Z2507,Z2507⟩⟩,⟨⟨Z175,Z3729,Z175,Z175⟩,⟨Z1123,(R (R Z5339 u63 63) u90 90),Z1123,Z1123⟩,⟨(R u110 Z1959 110),Z6242,(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R u117 Z2741 117),Z7097,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z422 65),Z4161,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1312,Z5488,Z1312,Z1312⟩,⟨Z2077,Z6713,Z2077,Z2077⟩,⟨(R u121 Z2937 121),Z7239,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u14 Z663 14),Z4528,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R Z1499 u125 125),(R Z5665 u106 106),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2273,Z6820,Z2273,Z2273⟩,⟨(R u64 Z3278 64),Z7401,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3589,Z7720,(R u65 Z34 65)⟩,⟨(R u68 Z999 68),Z5112,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1805,(R Z5859 u63 63),Z1805,Z1805⟩,⟨(R u116 Z2600 116),Z6995,(R u116 Z2600 116),(R u116 Z2600 116)⟩⟩,⟨⟨(R u14 Z237 14),Z3791,(R u14 Z237 14),(R u14 Z237 14)⟩,⟨(R u87 Z1167 87),(R (R Z5377 u90 90) u106 106),(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨Z1995,Z6350,Z1995,Z1995⟩,⟨(R u53 Z2761 53),Z7131,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),(R Z4293 u90 90),(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨Z1372,(R Z5507 u63 63),Z1372,Z1372⟩,⟨Z2152,Z6738,Z2152,Z2152⟩,⟨(R u57 Z2956 57),Z7269,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u15 Z714 15),(R Z4578 u106 106),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R (R Z1551 u78 78) u90 90),(R Z5701 u63 63),(R (R Z1551 u78 78) u90 90),(R (R Z1551 u78 78) u90 90)⟩,⟨(R u110 (R u109 Z2328 109) 110),Z6857,(R u110 (R u109 Z2328 109) 110),(R u110 (R u109 Z2328 109) 110)⟩,⟨Z3353,Z7439,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3647,Z7779,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1058 117),(R (R Z5156 u63 63) u106 106),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1853 68),Z5989,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u116 Z2693 116),Z7043,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u87 Z317 87),Z3858,(R u87 Z317 87),(R u87 Z317 87)⟩,⟨(R (R Z1207 u23 23) u32 32),(R Z5405 u90 90),(R (R Z1207 u23 23) u32 32),(R (R Z1207 u23 23) u32 32)⟩,⟨Z2021,Z6453,Z2021,Z2021⟩,⟨(R u53 Z2809 53),Z7175,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z554 4),Z4358,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1396,(R Z5541 u63 63),Z1396,Z1396⟩,⟨Z2213,Z6758,Z2213,Z2213⟩,⟨(R u121 Z3036 121),Z7311,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u15 (R u14 Z759 14) 15),Z4673,(R u15 (R u14 Z759 14) 15),(R u15 (R u14 Z759 14) 15)⟩,⟨(R u96 Z1637 96),(R Z5749 u63 63),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u109 Z2430 109),Z6901,(R u109 Z2430 109),(R u109 Z2430 109)⟩,⟨Z3428,Z7468,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3696,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1103,(R Z5191 u63 63),Z1103,Z1103⟩,⟨(R u117 (R u109 Z1911 109) 117),Z6129,(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u116 Z2714 116),Z7068,(R u116 Z2714 116),(R u116 Z2714 116)⟩⟩,⟨⟨(R u68 Z366 68),Z3889,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u57 Z1242 57),Z5445,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2052,Z6549,Z2052,Z2052⟩,⟨(R u116 Z2891 116),Z7194,(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨(R u68 Z590 68),Z4416,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1444 u90 90),Z5572,(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨Z2237,Z6781,Z2237,Z2237⟩,⟨(R Z3101 u128 128),Z7355,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z873,(R Z4726 u63 63),Z873,Z873⟩,⟨(R u65 Z1689 65),(R Z5783 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u64 Z2471 64),Z6923,(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3495,Z7525,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3568,Z7649,(R u65 Z22 65)⟩,⟨(R u87 Z954 87),Z5095,(R u87 Z954 87),(R u87 Z954 87)⟩,⟨(R Z1763 u106 106),(R Z5842 u63 63),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6961,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u65 Z202 65),Z3760,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1127,(R Z5360 u90 90),Z1127,Z1127⟩,⟨(R u110 Z1964 110),Z6258,(R u110 Z1964 110),(R u110 Z1964 110)⟩,⟨(R u117 Z2747 117),Z7108,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z430 65),Z4175,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1344,Z5492,Z1344,Z1344⟩,⟨Z2081,Z6719,Z2081,Z2081⟩,⟨(R u121 Z2944 121),Z7245,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R u14 Z675 14) u46 46),Z4542,(R (R u14 Z675 14) u46 46),(R (R u14 Z675 14) u46 46)⟩,⟨Z1507,(R (R Z5671 u63 63) u106 106),Z1507,Z1507⟩,⟨Z2278,Z6829,Z2278,Z2278⟩,⟨(R u64 (R Z3290 u32 32) 64),Z7412,(R u64 (R Z3290 u32 32) 64),(R u64 (R Z3290 u32 32) 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3595,Z7736,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1008 68),Z5129,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1815,Z5864,Z1815,Z1815⟩,⟨Z2611,Z7003,Z2611,Z2611⟩⟩,⟨⟨(R u14 Z248 14),Z3806,(R u14 Z248 14),(R u14 Z248 14)⟩,⟨(R u87 Z1174 87),(R Z5383 u90 90),(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨Z2003,Z6362,Z2003,Z2003⟩,⟨(R u117 Z2781 117),Z7138,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z522,(R Z4305 u90 90),Z522,Z522⟩,⟨Z1379,Z5525,Z1379,Z1379⟩,⟨Z2160,Z6743,Z2160,Z2160⟩,⟨(R (R Z2998 u90 90) u106 106),Z7284,(R (R Z2998 u90 90) u106 106),(R (R Z2998 u90 90) u106 106)⟩⟩,⟨⟨(R u15 Z718 15),(R (R Z4588 u63 63) u106 106),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u96 (R u87 Z1581 87) 96),(R Z5707 u63 63),(R u96 (R u87 Z1581 87) 96),(R u96 (R u87 Z1581 87) 96)⟩,⟨(R u110 (R u109 Z2376 109) 110),Z6871,(R u110 (R u109 Z2376 109) 110),(R u110 (R u109 Z2376 109) 110)⟩,⟨Z3372,Z7446,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3671,Z7797,(R u4 Z145 4)⟩,⟨(R u117 (R u87 Z1065 87) 117),(R Z5164 u63 63),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨(R u116 (R u68 Z1860 68) 116),Z6034,(R u116 (R u68 Z1860 68) 116),(R u116 (R u68 Z1860 68) 116)⟩,⟨(R u116 Z2698 116),Z7048,(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨(R u4 Z335 4),Z3863,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u87 Z1212 87),(R Z5412 u90 90),(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2025,Z6494,Z2025,Z2025⟩,⟨(R u117 Z2835 117),Z7179,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4368 u63 63),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1410,(R Z5548 u106 106),Z1410,Z1410⟩,⟨Z2219,Z6765,Z2219,Z2219⟩,⟨(R u121 Z3040 121),Z7329,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u96 Z804 96),Z4693,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u96 Z1644 96),(R Z5757 u106 106),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u109 Z2438 109),Z6906,(R u109 Z2438 109),(R u109 Z2438 109)⟩,⟨Z3455,Z7476,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3712,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1108,(R (R Z5317 u90 90) u106 106),Z1108,Z1108⟩,⟨Z1924,Z6149,Z1924,Z1924⟩,⟨(R u116 Z2718 116),Z7072,(R u116 Z2718 116),(R u116 Z2718 116)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4125 u90 90),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 Z1274 121),(R Z5453 u63 63),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2058,Z6578,Z2058,Z2058⟩,⟨(R Z2909 u128 128),Z7199,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u15 (R u14 Z600 14) 15),(R Z4420 u63 63),(R u15 (R u14 Z600 14) 15),(R u15 (R u14 Z600 14) 15)⟩,⟨Z1471,Z5577,Z1471,Z1471⟩,⟨Z2241,Z6785,Z2241,Z2241⟩,⟨(R Z3183 u46 46),Z7362,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z885,(R Z4731 u63 63),Z885,Z885⟩,⟨(R u65 Z1700 65),(R (R Z5788 u63 63) u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2476 u46 46),Z6927,(R Z2476 u46 46),(R Z2476 u46 46)⟩,⟨Z3506,Z7536,Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3533,Z7599,(R u1 Z8 1)⟩,⟨Z913,(R Z5077 u90 90),Z913,Z913⟩,⟨Z1717,Z5800,Z1717,Z1717⟩,⟨Z2487,Z6936,Z2487,Z2487⟩⟩,⟨⟨(R u68 Z168 68),Z3719,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1116,(R Z5328 u90 90),Z1116,Z1116⟩,⟨(R Z1948 u46 46),Z6194,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2729 53),Z7079,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z387,Z4134,Z387,Z387⟩,⟨(R Z1282 u90 90),(R Z5466 u106 106),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2066,Z6606,Z2066,Z2066⟩,⟨(R u57 Z2928 57),Z7217,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4487,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1481,Z5582,Z1481,Z1481⟩,⟨Z2247,Z6797,Z2247,Z2247⟩,⟨(R (R Z3258 u125 125) u128 128),Z7377,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3577,Z7692,(R u65 Z27 65)⟩,⟨Z970,(R Z5101 u63 63),Z970,Z970⟩,⟨Z1787,Z5847,Z1787,Z1787⟩,⟨Z2560,Z6982,Z2560,Z2560⟩⟩,⟨⟨(R u65 Z213 65),Z3780,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u87 Z1160 87),(R Z5367 u90 90),(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z1969,Z6309,Z1969,Z1969⟩,⟨(R u53 Z2754 53),Z7120,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u14 Z452 14),(R Z4187 u63 63),(R u14 Z452 14),(R u14 Z452 14)⟩,⟨Z1352,(R Z5498 u63 63),Z1352,Z1352⟩,⟨(R u121 (R u109 Z2121 109) 121),Z6731,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u57 Z2949 57),Z7252,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u15 Z707 15),(R Z4556 u106 106),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1518,Z5678,Z1518,Z1518⟩,⟨(R Z2291 u106 106),Z6843,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3327,Z7424,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z88,Z3633,Z7751,Z88⟩,⟨(R u116 (R u68 Z1016 68) 116),Z5142,(R u116 (R u68 Z1016 68) 116),(R u116 (R u68 Z1016 68) 116)⟩,⟨(R u4 Z1825 4),(R Z5871 u63 63),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u116 Z2645 116),Z7024,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R Z276 u78 78),Z3833,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u87 Z1179 87),(R Z5397 u90 90),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2009,Z6382,Z2009,Z2009⟩,⟨(R u117 Z2786 117),Z7149,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R Z541 u79 79),Z4326,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1388,(R Z5531 u63 63),Z1388,Z1388⟩,⟨Z2193,Z6751,Z2193,Z2193⟩,⟨(R u57 Z3013 57),Z7298,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u15 Z723 15),Z4610,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u87 Z1590 87),(R Z5724 u63 63),(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨Z2401,Z6889,Z2401,Z2401⟩,⟨Z3382,Z7454,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3682,Z7834,(R u4 Z150 4)⟩,⟨Z1088,(R Z5177 u63 63),Z1088,Z1088⟩,⟨(R u53 Z1874 53),Z6070,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u116 Z2704 116),Z7057,(R u116 Z2704 116),(R u116 Z2704 116)⟩⟩,⟨⟨(R u4 Z346 4),Z3874,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u96 Z1222 96),(R (R Z5417 u63 63) u90 90),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2030,Z6535,Z2030,Z2030⟩,⟨(R u117 Z2846 117),Z7185,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u68 Z577 68),Z4386,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u96 Z1425 96),(R Z5558 u63 63),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2225,Z6770,Z2225,Z2225⟩,⟨(R u116 Z3086 116),Z7340,(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4708 u63 63),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R u96 Z1655 96) u128 128),(R Z5770 u106 106),(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2454,Z6911,Z2454,Z2454⟩,⟨Z3464,Z7503,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3547,Z7615,(R u1 Z13 1)⟩,⟨Z917,(R Z5082 u90 90),Z917,Z917⟩,⟨Z1729,Z5811,Z1729,Z1729⟩,⟨(R u110 Z2495 110),Z6940,(R u110 Z2495 110),(R u110 Z2495 110)⟩⟩,⟨⟨(R u68 Z172 68),Z3725,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1120,(R Z5336 u90 90),Z1120,Z1120⟩,⟨Z1954,Z6222,Z1954,Z1954⟩,⟨(R u117 Z2737 117),Z7087,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4149 u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1305,Z5475,Z1305,Z1305⟩,⟨Z2072,Z6630,Z2072,Z2072⟩,⟨(R u121 Z2933 121),Z7229,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u14 Z657 14),(R Z4510 u63 63),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R Z1496 u125 125),(R Z5586 u63 63),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2264,Z6809,Z2264,Z2264⟩,⟨(R Z3263 u125 125),Z7389,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3583,Z7712,(R u65 Z31 65)⟩,⟨(R u4 Z982 4),Z5108,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1796,(R Z5851 u63 63),Z1796,Z1796⟩,⟨(R u116 Z2597 116),Z6989,(R u116 Z2597 116),(R u116 Z2597 116)⟩⟩,⟨⟨Z225,Z3786,Z225,Z225⟩,⟨(R u87 Z1164 87),(R (R Z5373 u90 90) u106 106),(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨Z1982,Z6322,Z1982,Z1982⟩,⟨(R u53 Z2758 53),Z7128,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4265 u90 90),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1364,Z5504,Z1364,Z1364⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6735,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u57 Z2953 57),Z7260,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u15 Z711 15),(R Z4569 u106 106),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u96 Z1530 96),(R Z5692 u63 63),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u110 (R u109 Z2322 109) 110),Z6850,(R u110 (R u109 Z2322 109) 110),(R u110 (R u109 Z2322 109) 110)⟩,⟨Z3341,Z7434,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3642,Z7771,(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1044 u23 23),(R Z5151 u106 106),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u4 Z1836 4),Z5966,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u116 Z2649 116),Z7039,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨Z281,Z3840,Z281,Z281⟩,⟨(R (R Z1203 u23 23) u32 32),(R Z5401 u90 90),(R (R Z1203 u23 23) u32 32),(R (R Z1203 u23 23) u32 32)⟩,⟨Z2016,Z6418,Z2016,Z2016⟩,⟨Z2805,Z7160,Z2805,Z2805⟩⟩,⟨⟨Z546,Z4350,Z546,Z546⟩,⟨Z1392,Z5537,Z1392,Z1392⟩,⟨Z2207,Z6755,Z2207,Z2207⟩,⟨(R u121 Z3027 121),Z7302,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4670 u63 63),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u96 Z1633 96),(R Z5742 u63 63),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R u15 Z2419 15),Z6895,(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨Z3420,Z7461,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3690,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1100,Z5187,Z1100,Z1100⟩,⟨(R u117 (R u109 Z1905 109) 117),Z6110,(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨(R u116 Z2709 116),Z7062,(R u116 Z2709 116),(R u116 Z2709 116)⟩⟩,⟨⟨(R u4 Z353 4),Z3878,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u96 Z1228 96),Z5425,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2042,Z6542,Z2042,Z2042⟩,⟨(R u64 Z2868 64),Z7191,(R u64 Z2868 64),(R u64 Z2868 64)⟩⟩,⟨⟨(R u68 Z586 68),Z4405,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1430,Z5569,Z1430,Z1430⟩,⟨Z2234,Z6776,Z2234,Z2234⟩,⟨(R u116 Z3093 116),Z7350,(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨Z859,(R Z4720 u63 63),Z859,Z859⟩,⟨Z1659,(R Z5775 u106 106),Z1659,Z1659⟩,⟨(R u64 Z2462 64),Z6920,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3489,Z7513,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3563,Z7643,(R u1 Z18 1)⟩,⟨Z941,(R (R Z5087 u63 63) u90 90),Z941,Z941⟩,⟨(R Z1760 u106 106),(R Z5815 u63 63),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6949,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u1 Z176 1),Z3730,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1124,(R (R Z5353 u90 90) u106 106),Z1124,Z1124⟩,⟨(R u110 Z1961 110),Z6250,(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨(R u117 Z2742 117),Z7098,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z424 65),Z4165,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1313,Z5489,Z1313,Z1313⟩,⟨Z2078,Z6714,Z2078,Z2078⟩,⟨(R u121 Z2938 121),Z7241,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u14 Z664 14),Z4533,(R u14 Z664 14),(R u14 Z664 14)⟩,⟨Z1500,(R Z5668 u106 106),Z1500,Z1500⟩,⟨Z2274,Z6823,Z2274,Z2274⟩,⟨(R u64 Z3281 64),Z7402,(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3591,Z7724,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1002 68),Z5113,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1808,(R Z5861 u63 63),Z1808,Z1808⟩,⟨(R u116 Z2601 116),Z6996,(R u116 Z2601 116),(R u116 Z2601 116)⟩⟩,⟨⟨Z238,Z3792,Z238,Z238⟩,⟨(R u87 Z1169 87),(R (R Z5378 u90 90) u106 106),(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z1998,Z6354,Z1998,Z1998⟩,⟨(R u53 Z2762 53),Z7132,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z493,(R Z4301 u90 90),Z493,Z493⟩,⟨Z1373,(R Z5508 u63 63),Z1373,Z1373⟩,⟨(R Z2157 u46 46),Z6739,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2973 121),Z7273,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u15 Z715 15),(R Z4581 u106 106),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨Z1553,Z5702,Z1553,Z1553⟩,⟨(R u110 (R u109 Z2330 109) 110),Z6860,(R u110 (R u109 Z2330 109) 110),(R u110 (R u109 Z2330 109) 110)⟩,⟨Z3355,Z7441,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3649,Z7782,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1059 117),Z5158,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u116 (R u68 Z1854 68) 116),Z5990,(R u116 (R u68 Z1854 68) 116),(R u116 (R u68 Z1854 68) 116)⟩,⟨(R u116 Z2694 116),Z7044,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u87 Z323 87),Z3859,(R u87 Z323 87),(R u87 Z323 87)⟩,⟨(R Z1208 u32 32),(R (R Z5407 u63 63) u90 90),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2022,Z6454,Z2022,Z2022⟩,⟨(R u53 Z2818 53),Z7176,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z555 4),Z4362,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1398,(R Z5544 u106 106),Z1398,Z1398⟩,⟨Z2214,Z6759,Z2214,Z2214⟩,⟨(R u121 Z3037 121),Z7321,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u15 (R u14 Z760 14) 15),(R Z4689 u63 63),(R u15 (R u14 Z760 14) 15),(R u15 (R u14 Z760 14) 15)⟩,⟨(R u96 Z1638 96),(R Z5751 u63 63),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2432,Z6902,Z2432,Z2432⟩,⟨Z3430,Z7469,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3707,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1104,(R Z5192 u63 63),Z1104,Z1104⟩,⟨(R u117 Z1913 117),Z6130,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u116 Z2715 116),Z7069,(R u116 Z2715 116),(R u116 Z2715 116)⟩⟩,⟨⟨(R u68 Z367 68),Z3890,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u57 Z1244 57),Z5447,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2054,Z6550,Z2054,Z2054⟩,⟨(R u116 Z2897 116),Z7195,(R u116 Z2897 116),(R u116 Z2897 116)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4417 u63 63),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1447,Z5573,Z1447,Z1447⟩,⟨Z2238,Z6782,Z2238,Z2238⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7356,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z875,(R Z4728 u63 63),Z875,Z875⟩,⟨(R u65 Z1692 65),(R (R Z5785 u63 63) u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2472,Z6924,Z2472,Z2472⟩,⟨Z3498,Z7526,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3569,Z7655,(R u65 Z23 65)⟩,⟨(R u87 Z956 87),Z5096,(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R Z1764 u106 106),Z5843,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6972,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u65 Z206 65),Z3761,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1128,(R (R Z5362 u63 63) u90 90),Z1128,Z1128⟩,⟨(R u110 Z1965 110),Z6262,(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨(R u117 Z2748 117),Z7109,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z431 65),Z4177,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1346,(R Z5493 u63 63),Z1346,Z1346⟩,⟨Z2082,Z6721,Z2082,Z2082⟩,⟨(R (R u121 Z2945 121) u125 125),Z7248,(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨(R (R u14 Z676 14) u46 46),(R Z4549 u63 63),(R (R u14 Z676 14) u46 46),(R (R u14 Z676 14) u46 46)⟩,⟨(R u14 Z1508 14),Z5673,(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨Z2285,Z6830,Z2285,Z2285⟩,⟨Z3317,Z7413,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3596,Z7738,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1010 68),Z5133,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1816,(R Z5865 u63 63),Z1816,Z1816⟩,⟨Z2613,Z7004,Z2613,Z2613⟩⟩,⟨⟨Z251,Z3808,Z251,Z251⟩,⟨(R u87 Z1175 87),(R Z5384 u90 90),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2004,Z6366,Z2004,Z2004⟩,⟨(R u117 Z2782 117),Z7139,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z523,(R (R Z4309 u63 63) u90 90),Z523,Z523⟩,⟨Z1381,Z5526,Z1381,Z1381⟩,⟨(R Z2161 u46 46),Z6745,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z2999,Z7294,Z2999,Z2999⟩⟩,⟨⟨(R u15 Z719 15),Z4596,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u96 Z1583 96),(R Z5708 u106 106),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u110 (R u109 Z2377 109) 110),Z6875,(R u110 (R u109 Z2377 109) 110),(R u110 (R u109 Z2377 109) 110)⟩,⟨Z3373,Z7447,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3674,Z7805,(R u4 Z146 4)⟩,⟨(R u117 Z1067 117),Z5172,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1862 68),Z6038,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u116 Z2699 116),Z7050,(R u116 Z2699 116),(R u116 Z2699 116)⟩⟩,⟨⟨(R u4 Z339 4),Z3864,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u96 (R u87 Z1213 87) 96),(R Z5413 u90 90),(R u96 (R u87 Z1213 87) 96),(R u96 (R u87 Z1213 87) 96)⟩,⟨Z2026,Z6498,Z2026,Z2026⟩,⟨(R u117 (R u87 Z2836 87) 117),Z7180,(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩,⟨⟨(R u4 Z563 4),Z4373,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1415 u32 32),(R (R Z5550 u63 63) u106 106),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2220,Z6766,Z2220,Z2220⟩,⟨(R u121 Z3041 121),Z7333,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4697,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u96 Z1646 96),(R Z5759 u106 106),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u109 Z2439 109),Z6907,(R u109 Z2439 109),(R u109 Z2439 109)⟩,⟨Z3456,Z7480,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3713,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1110,(R Z5320 u90 90),Z1110,Z1110⟩,⟨Z1937,Z6151,Z1937,Z1937⟩,⟨(R u53 Z2722 53),Z7073,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4126 u90 90),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u121 Z1276 121),Z5455,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2059,Z6581,Z2059,Z2059⟩,⟨(R u57 Z2917 57),Z7204,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u15 (R u14 Z601 14) 15),Z4472,(R u15 (R u14 Z601 14) 15),(R u15 (R u14 Z601 14) 15)⟩,⟨Z1472,Z5578,Z1472,Z1472⟩,⟨Z2242,Z6787,Z2242,Z2242⟩,⟨(R u110 Z3203 110),Z7363,(R u110 Z3203 110),(R u110 Z3203 110)⟩⟩,⟨⟨Z887,(R Z4732 u63 63),Z887,Z887⟩,⟨Z1706,Z5796,Z1706,Z1706⟩,⟨(R u110 Z2481 110),Z6929,(R u110 Z2481 110),(R u110 Z2481 110)⟩,⟨Z3521,Z7546,Z3521,Z3521⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3534,Z7602,(R u1 Z9 1)⟩,⟨(R Z914 u90 90),(R (R Z5078 u90 90) u106 106),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1718,(R Z5801 u63 63),Z1718,Z1718⟩,⟨Z2489,Z6937,Z2489,Z2489⟩⟩,⟨⟨(R u68 Z169 68),Z3721,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1117,(R Z5333 u90 90),Z1117,Z1117⟩,⟨(R Z1949 u46 46),Z6198,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2732 53),Z7083,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u1 Z389 1),Z4141,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1299,(R Z5469 u106 106),Z1299,Z1299⟩,⟨Z2068,Z6610,Z2068,Z2068⟩,⟨(R u57 Z2929 57),Z7221,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u14 Z653 14),Z4493,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1485,(R Z5583 u63 63),Z1485,Z1485⟩,⟨Z2248,Z6798,Z2248,Z2248⟩,⟨(R (R Z3259 u125 125) u128 128),Z7380,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3579,Z7694,(R u65 Z28 65)⟩,⟨(R u4 Z973 4),Z5103,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1788,Z5848,Z1788,Z1788⟩,⟨(R Z2581 u52 52),Z6983,(R Z2581 u52 52),(R Z2581 u52 52)⟩⟩,⟨⟨(R u65 Z214 65),Z3782,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u87 Z1161 87),(R Z5369 u90 90),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨(R u110 Z1970 110),Z6310,(R u110 Z1970 110),(R u110 Z1970 110)⟩,⟨(R u53 Z2755 53),Z7122,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u14 Z453 14),(R Z4188 u63 63),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1355,Z5499,Z1355,Z1355⟩,⟨(R u121 Z2123 121),Z6732,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2950 57),Z7254,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u15 Z708 15),(R Z4561 u106 106),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u14 Z1519 14),(R Z5679 u63 63),(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨(R Z2292 u106 106),Z6845,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3331,Z7425,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3635,Z7754,(R u4 (R u1 Z89 1) 4)⟩,⟨Z1023,(R Z5147 u63 63),Z1023,Z1023⟩,⟨(R u4 Z1827 4),(R Z5872 u63 63),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u116 Z2646 116),Z7028,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨Z277,Z3835,Z277,Z277⟩,⟨(R u87 Z1180 87),(R Z5398 u90 90),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2010,Z6409,Z2010,Z2010⟩,⟨(R u117 Z2787 117),Z7152,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z543,(R Z4330 u106 106),Z543,Z543⟩,⟨Z1389,Z5533,Z1389,Z1389⟩,⟨Z2194,Z6752,Z2194,Z2194⟩,⟨(R u57 Z3014 57),Z7299,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u15 Z724 15),(R Z4617 u63 63),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨Z1592,Z5735,Z1592,Z1592⟩,⟨Z2406,Z6890,Z2406,Z2406⟩,⟨Z3385,Z7455,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3683,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z1090,Z5178,Z1090,Z1090⟩,⟨(R Z1893 u45 45),Z6074,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u116 Z2705 116),Z7058,(R u116 Z2705 116),(R u116 Z2705 116)⟩⟩,⟨⟨(R u4 Z347 4),Z3875,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u96 Z1223 96),Z5419,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2032,Z6537,Z2032,Z2032⟩,⟨(R u117 (R u87 Z2847 87) 117),Z7188,(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨(R u68 Z580 68),Z4393,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 Z1426 96),Z5566,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2228,Z6772,Z2228,Z2228⟩,⟨(R u116 Z3087 116),Z7343,(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4717 u63 63),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R u96 Z1656 96) u128 128),(R Z5771 u106 106),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2459,Z6912,Z2459,Z2459⟩,⟨Z3465,Z7507,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3548,Z7620,(R u1 Z14 1)⟩,⟨Z926,(R Z5084 u90 90),Z926,Z926⟩,⟨Z1734,Z5812,Z1734,Z1734⟩,⟨Z2498,Z6941,Z2498,Z2498⟩⟩,⟨⟨(R u68 Z173 68),Z3726,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1121,(R Z5337 u90 90),Z1121,Z1121⟩,⟨(R u110 Z1955 110),Z6234,(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨(R u117 Z2738 117),Z7089,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4151 u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1310,Z5477,Z1310,Z1310⟩,⟨Z2073,Z6634,Z2073,Z2073⟩,⟨(R u121 Z2934 121),Z7235,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u14 Z658 14),(R Z4512 u63 63),(R u14 Z658 14),(R u14 Z658 14)⟩,⟨(R Z1497 u125 125),(R Z5662 u63 63),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2267,Z6815,Z2267,Z2267⟩,⟨(R u64 Z3275 64),Z7399,(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3585,Z7713,(R u65 Z32 65)⟩,⟨(R u4 Z984 4),Z5110,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1802,(R Z5852 u63 63),Z1802,Z1802⟩,⟨(R u116 Z2598 116),Z6992,(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨Z228,Z3787,Z228,Z228⟩,⟨(R u87 Z1165 87),(R (R Z5375 u90 90) u106 106),(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z1984,Z6326,Z1984,Z1984⟩,⟨(R u53 Z2759 53),Z7129,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R (R Z4273 u90 90) u106 106),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨Z1367,(R Z5505 u63 63),Z1367,Z1367⟩,⟨Z2140,Z6736,Z2140,Z2140⟩,⟨(R u57 Z2954 57),Z7262,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u15 Z712 15),(R Z4573 u106 106),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨Z1535,Z5694,Z1535,Z1535⟩,⟨(R u110 (R u109 Z2323 109) 110),Z6851,(R u110 (R u109 Z2323 109) 110),(R u110 (R u109 Z2323 109) 110)⟩,⟨Z3351,Z7435,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3644,Z7776,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 (R u87 Z1053 87) 117),(R Z5153 u106 106),(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨(R u68 Z1848 68),Z5970,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2658,Z7040,Z2658,Z2658⟩⟩,⟨⟨(R u15 Z296 15),Z3841,(R u15 Z296 15),(R u15 Z296 15)⟩,⟨(R Z1205 u23 23),(R (R Z5402 u63 63) u90 90),(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z2018,Z6422,Z2018,Z2018⟩,⟨Z2806,Z7164,Z2806,Z2806⟩⟩,⟨⟨(R u4 Z548 4),Z4354,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1393,Z5538,Z1393,Z1393⟩,⟨Z2210,Z6756,Z2210,Z2210⟩,⟨(R u121 Z3028 121),Z7304,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4671 u63 63),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u96 Z1634 96),Z5747,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u109 Z2428 109),Z6896,(R u109 Z2428 109),(R u109 Z2428 109)⟩,⟨Z3422,Z7462,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3691,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1101,Z5188,Z1101,Z1101⟩,⟨(R u117 Z1907 117),Z6114,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u116 Z2710 116),Z7063,(R u116 Z2710 116),(R u116 Z2710 116)⟩⟩,⟨⟨(R u68 Z361 68),Z3879,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1235,Z5426,Z1235,Z1235⟩,⟨Z2044,Z6545,Z2044,Z2044⟩,⟨(R u64 Z2879 64),Z7192,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R u68 Z587 68),Z4412,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 Z1438 96),Z5570,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2235,Z6779,Z2235,Z2235⟩,⟨Z3094,Z7353,Z3094,Z3094⟩⟩,⟨⟨Z864,Z4721,Z864,Z864⟩,⟨(R u1 Z1663 1),(R Z5776 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2463,Z6921,Z2463,Z2463⟩,⟨Z3491,Z7516,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3564,Z7646,(R u65 Z20 65)⟩,⟨(R Z943 u23 23),Z5088,(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z1761,(R Z5816 u63 63),Z1761,Z1761⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6950,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u1 Z180 1),Z3732,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1125,(R Z5354 u90 90),Z1125,Z1125⟩,⟨Z1962,Z6253,Z1962,Z1962⟩,⟨(R u117 Z2744 117),Z7104,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z427 65),Z4169,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1314,Z5490,Z1314,Z1314⟩,⟨Z2079,Z6715,Z2079,Z2079⟩,⟨(R u121 Z2942 121),Z7242,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u14 Z666 14),Z4538,(R u14 Z666 14),(R u14 Z666 14)⟩,⟨Z1505,(R Z5669 u106 106),Z1505,Z1505⟩,⟨Z2275,Z6824,Z2275,Z2275⟩,⟨(R u64 (R Z3285 u63 63) 64),Z7405,(R u64 (R Z3285 u63 63) 64),(R u64 (R Z3285 u63 63) 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3593,Z7733,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1004 68),(R Z5114 u63 63),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1813,(R Z5862 u63 63),Z1813,Z1813⟩,⟨(R u116 Z2602 116),Z6998,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u14 Z242 14),Z3801,(R u14 Z242 14),(R u14 Z242 14)⟩,⟨(R u87 Z1172 87),(R (R Z5379 u90 90) u106 106),(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z2000,Z6358,Z2000,Z2000⟩,⟨(R u53 Z2763 53),Z7134,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u15 Z512 15),(R Z4302 u90 90),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1375,Z5521,Z1375,Z1375⟩,⟨(R Z2158 u46 46),Z6740,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u121 Z2974 121),Z7275,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u15 Z716 15),(R (R Z4585 u63 63) u106 106),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u15 Z1565 15),(R Z5704 u63 63),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u109 Z2336 109),Z6866,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3357,Z7444,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3651,Z7784,(R u4 Z143 4)⟩,⟨(R u117 (R u87 Z1062 87) 117),Z5159,(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨(R u68 Z1857 68),Z5998,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u116 Z2696 116),Z7046,(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨(R Z329 u79 79),Z3861,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u96 (R u87 Z1210 87) 96),(R Z5409 u90 90),(R u96 (R u87 Z1210 87) 96),(R u96 (R u87 Z1210 87) 96)⟩,⟨Z2023,Z6462,Z2023,Z2023⟩,⟨(R u117 Z2833 117),Z7177,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4365 u63 63),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1403,(R Z5546 u106 106),Z1403,Z1403⟩,⟨Z2215,Z6761,Z2215,Z2215⟩,⟨(R u121 Z3038 121),Z7322,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u15 (R u14 Z762 14) 15),(R Z4690 u63 63),(R u15 (R u14 Z762 14) 15),(R u15 (R u14 Z762 14) 15)⟩,⟨(R u96 Z1640 96),(R Z5752 u63 63),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2433,Z6904,Z2433,Z2433⟩,⟨Z3451,Z7471,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3708,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1105,(R Z5313 u90 90),Z1105,Z1105⟩,⟨(R u117 (R u109 Z1914 109) 117),Z6134,(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u116 Z2716 116),Z7070,(R u116 Z2716 116),(R u116 Z2716 116)⟩⟩,⟨⟨(R u68 Z371 68),Z3892,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u57 Z1245 57),Z5450,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2055,Z6557,Z2055,Z2055⟩,⟨Z2901,Z7196,Z2901,Z2901⟩⟩,⟨⟨Z595,(R Z4418 u63 63),Z595,Z595⟩,⟨Z1469,Z5574,Z1469,Z1469⟩,⟨Z2239,Z6783,Z2239,Z2239⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7357,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z879,(R Z4729 u63 63),Z879,Z879⟩,⟨(R u65 Z1694 65),(R Z5786 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u64 Z2473 64),Z6925,(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3500,Z7528,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3570,Z7657,(R u65 Z24 65)⟩,⟨Z958,Z5098,Z958,Z958⟩,⟨Z1765,Z5844,Z1765,Z1765⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6973,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u65 Z207 65),Z3763,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u87 Z1156 87),(R (R Z5363 u90 90) u106 106),(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨Z1966,Z6294,Z1966,Z1966⟩,⟨(R u117 Z2751 117),Z7115,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z436,Z4179,Z436,Z436⟩,⟨Z1347,Z5495,Z1347,Z1347⟩,⟨(R u57 Z2086 57),Z6722,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2946,Z7249,Z2946,Z2946⟩⟩,⟨⟨(R (R u14 Z677 14) u46 46),(R Z4550 u63 63),(R (R u14 Z677 14) u46 46),(R (R u14 Z677 14) u46 46)⟩,⟨Z1509,Z5674,Z1509,Z1509⟩,⟨Z2287,Z6836,Z2287,Z2287⟩,⟨Z3319,Z7414,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3613,Z7743,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u116 (R u68 Z1012 68) 116),Z5134,(R u116 (R u68 Z1012 68) 116),(R u116 (R u68 Z1012 68) 116)⟩,⟨Z1817,(R Z5868 u63 63),Z1817,Z1817⟩,⟨(R Z2634 u52 52),Z7006,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨Z264,Z3823,Z264,Z264⟩,⟨(R u87 Z1176 87),(R Z5387 u90 90),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2005,Z6370,Z2005,Z2005⟩,⟨(R u117 Z2783 117),Z7140,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z529,(R (R Z4310 u63 63) u90 90),Z529,Z529⟩,⟨Z1384,Z5527,Z1384,Z1384⟩,⟨(R Z2162 u46 46),Z6748,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z3001 57),Z7295,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u15 Z720 15),Z4601,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u96 (R u87 Z1584 87) 96),(R Z5710 u106 106),(R u96 (R u87 Z1584 87) 96),(R u96 (R u87 Z1584 87) 96)⟩,⟨(R u110 (R u109 Z2382 109) 110),Z6884,(R u110 (R u109 Z2382 109) 110),(R u110 (R u109 Z2382 109) 110)⟩,⟨Z3375,Z7448,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3675,Z7809,(R u4 Z147 4)⟩,⟨(R u117 Z1069 117),Z5174,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u116 (R u68 Z1863 68) 116),Z6042,(R u116 (R u68 Z1863 68) 116),(R u116 (R u68 Z1863 68) 116)⟩,⟨(R u116 Z2700 116),Z7053,(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R u4 Z340 4),Z3866,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u96 (R u87 Z1216 87) 96),(R (R Z5414 u63 63) u90 90),(R u96 (R u87 Z1216 87) 96),(R u96 (R u87 Z1216 87) 96)⟩,⟨Z2027,Z6502,Z2027,Z2027⟩,⟨(R u117 Z2843 117),Z7181,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z564 4),Z4378,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1418,Z5552,Z1418,Z1418⟩,⟨Z2222,Z6767,Z2222,Z2222⟩,⟨Z3052,Z7334,Z3052,Z3052⟩⟩,⟨⟨Z811,Z4698,Z811,Z811⟩,⟨(R u96 Z1649 96),(R (R Z5760 u63 63) u106 106),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u109 Z2441 109),Z6908,(R u109 Z2441 109),(R u109 Z2441 109)⟩,⟨Z3458,Z7490,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3715,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1113,(R Z5324 u90 90),Z1113,Z1113⟩,⟨(R Z1945 u46 46),Z6170,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2724 53),Z7074,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4128 u90 90),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u121 Z1277 121),Z5457,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2061,Z6582,Z2061,Z2061⟩,⟨(R u57 Z2918 57),Z7205,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u15 (R u14 Z602 14) 15),(R Z4473 u106 106),(R u15 (R u14 Z602 14) 15),(R u15 (R u14 Z602 14) 15)⟩,⟨Z1473,Z5579,Z1473,Z1473⟩,⟨Z2243,Z6788,Z2243,Z2243⟩,⟨(R u110 Z3204 110),Z7364,(R u110 Z3204 110),(R u110 Z3204 110)⟩⟩,⟨⟨Z888,(R Z5073 u90 90),Z888,Z888⟩,⟨Z1712,Z5797,Z1712,Z1712⟩,⟨(R u110 Z2482 110),Z6932,(R u110 Z2482 110),(R u110 Z2482 110)⟩,⟨Z3527,Z7578,Z3527,Z3527⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3545,Z7609,(R u1 Z10 1)⟩,⟨(R Z915 u90 90),(R Z5079 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1723,Z5803,Z1723,Z1723⟩,⟨(R u110 Z2491 110),Z6938,(R u110 Z2491 110),(R u110 Z2491 110)⟩⟩,⟨⟨(R u68 Z170 68),Z3722,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1118,(R Z5334 u90 90),Z1118,Z1118⟩,⟨(R Z1950 u46 46),Z6202,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2735 53),Z7085,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u1 Z392 1),Z4144,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1300,(R (R Z5472 u63 63) u106 106),Z1300,Z1300⟩,⟨Z2070,Z6611,Z2070,Z2070⟩,⟨(R u121 Z2930 121),Z7224,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u14 Z654 14),Z4501,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1487,Z5584,Z1487,Z1487⟩,⟨Z2253,Z6801,Z2253,Z2253⟩,⟨(R (R Z3260 u125 125) u128 128),Z7383,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3581,Z7699,(R u65 Z29 65)⟩,⟨(R u4 Z976 4),Z5104,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1789,(R Z5849 u63 63),Z1789,Z1789⟩,⟨(R Z2582 u52 52),Z6985,(R Z2582 u52 52),(R Z2582 u52 52)⟩⟩,⟨⟨(R u65 Z218 65),Z3783,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u87 Z1162 87),(R Z5370 u90 90),(R u87 Z1162 87),(R u87 Z1162 87)⟩,⟨Z1973,Z6314,Z1973,Z1973⟩,⟨(R u53 Z2756 53),Z7123,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u14 Z459 14),(R Z4257 u90 90),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨Z1358,(R Z5502 u63 63),Z1358,Z1358⟩,⟨(R u121 Z2125 121),Z6733,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2951 57),Z7258,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u15 Z709 15),(R Z4562 u106 106),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R u14 Z1520 14),Z5689,(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨Z2293,Z6848,Z2293,Z2293⟩,⟨Z3333,Z7428,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3639,Z7756,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1032 53),(R Z5148 u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1831 4),Z5927,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u116 Z2647 116),Z7037,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R Z279 u78 78),Z3837,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u87 Z1181 87),(R Z5399 u90 90),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2011,Z6410,Z2011,Z2011⟩,⟨(R u117 Z2788 117),Z7155,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R Z544 u79 79),(R Z4332 u106 106),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1390,Z5535,Z1390,Z1390⟩,⟨Z2196,Z6753,Z2196,Z2196⟩,⟨(R u57 Z3015 57),Z7300,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u15 Z725 15),(R Z4620 u63 63),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u87 Z1594 87),Z5736,(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨(R u15 Z2408 15),Z6891,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨Z3413,Z7456,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3684,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1093,(R Z5182 u63 63),Z1093,Z1093⟩,⟨(R u117 Z1900 117),Z6101,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u116 Z2706 116),Z7059,(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨(R u4 Z351 4),Z3876,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1224,(R Z5421 u106 106),Z1224,Z1224⟩,⟨Z2033,Z6538,Z2033,Z2033⟩,⟨(R u117 (R u87 Z2848 87) 117),Z7189,(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩⟩,⟨⟨(R u68 Z581 68),Z4397,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 Z1427 96),Z5567,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2230,Z6773,Z2230,Z2230⟩,⟨Z3088,Z7344,Z3088,Z3088⟩⟩,⟨⟨(R u65 Z849 65),(R Z4718 u63 63),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z5772 u106 106),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R u64 Z2460 64),Z6914,(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3467,Z7509,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3550,Z7624,(R u1 Z15 1)⟩,⟨(R Z938 u23 23),(R Z5085 u90 90),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z1735,(R Z5813 u63 63),Z1735,Z1735⟩,⟨(R Z2505 u128 128),Z6943,(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨(R u68 Z174 68),Z3727,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1122,(R Z5338 u90 90),Z1122,Z1122⟩,⟨Z1957,Z6238,Z1957,Z1957⟩,⟨(R u117 Z2740 117),Z7096,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4152 u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1311,(R Z5480 u63 63),Z1311,Z1311⟩,⟨Z2076,Z6654,Z2076,Z2076⟩,⟨(R u121 Z2936 121),Z7238,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u14 Z660 14),Z4520,(R u14 Z660 14),(R u14 Z660 14)⟩,⟨(R Z1498 u125 125),(R Z5663 u106 106),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2268,Z6819,Z2268,Z2268⟩,⟨(R u64 Z3276 64),Z7400,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3586,Z7715,(R u65 Z33 65)⟩,⟨(R u4 Z987 4),Z5111,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1803,(R Z5856 u63 63),Z1803,Z1803⟩,⟨(R u116 Z2599 116),Z6994,(R u116 Z2599 116),(R u116 Z2599 116)⟩⟩,⟨⟨(R u14 Z230 14),Z3789,(R u14 Z230 14),(R u14 Z230 14)⟩,⟨(R u87 Z1166 87),(R (R Z5376 u90 90) u106 106),(R u87 Z1166 87),(R u87 Z1166 87)⟩,⟨Z1986,Z6330,Z1986,Z1986⟩,⟨(R u53 Z2760 53),Z7130,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),(R Z4285 u90 90),(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨Z1370,Z5506,Z1370,Z1370⟩,⟨Z2151,Z6737,Z2151,Z2151⟩,⟨(R u57 Z2955 57),Z7267,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u15 Z713 15),(R Z4577 u106 106),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u96 Z1541 96),(R Z5697 u63 63),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R u110 (R u109 Z2325 109) 110),Z6853,(R u110 (R u109 Z2325 109) 110),(R u110 (R u109 Z2325 109) 110)⟩,⟨Z3352,Z7438,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3645,Z7777,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1056 117),(R Z5154 u106 106),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1851 68),Z5974,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2665,Z7042,Z2665,Z2665⟩⟩,⟨⟨(R Z304 u23 23),Z3854,(R Z304 u23 23),(R Z304 u23 23)⟩,⟨(R (R Z1206 u23 23) u32 32),(R Z5404 u90 90),(R (R Z1206 u23 23) u32 32),(R (R Z1206 u23 23) u32 32)⟩,⟨Z2020,Z6450,Z2020,Z2020⟩,⟨(R u53 Z2807 53),Z7173,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z551 4),Z4357,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1394,Z5539,Z1394,Z1394⟩,⟨Z2212,Z6757,Z2212,Z2212⟩,⟨(R u121 Z3029 121),Z7310,(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨Z758,(R Z4672 u63 63),Z758,Z758⟩,⟨(R u96 Z1635 96),Z5748,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R u109 Z2429 109),Z6898,(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨Z3424,Z7465,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3692,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1102,(R Z5189 u63 63),Z1102,Z1102⟩,⟨(R u117 Z1909 117),Z6126,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u116 Z2713 116),Z7065,(R u116 Z2713 116),(R u116 Z2713 116)⟩⟩,⟨⟨(R u68 Z365 68),Z3881,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u57 Z1239 57),(R Z5430 u63 63),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2051,Z6546,Z2051,Z2051⟩,⟨(R Z2882 u52 52),Z7193,(R Z2882 u52 52),(R Z2882 u52 52)⟩⟩,⟨⟨(R u68 Z589 68),Z4413,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u96 Z1439 96),(R Z5571 u63 63),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2236,Z6780,Z2236,Z2236⟩,⟨(R u116 Z3098 116),Z7354,(R u116 Z3098 116),(R u116 Z3098 116)⟩⟩,⟨⟨Z869,(R Z4725 u63 63),Z869,Z869⟩,⟨(R u1 Z1668 1),(R (R Z5778 u63 63) u106 106),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u64 Z2464 64),Z6922,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3493,Z7522,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3566,Z7647,(R u65 Z21 65)⟩,⟨(R u87 Z948 87),Z5090,(R u87 Z948 87),(R u87 Z948 87)⟩,⟨(R Z1762 u106 106),Z5839,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6956,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u1 Z186 1),Z3756,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1126,(R Z5356 u90 90),Z1126,Z1126⟩,⟨Z1963,Z6254,Z1963,Z1963⟩,⟨(R u117 Z2745 117),Z7107,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z428 65),Z4173,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1341,Z5491,Z1341,Z1341⟩,⟨Z2080,Z6716,Z2080,Z2080⟩,⟨(R u121 Z2943 121),Z7243,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u14 Z669 14),Z4540,(R u14 Z669 14),(R u14 Z669 14)⟩,⟨(R u14 Z1506 14),(R Z5670 u106 106),(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨Z2276,Z6826,Z2276,Z2276⟩,⟨(R u64 (R (R Z3288 u32 32) u63 63) 64),Z7408,(R u64 (R (R Z3288 u32 32) u63 63) 64),(R u64 (R (R Z3288 u32 32) u63 63) 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3594,Z7734,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u116 (R u68 Z1006 68) 116),(R Z5128 u106 106),(R u116 (R u68 Z1006 68) 116),(R u116 (R u68 Z1006 68) 116)⟩,⟨Z1814,Z5863,Z1814,Z1814⟩,⟨Z2604,Z7002,Z2604,Z2604⟩⟩,⟨⟨(R u14 Z243 14),Z3803,(R u14 Z243 14),(R u14 Z243 14)⟩,⟨(R u87 Z1173 87),(R (R (R Z5381 u63 63) u90 90) u106 106),(R u87 Z1173 87),(R u87 Z1173 87)⟩,⟨Z2001,Z6361,Z2001,Z2001⟩,⟨(R u117 Z2780 117),Z7137,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z517,(R Z4304 u90 90),Z517,Z517⟩,⟨Z1377,Z5523,Z1377,Z1377⟩,⟨(R Z2159 u46 46),Z6742,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2977 121),Z7280,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u15 Z717 15),(R (R Z4586 u63 63) u106 106),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u96 Z1580 96),(R Z5706 u63 63),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R (R u109 Z2347 109) u125 125),Z6869,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨Z3359,Z7445,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3670,Z7788,(R u4 Z144 4)⟩,⟨(R u117 (R u87 Z1064 87) 117),Z5162,(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨(R u68 Z1859 68),Z6009,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u116 Z2697 116),Z7047,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨Z334,Z3862,Z334,Z334⟩,⟨(R u87 Z1211 87),(R (R Z5411 u63 63) u90 90),(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨Z2024,Z6493,Z2024,Z2024⟩,⟨(R u117 Z2834 117),Z7178,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4366 u63 63),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1409,(R Z5547 u106 106),Z1409,Z1409⟩,⟨Z2217,Z6764,Z2217,Z2217⟩,⟨(R u121 Z3039 121),Z7323,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u96 Z803 96),(R Z4692 u63 63),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u96 Z1643 96),(R Z5754 u106 106),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2435,Z6905,Z2435,Z2435⟩,⟨Z3454,Z7474,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3710,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1107,(R Z5315 u90 90),Z1107,Z1107⟩,⟨(R u117 (R u109 Z1917 109) 117),Z6138,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u116 Z2717 116),Z7071,(R u116 Z2717 116),(R u116 Z2717 116)⟩⟩,⟨⟨(R u68 Z372 68),(R Z3970 u63 63),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u57 Z1248 57),Z5451,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2056,Z6570,Z2056,Z2056⟩,⟨(R u116 Z2904 116),Z7197,(R u116 Z2904 116),(R u116 Z2904 116)⟩⟩,⟨⟨Z599,(R Z4419 u63 63),Z599,Z599⟩,⟨Z1470,(R Z5576 u63 63),Z1470,Z1470⟩,⟨Z2240,Z6784,Z2240,Z2240⟩,⟨Z3158,Z7359,Z3158,Z3158⟩⟩,⟨⟨Z882,(R Z4730 u63 63),Z882,Z882⟩,⟨(R u65 Z1698 65),(R (R Z5787 u63 63) u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u64 Z2474 64),Z6926,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3505,Z7534,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3572,Z7688,(R u65 Z25 65)⟩,⟨(R u87 Z961 87),Z5099,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z1771,Z5845,Z1771,Z1771⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6976,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u65 Z208 65),Z3775,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u87 Z1157 87),(R Z5364 u90 90),(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨(R u110 Z1967 110),Z6302,(R u110 Z1967 110),(R u110 Z1967 110)⟩,⟨(R (R u117 Z2752 117) u125 125),Z7118,(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨Z440,(R Z4185 u63 63),Z440,Z440⟩,⟨Z1349,Z5496,Z1349,Z1349⟩,⟨(R u57 Z2091 57),Z6725,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2947 57),Z7250,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R u14 Z678 14) u46 46),(R Z4552 u63 63),(R (R u14 Z678 14) u46 46),(R (R u14 Z678 14) u46 46)⟩,⟨(R u14 Z1510 14),Z5676,(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R Z2289 u106 106),Z6839,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3321,Z7420,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3620,Z7745,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1013 68),(R Z5137 u63 63),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1818,Z5869,Z1818,Z1818⟩,⟨(R Z2635 u52 52),Z7016,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨Z270,Z3829,Z270,Z270⟩,⟨(R u87 Z1177 87),(R Z5388 u90 90),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2007,Z6374,Z2007,Z2007⟩,⟨(R u117 Z2784 117),Z7142,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z535,(R (R Z4311 u63 63) u90 90),Z535,Z535⟩,⟨Z1386,Z5528,Z1386,Z1386⟩,⟨Z2189,Z6749,Z2189,Z2189⟩,⟨(R u57 Z3002 57),Z7296,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u15 Z721 15),Z4608,(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R u96 Z1586 96),(R (R Z5716 u63 63) u106 106),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R u110 Z2388 110),Z6885,(R u110 Z2388 110),(R u110 Z2388 110)⟩,⟨Z3378,Z7450,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3677,Z7820,(R u4 Z148 4)⟩,⟨Z1076,Z5175,Z1076,Z1076⟩,⟨(R u116 (R u68 Z1864 68) 116),Z6061,(R u116 (R u68 Z1864 68) 116),(R u116 (R u68 Z1864 68) 116)⟩,⟨(R u116 Z2701 116),Z7055,(R u116 Z2701 116),(R u116 Z2701 116)⟩⟩,⟨⟨(R u4 Z341 4),Z3868,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u96 (R u87 Z1217 87) 96),(R Z5415 u90 90),(R u96 (R u87 Z1217 87) 96),(R u96 (R u87 Z1217 87) 96)⟩,⟨Z2028,Z6533,Z2028,Z2028⟩,⟨(R u117 Z2844 117),Z7182,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4381 u106 106),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1419 u32 32),Z5554,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2223,Z6768,Z2223,Z2223⟩,⟨(R u64 Z3071 64),Z7336,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R u1 Z814 1),Z4701,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u96 Z1653 96),(R Z5768 u106 106),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2444,Z6909,Z2444,Z2444⟩,⟨Z3462,Z7501,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3716,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1114,(R Z5325 u90 90),Z1114,Z1114⟩,⟨(R Z1946 u46 46),Z6174,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u53 Z2725 53),Z7076,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z379 68),Z4132,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u121 Z1279 121),Z5460,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2064,Z6601,Z2064,Z2064⟩,⟨(R u57 Z2921 57),Z7206,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u109 Z644 109),Z4480,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1476,(R Z5580 u63 63),Z1476,Z1476⟩,⟨Z2244,Z6790,Z2244,Z2244⟩,⟨(R (R Z3206 u125 125) u128 128),Z7365,(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩,⟨⟨Z890,(R Z5074 u90 90),Z890,Z890⟩,⟨Z1713,Z5798,Z1713,Z1713⟩,⟨(R u110 Z2484 110),Z6934,(R u110 Z2484 110),(R u110 Z2484 110)⟩,⟨Z3530,Z7582,Z3530,Z3530⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35152 ok35152)
