import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s30719 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3359091) (lf 155653) (lf 155653)) (node (lf 11879653541) (lf 1144009971319881774) (lf 11879653541) (lf 11879653541)) (node (lf 112713566560397) (lf 9150666047623862812768) (lf 112713566560397) (lf 112713566560397)) (node (lf 893005) (lf 8560009908611962896406) (lf 893005) (lf 893005))) (node (node (lf 10403045515) (lf 113258757996596) (lf 10403045515) (lf 10403045515)) (node (lf 11879702673) (lf 1144016568389681204) (lf 11879702673) (lf 11879702673)) (node (lf 8855446076609906966728) (lf 6936696424625011425292) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 135256306499762) (lf 8117423161029972967450) (lf 135256306499762) (lf 135256306499762))) (node (node (lf 10201768068) (lf 1144016568389681157) (lf 10201768068) (lf 10201768068)) (node (lf 846779546229620890) (lf 1144037459110920246) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1117015867454455960) (lf 8117261024846317568014) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 2089087) (lf 6936768496512700645414) (lf 2089087) (lf 2089087))) (node (node (lf 10478164998019837231116) (lf 1035951066443415557) (lf 10478164998019837231116) (lf 10478164998019837231116)) (node (lf 13758963909) (lf 9298122895628379537484) (lf 13758963909) (lf 13758963909)) (node (lf 134155989450916) (lf 6493974571253223391252) (lf 134155989450916) (lf 134155989450916)) (node (lf 3506491) (lf 8117540274411494113342) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1597587) (lf 3375485) (lf 1597587) (lf 1597587)) (node (lf 12550758563) (lf 9371864819434403758126) (lf 12550758563) (lf 12550758563)) (node (lf 1695823) (lf 936845486160740400) (lf 1695823) (lf 1695823)) (node (lf 8523735087) (lf 7010609507207108591638) (lf 8523735087) (lf 8523735087))) (node (node (lf 81605370723237347941498886) (lf 138547391594548) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 31339638464533) (lf 1117010363385823284) (lf 31339638464533) (lf 31339638464533)) (node (lf 51133264076869) (lf 7010591487311040937996) (lf 51133264076869) (lf 51133264076869)) (node (lf 8523800679) (lf 7305658338692754096160) (lf 8523800679) (lf 8523800679))) (node (node (lf 2214797333) (lf 1144026464464650316) (lf 2214797333) (lf 2214797333)) (node (lf 34638576148527) (lf 9298077849736501100602) (lf 34638576148527) (lf 34638576148527)) (node (lf 8389369941) (lf 8117315068041846112270) (lf 8389369941) (lf 8389369941)) (node (lf 3227913) (lf 118758396592166) (lf 3227913) (lf 3227913))) (node (node (lf 1288063580033433614) (lf 1117019159478976517) (lf 1288063580033433614) (lf 1288063580033433614)) (node (lf 8486466157489772093574) (lf 1080977167783460942) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1108013067185733798) (lf 6936723450620822208532) (lf 1108013067185733798) (lf 1108013067185733798)) (node (lf 3490125) (lf 118761215164496) (lf 3490125) (lf 3490125)))) (node (node (node (lf 581639) (lf 9060384773) (lf 581639) (lf 581639)) (node (lf 34637904994343) (lf 9298122879135705120814) (lf 34637904994343) (lf 34637904994343)) (node (lf 16040714439) (lf 78074720927756) (lf 16040714439) (lf 16040714439)) (node (lf 13577312605488510992464) (lf 120956346138646) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 3288604689) (lf 117656670355510) (lf 3288604689) (lf 3288604689)) (node (lf 93696104730989123407855638) (lf 927843783054671926) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12618104419557713690646) (lf 114358605185036) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 13872496543863466164280) (lf 7969849211738563002400) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 7969822190145161576596) (lf 1144027563506122757) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12819341489) (lf 8486511182484352008250) (lf 12819341489) (lf 12819341489)) (node (lf 17114521807) (lf 8117423154432903200782) (lf 17114521807) (lf 17114521807)) (node (lf 3522845) (lf 114361021104176) (lf 3522845) (lf 3522845))) (node (node (lf 12013887651) (lf 1144046255204073479) (lf 12013887651) (lf 12013887651)) (node (lf 15638012103) (lf 1135024762163740756) (lf 15638012103) (lf 15638012103)) (node (lf 136904835915977) (lf 7969840197942238478356) (lf 136904835915977) (lf 136904835915977)) (lf 3424599))) (node (node (node (lf 1253509) (lf 1035923578652311557) (lf 1253509) (lf 1253509)) (node (lf 131404458745999) (lf 112155286749236) (lf 131404458745999) (lf 131404458745999)) (node (lf 101553310987325458780586000) (lf 7010438364923710062604) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 974965) (lf 6936723453919357091866) (lf 974965) (lf 974965))) (node (node (lf 10403094675) (lf 139646903238710) (lf 10403094675) (lf 10403094675)) (node (lf 34638710399003) (lf 1008919572671742006) (lf 34638710399003) (lf 34638710399003)) (node (lf 66526963769429) (lf 5903633721598635327502) (lf 66526963769429) (lf 66526963769429)) (node (lf 1024123) (lf 120957017227296) (lf 1024123) (lf 1024123))) (node (node (lf 4093861901) (lf 138547391594580) (lf 4093861901) (lf 4093861901)) (node (lf 5033730115) (lf 8486430127586663841868) (lf 5033730115) (lf 5033730115)) (node (lf 15101206689) (lf 7010438369321756573716) (lf 15101206689) (lf 15101206689)) (node (lf 3375413) (lf 127555697705016) (lf 3375413) (lf 3375413))) (node (node (lf 1035923583082487942) (lf 1008901980485484590) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1663115) (lf 8855446079352376918102) (lf 1663115) (lf 1663115)) (node (lf 811051) (lf 5903651740395191353366) (lf 811051) (lf 811051)) (lf 3408231)))) (node (node (node (node (lf 1138821) (lf 3506547) (lf 1138821) (lf 1138821)) (node (lf 15637815465) (lf 7896044228741662457902) (lf 15637815465) (lf 15637815465)) (node (lf 121510062301325) (lf 9372063005305799114848) (lf 121510062301325) (lf 121510062301325)) (node (lf 2072813) (lf 6494001593950499291158) (lf 2072813) (lf 2072813))) (node (node (lf 13624369291) (lf 117653515960325) (lf 13624369291) (lf 13624369291)) (node (lf 1080961229026295952) (lf 1144026463994478644) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 8855446076609906933904) (lf 7674566187574735667212) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 8121131061) (lf 7969930273233320935450) (lf 8121131061) (lf 8121131061))) (node (node (lf 5838921751) (lf 112159112200268) (lf 5838921751) (lf 5838921751)) (node (lf 4094124085) (lf 1117024657037197366) (lf 4094124085) (lf 4094124085)) (node (lf 1728667) (lf 7010483402019495477262) (lf 1728667) (lf 1728667)) (node (lf 1720444884832075838) (lf 96768163708966) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 4228128795) (lf 1080987064931844192) (lf 4228128795) (lf 4228128795)) (node (lf 56630687899719) (lf 9150593979034708475980) (lf 56630687899719) (lf 56630687899719)) (node (lf 108203214782563847118798918) (lf 7305631310497920057364) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3178821) (lf 108864805060676) (lf 3178821) (lf 3178821)))) (node (node (node (lf 106501) (lf 3473789) (lf 106501) (lf 106501)) (node (lf 4094042149) (lf 8855364992568851546158) (lf 4094042149) (lf 4094042149)) (node (lf 12322920481182758518798) (lf 12751495230) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 16175194319) (lf 7305766419586253045782) (lf 16175194319) (lf 16175194319))) (node (node (lf 927820697673220230) (lf 139646432870407) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 93091568007182266614972436) (lf 1080987063388209204) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 102762974726248130400632900) (lf 8117414146134136815628) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7986798647) (lf 7010555469509138186272) (lf 7986798647) (lf 7986798647))) (node (node (lf 5972959257) (lf 963883579015348302) (lf 5972959257) (lf 5972959257)) (node (lf 69823216705583) (lf 8486430117691059191866) (lf 69823216705583) (lf 69823216705583)) (node (lf 16980353229) (lf 7010555459613533536270) (lf 16980353229) (lf 16980353229)) (node (lf 3162383) (lf 7969822198936891752496) (lf 3162383) (lf 3162383))) (node (node (lf 794657) (lf 1135033558995271782) (lf 794657) (lf 794657)) (node (lf 5436416071) (lf 8855401038958056620110) (lf 5436416071) (lf 5436416071)) (node (lf 62129454243913) (lf 6936768486617095995412) (lf 62129454243913) (lf 62129454243913)) (node (lf 3457359) (lf 120960775323736) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1630343) (lf 95666437537838) (lf 1630343) (lf 1630343)) (node (lf 91277957943850287122169894) (lf 9150593962542034059310) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1712209) (lf 6124985642184786214924) (lf 1712209) (lf 1712209)) (node (lf 132507192074417) (lf 6789122479731647971354) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10805715087) (lf 126452763508790) (lf 10805715087) (lf 10805715087)) (node (lf 31339772813337) (lf 1035930175722176566) (lf 31339772813337) (lf 31339772813337)) (node (lf 16577667287) (lf 127552744914956) (lf 16577667287) (lf 16577667287)) (node (lf 136905775456441) (lf 107762877497376) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 483355) (lf 117656804573268) (lf 483355) (lf 483355)) (node (lf 12819243169) (lf 9371954898024021098554) (lf 12819243169) (lf 12819243169)) (node (lf 53332555800609) (lf 7969885230639977381902) (lf 53332555800609) (lf 53332555800609)) (node (lf 3490079) (lf 103366441533496) (lf 3490079) (lf 3490079))) (node (node (lf 10773132748219717271556) (lf 1135043454599921784) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 14564335817) (lf 1117015860944044116) (lf 14564335817) (lf 14564335817)) (node (lf 16175145129) (lf 7969849205141493235732) (lf 16175145129) (lf 16175145129)) (lf 3211609))) (node (node (node (lf 1384593) (lf 1135002771930857477) (lf 1384593) (lf 1384593)) (node (lf 8781505959783715651726) (lf 123151745204276) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 132505178595533) (lf 6493947545257412608012) (lf 132505178595533) (lf 132505178595533)) (node (lf 974947) (lf 8560081968405024210970) (lf 974947) (lf 974947))) (node (node (lf 12013723795) (lf 927843786745823290) (lf 12013723795) (lf 12013723795)) (node (lf 94905178115550791936065562) (lf 123151745450038) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 103972048137830297584074776) (lf 7010438366023221690382) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 14020088513050675347548) (lf 6936768495413189017636) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 4093911061) (lf 1008923973335646294) (lf 4093911061) (lf 4093911061)) (node (lf 14161584323) (lf 9371873843126332932172) (lf 14161584323) (lf 14161584323)) (node (lf 843875) (lf 5903651739295679725588) (lf 843875) (lf 843875)) (node (lf 3506485) (lf 107764756545596) (lf 3506485) (lf 3506485))) (node (node (lf 3288670247) (lf 1135002771930906670) (lf 3288670247) (lf 3288670247)) (node (lf 42336231399437) (lf 8855473100950141190230) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941707) (lf 7969687076654419230742) (lf 1941707) (lf 1941707)) (lf 3178857)))) (node (node (node (node (lf 1138823) (lf 3408249) (lf 1138823) (lf 1138823)) (node (lf 385067) (lf 9150422825756193669166) (lf 385067) (lf 385067)) (node (lf 130305886822541) (lf 9372026979807314968678) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584211047) (lf 6936768487716607623190) (lf 7584211047) (lf 7584211047))) (node (node (lf 918813498284261508) (lf 126452763508788) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3557187619) (lf 1144027563506122804) (lf 3557187619) (lf 3557187619)) (node (lf 1761491) (lf 6936714439023520940044) (lf 1761491) (lf 1761491)) (node (lf 16980582645) (lf 120956614574106) (lf 16980582645) (lf 16980582645))) (node (node (lf 963853893275631750) (lf 1035940071326973957) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 8389107771) (lf 1144052852273938486) (lf 8389107771) (lf 8389107771)) (node (lf 53332555767885) (lf 8117288046444081840142) (lf 53332555767885) (lf 53332555767885)) (node (lf 140204243271870) (lf 7231970444888118886438) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 1812127759) (lf 1117015861950873696) (lf 1812127759) (lf 1812127759)) (node (lf 98530627489893313900199942) (lf 9298194953222417596492) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407277777063) (lf 8560009907512451268628) (lf 131407277777063) (lf 131407277777063)) (node (lf 3342661) (lf 8117504250012521594950) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1155205) (lf 3383707) (lf 1155205) (lf 1155205)) (node (lf 11068316686594471133196) (lf 1035923578652622894) (lf 11068316686594471133196) (lf 11068316686594471133196)) (node (lf 114912858300559) (lf 5460875833932270125068) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040911023) (lf 8560145016600784257046) (lf 16040911023) (lf 16040911023))) (node (node (lf 1187857) (lf 112159246352438) (lf 1187857) (lf 1187857)) (node (lf 34638441930791) (lf 1080990361923141684) (lf 34638441930791) (lf 34638441930791)) (node (lf 102762974726246480931749908) (lf 8117423153333391573004) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16712130775) (lf 96767761055776) (lf 16712130775) (lf 16712130775))) (node (node (lf 12416393367) (lf 1035941170838618117) (lf 12416393367) (lf 12416393367)) (node (lf 8523341879) (lf 1035930175722389562) (lf 8523341879) (lf 8523341879)) (node (lf 1843407) (lf 96766553096206) (lf 1843407) (lf 1843407)) (node (lf 3162391) (lf 7010609521500759752752) (lf 3162391) (lf 3162391))) (node (node (lf 15100813457) (lf 1117024657909678192) (lf 15100813457) (lf 15100813457)) (node (lf 5973286981) (lf 9298167932724164952142) (lf 5973286981) (lf 5973286981)) (node (lf 13282160193960348811304) (lf 96766955749396) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3375445))) (node (node (node (lf 598041) (lf 918829990421299246) (lf 598041) (lf 598041)) (node (lf 97318524510375) (lf 9150620984139798331438) (lf 97318524510375) (lf 97318524510375)) (node (lf 44535523155985) (lf 7010429357724455305228) (lf 44535523155985) (lf 44535523155985)) (node (lf 132507057660081) (lf 7674566195271317061658) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 11879456909) (lf 131950455947318) (lf 11879456909) (lf 11879456909)) (node (lf 11511025036863824265240) (lf 927853678659469366) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 16577650839) (lf 6493920524759159963662) (lf 16577650839) (lf 16577650839)) (node (lf 136905641107641) (lf 108862389141536) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 102264984453258) (lf 126450682986501) (lf 102264984453258) (lf 102264984453258)) (node (lf 12416589985) (lf 9371981919621785370682) (lf 12416589985) (lf 12416589985)) (node (lf 1585320401323098144) (lf 8117540248023215046670) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3375405) (lf 8117450199120411656248) (lf 3375405) (lf 3375405))) (node (node (lf 56628003282983) (lf 1144052852273938437) (lf 56628003282983) (lf 56628003282983)) (node (lf 5302231115) (lf 1135033558256894036) (lf 5302231115) (lf 5302231115)) (node (lf 136905372803241) (lf 7674737328758622568468) (lf 136905372803241) (lf 136905372803241)) (lf 3318163))) (node (node (node (lf 1646761) (lf 1144009971790233646) (lf 1646761) (lf 1646761)) (node (lf 3288719401) (lf 139646432886836) (lf 3288719401) (lf 3288719401)) (node (lf 132505178595473) (lf 7674539165976971395084) (lf 132505178595473) (lf 132505178595473)) (node (lf 679987) (lf 7010609509406131847194) (lf 679987) (lf 679987))) (node (node (lf 7748434236364146507923) (lf 963872583764852794) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105016045559963) (lf 1008923970718318646) (lf 105016045559963) (lf 105016045559963)) (node (lf 136903762043033) (lf 8117243010447808053262) (lf 136903762043033) (lf 136903762043033)) (node (lf 114852565098911132447113276) (lf 101166076067876) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 6241624097) (lf 1080981567373705302) (lf 6241624097) (lf 6241624097)) (node (lf 1613893) (lf 1080976068271833164) (lf 1613893) (lf 1613893)) (node (lf 15906709669) (lf 6936669407425293664276) (lf 15906709669) (lf 15906709669)) (node (lf 3473719) (lf 114361826410556) (lf 3473719) (lf 3473719))) (node (node (lf 3825541157) (lf 927837185984872494) (lf 3825541157) (lf 3825541157)) (node (lf 51132458639373) (lf 9298239994716249522262) (lf 51132458639373) (lf 51132458639373)) (node (lf 1663147) (lf 6051252714582900473878) (lf 1663147) (lf 1663147)) (lf 3359083)))) (node (node (node (node (lf 1204363) (lf 3506553) (lf 1204363) (lf 1204363)) (node (lf 3154468875) (lf 918829987132964910) (lf 3154468875) (lf 3154468875)) (node (lf 8707800064226900869260) (lf 9372081028500401651824) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8523735143) (lf 6936804516513626652694) (lf 8523735143) (lf 8523735143))) (node (node (lf 3154255887) (lf 131950455947316) (lf 3154255887) (lf 3154255887)) (node (lf 12550824083) (lf 136347495596084) (lf 12550824083) (lf 12550824083)) (node (lf 1728659) (lf 7674638245168773726220) (lf 1728659) (lf 1728659)) (node (lf 8523817079) (lf 7231862355198526914592) (lf 8523817079) (lf 8523817079))) (node (node (lf 1677910037) (lf 1080976069815566412) (lf 1677910037) (lf 1677910037)) (node (lf 1024061) (lf 8265060181606887161914) (lf 1024061) (lf 1024061)) (node (lf 6510321741) (lf 7305649321597894688782) (lf 6510321741) (lf 6510321741)) (node (lf 3514795) (lf 7969885243834116915238) (lf 3514795) (lf 3514795))) (node (node (lf 1288047087359016974) (lf 1144037459110920199) (lf 1288047087359016974) (lf 1288047087359016974)) (node (lf 127008023109831) (lf 9372026965513663807564) (lf 127008023109831) (lf 127008023109831)) (node (lf 135805189808295) (lf 8117306064141126238228) (lf 135805189808295) (lf 135805189808295)) (node (lf 3342663) (lf 118760544075846) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1105927) (lf 3506559) (lf 1105927) (lf 1105927)) (node (lf 11068532865973654683660) (lf 1144009971320127534) (lf 11068532865973654683660) (lf 11068532865973654683660)) (node (lf 16040730831) (lf 7010402336126691033100) (lf 16040730831) (lf 16040730831)) (node (lf 1974385) (lf 8117504223624242528278) (lf 1974385) (lf 1974385))) (node (node (lf 5435957263) (lf 5637586949) (lf 5435957263) (lf 5435957263)) (node (lf 34638307680279) (lf 1144046255204073524) (lf 34638307680279) (lf 34638307680279)) (node (lf 48934106488855) (lf 7969885229540465754124) (lf 48934106488855) (lf 48934106488855)) (node (lf 2039929) (lf 7010609512704666730528) (lf 2039929) (lf 2039929))) (node (node (lf 14563877013) (lf 1117005966212005966) (lf 14563877013) (lf 14563877013)) (node (lf 17114325167) (lf 8265105217603160948794) (lf 17114325167) (lf 17114325167)) (node (lf 17114603727) (lf 8117414147233648443406) (lf 17114603727) (lf 17114603727)) (node (lf 3375389) (lf 104465416306736) (lf 3375389) (lf 3375389))) (node (node (lf 11476967587) (lf 1135039055815114759) (lf 11476967587) (lf 11476967587)) (node (lf 7047159881) (lf 9298239990318203011150) (lf 7047159881) (lf 7047159881)) (node (lf 16712016103) (lf 7969822183543728963604) (lf 16712016103) (lf 16712016103)) (lf 3490133))) (node (node (node (lf 1253511) (lf 95666437783598) (lf 1253511) (lf 1253511)) (node (lf 131403519221903) (lf 9372026949020989390894) (lf 131403519221903) (lf 131403519221903)) (node (lf 62128917192781) (lf 8117234002149041668108) (lf 62128917192781) (lf 62128917192781)) (node (lf 8892402629997261095088) (lf 6936714446720102334490) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14027202705) (lf 138546787041285) (lf 14027202705) (lf 14027202705)) (node (lf 16711622825) (lf 1080976068271767606) (lf 16711622825) (lf 16711622825)) (node (lf 66526426882133) (lf 7969660050658608447502) (lf 66526426882133) (lf 66526426882133)) (node (lf 1121531563521802424) (lf 8117540257918819696672) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 6241394715) (lf 136347495596037) (lf 6241394715) (lf 6241394715)) (node (lf 104465954111648) (lf 9372080998813587701818) (lf 104465954111648) (lf 104465954111648)) (node (lf 15101305041) (lf 5903633724897170210836) (lf 15101305041) (lf 15101305041)) (node (lf 3506477) (lf 114361557975096) (lf 3506477) (lf 3506477))) (node (node (lf 127005338427555) (lf 837765192095268910) (lf 127005338427555) (lf 127005338427555)) (node (lf 13758980235) (lf 1135043453861691476) (lf 13758980235) (lf 13758980235)) (node (lf 893003) (lf 8117540251321749930004) (lf 893003) (lf 893003)) (lf 3473761))) (node (node (node (lf 9597722763) (lf 102263507337268) (lf 9597722763) (lf 9597722763)) (node (lf 62125695688721) (lf 963872580610506804) (lf 62125695688721) (lf 62125695688721)) (node (lf 123709085556881) (lf 6051252709085342334988) (lf 123709085556881) (lf 123709085556881)) (node (lf 2007219) (lf 7231979445490303877146) (lf 2007219) (lf 2007219))) (node (node (lf 83418980840614172431630340) (lf 1080966174210916410) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 105015911211163) (lf 1035951066443415606) (lf 105015911211163) (lf 105015911211163)) (node (lf 1008925627905540248) (lf 7010456380421731205134) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 139104597409980) (lf 108862657576996) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 6241624077) (lf 1135024762768031830) (lf 6241624077) (lf 6241624077)) (node (lf 11953832472922519257092) (lf 8265105227498765598796) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16443285669) (lf 8117261028144852451348) (lf 16443285669) (lf 16443285669)) (node (lf 3359035) (lf 127555966140476) (lf 3359035) (lf 3359035))) (node (node (lf 11342766245) (lf 1035923578652377134) (lf 11342766245) (lf 11342766245)) (node (lf 100344827939107644646129676) (lf 8855473106447699329120) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7584194637) (lf 7010483406417541988374) (lf 7584194637) (lf 7584194637)) (lf 3408241))))) (node (node (node (node (node (lf 548869) (lf 3391859) (lf 548869) (lf 548869)) (node (lf 12416524453) (lf 7527109347266800336942) (lf 12416524453) (lf 12416524453)) (node (lf 121509793849485) (lf 9298240000213807661152) (lf 121509793849485) (lf 121509793849485)) (node (lf 1974509) (lf 87970996813846) (lf 1974509) (lf 1974509))) (node (node (lf 11476787339) (lf 5637570565) (lf 11476787339) (lf 11476787339)) (node (lf 16174686383) (lf 112155823800372) (lf 16174686383) (lf 16174686383)) (node (lf 8265082710607389065360) (lf 7010483400919983849484) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2007157) (lf 8560145018799807512602) (lf 2007157) (lf 2007157))) (node (node (lf 1237015) (lf 1144016568860000314) (lf 1237015) (lf 1237015)) (node (lf 855786745484361882) (lf 1080990361923141686) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1810643) (lf 84671925010446) (lf 1810643) (lf 1810643)) (node (lf 1720444884832141422) (lf 7305703377987562766374) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 10478164998020239884300) (lf 1035951066443415559) (lf 10478164998020239884300) (lf 10478164998020239884300)) (node (lf 918844288368394372) (lf 9371909871923351961676) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 134156257886372) (lf 6789122476433113088020) (lf 134156257886372) (lf 134156257886372)) (node (lf 3522875) (lf 118760007204926) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1597603) (lf 3391869) (lf 1597603) (lf 1597603)) (node (lf 12550758539) (lf 927837186387722286) (lf 12550758539) (lf 12550758539)) (node (lf 44535523106831) (lf 882806688678707256) (lf 44535523106831) (lf 44535523106831)) (node (lf 7449731119) (lf 7305757412386998288406) (lf 7449731119) (lf 7449731119))) (node (node (lf 113811198713999) (lf 138547525812276) (lf 113811198713999) (lf 113811198713999)) (node (lf 33538661720085) (lf 1135024762163740724) (lf 33538661720085) (lf 33538661720085)) (node (lf 51133264076821) (lf 101164465455116) (lf 51133264076821) (lf 51133264076821)) (node (lf 8523800663) (lf 8117315077937450762272) (lf 8523800663) (lf 8523800663))) (node (node (lf 3825410069) (lf 1144026464598868044) (lf 3825410069) (lf 3825410069)) (node (lf 4228341815) (lf 9371864826031473524794) (lf 4228341815) (lf 4228341815)) (node (lf 8389369933) (lf 91268994875406) (lf 8389369933) (lf 8389369933)) (node (lf 3260681) (lf 120957419880486) (lf 3260681) (lf 3260681))) (node (node (lf 1318945) (lf 1117019160351539302) (lf 1318945) (lf 1318945)) (node (lf 8486466157489704943750) (lf 1135020364117213262) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1108016365720617126) (lf 7010510426915794632724) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3539277) (lf 120960238452816) (lf 3539277) (lf 3539277)))) (node (node (node (lf 1171591) (lf 138547525812229) (lf 1171591) (lf 1171591)) (node (lf 26941189316623) (lf 9371909855430677545006) (lf 26941189316623) (lf 26941189316623)) (node (lf 13893165199) (lf 5682263784414951669772) (lf 13893165199) (lf 13893165199)) (node (lf 13577312605488510992432) (lf 127553416003606) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 5436088337) (lf 123151745204231) (lf 5436088337) (lf 5436088337)) (node (lf 93696104730988573316399126) (lf 102260219002934) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12618104419007622332438) (lf 8117540246923703418892) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 13872496543863466033208) (lf 8117423164328507850784) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1269787) (lf 1144027563976278094) (lf 1269787) (lf 1269787)) (node (lf 12819341473) (lf 8855446063959214129210) (lf 12819341473) (lf 12819341473)) (node (lf 139653010866382) (lf 8560145012202737745934) (lf 139653010866382) (lf 139653010866382)) (node (lf 3359007) (lf 118759067680816) (lf 3359007) (lf 3359007))) (node (node (lf 1351717) (lf 1144046255808168048) (lf 1351717) (lf 1351717)) (node (lf 14027399365) (lf 1144031961552699476) (lf 14027399365) (lf 14027399365)) (node (lf 136904835915945) (lf 8117414150532183326740) (lf 136904835915945) (lf 136904835915945)) (lf 3473751))) (node (node (node (lf 1384581) (lf 1080959577006932014) (lf 1384581) (lf 1384581)) (node (lf 7010555477762724118670) (lf 113254932594740) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 101553901350691461298454544) (lf 7969669056758351577100) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 958563) (lf 7010510430214329516058) (lf 958563) (lf 958563))) (node (node (lf 12013707411) (lf 139647037456438) (lf 12013707411) (lf 12013707411)) (node (lf 94905178124558541550665770) (lf 1080977167783411766) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 66526426865737) (lf 6051207674188580175886) (lf 66526426865737) (lf 66526426865737)) (node (lf 1040507) (lf 127554087092256) (lf 1040507) (lf 1040507))) (node (node (lf 6241345549) (lf 138547525812308) (lf 6241345549) (lf 6241345549)) (node (lf 5570617411) (lf 8855365009061525962828) (lf 5570617411) (lf 5570617411)) (node (lf 123709890896033) (lf 7969669061156398088212) (lf 123709890896033) (lf 123709890896033)) (node (lf 3391797) (lf 7231979464182001549372) (lf 3391797) (lf 3391797))) (node (node (lf 1035923583015338118) (lf 1035923578652360750) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1679437) (lf 9150593984532266614870) (lf 1679437) (lf 1679437)) (node (lf 614443) (lf 6493947550754970746902) (lf 614443) (lf 614443)) (lf 3424615)))) (node (node (node (node (lf 1204357) (lf 3539315) (lf 1204357) (lf 1204357)) (node (lf 15637881001) (lf 8264979110216524578862) (lf 15637881001) (lf 15637881001)) (node (lf 130306155323533) (lf 9372081019704308629600) (lf 130306155323533) (lf 130306155323533)) (node (lf 1941709) (lf 7010510428015306260502) (lf 1941709) (lf 1941709))) (node (node (lf 1155085) (lf 123151745187845) (lf 1155085) (lf 1155085)) (node (lf 1466419) (lf 113255335444532) (lf 1466419) (lf 1466419)) (node (lf 8855446076609772716176) (lf 7969714092754625363980) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 8389566549) (lf 8117504225823265783834) (lf 8389566549) (lf 8389566549))) (node (node (lf 84023517546404981246148614) (lf 112159246417996) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 68723570860085) (lf 1135039055815114806) (lf 68723570860085) (lf 68723570860085)) (node (lf 1663131) (lf 7231844330904412749838) (lf 1663131) (lf 1663131)) (node (lf 14093884496544902529086) (lf 6936804525309719674918) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 2214780943) (lf 1117015860944044037) (lf 2214780943) (lf 2214780943)) (node (lf 47834057990211) (lf 9298167931624653324364) (lf 47834057990211) (lf 47834057990211)) (node (lf 108203214782563847118798886) (lf 7674566191972782178324) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3195205) (lf 114362363281476) (lf 3195205) (lf 3195205)))) (node (node (node (lf 172037) (lf 3506557) (lf 172037) (lf 172037)) (node (lf 3288637453) (lf 9298086850338686091310) (lf 3288637453) (lf 3288637453)) (node (lf 12322920480632667160590) (lf 14496325720) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 16175194287) (lf 7674701301061115166742) (lf 16175194287) (lf 16175194287))) (node (node (lf 7600842263877932630150) (lf 102263507337270) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 93091568025196665124454420) (lf 1117015860944044084) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 102762089264516544363790356) (lf 103363488743436) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7986667575) (lf 7674638256163890004000) (lf 7986667575) (lf 7986667575))) (node (node (lf 5973155865) (lf 1008919575154917454) (lf 5973155865) (lf 5973155865)) (node (lf 8523341883) (lf 8855364999165921312826) (lf 8523341883) (lf 8523341883)) (node (lf 139103322218701) (lf 7305703364793423233038) (lf 139103322218701) (lf 139103322218701)) (node (lf 3195157) (lf 8117396151526836600880) (lf 3195157) (lf 3195157))) (node (node (lf 6509830169) (lf 1144040757645852677) (lf 6509830169) (lf 6509830169)) (node (lf 5973286983) (lf 8486511193479468286030) (lf 5973286983) (lf 5973286983)) (node (lf 62129454243881) (lf 7010555462912068419604) (lf 62129454243881) (lf 62129454243881)) (node (lf 3490127) (lf 127557845188696) (lf 3490127) (lf 3490127)))) (node (node (node (lf 204805) (lf 95666571755566) (lf 204805) (lf 204805)) (node (lf 91277957943850287122169870) (lf 9298167915131978907694) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 44535523156041) (lf 6493920523659648335884) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507191877809) (lf 6936696432321592819738) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 11879456911) (lf 131948911968261) (lf 11879456911) (lf 11879456911)) (node (lf 66524279136309) (lf 1080966172666970166) (lf 66524279136309) (lf 66524279136309)) (node (lf 14564384919) (lf 5534689832924518449166) (lf 14564384919) (lf 14564384919)) (node (lf 136905775325369) (lf 7674737335355692335136) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 3959644171) (lf 123151745449989) (lf 3959644171) (lf 3959644171)) (node (lf 12685090993) (lf 8855473085556978401338) (lf 12685090993) (lf 12685090993)) (node (lf 53332555735073) (lf 108861181181966) (lf 53332555735073) (lf 53332555735073)) (node (lf 3522847) (lf 7969849224932702535736) (lf 3522847) (lf 3522847))) (node (node (lf 92370051022980) (lf 1144050653250650117) (lf 92370051022980) (lf 92370051022980)) (node (lf 15638077641) (lf 1135030259721961556) (lf 15638077641) (lf 15638077641)) (node (lf 16712016073) (lf 8117423157731438084116) (lf 16712016073) (lf 16712016073)) (lf 3277145))) (node (node (node (lf 1646737) (lf 1135002772535476270) (lf 1646737) (lf 1646737)) (node (lf 8781505959783715618958) (lf 126450682740788) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 132505178595529) (lf 6789095450437302304780) (lf 132505178595529) (lf 132505178595529)) (node (lf 974931) (lf 96767358402586) (lf 974931) (lf 974931))) (node (node (lf 14161207443) (lf 102260219002885) (lf 14161207443) (lf 14161207443)) (node (lf 94905178124557991190806554) (lf 131948912214070) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 103972048137830297449857048) (lf 7305586271203111387150) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 14020088513050675347516) (lf 8117360116132747804708) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 6241394709) (lf 1035945568885194757) (lf 6241394709) (lf 6241394709)) (node (lf 13624729795) (lf 963882476215369804) (lf 13624729795) (lf 13624729795)) (node (lf 811075) (lf 6125012668180596998164) (lf 811075) (lf 811075)) (node (lf 3522869) (lf 8117459208518689669180) (lf 3522869) (lf 3522869))) (node (node (lf 3825541159) (lf 1144009971319865390) (lf 3825541159) (lf 3825541159)) (node (lf 51132727140421) (lf 9298194958719975735382) (lf 51132727140421) (lf 51132727140421)) (node (lf 1941675) (lf 8117261029244364079126) (lf 1941675) (lf 1941675)) (lf 3211625)))) (node (node (node (node (lf 1204359) (lf 3424633) (lf 1204359) (lf 1204359)) (node (lf 483371) (lf 9297996778346138517550) (lf 483371) (lf 483371)) (node (lf 130306960629901) (lf 9298276032309361573990) (lf 130306960629901) (lf 130306960629901)) (node (lf 8523751535) (lf 7010555464011580047382) (lf 8523751535) (lf 8523751535))) (node (node (lf 112159649513604) (lf 126452897726516) (lf 112159649513604) (lf 112159649513604)) (node (lf 3959873587) (lf 117653516222516) (lf 3959873587) (lf 3959873587)) (node (lf 14430134467) (lf 90169349013516) (lf 14430134467) (lf 14430134467)) (node (lf 2040053) (lf 127553684439066) (lf 2040053) (lf 2040053))) (node (node (lf 117657945956486) (lf 1035940073407561804) (lf 117657945956486) (lf 117657945956486)) (node (lf 499765) (lf 7600977394952135344186) (lf 499765) (lf 499765)) (node (lf 68725987057749) (lf 8560009904213916385294) (lf 68725987057749) (lf 68725987057749)) (node (lf 3162371) (lf 103365233573926) (lf 3162371) (lf 3162371))) (node (node (lf 4228079639) (lf 1135030259721961479) (lf 4228079639) (lf 4228079639)) (node (lf 98531217821732469624815622) (lf 9371981929517390020684) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 135805324288199) (lf 87970862596116) (lf 135805324288199) (lf 135805324288199)) (node (lf 3162439) (lf 114362497499206) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1220741) (lf 3408255) (lf 1220741) (lf 1220741)) (node (lf 11068532865974057386020) (lf 1080959575597416494) (lf 11068532865974057386020) (lf 11068532865974057386020)) (node (lf 14027448519) (lf 5534662810227242549260) (lf 14027448519) (lf 14027448519)) (node (lf 17114718415) (lf 104463671476246) (lf 17114718415) (lf 17114718415))) (node (node (lf 1140973581) (lf 113254932594693) (lf 1140973581) (lf 1140973581)) (node (lf 34638441930775) (lf 1144040757645852724) (lf 34638441930775) (lf 34638441930775)) (node (lf 102762974726248130400518164) (lf 104463000387596) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 17114783975) (lf 7010591498306157215776) (lf 17114783975) (lf 17114783975))) (node (node (lf 14563877015) (lf 1080977167783411717) (lf 14563877015) (lf 14563877015)) (node (lf 8523341871) (lf 1080966172667183162) (lf 8523341871) (lf 8523341871)) (node (lf 2089185) (lf 7305739393590442262542) (lf 2089185) (lf 2089185)) (node (lf 3211543) (lf 7231970450385677025328) (lf 3211543) (lf 3211543))) (node (node (lf 123156108083344) (lf 1117024658043895920) (lf 123156108083344) (lf 123156108083344)) (node (lf 7047028805) (lf 9371954909019137376334) (lf 7047028805) (lf 7047028805)) (node (lf 13282196222757367775272) (lf 6936804515414115024916) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3391829))) (node (node (node (lf 598057) (lf 927837185984806917) (lf 598057) (lf 598057)) (node (lf 97318524510351) (lf 9298194936729743179822) (lf 97318524510351) (lf 97318524510351)) (node (lf 53331750412361) (lf 7231790286609372577804) (lf 53331750412361) (lf 53331750412361)) (node (lf 132506789224625) (lf 7969714100451206758426) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14026940557) (lf 136347495350277) (lf 14026940557) (lf 14026940557)) (node (lf 94300641405253634983526424) (lf 112155823800374) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 9076770979996205891734) (lf 6936642382528994508814) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 136904835801273) (lf 7969930276531855818784) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 2214813717) (lf 131948912214021) (lf 2214813717) (lf 2214813717)) (node (lf 104466222612656) (lf 9150666026733141884986) (lf 104466222612656) (lf 104466222612656)) (node (lf 1585320401323032608) (lf 118756785979406) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3391789) (lf 7674737348549831868472) (lf 3391789) (lf 3391789))) (node (node (lf 56628003266595) (lf 1144052852743716988) (lf 56628003266595) (lf 56628003266595)) (node (lf 13893214411) (lf 1117024657037197396) (lf 13893214411) (lf 13893214411)) (node (lf 9150666052579047833768) (lf 108861583835156) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3375457))) (node (node (node (lf 7379454317793767374980) (lf 1144009971924451374) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 3288719377) (lf 918836583665713204) (lf 3288719377) (lf 3288719377)) (node (lf 123709085556937) (lf 7969687071156861091852) (lf 123709085556937) (lf 123709085556937)) (node (lf 111830139851395718072385586) (lf 7969840201240773361690) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1220629) (lf 1008908580172857402) (lf 1220629) (lf 1220629)) (node (lf 103916399648923) (lf 1035945568885194806) (lf 103916399648923) (lf 103916399648923)) (node (lf 136904298930377) (lf 8559964868217642598414) (lf 136904298930377) (lf 136904298930377)) (node (lf 139104664395965) (lf 7010609514903689986084) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 4093812749) (lf 1117010363385823237) (lf 4093812749) (lf 4093812749)) (node (lf 46734412128323) (lf 1117004865827668044) (lf 46734412128323) (lf 46734412128323)) (node (lf 16443580613) (lf 7010456383720266088468) (lf 16443580613) (lf 16443580613)) (node (lf 3506487) (lf 8117540273311982485564) (lf 3506487) (lf 3506487))) (node (node (lf 3825606697) (lf 95663149203502) (lf 3825606697) (lf 3825606697)) (node (lf 100344237589254090412032012) (lf 9372026971011221946454) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 130857723052202) (lf 6493974572352735019030) (lf 130857723052202) (lf 130857723052202)) (lf 3391851)))) (node (node (node (node (lf 1335435) (lf 3539321) (lf 1335435) (lf 1335435)) (node (lf 11745452195) (lf 7896125293534955274286) (lf 11745452195) (lf 11745452195)) (node (lf 8707854109071898132620) (lf 9372081032898448162936) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449927759) (lf 7010591492808599076886) (lf 7449927759) (lf 7449927759))) (node (node (lf 5301739535) (lf 136348368306228) (lf 5301739535) (lf 5301739535)) (node (lf 102266595197074) (lf 139646433132596) (lf 102266595197074) (lf 102266595197074)) (node (lf 51133264076883) (lf 8117360102938608271372) (lf 51133264076883) (lf 51133264076883)) (node (lf 8121147495) (lf 90170691190816) (lf 8121147495) (lf 8121147495))) (node (node (lf 2214797335) (lf 1135019265209892940) (lf 2214797335) (lf 2214797335)) (node (lf 16980091067) (lf 8486421110491804434490) (lf 16980091067) (lf 16980091067)) (node (lf 8389402717) (lf 7674584203072756809742) (lf 8389402717) (lf 8389402717)) (node (lf 3383707) (lf 108862791794726) (lf 3383707) (lf 3383707))) (node (node (lf 1288063580436119574) (lf 1144037459715145824) (lf 1288063580436119574) (lf 1288063580436119574)) (node (lf 7896134315035445444742) (lf 9298276018015710412876) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1108016365787996358) (lf 90169885884436) (lf 1108016365787996358) (lf 1108016365787996358)) (node (lf 3375437) (lf 120959567364166) (lf 3375437) (lf 3375437)))) (node (node (node (lf 122887) (lf 3539327) (lf 122887) (lf 122887)) (node (lf 11068532865974057336844) (lf 8265105211006091182126) (lf 11068532865974057336844) (lf 11068532865974057336844)) (node (lf 14027448463) (lf 7305550241306580729868) (lf 14027448463) (lf 14027448463)) (node (lf 62129856716849) (lf 114359276273686) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 2214731789) (lf 8926167094) (lf 2214731789) (lf 2214731789)) (node (lf 30239992635415) (lf 1144050653250650164) (lf 30239992635415) (lf 30239992635415)) (node (lf 47834326425623) (lf 108861046964236) (lf 47834326425623) (lf 47834326425623)) (node (lf 66528305946681) (lf 8117414157129253093408) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 12416458905) (lf 1135020364117164037) (lf 12416458905) (lf 12416458905)) (node (lf 140200551866543) (lf 8486466146488078221370) (lf 140200551866543) (lf 140200551866543)) (node (lf 1761487) (lf 103363622961166) (lf 1761487) (lf 1761487)) (node (lf 3440925) (lf 7674728336952530599984) (lf 3440925) (lf 3440925))) (node (node (lf 12013838499) (lf 1135039056553410672) (lf 12013838499) (lf 12013838499)) (node (lf 13490512069) (lf 9372026966613175435342) (lf 13490512069) (lf 13490512069)) (node (lf 136905372803303) (lf 8117396136133673811988) (lf 136905372803303) (lf 136905372803303)) (lf 3539285))) (node (node (node (lf 1384583) (lf 963865983540641797) (lf 1384583) (lf 1384583)) (node (lf 105015105904807) (lf 9298276001523035996206) (lf 105015105904807) (lf 105015105904807)) (node (lf 53331750395921) (lf 81373255860236) (lf 53331750395921) (lf 53331750395921)) (node (lf 1085498367919390896) (lf 7010501423015074758682) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 7674638256168252850316) (lf 138547391594550) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16711622809) (lf 1135019264605519926) (lf 16711622809) (lf 16711622809)) (node (lf 53332287348809) (lf 8117234003248553295886) (lf 53332287348809) (lf 53332287348809)) (node (lf 9187586568371679461560) (lf 8560262115688654241824) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1812111373) (lf 136348368306260) (lf 1812111373) (lf 1812111373)) (node (lf 103366442483872) (lf 927853679062138956) (lf 103366442483872) (lf 103366442483872)) (node (lf 15101304993) (lf 6124994653782087483412) (lf 15101304993) (lf 15101304993)) (node (lf 3457327) (lf 8117540271112959230008) (lf 3457327) (lf 3457327))) (node (node (lf 783718705347707014) (lf 927837185984856110) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 13893198019) (lf 1144050653250650196) (lf 13893198019) (lf 13893198019)) (node (lf 892971) (lf 118757188632596) (lf 892971) (lf 892971)) (lf 3490145))) (node (node (node (lf 10403029131) (lf 112155286732805) (lf 10403029131) (lf 10403029131)) (node (lf 7583703081) (lf 1008908577555300404) (lf 7583703081) (lf 7583703081)) (node (lf 132505178579089) (lf 6125039685380314759180) (lf 132505178579089) (lf 132505178579089)) (node (lf 2023635) (lf 7305766421785276301338) (lf 2023635) (lf 2023635))) (node (node (lf 83572884127876) (lf 1116994971095728186) (lf 83572884127876) (lf 83572884127876)) (node (lf 855787295844221098) (lf 1080987063388209206) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1117015867454570648) (lf 7231817309306648477710) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 139104597278908) (lf 114360215797796) (lf 139104597278908) (lf 139104597278908))) (node (node (lf 10478164982626674442252) (lf 1135024762902249558) (lf 10478164982626674442252) (lf 10478164982626674442252)) (node (lf 11953868501719538221060) (lf 8486466156383682871372) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 134156258181316) (lf 84672327663636) (lf 134156258181316) (lf 134156258181316)) (node (lf 3391803) (lf 7969885257028256448574) (lf 3391803) (lf 3391803))) (node (node (lf 11879653543) (lf 1080959575597170734) (lf 11879653543) (lf 11879653543)) (node (lf 100344827939109294114897932) (lf 9150621011627589025888) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 925805) (lf 7674566193072293806102) (lf 925805) (lf 925805)) (lf 3441009))))) (node (node (node (node (node (lf 548883) (lf 3424627) (lf 548883) (lf 548883)) (node (lf 15637749925) (lf 7600896323561772761134) (lf 15637749925) (lf 15637749925)) (node (lf 121510062301381) (lf 9372026976508780085344) (lf 121510062301381) (lf 121510062301381)) (node (lf 16980517101) (lf 6936714444521079078934) (lf 16980517101) (lf 16980517101))) (node (node (lf 13624270987) (lf 8926167092) (lf 13624270987) (lf 13624270987)) (node (lf 16174686377) (lf 963882476215304244) (lf 16174686377) (lf 16174686377)) (node (lf 8855378520966094717072) (lf 7231844329804901122060) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 8389599349) (lf 104463939911706) (lf 8389599349) (lf 8389599349))) (node (node (lf 5838675991) (lf 927853678659469317) (lf 5838675991) (lf 5838675991)) (node (lf 1548349) (lf 1117019159478976566) (lf 1548349) (lf 1548349)) (node (lf 1810635) (lf 6493974567954688507918) (lf 1810635) (lf 1810635)) (node (lf 14093884496544902529086) (lf 8117360117232259432486) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 2214813719) (lf 1035951068658057312) (lf 2214813719) (lf 2214813719)) (node (lf 1630279) (lf 8486511192379956658252) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 6936696429023057936404) (lf 1892455) (lf 1892455)) (node (lf 3350935) (lf 120959030493246) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7158066364012550996100) (lf 3416479) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 837765199679471754) (lf 8265069182209072152622) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 12322920481182758551622) (lf 972881979761164350) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 16175194343) (lf 8117414151631694954518) (lf 16175194343) (lf 16175194343))) (node (node (lf 113811198697611) (lf 139646432870405) (lf 113811198697611) (lf 113811198697611)) (node (lf 93091568025198314593337380) (lf 1144031961552699444) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48933972254741) (lf 7010609501709550452748) (lf 48933972254741) (lf 48933972254741)) (node (lf 8523800631) (lf 91270202834976) (lf 8523800631) (lf 8523800631))) (node (node (lf 5972893717) (lf 113255335444485) (lf 5972893717) (lf 5972893717)) (node (lf 69823216705591) (lf 927843783457488954) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101305037) (lf 6789194530728616263694) (lf 15101305037) (lf 15101305037)) (node (lf 3293449) (lf 127554489745446) (lf 3293449) (lf 3293449))) (node (node (lf 270361) (lf 1135033558256893957) (lf 270361) (lf 270361)) (node (lf 1646665) (lf 1144027563506171982) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 7305658332095684329492) (lf 1908841) (lf 1908841)) (node (lf 3408207) (lf 127557308317776) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1237127) (lf 139647037456389) (lf 1237127) (lf 1237127)) (node (lf 34637904994319) (lf 8486511175887282241582) (lf 34637904994319) (lf 34637904994319)) (node (lf 16040714383) (lf 5903624713299868942348) (lf 16040714383) (lf 16040714383)) (node (lf 13577312605488510795824) (lf 6125039693076896153626) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 5436219409) (lf 123154362794038) (lf 5436219409) (lf 5436219409)) (node (lf 1515577) (lf 963872580610506806) (lf 1515577) (lf 1515577)) (node (lf 14564384979) (lf 118756651761676) (lf 14564384979) (lf 14564384979)) (node (lf 113643491687329514818043960) (lf 8560145022098342395936) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 221203) (lf 1144027564110495822) (lf 221203) (lf 221203)) (node (lf 12819308721) (lf 9150593969139103825978) (lf 12819308721) (lf 12819308721)) (node (lf 1843297) (lf 104463134605326) (lf 1843297) (lf 1843297)) (node (lf 3408159) (lf 120958090969136) (lf 3408159) (lf 3408159))) (node (node (lf 3557072931) (lf 1135043453861691397) (lf 3557072931) (lf 3557072931)) (node (lf 14564270277) (lf 1035951066443415636) (lf 14564270277) (lf 14564270277)) (node (lf 16712081641) (lf 103364025614356) (lf 16712081641) (lf 16712081641)) (lf 3490135))) (node (node (node (lf 1646725) (lf 1080959577141149742) (lf 1646725) (lf 1646725)) (node (lf 8781505959783715651750) (lf 5637586996) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 101553901350691461164236816) (lf 82472767504396) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 958547) (lf 91269800181786) (lf 958547) (lf 958547))) (node (node (lf 14161191059) (lf 918836583665713157) (lf 14161191059) (lf 14161191059)) (node (lf 94905178124558541550665754) (lf 1135020364117164086) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 103971162662587912732344344) (lf 6493929531958414721038) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1007675) (lf 6936723459416915230756) (lf 1007675) (lf 1007675))) (node (node (lf 6241624091) (lf 139646433132549) (lf 6241624091) (lf 6241624091)) (node (lf 13356277955) (lf 9150512914241415659596) (lf 13356277955) (lf 13356277955)) (node (lf 123709622460577) (lf 8117243013746342936596) (lf 123709622460577) (lf 123709622460577)) (node (lf 3424565) (lf 8117423179721670639676) (lf 3424565) (lf 3424565))) (node (node (lf 1384489) (lf 1080959575597154350) (lf 1384489) (lf 1384489)) (node (lf 51132727140427) (lf 9298167937122211463254) (lf 51132727140427) (lf 51132727140427)) (node (lf 109412288176133264657432618) (lf 7010456384819777716246) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3457383)))) (node (node (node (node (lf 1335429) (lf 3252619) (lf 1335429) (lf 1335429)) (node (lf 8560118009301034123428) (lf 8486340039101441851438) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 130306960629957) (lf 9150666050922397696102) (lf 130306960629957) (lf 130306960629957)) (node (lf 16980484301) (lf 8560036930209727168534) (lf 16980484301) (lf 16980484301))) (node (node (lf 630797) (lf 123154228576308) (lf 630797) (lf 630797)) (node (lf 3691421747) (lf 1008919572671742004) (lf 3691421747) (lf 3691421747)) (node (lf 1728595) (lf 8117288045344570212364) (lf 1728595) (lf 1728595)) (node (lf 8389566517) (lf 114359544709146) (lf 8389566517) (lf 8389566517))) (node (node (lf 83573018345606) (lf 963882479503720524) (lf 83573018345606) (lf 83573018345606)) (node (lf 499771) (lf 1144046255204073526) (lf 499771) (lf 499771)) (node (lf 120960373571738) (lf 7674566188674247294990) (lf 120960373571738) (lf 120960373571738)) (node (lf 17114783935) (lf 101166210285606) (lf 17114783935) (lf 17114783935))) (node (node (lf 4228128791) (lf 1117015861816655968) (lf 4228128791) (lf 4228128791)) (node (lf 56630687883331) (lf 9371954907919625748556) (lf 56630687883331) (lf 56630687883331)) (node (lf 108203214782563297027211302) (lf 7969714097152671875092) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3260741) (lf 118760409858116) (lf 3260741) (lf 3260741)))) (node (node (node (lf 303109) (lf 3539325) (lf 303109) (lf 303109)) (node (lf 4094042125) (lf 963865983540953134) (lf 4094042125) (lf 4094042125)) (node (lf 114912858300615) (lf 14764761180) (lf 114912858300615) (lf 114912858300615)) (node (lf 17114718439) (lf 7969849206241004863510) (lf 17114718439) (lf 17114718439))) (node (node (lf 927837190414786694) (lf 112155286749189) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 93091568025198314593222676) (lf 1135030259721961524) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 102762974726248130400632852) (lf 7674701295563557027852) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17114800375) (lf 8117360113933724549152) (lf 17114800375) (lf 17114800375))) (node (node (lf 10268893333) (lf 1008919572671741959) (lf 10268893333) (lf 10268893333)) (node (lf 4228309039) (lf 963872580610719802) (lf 4228309039) (lf 4228309039)) (node (lf 138553499295948) (lf 8117360104038119899150) (lf 138553499295948) (lf 138553499295948)) (node (lf 3293461) (lf 8560118009296671146032) (lf 3293461) (lf 3293461))) (node (node (lf 6509830161) (lf 1144040758115811430) (lf 6509830161) (lf 6509830161)) (node (lf 7047028807) (lf 8855446074954330406990) (lf 7047028807) (lf 7047028807)) (node (lf 66527500755017) (lf 7305703368091958116372) (lf 66527500755017) (lf 66527500755017)) (node (lf 3244369) (lf 127558113624156) (lf 3244369) (lf 3244369)))) (node (node (node (lf 335877) (lf 837765192095219717) (lf 335877) (lf 335877)) (node (lf 91277957943850287122137102) (lf 9371954891426951331886) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 53331750412365) (lf 6789068428839538032652) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507057856721) (lf 7010483408616565243930) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14026940559) (lf 131950321729590) (lf 14026940559) (lf 14026940559)) (node (lf 66524279136297) (lf 1135009369000722486) (lf 66524279136297) (lf 66524279136297)) (node (lf 14430134423) (lf 5682263785514463297550) (lf 14430134423) (lf 14430134423)) (node (lf 136905641238745) (lf 7969885240535582031904) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 12550627475) (lf 123154228576340) (lf 12550627475) (lf 12550627475)) (node (lf 12685090977) (lf 9150620990736868098106) (lf 12685090977) (lf 12685090977)) (node (lf 53332287299617) (lf 8117504219226196017166) (lf 53332287299617) (lf 53332287299617)) (node (lf 3178789) (lf 104465953177656) (lf 3178789) (lf 3178789))) (node (node (lf 1368103) (lf 1144050653720461432) (lf 1368103) (lf 1368103)) (node (lf 15638143177) (lf 1144037459110920276) (lf 15638143177) (lf 15638143177)) (node (lf 16712016041) (lf 104463537258516) (lf 16712016041) (lf 16712016041)) (lf 3293529))) (node (node (node (lf 1384601) (lf 1135002772669693998) (lf 1384601) (lf 1384601)) (node (lf 8781505959233624260750) (lf 131948911968308) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 132506252353743) (lf 6936669403027247153164) (lf 132506252353743) (lf 132506252353743)) (node (lf 974899) (lf 7010591495007622332442) (lf 974899) (lf 974899))) (node (node (lf 12013756563) (lf 102263507550266) (lf 12013756563) (lf 12013756563)) (node (lf 105016045559987) (lf 138546787287094) (lf 105016045559987) (lf 105016045559987)) (node (lf 136904298930391) (lf 7674521152677973508110) (lf 136904298930391) (lf 136904298930391)) (node (lf 14020088513050675216444) (lf 96768029491236) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 4093911053) (lf 1035945571099918422) (lf 4093911053) (lf 4093911053)) (node (lf 14161600707) (lf 1008918473160163404) (lf 14161600707) (lf 14161600707)) (node (lf 811043) (lf 6493947549655459119124) (lf 811043) (lf 811043)) (node (lf 3408183) (lf 108864268189756) (lf 3408183) (lf 3408183))) (node (node (lf 7046766631) (lf 837765192095285294) (lf 7046766631) (lf 7046766631)) (node (lf 44535388872717) (lf 9371981935014948159574) (lf 44535388872717) (lf 44535388872717)) (node (lf 1958091) (lf 8559982887014198624278) (lf 1958091) (lf 1958091)) (lf 3260777)))) (node (node (node (node (lf 1335431) (lf 3449251) (lf 1335431) (lf 1335431)) (node (lf 3154468899) (lf 9371783754641110941742) (lf 3154468899) (lf 3154468899)) (node (lf 8707854109071898132676) (lf 9298276037806919712880) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7584211023) (lf 8560081966206000955414) (lf 7584211023) (lf 7584211023))) (node (node (lf 112159850864772) (lf 131948911951877) (lf 112159850864772) (lf 112159850864772)) (node (lf 3691405347) (lf 123151745450036) (lf 3691405347) (lf 3691405347)) (node (lf 14430134419) (lf 6936723446222775697420) (lf 14430134419) (lf 14430134419)) (node (lf 2072821) (lf 6493992592248802672672) (lf 2072821) (lf 2072821))) (node (node (lf 117657878806662) (lf 1035940073541779532) (lf 117657878806662) (lf 117657878806662)) (node (lf 8389107765) (lf 918836584202731578) (lf 8389107765) (lf 8389107765)) (node (lf 6510321749) (lf 87970459942926) (lf 6510321749) (lf 6510321749)) (node (lf 3195139) (lf 8117423167627042734118) (lf 3195139) (lf 3195139))) (node (node (lf 4228079631) (lf 1135030260460388448) (lf 4228079631) (lf 4228079631)) (node (lf 127007486189767) (lf 9150666036628746534988) (lf 127007486189767) (lf 127007486189767)) (node (lf 135805324288167) (lf 6493992585651732906004) (lf 135805324288167) (lf 135805324288167)) (node (lf 3211591) (lf 8117540278809540624454) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1351813) (lf 3441023) (lf 1351813) (lf 1351813)) (node (lf 11068532859376584917004) (lf 1116988373153251374) (lf 11068532859376584917004) (lf 11068532859376584917004)) (node (lf 131405666967751) (lf 5903597691702104670220) (lf 131405666967751) (lf 131405666967751)) (node (lf 17114718383) (lf 7969885235038023893014) (lf 17114718383) (lf 17114718383))) (node (node (lf 2214731791) (lf 113258623778870) (lf 2214731791) (lf 2214731791)) (node (lf 31339772698647) (lf 1117024657037197364) (lf 31339772698647) (lf 31339772698647)) (node (lf 1761367) (lf 107761535320076) (lf 1761367) (lf 1761367)) (node (lf 17114783959) (lf 7969822190140798730272) (lf 17114783959) (lf 17114783959))) (node (node (lf 10805780629) (lf 1080977169192976462) (lf 10805780629) (lf 10805780629)) (node (lf 12819325103) (lf 1135009369000935482) (lf 12819325103) (lf 12819325103)) (node (lf 15101255887) (lf 101164599672846) (lf 15101255887) (lf 15101255887)) (node (lf 3277079) (lf 103365904662576) (lf 3277079) (lf 3277079))) (node (node (lf 2617548835) (lf 1135039055815114757) (lf 2617548835) (lf 2617548835)) (node (lf 5973352521) (lf 8855473096552094679118) (lf 5973352521) (lf 5973352521)) (node (lf 13282196226605859799080) (lf 7010591491709087449108) (lf 13282196226605859799080) (lf 13282196226605859799080)) (lf 3424597))) (node (node (node (lf 79791760605869320014184452) (lf 927837189676056622) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 97318524477583) (lf 9150666020136072118318) (lf 97318524477583) (lf 97318524477583)) (node (lf 62128917192783) (lf 7674512144379207122956) (lf 62128917192783) (lf 62128917192783)) (node (lf 1085498367919587536) (lf 8117288053041151606810) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 11879587985) (lf 136348368306230) (lf 11879587985) (lf 11879587985)) (node (lf 11511308765289750265880) (lf 963882476215304246) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1777753) (lf 7010429358823966933006) (lf 1777753) (lf 1777753)) (node (lf 1121531563521933528) (lf 8117504229121800667168) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 2214813709) (lf 131950321729620) (lf 2214813709) (lf 2214813709)) (node (lf 104466222612640) (lf 9298239979323086733370) (lf 104466222612640) (lf 104466222612640)) (node (lf 1585320401054597152) (lf 120955809267726) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3440941) (lf 8117459206319666413624) (lf 3440941) (lf 3440941))) (node (node (lf 56628540203047) (lf 1144052852877934716) (lf 56628540203047) (lf 56628540203047)) (node (lf 13758980291) (lf 1135039055815114836) (lf 13758980291) (lf 13758980291)) (node (lf 909421) (lf 8117504222524730900500) (lf 909421) (lf 909421)) (lf 3408225))) (node (node (node (lf 1006739467) (lf 8925921332) (lf 1006739467) (lf 1006739467)) (node (lf 7583703087) (lf 927843783054671924) (lf 7583703087) (lf 7583703087)) (node (lf 132505178579145) (lf 8117261023746805940236) (lf 132505178579145) (lf 132505178579145)) (node (lf 2023669) (lf 8117414153830718210074) (lf 2023669) (lf 2023669))) (node (node (lf 5704425491) (lf 1035930177802911802) (lf 5704425491) (lf 5704425491)) (node (lf 103916399583387) (lf 1080981565829988406) (lf 103916399583387) (lf 103916399583387)) (node (lf 136904298930329) (lf 82472901722126) (lf 136904298930329) (lf 136904298930329)) (node (lf 139104127525053) (lf 103365099356196) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 6241296397) (lf 1117010364258517078) (lf 6241296397) (lf 6241296397)) (node (lf 46734412161093) (lf 1135019264605585484) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443580581) (lf 7674539170375017906196) (lf 16443580581) (lf 16443580581)) (node (lf 3277113) (lf 118759872987196) (lf 3277113) (lf 3277113))) (node (node (lf 7046832169) (lf 963865983540707374) (lf 7046832169) (lf 7046832169)) (node (lf 100344827885064449117683724) (lf 9298276023513268551766) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1941613) (lf 6789122477532624715798) (lf 1941613) (lf 1941613)) (lf 3457387)))) (node (node (node (node (lf 1597579) (lf 3187075) (lf 1597579) (lf 1597579)) (node (lf 12550791339) (lf 8265060175009817395246) (lf 12550791339) (lf 12550791339)) (node (lf 8707854107422429315212) (lf 747678910258659348) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449927727) (lf 7969822184643240591382) (lf 7449927727) (lf 7449927727))) (node (node (lf 3154239499) (lf 136347495333895) (lf 3154239499) (lf 3154239499)) (node (lf 33538930286629) (lf 1008923970718318644) (lf 33538930286629) (lf 33538930286629)) (node (lf 48933972369429) (lf 96766418878476) (lf 48933972369429) (lf 48933972369429)) (node (lf 8121147479) (lf 6494001599448057430048) (lf 8121147479) (lf 8121147479))) (node (node (lf 3825410071) (lf 1135019265344110668) (lf 3825410071) (lf 3825410071)) (node (lf 16912982202) (lf 8855355991966666555450) (lf 16912982202) (lf 16912982202)) (node (lf 68725718556749) (lf 90169483231246) (lf 68725718556749) (lf 68725718556749)) (node (lf 3178761) (lf 8117504232420335550502) (lf 3178761) (lf 3178761))) (node (node (lf 1288063580436119566) (lf 1080990361923141637) (lf 1288063580436119566) (lf 1288063580436119566)) (node (lf 8486430125394151096454) (lf 9372081008709192351820) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1108016365787996326) (lf 6494001592850987663380) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3440973) (lf 127556637229126) (lf 3440973) (lf 3440973)))) (node (node (node (lf 188423) (lf 9060139013) (lf 188423) (lf 188423)) (node (lf 1433647) (lf 8855401021365870575662) (lf 1433647) (lf 1433647)) (node (lf 13893198023) (lf 7969633027961332547596) (lf 13893198023) (lf 13893198023)) (node (lf 62129722499121) (lf 8117540252421261557782) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 3288473613) (lf 9060384822) (lf 3288473613) (lf 3288473613)) (node (lf 34638307581975) (lf 1144052852273938484) (lf 34638307581975) (lf 34638307581975)) (node (lf 12618104419557713788998) (lf 7969930265536739541004) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 66527500640313) (lf 103364830920736) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14563942553) (lf 1135020364721520718) (lf 14563942553) (lf 14563942553)) (node (lf 139650796044462) (lf 8855401027962940342330) (lf 139650796044462) (lf 139650796044462)) (node (lf 2089175) (lf 7674701296663068655630) (lf 2089175) (lf 2089175)) (node (lf 3473693) (lf 107763951239216) (lf 3473693) (lf 3473693))) (node (node (lf 11476983971) (lf 1144046255204073477) (lf 11476983971) (lf 11476983971)) (node (lf 14027399367) (lf 1008923970718318676) (lf 14027399367) (lf 14027399367)) (node (lf 132506789404873) (lf 101165002326036) (lf 132506789404873) (lf 132506789404873)) (lf 3359063))) (node (node (node (lf 1646727) (lf 1008901982968873006) (lf 1646727) (lf 1646727)) (node (lf 105015105904783) (lf 9372080992216517935150) (lf 105015105904783) (lf 105015105904783)) (node (lf 62128917192777) (lf 5903633720499123699724) (lf 62128917192777) (lf 62128917192777)) (node (lf 1085498367650955440) (lf 90170288537626) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1543675923) (lf 138547525812278) (lf 1543675923) (lf 1543675923)) (node (lf 136351858360472) (lf 1144026463994478646) (lf 136351858360472) (lf 136351858360472)) (node (lf 66526963769431) (lf 81373390077966) (lf 66526963769431) (lf 66526963769431)) (node (lf 1121531562716496056) (lf 118757993938976) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 4093861909) (lf 136347495596039) (lf 4093861909) (lf 4093861909)) (node (lf 1597507) (lf 7896134317226884448332) (lf 1597507) (lf 1597507)) (node (lf 15101272273) (lf 6789077440436839301140) (lf 15101272273) (lf 15101272273)) (node (lf 3506479) (lf 118759604551736) (lf 3506479) (lf 3506479))) (node (node (lf 8486285992611741450374) (lf 95663149187118) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1695947) (lf 1144052852273938516) (lf 1695947) (lf 1695947)) (node (lf 909411) (lf 120956211920916) (lf 909411) (lf 909411)) (lf 3514795))) (node (node (node (lf 11476770955) (lf 113254932578309) (lf 11476770955) (lf 11476770955)) (node (lf 11216124826914795094032) (lf 1080966172666970164) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 132506252353737) (lf 6493974566855176880140) (lf 132506252353737) (lf 132506252353737)) (node (lf 2023603) (lf 7674701303260138422298) (lf 2023603) (lf 2023603))) (node (node (lf 83572884127876) (lf 1135009369000722437) (lf 83572884127876) (lf 83572884127876)) (node (lf 855787295844221082) (lf 1117015860944044086) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1117012018962432152) (lf 7305604285601620901902) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 139104060407996) (lf 118758262374436) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 10478164998020239933460) (lf 1144031961552699397) (lf 10478164998020239933460) (lf 10478164998020239933460)) (node (lf 13490495683) (lf 8855401037858544992332) (lf 13490495683) (lf 13490495683)) (node (lf 134156258181284) (lf 6051252713483388846100) (lf 134156258181284) (lf 134156258181284)) (node (lf 3440955) (lf 108864402407486) (lf 3440955) (lf 3440955))) (node (node (lf 12416524455) (lf 1116988373153005614) (lf 12416524455) (lf 12416524455)) (node (lf 114912724082829) (lf 9298194964217533874272) (lf 114912724082829) (lf 114912724082829)) (node (lf 8389501005) (lf 7969714098252183502870) (lf 8389501005) (lf 8389501005)) (lf 3457393))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3473779) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416589993) (lf 837765193840148526) (lf 12416589993) (lf 12416589993)) (node (lf 114912724033677) (lf 9298276029010826690656) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175177933) (lf 7010501420816051503126) (lf 16175177933) (lf 16175177933))) (node (node (lf 11476885643) (lf 9060384820) (lf 11476885643) (lf 11476885643)) (node (lf 16174686353) (lf 1080976068271767604) (lf 16174686353) (lf 16174686353)) (node (lf 8855446076609906966672) (lf 7305631306099873546252) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 8121131093) (lf 108861986488346) (lf 8121131093) (lf 8121131093))) (node (node (lf 5838659603) (lf 112155823800325) (lf 5838659603) (lf 5838659603)) (node (lf 4094124085) (lf 1135033558256894006) (lf 4094124085) (lf 4094124085)) (node (lf 1810587) (lf 6936696425724523053070) (lf 1810587) (lf 1810587)) (node (lf 1720444884832141374) (lf 8560081975002093977638) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 2214813711) (lf 1080987064797626464) (lf 2214813711) (lf 2214813711)) (node (lf 47834058006599) (lf 8855446073854818779212) (lf 47834058006599) (lf 47834058006599)) (node (lf 57731273252903) (lf 7010483405318030360596) (lf 57731273252903) (lf 57731273252903)) (node (lf 3547567) (lf 127556100358206) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1089541) (lf 3441021) (lf 1089541) (lf 1089541)) (node (lf 2885984269) (lf 8486430111093989425198) (lf 2885984269) (lf 2885984269)) (node (lf 12322920481182758551566) (lf 990896378270679102) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 17114734831) (lf 103364159832086) (lf 17114734831) (lf 17114734831))) (node (node (lf 783705509597364358) (lf 139646903238708) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 93091568025198314593337364) (lf 1035951066443415604) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 51132995510293) (lf 7969840193544191967244) (lf 51132995510293) (lf 51132995510293)) (node (lf 7986798679) (lf 6789194540624220913696) (lf 7986798679) (lf 7986798679))) (node (node (lf 3825475609) (lf 113258758045774) (lf 3825475609) (lf 3825475609)) (node (lf 4228341807) (lf 8265069188806141919290) (lf 4228341807) (lf 4228341807)) (node (lf 16980386013) (lf 6936768483318561112078) (lf 16980386013) (lf 16980386013)) (node (lf 3326217) (lf 6936804530807277813808) (lf 3326217) (lf 3326217))) (node (node (lf 270353) (lf 1135033558861054054) (lf 270353) (lf 270353)) (node (lf 4899528773) (lf 8265105228598277226574) (lf 4899528773) (lf 4899528773)) (node (lf 66528037642343) (lf 6789194534027151147028) (lf 66528037642343) (lf 66528037642343)) (node (lf 3440975) (lf 8560280160873489334360) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1368199) (lf 95666437521454) (lf 1368199) (lf 1368199)) (node (lf 34637770711055) (lf 8855446057362144362542) (lf 34637770711055) (lf 34637770711055)) (node (lf 8781587041621250719886) (lf 6051198665889813790732) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 132507192074449) (lf 6493974574551758274586) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 9731956877) (lf 126450682740741) (lf 9731956877) (lf 9731956877)) (node (lf 31339772813353) (lf 1008908577555300406) (lf 31339772813353) (lf 31339772813353)) (node (lf 14564384967) (lf 120955675049996) (lf 14564384967) (lf 14564384967)) (node (lf 136905775456473) (lf 104464342564896) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 221195) (lf 117656670355540) (lf 221195) (lf 221195)) (node (lf 12819308705) (lf 9298167921729048674362) (lf 12819308705) (lf 12819308705)) (node (lf 53332555800657) (lf 107761669537806) (lf 53332555800657) (lf 53332555800657)) (node (lf 3440927) (lf 127555160834096) (lf 3440927) (lf 3440927))) (node (node (lf 3557105701) (lf 1135043454465704056) (lf 3557105701) (lf 3557105701)) (node (lf 15638012101) (lf 1080987063388209236) (lf 15638012101) (lf 15638012101)) (node (lf 16175145161) (lf 7674701299961603538964) (lf 16175145161) (lf 16175145161)) (lf 3178841))) (node (node (node (lf 1253521) (lf 1116988374025961518) (lf 1253521) (lf 1253521)) (node (lf 8781442908838841073806) (lf 117653515976756) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 123709085573325) (lf 6125012663782550487052) (lf 123709085573325) (lf 123709085573325)) (node (lf 958515) (lf 7010555466210603302938) (lf 958515) (lf 958515))) (node (node (lf 10403111059) (lf 918836587625283642) (lf 10403111059) (lf 10403111059)) (node (lf 94905178124558541550600218) (lf 117653516222518) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 103972048106303450790821912) (lf 6936651389728249266190) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 2072701) (lf 6789194542823244169252) (lf 2072701) (lf 2072701))) (node (node (lf 2214764557) (lf 139646903238740) (lf 2214764557) (lf 2214764557)) (node (lf 13624713411) (lf 9298086866831360507980) (lf 13624713411) (lf 13624713411)) (node (lf 1013430876934635680) (lf 82473304375316) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3473717) (lf 104466221613116) (lf 3473717) (lf 3473717))) (node (node (lf 2751782949) (lf 1116988373152989230) (lf 2751782949) (lf 2751782949)) (node (lf 51132458688581) (lf 9371954913417183887446) (lf 51132458688581) (lf 51132458688581)) (node (lf 1958125) (lf 7674539171474529533974) (lf 1958125) (lf 1958125)) (lf 3506535)))) (node (node (node (node (lf 1597573) (lf 3375481) (lf 1597573) (lf 1597573)) (node (lf 1400875) (lf 8855274920576303972398) (lf 1400875) (lf 1400875)) (node (lf 121509793800333) (lf 9298240003512342544486) (lf 121509793800333) (lf 121509793800333)) (node (lf 1957999) (lf 91269531746326) (lf 1957999) (lf 1957999))) (node (node (lf 79174300680324) (lf 123154362794036) (lf 79174300680324) (lf 79174300680324)) (node (lf 3959857203) (lf 1135020364117164084) (lf 3959857203) (lf 3959857203)) (node (lf 5839167571) (lf 87970325725196) (lf 5839167571) (lf 5839167571)) (node (lf 7852433461) (lf 118757591285786) (lf 7852433461) (lf 7852433461))) (node (node (lf 963853893275631750) (lf 1008918475777507404) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 8389107771) (lf 1135043453861691446) (lf 8389107771) (lf 8389107771)) (node (lf 1810525) (lf 7969714093854136991758) (lf 1810525) (lf 1810525)) (node (lf 17114718399) (lf 7010609516003201613862) (lf 17114718399) (lf 17114718399))) (node (node (lf 4228128783) (lf 1117015860944044039) (lf 4228128783) (lf 4228128783)) (node (lf 56630687948871) (lf 8855473095452583051340) (lf 56630687948871) (lf 56630687948871)) (node (lf 131407277777095) (lf 8117288049742616723476) (lf 131407277777095) (lf 131407277777095)) (node (lf 3293509) (lf 120959433146436) (lf 3293509) (lf 3293509)))) (node (node (node (lf 565253) (lf 3359103) (lf 565253) (lf 565253)) (node (lf 4093943821) (lf 1008901980485746734) (lf 4093943821) (lf 4093943821)) (node (lf 14027448523) (lf 15570108515) (lf 14027448523) (lf 14027448523)) (node (lf 16040911055) (lf 8117423158830949711894) (lf 16040911055) (lf 16040911055))) (node (node (lf 927837190347636870) (lf 112159112134710) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 31339772796967) (lf 1144037459110920244) (lf 31339772796967) (lf 31339772796967)) (node (lf 102762974708232082422267924) (lf 7969849200743446724620) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16712130791) (lf 8560081971703559094304) (lf 16712130791) (lf 16712130791))) (node (node (lf 10805780631) (lf 1008919575289135182) (lf 10805780631) (lf 10805780631)) (node (lf 69823216672815) (lf 1008908577555513402) (lf 69823216672815) (lf 69823216672815)) (node (lf 1843415) (lf 8560081961807954444302) (lf 1843415) (lf 1843415)) (node (lf 3326229) (lf 101166881374256) (lf 3326229) (lf 3326229))) (node (node (lf 15100813465) (lf 1144040758250029158) (lf 15100813465) (lf 15100813465)) (node (lf 5436416069) (lf 9150593980134220103758) (lf 5436416069) (lf 5436416069)) (node (lf 66527500754985) (lf 8117360107336654782484) (lf 66527500754985) (lf 66527500754985)) (lf 3260753))) (node (node (node (lf 598021) (lf 837765197128482862) (lf 598021) (lf 598021)) (node (lf 91277957943849737030778894) (lf 8855473078959908634670) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 62127843434573) (lf 6936642381429482881036) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507057856689) (lf 7231844337501482516506) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10805715085) (lf 131948911968263) (lf 10805715085) (lf 10805715085)) (node (lf 66524279136281) (lf 1144016568389681206) (lf 66524279136281) (lf 66524279136281)) (node (lf 14430036119) (lf 5903624714399380570126) (lf 14430036119) (lf 14430036119)) (node (lf 136905641238713) (lf 8117459193125526880288) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12550627467) (lf 123154362794068) (lf 12550627467) (lf 12550627467)) (node (lf 12685025441) (lf 9298194943326812946490) (lf 12685025441) (lf 12685025441)) (node (lf 1585320401323098192) (lf 114358739402766) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3162407) (lf 7969876246530466807864) (lf 3162407) (lf 3162407))) (node (node (lf 30239724216359) (lf 1144050653854679160) (lf 30239724216359) (lf 30239724216359)) (node (lf 1663051) (lf 1080990361923141716) (lf 1663051) (lf 1663051)) (node (lf 136905372803273) (lf 107762072190996) (lf 136905372803273) (lf 136905372803273)) (lf 3342681))) (node (node (node (lf 1646745) (lf 1144009971319816197) (lf 1646745) (lf 1646745)) (node (lf 1450033) (lf 138546787041332) (lf 1450033) (lf 1450033)) (node (lf 123709085573265) (lf 7010456379322219577356) (lf 123709085573265) (lf 123709085573265)) (node (lf 811059) (lf 101165404979226) (lf 811059) (lf 811059))) (node (node (lf 14161240211) (lf 963872580610506757) (lf 14161240211) (lf 14161240211)) (node (lf 105016045559979) (lf 139646433132598) (lf 105016045559979) (lf 105016045559979)) (node (lf 136903762043081) (lf 7969669057857863204878) (lf 136903762043081) (lf 136903762043081)) (node (lf 14020088513050138345532) (lf 8117396144929766834212) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 6241394701) (lf 1080981565829988357) (lf 6241394701) (lf 6241394701)) (node (lf 945866985711370435) (lf 1035940071327039564) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 15906709701) (lf 6789095454835348815892) (lf 15906709701) (lf 15906709701)) (node (lf 3424567) (lf 8117504244514963456060) (lf 3424567) (lf 3424567))) (node (node (lf 3288670245) (lf 918829986595913774) (lf 3288670245) (lf 3288670245)) (node (lf 51132727140365) (lf 9150666042126304673878) (lf 51132727140365) (lf 51132727140365)) (node (lf 1958059) (lf 84672461881366) (lf 1958059) (lf 1958059)) (lf 3309929)))) (node (node (node (node (lf 1597575) (lf 3473785) (lf 1597575) (lf 1597575)) (node (lf 3959808043) (lf 7600977388355065577518) (lf 3959808043) (lf 3959808043)) (node (lf 8117504253868195217548) (lf 9372063014101892137072) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7584210991) (lf 96767089967126) (lf 7584210991) (lf 7584210991))) (node (node (lf 1171471) (lf 131950321729588) (lf 1171471) (lf 1171471)) (node (lf 12550824099) (lf 131948912214068) (lf 12550824099) (lf 12550824099)) (node (lf 1728707) (lf 7010555458514021908492) (lf 1728707) (lf 1728707)) (node (lf 2023543) (lf 6789140497428692369440) (lf 2023543) (lf 2023543))) (node (node (lf 1253401) (lf 1080976069681348684) (lf 1253401) (lf 1253401)) (node (lf 8389107765) (lf 7896125300132025040954) (lf 8389107765) (lf 8389107765)) (node (lf 68725987057741) (lf 6493992582353198022670) (lf 68725987057741) (lf 68725987057741)) (node (lf 3416479) (lf 104464745218086) (lf 3416479) (lf 3416479))) (node (node (lf 4228046863) (lf 1144037459580928096) (lf 4228046863) (lf 4228046863)) (node (lf 127008023044291) (lf 9298239989218691383372) (lf 127008023044291) (lf 127008023044291)) (node (lf 128108608413863) (lf 6936714443421567451156) (lf 128108608413863) (lf 128108608413863)) (node (lf 3260743) (lf 8560262136579375169606) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1613957) (lf 3473791) (lf 1613957) (lf 1613957)) (node (lf 11068532865974057385996) (lf 1135002771931168814) (lf 11068532865974057385996) (lf 11068532865974057385996)) (node (lf 114912858267791) (lf 6936615359831718608908) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040714415) (lf 108861718052886) (lf 16040714415) (lf 16040714415))) (node (node (lf 3288473615) (lf 113258757996598) (lf 3288473615) (lf 3288473615)) (node (lf 34638307680295) (lf 1135039055815114804) (lf 34638307680295) (lf 34638307680295)) (node (lf 48934106587207) (lf 7674737324360576057356) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577781975) (lf 101165807632416) (lf 16577781975) (lf 16577781975))) (node (node (lf 12416393365) (lf 1117005965339246597) (lf 12416393365) (lf 12416393365)) (node (lf 17114325179) (lf 1144016568389894202) (lf 17114325179) (lf 17114325179)) (node (lf 17114603735) (lf 7305757407988951777294) (lf 17114603735) (lf 17114603735)) (node (lf 3293463) (lf 8117423173124600873008) (lf 3293463) (lf 3293463))) (node (node (lf 11208532131) (lf 1135039056419192944) (lf 11208532131) (lf 11208532131)) (node (lf 7047094345) (lf 9150666037728258162766) (lf 7047094345) (lf 7047094345)) (node (lf 16175145191) (lf 7231952420594004721684) (lf 16175145191) (lf 16175145191)) (lf 3473749))) (node (node (node (lf 1187975) (lf 95663149137925) (lf 1187975) (lf 1187975)) (node (lf 105015240155279) (lf 9298239972726016966702) (lf 105015240155279) (lf 105015240155279)) (node (lf 53331750412305) (lf 7969660049559096819724) (lf 53331750412305) (lf 53331750412305)) (node (lf 1085498367919587504) (lf 87971265249306) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 14027071633) (lf 136347495350279) (lf 14027071633) (lf 14027071633)) (node (lf 11511308765289616048152) (lf 1008918473160097846) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 53332287348821) (lf 7305577264003856629774) (lf 53332287348821) (lf 53332287348821)) (node (lf 1121531563521933496) (lf 114359947362336) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 4093911067) (lf 131950455947348) (lf 4093911067) (lf 4093911067)) (node (lf 104466222547104) (lf 9372026955618059157562) (lf 104466222547104) (lf 104466222547104)) (node (lf 15101305049) (lf 127552879132686) (lf 15101305049) (lf 15101305049)) (node (lf 3457325) (lf 108863999754296) (lf 3457325) (lf 3457325))) (node (node (lf 88859811084653856798556166) (lf 95661135921198) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1679563) (lf 1144046255204073556) (lf 1679563) (lf 1679563)) (node (lf 893027) (lf 114359142055956) (lf 893027) (lf 893027)) (lf 3440993))) (node (node (node (lf 5033271307) (lf 102258474123269) (lf 5033271307) (lf 5033271307)) (node (lf 62125695688745) (lf 102260219002932) (lf 62125695688745) (lf 62125695688745)) (node (lf 132506252353741) (lf 84671790792716) (lf 132506252353741) (lf 132506252353741)) (node (lf 2007251) (lf 103364428267546) (lf 2007251) (lf 2007251))) (node (node (lf 5704687637) (lf 1080966174076698682) (lf 5704687637) (lf 5704687637)) (node (lf 105015911276715) (lf 1117010363385823286) (lf 105015911276715) (lf 105015911276715)) (node (lf 1117015867454570696) (lf 5903651735997144842254) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 139104597410012) (lf 104464611000356) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 6241624085) (lf 1135024762163740677) (lf 6241624085) (lf 6241624085)) (node (lf 97926090784102505085681668) (lf 1144026463994544204) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15637979301) (lf 7969687075554907602964) (lf 15637979301) (lf 15637979301)) (node (lf 3309881) (lf 120958896275516) (lf 3309881) (lf 3309881))) (node (node (lf 7046897705) (lf 1008901980485500974) (lf 7046897705) (lf 7046897705)) (node (lf 100344827939109294114947084) (lf 9372081014206750490710) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8389533805) (lf 6936696430122569564182) (lf 8389533805) (lf 8389533805)) (lf 3285391)))) (node (node (node (node (lf 1335443) (lf 3219847) (lf 1335443) (lf 1335443)) (node (lf 11745452171) (lf 8855355985369596788782) (lf 11745452171) (lf 11745452171)) (node (lf 8707854109071898083468) (lf 9932922900) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8523735119) (lf 101165136543766) (lf 8523735119) (lf 8523735119))) (node (node (lf 5301985295) (lf 138546787024901) (lf 5301985295) (lf 5301985295)) (node (lf 33538930286613) (lf 1080981565829988404) (lf 33538930286613) (lf 33538930286613)) (node (lf 46734814781461) (lf 6936804511016068513804) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121147447) (lf 6789149504627947126816) (lf 8121147447) (lf 8121147447))) (node (node (lf 5972893719) (lf 1144026463994478597) (lf 5972893719) (lf 5972893719)) (node (lf 1564735) (lf 9150503897146556252218) (lf 1564735) (lf 1564735)) (node (lf 6241820749) (lf 6936723447322287325198) (lf 6241820749) (lf 6241820749)) (node (lf 3211529) (lf 114360350015526) (lf 3211529) (lf 3211529))) (node (node (lf 1288063580436086798) (lf 1080990363332509798) (lf 1288063580436086798) (lf 1288063580436086798)) (node (lf 8486466154191170060422) (lf 1008919572671791182) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1071984270166769830) (lf 6789149498030877360148) (lf 1071984270166769830) (lf 1071984270166769830)) (node (lf 3457357) (lf 8560262142076933308496) (lf 3457357) (lf 3457357)))) (node (node (node (lf 319495) (lf 113258757996549) (lf 319495) (lf 319495)) (node (lf 26941189349415) (lf 9150548926545760272430) (lf 26941189349415) (lf 26941189349415)) (node (lf 13893197967) (lf 8117206980551277395980) (lf 13893197967) (lf 13893197967)) (node (lf 62129454063665) (lf 118757322850326) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5435957261) (lf 117653515976709) (lf 5435957261) (lf 5435957261)) (node (lf 93696104730989123407855654) (lf 918836583665713206) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12618104419557713788950) (lf 8117504218126684389388) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 13872496543863466164312) (lf 7674701306558673305632) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14564139161) (lf 1135020364855738446) (lf 14564139161) (lf 14564139161)) (node (lf 12819341497) (lf 9371909862027747311674) (lf 12819341497) (lf 12819341497)) (node (lf 2089167) (lf 7969849201842958352398) (lf 2089167) (lf 2089167)) (node (lf 3490077) (lf 108863462883376) (lf 3490077) (lf 3490077))) (node (node (lf 12013854883) (lf 1144046255673950320) (lf 12013854883) (lf 12013854883)) (node (lf 14564270279) (lf 1080981565829988436) (lf 14564270279) (lf 14564270279)) (node (lf 132506789404841) (lf 7010609506107596963860) (lf 132506789404841) (lf 132506789404841)) (lf 3408215))) (node (node (node (lf 1187973) (lf 1008901983103090734) (lf 1187973) (lf 1187973)) (node (lf 131403384938639) (lf 102258474139700) (lf 131403384938639) (lf 131403384938639)) (node (lf 62128917192721) (lf 6936651388628737638412) (lf 62128917192721) (lf 62128917192721)) (node (lf 1085497268139327664) (lf 6789149501329412243482) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 10134659219) (lf 139646432886789) (lf 10134659219) (lf 10134659219)) (node (lf 1531963) (lf 113255335444534) (lf 1531963) (lf 1531963)) (node (lf 53332287348761) (lf 5682272792713718054926) (lf 53332287348761) (lf 53332287348761)) (node (lf 1121530463204868280) (lf 8560280130087163756576) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 6241345557) (lf 138546787287045) (lf 6241345557) (lf 6241345557)) (node (lf 4765294659) (lf 8265069198701746569292) (lf 4765294659) (lf 4765294659)) (node (lf 15101272225) (lf 6936651393026784149524) (lf 15101272225) (lf 15101272225)) (node (lf 3309873) (lf 120958627840056) (lf 3309873) (lf 3309873))) (node (node (lf 1035920284480454790) (lf 963865983540690990) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1663171) (lf 8486511197877514797142) (lf 1663171) (lf 1663171)) (node (lf 909355) (lf 127553281785876) (lf 909355) (lf 909355)) (lf 3359079))) (node (node (node (lf 13624254603) (lf 113258623778868) (lf 13624254603) (lf 13624254603)) (node (lf 11879702697) (lf 1135009369000722484) (lf 11879702697) (lf 11879702697)) (node (lf 132506252353681) (lf 6789122472035066576908) (lf 132506252353681) (lf 132506252353681)) (node (lf 1728691) (lf 7969849208440028119066) (lf 1728691) (lf 1728691))) (node (node (lf 10000416900) (lf 1135009369605242938) (lf 10000416900) (lf 10000416900)) (node (lf 855787295844155546) (lf 1135030259721961526) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 9150593986187843141784) (lf 7969687072256372719630) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 1139544861982818492) (lf 120957285662756) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 10478164998020239933452) (lf 1144031962157006934) (lf 10478164998020239933452) (lf 10478164998020239933452)) (node (lf 13758931139) (lf 9150548943038434689100) (lf 13758931139) (lf 13758931139)) (node (lf 129757942939812) (lf 6125039689778361270292) (lf 129757942939812) (lf 129757942939812)) (node (lf 3473723) (lf 114361960628286) (lf 3473723) (lf 3473723))) (node (node (lf 15637749927) (lf 1135002771930923054) (lf 15637749927) (lf 15637749927)) (node (lf 121509793849541) (lf 9371981940512506298464) (lf 121509793849541) (lf 121509793849541)) (node (lf 1024109) (lf 8117288050842128351254) (lf 1024109) (lf 1024109)) (lf 3482023))))))
set_option maxRecDepth 524288 in
private def p30719 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x85c19082e2a20320ec83750ff8bde196a87ec75b0efd43ee314846d0ca943e63138710a1ef18942ce50f58a223f82879c6b109da1b52878c62b0506195a877c7e3102a1e9a876c6930b8a15ea868c6190b11118e23190d100a91cc640e8730a1d713d40394803904a200c339472b903e1caa874c4f521cf11fc03950e58d421aa458850e3858220d43b7c8150edd201640a88050ce51d8e41287628e53207439450e18d42186422383850e1641842c450df8d4e12f48218588a1bb02e416a50db827a035403950d981ae01ca86bc1a306b543563d884aca1a713ac769c0551da61f2a868c721101a1eb2867c28306b14336143828500e5432e3158268a193047409584bea18f12441b6839aa153146c85450698c6a41a2862c6b30c5a1c42861c6e5064a1f6a851c6ab2145424e8498710a18320543e050bf8d463fa23d2c615089e17943d28424a17b1f743d54207827e081c85dc0d900e542e63c38782a16f1dc485ac7ff0fc941063728325208142ce372829306460b8a858cfed104142be321826f04c942b618d8fe2a15720943ea50a98352154a822c5692089429e35086190e05429606580a8a147042416150a1871e162284fc3311f09427630286f89fcf1464300808d1fcd426e0ac816b1ae542663108708a12f372c0b48ec2a0c71fcc1808fb7052e418a7f1c6fb0dfa19e47f14fb19da601523f9c5f10442088c7d847a58fe620943d250958f9a1dde3e887768e371c6c3a850938cfa0bea848c6130e05423e09d82dca11b18ac32d508b8fea179283ac3dd20e9422631585f28e2f1c5c4115087889e1912842c21d066a0bfa841c21d0be541ce83987c08e131b8c38450818446053c180507f80d641f603781b2a0f7187c38447db8d4a1c1a38cc7190fb541e60738114a0ef184c7ff505589ae12fa27dc5ff20a913de27b806f09f51c1631086e30d4a0cbc38250758c5217ca839c815106941c637186e9206241be37186a10c321c12836c5690b1941ae31783990d6e168a834c33b0e21419e0ff81f90af90f6e03881ff03f20f6a3f8c71b0fe21792832c6f10bca208441887f0a0c70a641f083df004941868238834a0bf1a8c381479f8ffe1e7a82ec52b0c1a1bf282dc5fb089e0f4404683f6a0b3190c3fcc823104a1fe282bc613207f1b8c38243db8bd20f4c1ed903ea0ab1bbc410871b105e1c0a829c6950c1215f2828cec7209f37340b38cb2a09b06fc0f1504b843a09a2824c2750c8940c6818882ea08f20543f15045871e1632821c7e50ffe1f0a820c29305c540fe1c1857ea07b09d41088248a077085c14982eaa07304cc0865037891e12f2381c6e30e0540d634a857ca06720bc418879aa06320c4410502f8dc61c2c816824c8eb71ffc3ad502d8eb61ffc41b410f815e02b400c8067021d40ae0ed863103bd408602381db0c62405216ac2d500aa1dd4769c7f70e453b361b2839c899303940718680820300cc08044c5898a13243404ecb9d963b341d48ed29d970eac1da8eca887b165c1e0902086d710f41b5839a9f5f3ebc81483a1073e10cc1b28414a0530eec1de84149f5f10f47d7502787a617ca810c047204103ee07080faa04b038409b80faa0470f5c2f9502183be008c1cf501f877a10cc244501d80920f04039501b9dc618fc76b50198d661a0280bc2f102a1023e018808ea027011c809501583f2011c0db81dea027077c0068072a023011c0fd81e0a01f01541c8871d0f2720743c9500d8d5a401a239c47300e5402e17581a120131dec4128744a00f18d419c8710a00b0c9c04f819ca007182434a86f8a0030b6416d80729fff1b8c35283310e153ff67fe86f110421c6c3bc880105c617843394ffd8bae176c7fdc67305c6201440a877c9ff3037c07f4fe98dc60cac7f48fb29fef1d543ce8ff59fa2178c1fc4ff380ce13e27f8c48f09ae12f27f7c3df07393fb641887789fd71b8c14986a505d63fa67eb8704890f2ed42a74481890201ac2434fe7889a0f441fb4fe5889a154a7e8c6011fa13f8e2f582fa9fc3135c2a74fdf87ae14327eec60d07ae1bfc7e4c6770a193ece371832b02920c3410982e6971f0f1436a499f971e267a5dacfbd0fa52e3e1898ab0933f06a47e48c0d18223ecc5da8c0f0d221be44cf860d171e3af40468cab019e02527ecc10903353f1619583111fb13eee1bf8024976b1b8c7e28fbb10421c6c4178bb49f771b8c7dd4fcf8d1a17fc18a86ea9f77146c7dd4fb398223f1460886e31f662d2c7e7871b10420c6c607851b060a17fc3774fcf905e3f3c6084fdb8dc63f727e9c6e31fa61c6c4108fdb0ef61c5c4198fdd8e0e1c2433085d50dd53f6e17286671f8d3f6637181490a363f4c38d88210dda1984333870705ca3f5e4198fd5904a1dea7e9c6e30ef220bc172866d0e0d3ece3718fb30ef61c5c4198fce9fa3023411c4fcf8dc62ed638387090d46187c5f4853b17693f3614782e29f933f243448ab09f9330447e28ab118221a643718707105e1c6c4078fc90d860b2c5814fb382920c147d982e49f971444226854e9f9313845e74fc785ce176c3754fc586622c0a7e1c3c70ba53f060d485509f7f1b8c31082110e0a179441988250fe53ef6418882e9f7717fc18c86ee9f731c6441c4fb78a1a19fc1804fb5811a05fa7d9c29316053ec62868497093200927d7c36b0745) (ReplayFast.packedGroup 6 0x2bd458484fd119a16b435e8f21202a078c77e801f01fa29b41508dda8b5b3d740f6c4d915d501de5818b0b119e232c08981ed0b0e01dc35c85ad1e5e3d0470b8f3f023a0edc1d0844321ba34c22d6c5a50dba1354581858715ea1a9c4fd86e1048208345869135106a20543e082cf897a09ce2478aea847f031416a420d8dba14cc27c4077960627ec0e9858703da07342d2861d0ad22c2c3708af5119a233c4658113161209dc4f885ad00d20834121823f0482070c53683150bfe09cc31d82cf1f9e04740838829104201543ff88310e3a1d5c3fa8779105e207411c85e51afe41bc389807715962c34003833706ba0e7c7be45a98b5209e231dce1519e90b3e69a8f57014e00741cf42778ba6296c13b81e1022601cc167863b181a2c2452a8e0917dd18ee2e989f08b5307542d442cf822607841678c0d161229548a48bee859f16ac08981e1059e27ec2328f0d0d7a13f47904465960616b457a81f50162161c121824108ca1af4375863b024e0414701463b919e232c02a87230fee1dd431d46eb8192354c2af84fe8c771b8416883591f9e0c5441088310ef220bc6bf906f15960cdc58644659a6a450c7ab42cf8b56044c0f0863b059e09e470f82cb13c90b3e01f81f501620754121899d17d2042470f8e3b19ea0b3c35e83b7018e015471f8c650e4213fc4068545011a1eb4232463b9c1e3c341658109153d16ae08981e10ba616ac6068b0914aa2fbc0848e0c8b57044c37081e10ba61a142d58b0315ea27ec34d8e431e4a090c1208d57228a3e1c06484d51dc61afc0c288111d2620941ad82f110461dec1828fc71595118e1d484628b5707842e98bf48b5304245f44279821228f213bc1e10c762bdc03381170dd627f458288d311ae09dc7a385a90b5607847848f410b0e3cfc1cf801d0042029c08a8d3101722c1a13bcbeb04f209dc1218a510c7e16a416a8f5894a33e947b08d5705aa029c1d4801d073e3e72375c0670dd641e40978115004200641cf80a714a23ac473581871a6129465f5901b1e5a18fc7c98d4f0b0e090c5284af78c760784089807301621bac4fe8b0511a6235c57b8f470b5216ac583cf2f160e385a57bc1130dd6235c4698b0501622fac13b824315ee18fc2d48f591c762c1e08e82d495ef044c57b84fd22891bae3758c131e0d1bae5f58c131ec20ad4721463b83c218ec03386eb092a04f40998eb11c2e062c0c28d31227e39aa375c0671a5e2fac73286eb20f204bc58381149ccb169c31f89f90486353c70ac0a7185f020c4fac0850be51bae03385f71c8627d426a813d02723b8c6ef86eb13f2090c0c28d57227e3a4a375c6850dc21a6c35f8811104a208c0b486ea93eb09d47d58e4313ea451426e818b13ee06bc80d463b83c201cc31d89f189fa125231dcd2f17d618ec2d3827513f118ee08986850bee1b8431d89f915e6090c34e914509aa13fc0d886bf06b62044182882510461baa31dc1130d0a17dc370869b0c76090c6ab80c9018e3b8c66489f109aa1afc4088825104605b437549f19dc6390c7d291451f5615340c28af122463a4a31dc69b1f4a18ec0898c2f0d0a27d470a84d509fe1afc40b880f0ffe20c43f2882f214227c48488539140138564fa8e43228a3eac0c584dd203606c44fb4d2f97ea304c0898133092a18fc7ac86bd1f41304e6098f091e5e0ad470b4c1397d618fc7ac82b51c752fd67928f61056a390c83c8113025e04540338b079fde3b8a52dc1e10ba62fd40338a5b181e295c585914103aa41e409781150032029c7328ea5030e348a52dcb0714b62c3c60981d51e122fae792863f1e3d2c1e033913d092a04f40998beb160e169c70a8eaf030a062c7348d2f227f0204053513da28e44fc03385a7227a41e4097811520363fbe00c80a71e5b355c0c38e9297eb07842e9811322822fd47f78beb160e169c7a34beb9e0e169c5f581091c2d3c1e7838f2d056a38528a0cc0f14ae2c2c8a48bf097eb044c8a08a5b17ea2c3c609914983aa04247075141822645048a3c27513fd45167218fab1aae12e47ce914388860e828a0d13d227f09d4529513d8b4e3c940ea8a410212390a7f7ca5b17ea2c3c6098e09821207547044e0d83aa383224acf471e861af4797436d873e0db43404493844608843408493092a00927dccebd1ee215347ba47ab8c32162a385c6e30c3e109c3858fb90f5510c60668431227510b62168feea277021405451398c42027c7ff902d049d44de34985c50da944d630e86a10e1544ce1e8844d084d44c66a282431e2d2e3e3498b8f0af51b7e735815519391b7636e86750dbd44be8758566a25b32c46e581671d8544ae1df83c506dd43ae27990eaa253054c0b38c74a24f13c426951259906361c0ba8ec2a247141c2b351219caa37fc0c88d10a23f18a4234865aa23b18a4238865a88d718a42e7846b0ca94406109832520821e0c3c39100a237208441887792165445e2b4861d0d52445a88cc521117542ae8558822a22f07542c5511582460b5238dc71b0ef1444e37086eaa2231ab487c4fcd8ffe1d5a723cef51b8a0a847a44e459c8e36040ad8c7c8ddb1b843764d7f842e3f3263dce4518f6056c6bf4e9f8b761abc87b4e5f9cbe367c0a98e9ea21f364c886cc8f2217056c72b51098c5211b432d51078b76441631286568f531ffc3d451038dca)) (q (ReplayFast.packedGroup 6 0x232c46788cd041201cc0588f250a622bec3d6809d1e0e387c71f84df05a93c9629884f88dd708443fe458d81323bf213bc26f012e0844125407791a201dc30488d100ee3c947a38b0915ea2c0c13b858d0b4a1a542bd857d202a13f42f28faf0dd614e426e8afa9f5f3c842c38f988bcb0d941cf458d91a201dc58189fb0c3a1634571809f1f5d163646880771e4a09dc7a38b0915ea27ec29c85e515f613fc26e8fab0ba601a40ff858d04863c8213bc8d104ed3ebe5818af5071e15a440f87e7217a10ac1e88ad90a523e1e34a86f69e8f1a4435686d90dae169458189fb09aa2bd430e82731a5e0e3c796c53f15c53c9646880771df32c0c4fd8b0d0666204c41c87190c123be2783c105020e3bf638987149df31a547664ee389b21afa766caf50dee149c7348afa9d5f0c6c19e4e698a1e2bac732c4d71f81385618d8fe91595383637190e08f4b0f443d244fb8dc213ea704c6e5201535fe3708ffc9a67010c70a4d2f8ad2437a617c47d21d120c6310902e904b0cb489c481f8d4e428240ec0491f5d20561928fea8b5b1b8c2d647ab8ad21eaa409c6e32269202e0b5912890131b946bf48078ad243423ffc6b1224d1fde30b903c821f011408747ed864240ea3edc6e30fb51f7e03d901685cf1b9417345898ad216220e4c02d03910de6017837886ef00bc1bb437b805e0dea085c03d021503e601580f8814300ec05041d7807e075a1c9c04107250e4602083908e0f1b8c383458b8ad2162a3a9c8250ea51ece41287b28e4b20c439247dd90621f7a3dec8310f791d0e41887428f1b1fdc3c647af8fee1fb23cbc7f70f5d1e1e3fb87968ed71e1c3b5474b8f0e1d2a3a0c7870e811f163ee87c48f731f743dc47a18fba1e823a4c7dd0e911cfe3ee873e8ffb1ffc84547ef8ffe1ff23dac81510251d9640a87648f2320543da47858f0a1e423e7c7850f9d1e663c287988fa31f443f7475f8fa21d7a003c81f000d1e2e40f878a8e272074389474f903a1d3a339c80b0ce5200640486728e4f201c3394725900219ca02ac72700a91c7e39280548e3b1c7c02a47158e3a0152003c715000d1e0e3c18787107640fa609c6e320f50b8e37282e285d71b9417542e58dca0b92174c6e505d11ba637086e88de31b8437846ef8dc21bba216c04908592fd6021913a97d7011481c4b0780864292582c607223d2bde02490c694b7011c8264a5183f240824f8c0472055235e068808e91a70124766482f808a41e2411c61f20bd0dae024836a8feb00cc812443d83fe10f207dc03301f51f0603d808e83b7011c0ed41dd808e07720efc04703bd078e02381e2873f01241cf43a380920e8a1cec04907390e6e024839a874301241d041e1808e0782391c5291fb9024e018809281ff00cc07f40ab808602aa057c043015d18ee0198ff8822301140884115808a0452089c045022502b602180ac814f010c05340a9808602a2048c03101210256018809481fb00cc07e410d808a04320e5c03503950e0e01b838288cb1b847e74431808610c2116c60321d901de0898b0b16062bd44fd80770e4608b42d2820d161214fc1d08ae30ef60e3c0348f3f03c2119478d422d8e4618ec116853f0ef508b6034822d0ba63d1a31dc9fb15ea2c0c31d853f07422b8c3bd809f071e3cfc6a580c70ae232ec1158ef88b570cdc565422d80d216aa114c22d0452324a03bcb0b0f8201da3d6c4451a6a1eb467a47e58ad21a4c36c84d504e6437a3e0c2770e472c0c4fd8b0d066641bc417883110421f8a13bc9fb15ea2c0c31983a115c61dec1c780691e7e07843878f1b04823df203bcb03161601dc13b87230226232c4678af50d7227ec58683330ad21a9c83788370ffe1f943d581d10c3a16241c487c121422b8c37088cd0b9a01cc05887f51c661eb47a647f58ad20cf41ee90e10be60324177835a8fc71b847e78a6c8f833e947b08f470f82390a391c53f0dd727ec57a8b0307422b8c04f838f1a9630bc057463b95ea2c0c37583a115c60e3c7ce45ad866644d2231c5fd15b10f6e18290d684ef01dc5818af50d4e27ec30e856916161b844668113161209dc342806903ca1dec1ed81ff08c616b42c58e0f0fbe1f8c70a8831102a348c4078835032e1afc83784dd161a14e457d44638ef61084581856913f62bd446788cb02263d0470b8e15020a34c40cb80990bca151429c8463161a3cfc1b590e08bcb2c2457a84ff15f613747a145ad96122c0c57a86a713f618742b481130482090c31d858d161a44d4417883710621ffc40787e50d7e12e42c4458d8ef62c2457a85391c2a13fc57d84dd1aa50f6e353861d0ad23d1c7218e151aae090c792858b03c61f7c0118831073e203c7ce84b90d7d01de58588cd00ee16b42c68f0903c2078c0de80690be60f6c391458d8d722bd446788cb022607d42c680690162078478f8f0d1c1e0edc3d6458d83ea1ae42d28b0315ea1a9c4fd861d0ad21b8446788cb022617943bd86eb161a0ccc89a88370ffe1f942c68385075a1fd40f1801b014e20361ee84468feb3c7c70787c1818a1eb608282d48ef727ec57a8b0307422b8c056809f0ef30e3c6a545e59e1a17940f181bd0eaf0f742f9472393f62bd458183a115c602b404f8721871e34aa389c713000d1bae36e853909f117964fd8af516060e8457180ad013e0e3c69945ad80ee) (ReplayFast.packedGroup 6 0xe3c27b8f988ef7150457a8afb16061dec58690a710721c648268b0b0d223fe2826cb0315d63ebe85388390e323eba3bdc53f0a8201dc03388d10a8640343bd4541960601dc0368067205e2c242e9854115f62c3481ecaeb09bf429c41c87190c321a6c27084df20772c2c3048695102d40e634a857a8a831ad42a0900715c62c0c4fd81e1015a027c6918d351aae161c35e8d4b098e354a817c6b109e2118e34986d884e7143c29284630dd101de03b8b030ad214bc299853115ea2c3457183a10c32429c1c788371eae42d440f827316121af427e8f9884e709cc403502b8d2a182429386f6a04b183437b502181022c1a80bcd4b1d0e402e04080a8900f1a9c41b880710693fbe140827f00e5201e85a90c1100e12f42d288d389aa1b7203bcafb160601dc4698af50a7e2c3485388390e323fbc5858ffd8d2a3fe673486090ded3ed60d48fb49fdf2c0c85388390e323f2e57a8afb15d63ebe26b84de91a714ec03b48179c2a1be203bcafb16062b8c03b8b0d0a861a848538835106620e43da87170e323f2c40b8b0b16122bec5818aeb0a02138434386bf0b4a1a54304857b0afa234c80a8fae9fd7145c7eec5fd0dd1205e40b90a69f971ac45758fcf16161a4436c8fbf09aa3f2c56c4fcf8d16144c7e3c5ff0dd13efe30685290ded01de5718afb00ee2c0c3bc8af507420e3c7df8b0909fe13747cc4fbfa01a01da3bcc6b5200d02c610b877880ef02c429880769d9b0c6c801477986221bc4167d0b105cd01de0588077089227ec5818ae3013e0b3c58688310a6e2bd41d087789063033405640b1816201dc76688309e8f183437c4ecd887614ec57d8b0902262bd427f84dd1aa638fc0c58edd1d5f035c0d94831961227ec581848915c601a4066809f03c2174c69a8d231aae1af42c38d531a96131c27f40b180ee11244fd8b03106202c458682cf0a622b8a418c0771d5e2bec4fd8b031f7e2c2c348853b15ea3d1c5868333102620e438c8e691d9a1bec306848b01ae03644184fbf80ee3abc57d844913f62c0c29f8b0d0666204c41c871921513e962898fe09d5f2bec4fd848915c6035c066809f03523452418ceaf06b10b3e1998813106e1ea430e809f08520e3c2978af4816301dc4fd8b030a6e0b3c57a86a70892187404f838f08521e9c82388310b1101de03b853d01613d8668a818d19e93cb60f982d49df31a4436b420d81ce0432058c9fb161a0ccc03b8b03041a2c240588ef91616182480186950dee149c57d850115d613841a08f829df327ec58683331026205e41c871916122bac2978afb09c2137e2898fc08163083458489fb161a0ccc581881310661c5c05885f50c122c2c34284958632444a058c20d161227ec58683331606204c41a87b50d4202c458584df0d2a1bdc2bd857d0a4e405457d8aeb0a02138424a8fab1f5e3c8412188d30886354a26fcb090b4a1a5437b852715f62bac1f3c68709c21afa058c20d161227ec58683331606204c41c871910661c5c34283e715f62bac27080b087cf14bc03b43db89c22baa106c07713f62c341998b03102620e438c86b107b608345858aeb0d161ac44fd8b0d06662c0c34986d909da2bec28983e58bfe41c21edcaeb07b6182458543db8bea1a2c83885130a5e2bea13bc6930dad083634886f70db2143c29384d51f822bea058c5130dda0f6c2a8407781622c2c304807701622c2c13b8f47041a2c2457a8113160627ec30e88171ec20f9c33286bb07ca34ba13bc0b11df22c2a058c0770162083458486852022044c58189fb0c3a234413b83e709be14fc7964817960640444fd88d109be205c796c3a115c61dec04f80cb1a95205e1068b0915ea14e457d84ff09ba3e641cf85e500463c9226fcb0915ea0e142c3838f1e1a2b8c35e853909fe3eba1f3cb0915ea2c0c72183e7071e12e45718fab0a7213fa1f3cb0315ea1a9c7ce8589074242d429c881715f6137435f43e595ea044c72183e50972151427f8faa87cb2bec57a8b03071e0b3e29c8ae284ef1a148088b0315ea1a9c08989fb0c3a15a45868333102620dc41a84df0eb642d43da82cf0b0e09dc1cf85e500463c9430585f515b241c47df83e507ce3e2a792c57f0fcb08040e5427793f62c341998f7d1c6e09dc1a48d4b03163b42167c6a70b121afc25c8e42841b08242e940b180ee2bd458189fb11a2233405885e7059e1ab41068711041201cc0658337068214fc56583a115c60c3c1c7809f1a6d0b3e058807720222c0c57a86a7022627ec5868333102620dc41a875b216a43043f285a50dba135426f8587059d1f964fd8b0d066617a42f386a70c3a15a42c4881f070a2b8c13b8446816327ec0588f2d160618743f288318b4a08323f2cb0315ea0e3c35687e48f5b032c05640b18d7201dc8088b0315ea1a9c08989fb0c3a2c341998813106e20d43ad90c10162169436e84d509be161c0e884c1020a1eb41d085a51e4a1b723d6c9fb161a0ccc46588cf1f263d5c7be83b7069209dc76882d5016a352a26fc33304de3c5c4188e0f0692062c75240b193f62c341998b03102620dc85a807715ea1a9c30e85690b16162440f81d303a20e241c68ae301621eb469984de8f5b2c342b480cb09bf0f7470640b195ea044c4fd88cb119e11140588e431f4a355c08281070172027477e40b18d722bd408989fb11a2))) (q (q (ReplayFast.packedGroup 6 0x5fe415873f02fd0da626e8fc084331a2c35184d7043215420dfc68101370da41c14077813614c403b90a115f601dc34981bf16110e1e19a901680ef026c2988076837f026c29d8af509ba1a1428d81be84e73f5c38341bf813614fc586853b15ea1a8c10c8fc080ef2bec03b809b15d614ec29f8af5161a1a8c24784d7037e2c2427b868704e62c2c7df8ad90a223ea42838e691d1e1f5c3e990c11f7a12fc0c9870684e7135c24786a30a2608647d485510a0e3a3c0c481850e0e093683984be837f09340df8b0a849b2bd43518aeb15f61a2c2898fcb04331f543e987171f7a1ba42ea8702842b16941c2859a837f1abc30491230dee06b62818680835716e40ec409b80ee2b8c2d58b0d013642842c281ab15f614bc341858503562bec57a882310661c5c13988390e9220d43da90c1106e1d6c35186770cea187c46588cf15d6123c3498b0909b21afc36184bd097e16940fb838507160e1c2cd85a10bda18c40e6850d13f6050c199809f049e067412682150432030478341ab95d6187c46588cf0d262c2434c8703106a20e43da87190355026e57185ab161a187c0df8b090d3206b404d8e151615026e0df8b0900ee2b8c2d58b0d0c3e1a6438188370f5220d43c890c10f6a026c0d644538a421ba204dcb090a5e2bd45718aeb0d0a161446588cf09b2123c35f86c3097a0eb486481f7071616c43f587d10f161c7c04d845315b20f44228842688a70f8c1bc8521095107662cd85a10bce18c4833901903b506b657185ab161a187c0df8b0900ee2bec0d68b0b0d32205a0d6c61f0d321c0c41c8719106a1ed42c288cb119e2bac0d5c68509c2144c35f85510a9e1b0c0d581ad08a607dc38f87d10b6106fe0ec80770d5e16ac2a18491037e1a02893d0312225131e07b82aa837f1abc2dc86d5098e166c2d085e70c62419c0df51238d221abc2dc86091df215f416c911f8376072a868c0f7062e12c437887b91055076603b86af21a216ac586852f15ea1a8c571861f223e40fc19989fb0c621abc2dc86d70b36167416c839b03b20d940e58580a23f14bc57a8aeb091e01dc2d58b0d0d4620d486090ed8d5e16e436a86d709aa0b6425e83850b3616842f389f1203306dc2be45aba03216ac850c695161516ae80c8693161214cc57d853d15ea137403b90c515d613dc2898fa90a0e3a3c0a485aaa03314cc57d853d15ea01dc57190a11612137480c8b0b1f7e2b64240844d09ee3e82874c3650735406658486850a662bec370853d15ea137434e8aeb09ee144c2478fa91856141c2818e8f20320a2c40288010fae1f142a88185097d428629e90a0a1c3444c85882e4a143428403b50d7829202c2850c6b30b72428486b86d4a1bf027c69a50dd8f8a2002812c52b2049435e31686b3077e0f342cd50d189e6170436a50a18c5a1acc2dc86d70b3616740fe839b004640340ed503d830a38ca81cc3392189407676b8ed1084634527fec1ff03b506fe0df81da9f5f0c5c37844df86ee1e1402a407780ee3ebc8158b0a80ef137c57a8faf16162c0c57d80770a7e2c3485388390e323ff27c3c6091f0d01de57d84df15ea3ebc585807716062b8c2a1838f207a2c2426e84f7119a407481c8f98a07b2b8c57d86910d5a3efc56c8481089a3e4c1df83c10da9137e2978faf161601dc81e8b090a7a137c575503d8d621a4427785cb0da93ebe7d78531160640f457a8faf15c60e3c5758b030a662c3485388330e2e1a2c13985210dd23e6c2fa85fd103a2b6281ec52f1f5f3ebc81e853f2141431e6998446a1433ebc8508ae3218e2baa80ec07100de01ac80e83cd1f31431e5818af5071e2c2457d869b0bfe431a850caeb1f5e2c2429e84df961a2bec26f8b029f5f3ebc575508b9dba3b4425c8e029f5f422c5818afb21422bd429f8faf1619422e5818afb21422bd4353807715c6150c1c786ad21162bac863c4d70a261a2c24784bd0dd2429638b87bea14301dc58186b115d61a2c84585130dd220847de853d214e2c32845c5f5171f172c5c743818c160e042bd50398776182481c50798102029a81dc6911df20f3436c47e38e2e20421edc0e703db04c4086407780ee0b1458183db0fc62c2434d852f15ea14cc58690a7106a1ed48158b0b0d0a07b436147e387b62c0c2978af50d4e14cc5868619214e20cc38b87e316161a4470ac5271c293fe60d8900087b701dc57d8ff9161a41e41ed4e159c2a1bea1edcb03214e20d43da86a10c320b14584903b0d0a0f6c36150799606429c41987170d4218643f18b0b0d22205e30488169ff314f483c853f1ff141ee10585d2a0f314f457a8077160614fc57183a1071e2b8c35688d1119a401c16d900113f6044c04f8e371a9603243af8ed1030a3a1a82fce35032e3dea826c26904d6086c0ef502f826e03f280bc21d05f53d5e14d801b02a11d7e04080ae8a83132407e427d8e3e1d7c13e40778a8214c403b477b9c6612e47c140778a8201dc033806d16062b8c3bd8b090ba614bc57a83a1071e3d5c7ce86bd1f3204f40998ed11c6e062c0c290168ef72c0c2a0807709ea1b7434986d90d5a2c3430c867d0b4a40bc57a86a70ad22b8c40f9047106a16b481f89fb063e0cac565821d060605340d7882f01fe05022a0c5410ef63fe429f903d961a2bec581903d16113fe657a8afb161213745818ae30742) (ReplayFast.packedGroup 6 0x30644de89c117ae2e645dd8bf30d16123c2fe83d109260c143788ab91052209c41580f721a202343cf8fcd0f221d9439f818106e60dd41fb84ad0306051c0a280c302520714003871d038e08ec0f982ac838b0a440e282aa89270f442fe848f0d16421403b8a590d5604241968623013e124c0cf81a102ae1bc441488270f5243042159167071e305c3a2d0ed1821124e355848f0dc21d1c3a2871722c5086628791c5092608646018bf10d462adc03b810914b5086613c84930a864714283850f04322f843518aa922ae209c410876f1f7a461c5238335043a18dc181828b0cfa01dc1988fff214618640e68bf904da110c2d14219835201dc8c588330e2e143c8ab8a9f04322a5a249d1c50a0e09e4287853b092646740d49190a33b300c554915710423ef48e38076a323143c8c851979f7a46728c8c30523222ee45ea8ab701ee1a3c8cb8335043a0c0c145829900ee03fc19891692376361c41a873f069e1d940c18dab04560aaa8cbcbd5156e1a3c07b8bb914ae084403b809f066645a41468825106a20e43b28749054e0ad40cf5191a2de1bb48bdc8211f7a4642249c53b238a141c842807722d620cc38b84930352300c287917a8927471428380770a7642148b588330e2e143c2498c0322f746e45e34493a38a141c03b853b210a45ac41c87190d4a0cc4287849322f6465c5ea517ba292334e2ff917a89274714283853b210a01dc28791d31772295c5ea809f19a626ec4db86b10925334e14c8ab71f96334a8e9d16b10661c5c8ab91b9152d471613c91c523a5476626b80f723af123c25651d5819e02528e9cbf3180a06a4287807702121aac3de8bd6a3a304bc08951c584f2301460c85070a1e14ec8e8830515721a348ab8829104e1e7c3c88765238a2f5c07b8077051a0a9c15582c50596070c60b86b10c161a4c2c186d906e2135425951d1977630140d48c19210a01dc52c832d013e474460b8ab9062e0b2c75e8f67068e3d228e8d085138626fc60c86b123a2124e3498492a3a30a6455c831717ae334e07b80ff19a636148e7c0c90159473631785f2a397160c0e18fd0a393031c04a51bf8c4240fa13cd01904f134260c88d08a2eb1d9415351438bd60c02852c28d1c1703dc15342798a6609e240bc303053204522d4c44d16f909e629e853f0a0e143c03b85a9035209e22d4cc03175a2f8419b86ab218a2fe42ff838f0c362aa47d78829216a41b40ea91bf148d09e6283853d1c1601dc287881702121aac3de8337218a09e42d48bcf0cfa1ab426e91430606087451948178a7a382c2878bbf066e1a2c2d48fc709c2205a70dc7190aa1382e03b850f17e204243558ab714b72f5426b848f20aa1a3c07b91748b53141c03b853d218a457c28782790d5a2fbc5e991b90212429482a427980ee43148af86e120d21c442f78303051645bc2d4832d146628f413c8a4f091e41542b490dc8b531c442f783030532045483490c514b60a5c8d980770b5247240848e0b1bf242841a681cb1c36381c15089e503aa2ac28e4cbbf01ee2a7a3dec4d70f7a41528e3cc0522d22eb28e2cb9923873f9c5dd51c1867646fe10e90690cfa0c0a8dec6850dd946ee41c91bb177245a460c51bb905646ec182916f0dd946ee41c882b210a45ac8ab8ab8a3730c648da51b7891e459a8dac68b0dd916a686280770cfa0a6414b906901fe04540f18d610b52368a8d9c2fd05fe19f42f78710a363135c2a851ad9f6246b28d7c6990e0d405e19d9016a35b1f2c27351aba3522efc2708beea353137426b8bd2a34f039c08847bd8aa21ef43e951a5851a0b028d1c211229d4686595844d1639467e2f78302a32f465c60a519da2d201da8cdc1c306e2160a8ccc69922f5465e2708550a32b023407b8180a327019c07e5191a31601da8c7d16b00ed463631786b70732166a8c5c3310fb546261468804a30f0ccc3835099866642628c2c30b1011419e3498582a0330cdc18d901920ce1be28c1c69b1009460631685a2a2ff0bcc340517d83aa428a8bdc6e922f340c438347b38f6620ca249c493060145de35b868083571a4c0d55175895a1ecc3df51738c3245748b8c8351ffd43b634990eca2df1a343458a969f5f1a347d7516d8d4a1a7c60b516395720a34346831722c620128b5cfff22d2188451451698c3e3ffa8b3c10909b212fa89dc29322754596355869f17dd458e2eb86f0a2c304241c784c2a2bf1aa43558be8a16f1aa40ea9117216e0afa8aec5690d5220128adc32316ad1bae31186eaa2b3088c17f440d881a17ca8abc3170d1a1bb28aac1091c59454e109830f216545463da86c2a29f027c311824aa29b06140c48e2ca297045441780e905f94526342868b17a5451e3928820a28b0a4c8515143847a0cb40ea8f831e2e0784038806d0a0145060ea8f16a267027c3119132a27f437425f513d82121aac82ac48f20a944ee1468a7ca2730a4c17251358266044a894d129156e0c245aa5129862e0c4453e51238ed619ca864c1fd03c14286034806d036541ce2d2857ca0cf179c2f59092a03319d433c87110bde0bea80bc635043a424a7e5c31306322ada787c1d51e1d3f0609d81b300d20b72783c2f90be539a6033848a9c2b052417249fb825e0432467c6370be5205e85585508fd720cc38b86e88b57020c05745a180fa023a0d5c6af0355)) (q (ReplayFast.packedGroup 6 0x5d40478c3c903b143c28c8b7507ae258c286853d0a7e2f040a28ba3250a4a2487c92110c4e181c35985f317a220744178d49810e0e3c054905f1a914a265d18bd520fa11547d05287819e1f02942c50f0a7e2e8c28c8b7507ae258c29e8bc10a1a151c26e8bd9201a44443af8a3720fa3a2604f8d4e92c7258c4b0867b09222f040a2928517ba14fc87c8ba317aa115428491f7166a052483e8e7d1d120c9c26e8a37201a2f6283ec0d720fa1222942c96312c247dc59a81490656142474252838d0a47fa940c5230a422db293fc08f082d49f67de8822953f3ec43e584e88e3f1c7c2d940ef81de2a7a93dc443137149e621d9277819a02a216bc2a105ad49d609e8500a4e704f492552718032023a937c59909c9296609f8a58a4db165c0ef526b827e1b4c1e684fca4d3033c0485267819e023a932c36507760e0a931c20b00e5498605683390a85497e8068542a4bb1ddc39b525b8b8a180c32b5259877e0e6a92bc009002201ca92ac06700d61402929c561085e4882928c8030fc241b2927c04106be137a90cc07d00fe17ca84ac4eb212a0b5a0fcc1f92431493609991a6a49700c406780728f2b0e9c1af839106ee1e2c3ca50fb8c0643ea129c25304b217ca11dc06700de12243038482846308c42ed823aa493156c0d9524780de03f2075c4cd01d60442922c3a1074601ac00e80aaa48704e407e4ff380d63fca920c20b040615f23c3c4432015000e3c38fb100060e4220ec4890906181c20e523f84aa077400d80aaa47b0f0c2028382a477031c03c80a6a473004402b8090a46f01e40555235826a0402919c17d24631cfc3c0522f81c203fa916cfed0ec148ae00c8090a453006407e471f8fa21c7a913c137020148964198fd505c9488e0ef8264a2c7034c8b1522181a6120a90fc3cb0ca6487606c8488a31f1a5437f4ed38c261a6481f443d807a10f467a4d479da613924aec5e70bd609a244ec2a10f1b03f466e443d8082352c267843c8b331e343e5443da43a354c0208d4b007e348c21e8d57022a166406f8cdd0d26166401f8d23231e34d435e895d113a12941508d470af2347290ec0411a96166409983bf0d2613f280ad1c7021916662cc8041099e352a2ccc03f1a4601046a590150b32486e8e38114a02b00fc69180411a96112c80a843d0b0104b606f812d022148660db81ca992b091c7804c5f992a0af462f5217852e088417d4ef38b463ff42cd4e598b0608142bd4d979cb232440ad8d969dcb182c1bf85829c0b3bcc77282bd1c0948560a79158a42704e407d51ed8d5a47b2908c60708f6033c20d520f8c0e11a422391c508352ed62708699176a1542906c0c920f1482e8a88834a41319741a886dca40f400403985d10db94816352903ea40718942dd8654a403189c8f651ffa24e1c0a8fed1fd0dba13cc27a865fa19a197632f85e70cb947f623f855d08fa400436e481f8ad2207a8fdc691213947e626e82cb1eb947de33f85030a121fcc18151f58d223efa8f9c13102251f763ee8820a3e3142483151ef80f60bfa8f6c3370e2147ae3b18810a3d340fc2ef82e2a3cf1d943da8805054e127436151e58b6e189432a51e389da1b628efc2c509aa1b627ecc3311fb127762fb91df0a420c64889868d13b942061eb9081083a1054069808ea3c31d240cd51df8bee0c6437747478e8e20d24f3c6850d1a279a8eec68d0616444a5dacbb50e05476e248868097f3144c5f5c68b0dd1267e4cf8bf88e5b2fac07480eb0d8f1b34363868080a3014402982d30e5a03e28e9c111238f03ac0748680a38b01e4063808ea377129420fc0dd01f1105e20f85e9082d467620984030be5465e14b822106011cb63bb872ca32304d407e518f826207f416e50278706182c813516f8bd617c420d474d894a0d7c1bb41d783ae1d328b5c06709fd458e204848aa1db034c24450d187820e8282cc5e70bda106a77ec13d09fd2f6e0738bea8fc717dc3f14abb8212474471f474fa16a1c9a0ebc74f03ad2a7e076868094b707e40ed4a598da60b724e0c07b0121028635a871080eb01d405049b980f2031c05446698cd219bc407d03f1fae0b8a3f1d0590dd11e6634585130dd900167d880550e6a1e64085800507211d1e3da86c08cdb1c944074663852635fa2f2c66d05c512fe2ff868b2225124e2498abb0d1e2f6a249c6870d122a6a228c7e30dd9112e1dd85e4871715ec1c085e486eb0c9c10b900520120b9a1b9c709055b2ed42a9429183aa209213cc33100ed086618c85ff0ddd07168189156800f3b340034147827204020a2c13d09f201ac0d940078a0e09e410c85250a6214bc2878007038a2f545cb8bb917e2123c1e8861f0d4605141828ab701ee1a3c0468147030606040c48187207e20dc41a87a90f2210ac2568385071e136460781ab1829051e8cb8738828b2fc4351861f07a22f5424789b513721b8c842807714ae0cc48b48109013e20dc41a883310721c2c3d4876521821d242258451085612fc0cf81a1071604a40ab8153028e051455b868f051a0aac153880303e215b477e41c58dc6143c0e2830522de17fc37888211f7a0a4419a821d060601dc14586a522d23ffc5d48ba10bba123c39242919f7a463a0e3c08d03050716371908500ee45ac41b88330e2e0c6428785ff0de2198c3458a3317422dc41e886ea800f) (ReplayFast.packedGroup 6 0x4a041eb881d03460d0c1a48347033a2c145e385f70a762ef40a2928f0d461d2c8ff8f351e9237149418f751c4e1a340f9812b01ba425408480508e97059467e419d979a1884199850f173e1c8404f8143033a1d2c41d870895ef10742aa8bcb0ae62f3494083d70a1e30dc5cf861f0e42050c57b831f066a2ba45978fff062220cc7ea913895ef155420e8bcb0ae62f34287928107ae2bdc61b8721103a2ba4352833119ae0d3c7b381771b99335e4a7894d1a6e019c4ae9299173e187c83e862b0be6087466b4d37a0fe42840d9924b1fde035c4ae841a99fb3f645744c3787ae25344a78cfd0a1a30dc0a48b2f066a47da67ec143186d335e7f48b2e986f068c66b4af78ae62f3494083d720fe143c0d180c915ee18dc0528c370286335e29d8bbd25162ba261bc3d70a1a471421d849724fe45bc8134af7a0161c86946850c8ae74a041eb850f0a7e15cc2868721145e4a4431a83390a7e2e7c1eb853d251e2ef483f90a10ffe2cbc82f8311073643145e28ae9209a0e3c084834f1c451ffe31a8339043a09a41a790928e43143c29f8b9f07ae14f49478bbd103a08f404f875f0e421ffc66547218a1e0f5c29e8bbd028a4a3c29f8b9f047a1d7c57b809f0286068c0ba817706ea2cbc0a7814d0e42484430386270be60bd40478c368e430cdc5cf809f177a25344a7907f178e41f43908c3719ce485c06784b9004a49fc1b28d368e430cdc5cf8bbd069e43145e283a104ea1c8257bc09f19de1ffe0848ae88ae7143c940853f173e0f5c29e8145177a20744a78509250a019c57b838f0ae62f143ff8a2f015a027c66c815f19fd2bde287928107ae253c942806720fe14fc57b85090cf62e7c40e8cd7200e28ba66bc23d013e02b467e815f19ad15ce28783d7129e4a1403385090a7e2e7c29e928f177a207425c838f178a1ffc51780ad013e15ca3ffc67b07ae0ce487c907d1f2d15ce665815f19bd10762878555252e148440e851f17164a5420e8c070d0e1ffc60586990ae614ec9078be5180613643098ddb0e0605d42538835198a3e343da84071a9115ce2908c0b0a3e2e2c2878543092214342b9928901ee2ab2944d2112016050c5d8861f180e1a640d1929f063e40fc41c8749033a027c525833525114a7e30f929b149618ac1418269043a4a2294dc333013e335294cc7c1083515ce2908c0b1762187c60386990dc61a1c83f90a1180641f438188350f6a352425184a10936307c6eb8dcf100a0a2c94c8ddf0ba615cc8bb52998c7e1af46d883511b7935267d08ddb0d7e05dc31f8f75069e3d0a3ffcc0720fe428429e853f17ca13643ff907d1a923e5e316860b083617cc06785a09a93300c5d88be5180e2ff41d085d3071e169c7cb47ff8a7e2ec429e928f17ca484430386270ffe19ec38686b30a1a17cc5fe83a11a911ffe5d88be521f2401c9308a4b25322bfa20ec50f0aaa4a5c290881d0a3e2e2c4ca9295083a14f4806853f17ca4a3c5258aad1762027c07b87ff180648440568ccb02122bfa3ffc6ad20fe428431c907d0ffe04ec1a3924b20b21c423ffc6ad201a1b6433b850d0ebe337220ec1a30a1e155494b852118164a5428f8b8b253610745f28543241e300c30987ff0276118a7ecd29f1fb11ffe3ff8aff253f1d2c41d8ffea5133fa45a347ff8cf6143457f81431fb1107609d812f20fe124429d87ff0a1a10741ce929d20fa4a2294ec5bb0db91076033907f003a0d9493f808f08394a6e4ca9285a0fe42840d9924b01ae4a1294cc109013e33ba944d2890f824a1294bc5210a3e0f5c5c55295827a06cc06780d70a1e148428f92851715155628a855497b32f640ce5293825e0832948c0c920154a3e09780eb81d6469c28645558a361552945d18b1fb22f663a4883892c70a0c865481d826a03f407d80e50a19155628781a30a322dd41eb881d063e0d249458bdd0aaa2f543038b051746187c946850d0286258c81f86990d422f648838bd092c72c145d1831f106620e47ea8749033a027c4b18a36a51b12442a1528b866e0ce45768b35146e1b940a487ed0f021d2429f90051745417e00e8021092e05442864555903a0d0c18f851916ea0f5c28786130e1220e438c874920be15540d980d72513033c942c60b083515560d18067027a04d409792850aaa151c6ed81771ee915562aa92892516389c29d8433178212e47b6528b82ca05dc0cd853b08662f0425c8dd2a5133dc40bb8dd6a50b28dc31c8ba320fa02b4844c4551d11417e40e831f0c261c244198fd512c70cd4942481d8a322dd41eb850f0346258c2868143103a2f7482f8547211214ec5d18aed22d20cc441988391faa1d240ce8097013e28dc944907d1efd4a26315828304d20874942cfb3166942268448bc10286068c942505f903a2f7482f853b028a4a2451b83331f05483e303862908d240a6907841506ca40a48f2839ea513143c28c8b7507ae258c82f853b178220745ee850d0c6e4a245ea860708d20a0c32d52898d46050c0d19091250b20e43a48fd915d9417e40e8bdd0a1e14645ba83d712c614340d18ba320be2f5422a85550fa63ef4844d18b15d9417e5d183d70a1e484430381b3027a04d482f808701024a148448a36a0bf2e8c0549285146e18ac82f5285813e0ccc69f505f8be6417c04f8a37011e087459a832b1b9205d4657505f99b2)))) (q (q (q (ReplayFast.packedGroup 6 0x2eb45238315013e001c69c4bdf8d0e2a9c5ef80f723cd4d9e37493650bee2d0a9b2c3110dd912f634e84d9091e43043da84bd042a3b8a9b1c30f097d451e147914723b94ae6343871f25f22f7a95bc1cb256e4ae291fc1fb247d4d861939184a6bf0324054535d83f60a229adc51d1fb94d6641a87daa6af3dd47bc86bd1e914d560468c9ca6a7024c957807f0a194d4629e8b00a69f181437b534da502147c5c54ea98c6a02821ccc3991de534a67548e13031634a2937c62524dd4d2e2db918ca4df16dc937857aa693028c13153479bba3ea42528f8ea68b183c2f953438c3e3fa298fc6e51faa4c7a9a0c8211f7a3b4a99fcedd1c7e0614747533d8c424cf28f4c77d106a47a2334c5e10cd14cf630f8a24a10718ac841533b9eea3da42528dc4a67318d484153378d2a160a99acf5f244e3772999cee11bba059c6635331955a462457f532fa45a4a621bac14906e94cb617a85f2a63f4c444014a8d953a2a34553848f09b21a7498f515589b24552995cd411c5e062c761532988d20f4c20c507383861a548394397872e3bca993c62d0b3519b634e866d1dc54c9601b80350b054c8e0648d32a6430e3c92851e7891e479a98fc38f09794c7623b86070a4a4c6e1eb841aa30715a48c15319a61212a298bd2650af54c560468ca905e232c26bfc2930d1635fa989c68b0dc2123c97153118bc219bc1714d7f891e35fa987c6931cb14c3607b8dcaa61703dc45353098b4a0dc42bd530787622a7a982c6af0b351b6e33c867d0db535fe3558d7ea607011c02485a28cc71a7c33153018d3e0a347a852ff83aa1fda97ec6110b4e1a6c2c552fb805600bc25852f98b4e1a6c36052f78c1615fa971c56925c54bd6033922aa5e7132407f52f18f721da2977c0ef02a14bb685a881ea5d71ee440052e980460dfc72c4ee38d0e3b8a38fc6870e3d1d5e31b8756a5cf3fb43d84ee38d3a3b8a972c37109614b8e3538804a3cf13642564f518d0e479a7a7c3c5070536de7a78db71ea14b8600e802102a1408e3039022a3131a7c8c452df8d6e43da96ec08d0c0208da1fcc3d107f14b6e6e18ca902ce3aea96cc6010ff94b5e0b981751d753d3e7a884a3094e3d3a6dbcdb7094236e2843c615210d4b5610e82fe8823100420885f2a5a703dc6e14091a4320242968c0d101294b3e30b8642a59b16e4357859ca59734e475d818b1c494b2672c92b707050d9e1b38382a58f008407f52c5a432235a896c6930b7206ac1ddc57d0b020eec1b2860b07054496896912502d605bc628471f8d3a136436143b7876e1c7a1cbc049072e0092961c1fd03b94b0606987c0a18f0994131863720153d6e2f785f1218d3d467ad8dbb094a3d4295fc0f715713ca626c8f28a57b19fc179850ca5770994583826c8b2b07e42ca857ca573174c2be52b79cb201c41e381cb0af94ad62fd8236a5671aac2b4838f24a2200415e87c5098539662c18e5903954ac685a906ca55f01ec04952ad83aa0afc12492ab8eb61dc2954c26f0cb911ce23c8472a237446c88947478e8e3b4a37cc60521f219d437c52a78d5a1c42942c8210bbe4a12952d113254740c48c54bd98c42027c5ec903ea5431bf437d929f8bce19d438851ef812601f48f75127a24e40fa873c47d21cd46168ee90b123094a6614783071c294a5e165869f0d8149462b492509c1b15a470647eb8bee1faa944c5f7251100061d58000a49f0e9c92751678d56459a8b9c6e322e53ed628c8fb486db01241b647a58bf21e923c1c6a50f054a5603380fa8b330eac2cc52838d324a0a8f8c50323e10e2e305838a8cd3177433451b78d5646da946c29325194a2e316928aa4db184c9024cd7808a335a929c51b2501417e1ef905e87fb0ff4929523f819648fa3a6c3ab0e9946ee08f91ba886b10ec41843c1878210d252cc20b14b147960ff926c903f186c40f51b98c06479203ac0b300e91fb629091b88f571a843d540c78dca1fb2001c0c7000548de09a80fa887b00ec21e50e9818e48da528c3bb21d110b61de842c836f06dc5284783864a1e0c820528d84260c94171528b8d663bca3f5c7eb24094a268939204a31f463c5e6502da05a453a942cfed05c549fe2e38380a4df49942cd52118bfe18045e58b6d241f1a547df518f8d4a2ba28b7c5290df945ae2ea85db101d44e604f8623066640fc41b875b0f52093c2f1842aa1b30f342804599823e0d7c25c837b0b32139a84ac8030eda0afa1d7c547075d1cd61da80c50e2901e60698094800b0ef421983a0800701e44dc8637014d000602084b9000a000c0008735021527d6349857c84bf087c12f89f4a127033421d900aa0fb18dc223502781a21f02812c0cb20f1022606984091381021e04480870be5122e06b848a886b163c21a839c94b706dc52d4f978876388e06684829a9318a41e98d378c0e17ca67ed22d054d335e09790d8875f0ebc25083eb24de0dda61cc6b521f130de1298af7819634ca3a5c7f90c8915ce34890248aab3ebc1469146883b19dc33d86d884d701ac8b5426384d617bc131419d8c12463a028c50f0aaa10745e5928107ae20742b98bcd15ee28bc1998051033a2e7c390875f013e4a6c0ba9287187106762aa841d17962bdc51780510ae62f34199850f25020f5c40e81a30a762ef49478ae9251604240af8d6080a315cc5e686210a1e) (ReplayFast.packedGroup 6 0xc4c9b442b790ba0adc1f2ca4b148a0cc41f247bb8a1e0e5c84082e506fe20cc01287170fda265234dc6e105960c5c98043978a42292a172c32f237d0ade35b8396842b0adc86e8b010a7a2bc424782e515f6431457c85a70d3615a410a86e50d0e1eec40187e1103e14fc57047bb851e29a215bc2b7042a1eec801853d060a0a4c3438be7059603dc15387611fda0c8c94c4be785261a7c1918ffa8f770adc30486950d3e437410a91e917ce123c26c90031f0e3efc182850f155e2e3410980f70f7547a686e82b705ca301434a821505261a1c8018f871f7e0c142878aaf171a0b2c07b82a70ece1e7c8f441d98af649940ec52258ad2448a8f4d05b0a762eca86ec2e5042a43749c38afaa2ef12448bb50dd842a4374184866985960c9414986990dca47a43349300a1bb085419282e515523d2e76988331faa34be186928c85cb34bc17282b7042a1b949078f4b15ae29a457c93510a3e0a3c2b4869b15e203dc3cb4f4b8d0e0adc10a8d2f241e0b94372869f0526437416590031f0e3d2c182850f244a29345228c390ad203dc3cb8a3aa44b0a4c190880922cf42543be50dd8dca1ae45578c3909ee437454e4d2f856e0b9410a8d2f14d20c1c34a8fbf1e9648944fb4ffb8d7213dc3728687153a123c26c82131ff534be10a832505260adc172868720060c146979101859642543be9298a12b1d947054f4b8c0a0a0c31590f10cb64ea42e38f969a5f400c1829101154d309e1098782984b07543be876f057d0b9615b86250c0a483c17246f9906a40fa172c6950b6e459c2ca93170b3d087e00f8150842b08548628b41043e2d0c29e8b3909b2123c30885a71a5e0e3c29f8b26843f0adc10a8701158e1a1c87c86f9187219d41828b3927164d3c24784d905960a3428780f725e108565638b4906622d24563868705ca2d0c76988350f6a08545a085a7252e29ea10aced3106a4304563869f056e46dc59c84910d6e14ec10a8b271416027c10f8b1907a2113c385421f8c121a54593809f07ae14a42868143274a03bc5ec8d4101fe05ac94d42158c6220dc3f787a90c26124435b853b164e087c58c844f0bf20f4432082150849087e304869507ae14a42f9850d043e4bba172cb49056e2b1c34382e51682309c5058a7b051a309459c848f22e5309e5638a7b051a0b2c34f868703aa0afc3b690030ec60c147054c258c0a0a0c31590f10cb6169429d8b2722d220dc85a87ab039a0994131821f24ed0b9656382b70c0a29ec14682cb0dc61a7c34386b90c4a0b9427b8b39091e13646128f4b1006425440881cd0d8a169432b859d069619d484e42e585ca309a8b3c6050d2a49ba613cac70a7645a459342e58d6e2b1c53d828d05961a7c41a876f057e07342db90f6856f0b9415b868722ce309c1918aff15e2123c26c936f15f64e6c9b2536fa18a14fc57c8ae10c360e3c1938d2f13ee169430190f0a567186c9594c27984e1ae48b384f70dca1a1c34f8293064a302c5f3848f09b24d8e6158805104e4d8a96cc6030b6e43c28b3c53d0646309e1958b00856f0b945a38c270dc214f459c848f158e1a7c34390c50a7e2d04593861b071e4acc8b382b725634ac43e14c27958e0b941988b4885cb1ae49ca82e50a7a13dc9b7853d184d0b969ca82e52742309e9c99396902b14849d142e5a72a0b949da8afe85cb4e549d88c0b05ca2ff430c814904262052172c2930d3e309c6018ed30c2620cc7ea82e51f0a14b41eb860b02924e74063863114950b9602881491d8e05c41724c2795fe18949cf93b7171614b4613853b1762187c81f92d9106d4e762f9814927394ede3129023041e052440a861f0a762ec29cfc4910a1e4d3429d83d720462ec49cf850c9aff0c446bf539385264e4a9dac68727622c049b2869910423ef481f861f276714ec57053b18d0e4eb6149831126ca20847f68e14a72b1a1c5a38521275a2d049d88b490a7a4e529d8c3e5168d4eb656390c516924eb49d7c8211f7a1f6a9d6c7ed168d4eae87893a984c607fc82653a7862a449a148c21105214e964dc909308354dce30193728937126c40253a18d724e829d1c6130fd54e8627b936ea73f187c0a1939d841e20529b7d36f15e14e6e41387b527322be425ec62d0d6614f425e8af0a733169c771853d15e14e5e35c8be509ee4dba9cac6b909ee4dbc59c539384260c3c9b190b105c54e4691780ff05320bf296cc6e504260f4496c50dd85261364247869f0d0e0c8c8b38c2521b94e3e9748024a71b1a64848538b94f64064557538985062c12336c687091e19b29c3c32b1f663f5c76953859b8a48bc73b5383a5322a72934c07b24d14e0626c8dc0a6ff0cac94c52a988924aa2846c28321194df60a48fb326f748c40c047bb811a1a1c25687b70f761ee47e6874110323f4496e8183038609bc0d1857d06b2169416286c4a44b0a3c34c880f8652188410b880e84e70cac1398fb2810f021c0a850d582920cac912903e8f2f1a1c24784d90e4a4352230c79708c14de630286fca6ef187c81f53759faa4a629b9c5b70cad1fc631183d10fe13fee6128ffaa5e312b497882a6a6e314848ab53658a424d929b7c4d91f054db630f8702a6d30bf42839368a6d71864836536985fa48bc6e14ba796f22e9c82d8be0a5a7148434393690bee1ba441384bd153a0c5c96953699552)) (q (ReplayFast.packedGroup 6 0x3dd25d3c52121ad27861728ac705ca2bfc10a831f27691e5e306916e8ee70b2c8d2469b842e0c34046827505c61c6c95a459fa2d6449a2cac8210bbe3fb482042e58b2a3b342ca8695042a0c7c172833920063e1c7df830506820cfc287853d0d36167c3b98293042e0b8c3bf877d0f3e430429f91b7174d1dce35c84f714f62d0c59c82cb04ea3ca22cfc59505ca085419c9003060a14f47c3850f06820c7c313859f0ee64dcc2b4931125ce2f7a172c2e516920a4c1728595042a0c7c3439003060a440455746698a163c1a2cac2e5042a165419b8ffa87cb1a1c1f24595842a2f8419c831f0d7214f427b86690b2a1b9410b89e109b230ac3cb49e18d0e2f9418889e12165165629e8595168d19a63348a4a97c30b9410a831f0d0e2d249d68c0a93c342e441693648d37085418f868714162784149869a8b3f085418f868717c21dcc37282930f2e2a742cf93828ee70b9434f8215063e4e2c59c82cb051a042416087730f8a46da5f0c215063e1a1c50589e114761b9494c848f23121df234dc2cb01ee0c2467e92988cd314845058d7f1475165659c8f23218246da1cbc21104ea08d2172c2e51d9a0b942ca839720060c1433493871551167e165830922cd16561728609042a0c7c1cb8b431da620d43da876505ca1a1c53d82cb051a4a5c07b907305510e5e17286050e02085419e90f10b4a0c7c3ed8687106a20cc3da8fd5252e34bc53d42e58dc6085418f8687072e165419a82e518063b4c41a87650b3e1a6c8aa466f8ebe141c6aa459f8ce219bc99842e58d3e085418f82e5106a43042cf8215063e1a1c29093a3236e2f822cfc69f042a0c7c343859f10661c5c86f4595872e085418f8595168e3d2c60142e5a4da0b945234595872e085418f85950fb5167e81f853b22e9165634388330e2e14849b34397842a42c419a8397269a1a7c343859f1f8e2e2c52585950c420b9441b87a90a762ec404f83d108560e148a5829117f9452e31286b70b6e166a2cfc69f042a0c7c410859f1f7a40fc29d933ca16342c45a3869f0b2a14ec9a18bb0a1630e5c10a831f0d0e4d349d7935b0dda0c4458c4397842a42c419a8397149616548a58bfd03aa479c31482911761479e811820f0a7620945d8514b8c4a14ec35b85b720462ec487b820f039a20921cbc69f072e0b9441987170d0e437e2908fc6872f085485883350d3e0c7c343839719a542c68588701067a0852858c62b0c0e0f5c8588b470b2a4edc5fe8619273942c634f82150d0e0c7c2908cd2a14b0b2c84fc0f706120a9a3cbc21705261a7c343848f100a1df406382e302ca05743cb43998d6e0e6284ac2cb21bd405e07481149f770c3c8a990b10de13c963129372903715a45ff4595842a0c7c2ca881a985317a4286481ba36e2f922cad0c126b112f628e93a2856f184c9444215856e085425e8aff103614a418d859514d203fc07b8ad723de0c4c546c08d189d206e10a82b7097a2bfc18d819c897b206c15b852114d203dc8ab88270f221ed425e87bb15f22bc49cc86b521f22bea40dc2b716021a6415b868714d2148418b80f70dda209c41087911f7a1eec578936d27651eee34391e6856f085415b9019151a1eec55682cb0d0e0a3418280f7054e1dac40d871f0a7a2f92546c7bb060a0adc29e853f18522a34791c8270fd92a36343876521822a3416590a49853431415b4aa78bee1ba23ddc215056e46cc10a82b720323eec6148f230f760adc34385211f8e20a4413875b0f6a405c79282cb13c22aa45539081865a4bfa80bc215242a4e4431686b30a0e14fc05792d2985314f415b47bb842a485c15b901918724314283914b03c61eec1cb852118513eee10a9017056d3c9638f92b917c13c8e5258c29842a0adc80c832d1f751eee7c28e41057a3c8a3a3c06705110ade10a8ecd056d1a6e07b82cb06260a9a1f2c2cb051a0c5c70542b79ff61d1c15b934d0a5a3e14616832f1496278434d882722ad0ade10a82b7060a1d1c7fd86e30d3e1a1c19883e518521eec8aa82cb260220d41728ed3148d1eee30583d70c4a16dc8dc902326e611a411082f51e4a101439042b78e8e3fec15b82150b2a03fc3438331212a455215bc215056e165614c814d05f90ade1988215242a485c305859503c63c5c84f82b70cf24c949c742b78662085490a92170d3e1a1c3dd9081056e4e5a84fc98503aa217a840c215242a485c34f86870f760adc2cf8fc68f77182c28787bb006e42023a3cffb213e08548f4821d1ff61ae41eb860b0be64d14318926f060a1a7c34392ef155a2ff460182cb0662169c3a352ef8d3e1a1c19892778bfe449a937c3d7043a182c2f98631242e48548428387029a19e43059325256e4ba402d8024a3d3087430182830c56420c13484310cb52f9e5f38fae9dff3bfc1158cc6a2eb184c30f8baca2ab2ab440a8aa8a13f4d34296909ea1bb04ec0d9509581ee37327ddc6b909ee20bc8aa8be48b3f1a7c413882121823ef417291b71475165630186250b6e3eec33a8595264a4ba42cf804900493eee981859d14b6076c2bf80631f750f9634f868721ba0f94172883510661c5c7e39094a1bb1a7c343839705ca20d42909095955a0b2c14690949ff71a1c6058aaf0a420b2c146915701ee0c5c5f3d175104d0ade90a921705f617bc15b82e510661c5c7e38aad01ee) (ReplayFast.packedGroup 6 0x18d43884ac98a4a3f7a506d0310f311f762fb92fd0fba1ba2103c693040d1f562e2865c840f189c35682068a231f545a7851120562d023ebcfcd047114463ea8b4f0fae1a447df85108faf1f5c5a88b31169a28345a58613159206a45da4ac98a2a2cc2506cb310a2a14443eb8b51166206a45da90df0c422ca49c48a0c8a2306a428847d988b2121a288cb1b0fae2d445648b310fb2135c59d851110721c647ee47d9966214443eb8b510aa240143e947d78a7a2cec59885331682135c3ea8b4f0fb213dc3eb8b1b0a5214547d447d78a7a2cec598853316821f6429f8b29169a1a7424787d5169e144461290870fad1f662998b410a7a2cec3ea8b4f166247d43568b1b0a7e2ca461287d90f5244cc8038a0c8fab40245a887d50a7a2cea3eacff716623f945a085130d1646c43ea90738e2e3f1a804cb311fca2d047e78821200b3ef45644ffb831e35527fbcfe503522d027f2c53316a214bc59d8b310a622ca45ef88229593462c5644fdd8a763f9459442078c06171492d9137171e195410386d699fb108c71d4c2d8796498a615c7b707ef1e7c7e683fb07ee0dc42f191ca984b113487a4bf78d4642422a7c4550bee153c85586e897db1a643814a43851a1a3c40148cf8386414a128c1fb037a09440ed48a98f5210aa408c113021a1ac48e347e98d221bda38fcec91dba12946c9471b85320c0a300c08d0c023fda389c093255e088c18046c58032464a336c21d119d079e82981f90b3906d60f381b486f30ecc1bc466382ce4b5a2f0c60b25d116c635193768ad71a849b545558d164d6a295c60726511276346855488a32904529838f14550a963b287b5054a41cc36243bb8526309488142e587963e5a166c6b3264d031e0d48149018e402480242958a42147c5c040f5852a0b9428a80f4852b14cc7ee84d901ea0a542909188852b03d40ebc50f1f0d052e52d83ba81eb03d417284e10d7233f427b8fa90a0e052474740f58a661a1c8f390a519fa03d4247923117ee138424e8215154a149c165933481eb1c7c31c8687214a1a7c14986e50cc6075c2289365104e20843c887b5100a45747f6829525f612b425486c30d7e17842b583b3059a16c43f488a9062203d4174814b0e25075e33190a5246214ac3318cfd0d72075c6158c2d0a4e13da0ebc71f03ae1a1c852869f05261b94392866d0ec216947fd871b1511198e38f8cfd0d0e429414986e509b220445fb93650622209c331915d06422fb496c8a429023138410a90a519fa136455282cb01ee149c99a41d799fa1a1c34f86b905261b9440881d723de13dc9b141d783ae20448c4d0a50a5746dc55e41d7902233f435c81d709ee14a47d441d78e3e1a1c852869f05261b940eb905d0a560c1461688050e4a1df43b091031ff627aa408c4e109b2485410a471f99fa429438f82e509c220442479188a083056c66248118d0e1a7c14986e520822014408882726c9410638f82e509c21ae467e84f71855204638f82e509c21a1c852869f05261b9440188110d860b2c55e871f05ca1a7c37282930d2a1824820523199fa42948c4d1b71549410627086871006462238fc71f091e3f768528cfd06464104552471f8d0e42948f7871f1fba20847f691528e3f33f4852923109b21c7c616855718551c7e37282930d3e429467e92310d0e200c408871f059640ac55e5231a0562fda8f7c6870d3e0a4c3728525246247bc9b252318a4a30b490a8687214a1a7c14986e51006204438f82cb157a14947c352158a4a33f434390a50d3e0a4c3728c2d154a1c943b08ffaa3df209c6168804a3d718249924fbb8bfe3eea70dc5b70afd33f667e8e1a894312846e75035829238549188fb49c370a4c29782e509c205240d48213061a0ba470d87808e3718141099003060a43c481a89eb0386440c38d8fd0a3d3019c24151e786224d944108fed1c2933f628a8cfc9c2b0a4c1918e14a36f1a1c34f82cb1ff647ac36151a58c2a1154320475d885242f43ae51a39d82062c69f50878c121a5427086870f221ed484344518d3e0b2c18584510d85440e14991029fbb1ba47ee85f71731462639288110f62421e98c83e68bf317e484351758c2619025cbc455172d45be224854ea2cf190498483f49acb05a46b251558d124a5a880d19b1fa1429618690a4a1bf187c5da50d78526084c1754d7f8a1e159a0ebc4771afd07262278ba2836b06d40eb81c8a18741bc4cf50a5a14a430a858c60521e11e0e1098782a14b20cc7ea928ca0834cbc7fdc687052642922cac293064a45ac88985950b3d3d2e791835a8f07184c3c14f298bd217b432b49e9861227a2791c06900ce0b726bfc607211934be0b08c8e99fb14bc10a4be588ee19722b6c5690e9e445a167cd8702e236fa14ac56d052a1c92139c2752345085610a831f05ca0b3c182827306362b1c534929901ee1e0439f86951f0e143c7df8ad7011a2f860a4818084e70b9457f8215063e1a1c1398339066e27dc56385ff174d09ce1728aff042a0b3c3438b010d322f841398ac697c30c1418f833513ee188493b42cfa0060b3a4f0c313042209d496e42cf85ca08544f08337158e0ce44fb821715fe0c7c343831126ca052416749e185ca2bfc5808699042a0c7c4f0833513ee188481f8bdf90661c5c3f649e185ca2bfc35c8ac713c213dc57884d90622))) (q (q (ReplayFast.packedGroup 6 0x1f6c19c8a54900b084c29e8bef16121fde0848293064638222cec77d218216723edc53f176e0fec0638b088b3b0fec5e991a9206d15f609891a6859b305c0cd903105990fee1fd80988143187405044bb8bfe4e9a1fdc3fb0a4e30542928b950bfa452428784bb16a60c4437888211fda385458444bb800e0fea214c3bb182d0fee1fd8c150a66305c2978bef0d4614c45db861f1fd22d4c55a89b313620c4c18d8fe320c6053c214439982920e62214cbb717de0bc419a8b09105e29540578109013e339a1fdc533182e14c45db861f0a5e2fbc35191490bfe0c648ff43bb86622c221ccc3111fa50b368a486ec85930c8c8a24271814e41e48ac4249a3a20d620cdc7db1611026604c8b45059a066a11ec099168a3f940cdcaab0336302404c8b4525323f5c138419b9556381c0cd8a49047a300413a8099168a085c404877f0eb60eea0cdc3fb01322d140a482c90efa1dbc3bf8fcd04921d2429e8afd17c60a4c355810905820b140cd8399180e068c19c900706b219d41378fbf25ba2e221fdc09904262d12164c09905922d1211ec099168a381c1648099168a1dfc3be83fb1492085c11e43fb8ede14f45f18afd0d5602645a2829304921d240a481090582066c16281a307e70ce4867423d8eb60e6460386270a7a2f8c30284f7049242f43a48099168a08f41dd826f0cb6112429f8149175e20c4311809f1aa6068425c8428877714fc8a78bae876f1a8c81f43998bfe02645a2821306222bf42ce911a86c71a9c82242e78d520eea164ce1515f90b0e10b82e684e70fec2ec83f284e302645a2832b24d9092e7df83d70a523f22124c2490f0202645a28213061a0b8c04c82cd1689092604c8b4505262bf20e7c5f722250286190910303aa43f412440999322263493180a1097642148cb8a4915fa026460483372032301c5558e29062a3c3a04cc0a1097642145248afd039e2fec0ea85690d4a1884371821124c6263c4c58aab051a092c3418e21106e20d4148875b216a1dbc402824f0492445c2b582c3057e428c1b1809904e20eb408e900e8497028425d8afd15560a348428a49039e2fec0ea919703c61a94310821124c609cc3b782c31c4220dc3ad824f0fee0644600824b1cc109ce05084bb210a292431088351c41092e84e8315180d082e10582dc839f2aac05084bb210a29243108e21106e073c125826f1e49092e30185b70eb63f3405084bb210a292410892630492073487b8675213a15f460381c30bfe0c5411941cf814212ec57e828d210a29243108e21106a1dbc41b87ef0eb616143528211232e498c4c7898b180217ec13a87f704e6092c0e78baf013218bc1cc8be302120b041648645076e190a714d19705fa0bfc33c867d053217ac2f782231cb23bcc1b2802484430a5c11083029c433ffc57e44bb95560c6c603846510423ef425d8337066a43d460444bb95560c6c603846510423ef4413876f105242d434686e10142498c710867d0d2e0c0c10e8a49237e302435a86b315fa2f8c5fd828d03aa1874836915d09760b0a710caab0636301c23288211f7a20a47108a490eb6498c86f8c09240243146008afd25fe2fea710caab0636301c23288211f7a028493191c124da30225e4cca102aa3aca050caab01420bc45e480f70626050c9c2417f82fe455a050cafd01420c6c3cb926317124abc0468ca51c0f0c4c55540a1980e0c640508b890a46141c93b40a1980e0c640508c0924c63d9c1eb831924c60bd4555868d056e300430390231a92420c3128baf14920a445fd40a1a4c6381c31380a117c62bf441781092032301c28383191c5e388429182f520462e22703c53d15fa381c6008a4904ea498c5f1882f0212384c812853f19d2027c5d74e079d5218d410e8e2904d209948e281f917c6498c57e882f02123184709822b1c0d38a67548be30c6a08740a7926304fe431429f8bfb175e4aec57e882f071e077c0848e2900460e8a942ce27031634ea787cbfb03c63c3a93bd26317124abc98a526d8fb62bf2822c61b2089498e555926d24c549be35091fea4db49b429f8baea4db49b46038afd065a2924146868d0dc241a435a86b317c62fec959848f179149b680c926398120cc457e44c78d1e131a8b5c5230bfa3eba2cfd16b0b3e4a14889459d8d162f22166c32315f9052e359862d059a052c2ce47bd82121ef2732cd0f032e37f23a9c5151cc908de3a982369c130524704407d87ae181c32d841900fa235a174c14905d144ce303847707ae44ca918ca21065a2b7290ac33113dd47be199832b1425479e7de8704a3af0cbc89351cb965e429457451b789c208528d8cb55214a2c2a89cd0a515b507260e48b748b37189496f859b039a44e28c4c61f0c42281289cc3852271179619585e48e1340c4384513f89ae475a173c32705cd44ce2928414a1eb292486fc70515f942ae2ad850ca10f14842918b728bcb1c2438385df0bc940262528dbe8953123c2545005906e4262254c4d709513fde95884c29fcb0c9457e4fdd86624e8a7d2c6130e11309685591b0974f123c26b8ba697f30c3c88d4bb588aa2fe48558fa4974f1b9414981090d5644fa5a8c1091c112d3e1938ba68b2b1a942ca475d8c2e027c13984550eb92d363159022969717dc5fc4b418c0e14b259dc55b20c52cc6020803f0ad52ca630390829637) (ReplayFast.packedGroup 6 0x366630986429ac718143f44d09806600c407b808d18b5308e18d9084916b073474f4805806e08b44db46c1893609b4030805f006a00dc031806511763f5c1168693225a25844aa85810b06404c2fb86130b4a179c2f5888508ca0c543468829056e1fbc18f90ae8a5705540a98c5a89b300c401b852b136222d224dcdbb10423fb4136849b214a4dfc43a449b9b7620847de826d1ac600d401b86c10b0215fc33c85eb0c06182c6cc849b100a21d224dcdbb10561cfc41387b504da34246b186850d320c5424d86c3059622ac4578335060614740a191948937342418a806300c20b746dd88290f3e209c24d826d1ac61a1434c86e3006e136415388c911822334457918d0a3a416c45a42a78eca0b2c1468f51054e12946114d99a71a2552360cdbb104e1ed46848d630d0a09b434c85a50d8220847de849b1b320b2c46485b7271a23326cccdbb1ac609b44108fbd093621d444885b7100b225c1988ed2893734242ff826d1ac61a1434c86e30ad2366441b8835106642d43da871708ca1ba440287ab0d821afc43a8885055e126a6ddcd091ac636e634284958bfe1252402c569006a00dc2d285a70afe180c4668955112e0c544024d99a14e09b26b1cd090bfe235418c826d1a12256c34592a49a133f5c4b08fe500c6018416e88a1006603dc6de4c6384d227c41314bb58c06160a4bacd8d1916056c729494d8bee1bba47ace4d1a1237e2136c26d201a23d249cc5f71769240e62c822b1b3123d64b3826d114e03dc0198031001a00dc62d808d261e182c490426d84da23d448144c580c200cc01b8065268e131427e48ff824e36e247ac26d11ea002c004815091eb09b447a88ed0a66253403080650a0222ec19188ff0ef2251a47fc0610016043445d895b09ba042419c8e2c91eb23d447f8533013123fe47a806100ca085429b84fd127203d447f493980c2002c0888033006222ac47884d90212358c631815b1bd123fe01980311182136474790411bb523d6030800f00ca151428088ff0a7e24e425a839b11ea03d445a8975207223224bac4e112e923d6032800f096a0e6c27088e90672431447a8975871e3e6249cc9390ef223c249cc0f50a7a230247fc8d500c2017c005800f00c6019419c9007218a1ad480989a3073e04444ba84d70a7e24e41c78f191c6a0af47bd468791b603d447f433b9fae23fa136c68700c618d419d821d001a36ec13690c503bd3f9646d88a10596271a6ddc05f001214fc054468791c227344b388a705960a34031806105ba1a1c9858dbb0a1e3f940198031189a018402f8db32492403a6ddc03300624c2c6268fe91b7605e46d94fe5860a0c6c7f289d2a01f05b46c14fe980660c6c4e9930b0a4236ea7f2c5ff17cd240e4708967139a03d44814fe3806a00dc30593250afe1a4c2e94fd78d2a47aa7e9c0cb26b93c3e034806d19cd3bee09a81b29d6704d4924439186be0e42754c3a91f613a6e10a8a949cc30c3452f44b1891e12c2714c12f234d38862ae80d71c1304f40d94e07819e06ca425c2bd1095339e914808e9963102403c4c938032464260bc08d16f1305606481b2981b13948db84e89813029c00c810c980f14845774c0183fe077a5fdcbfb179a14846054bfb8a3614545ee4bef89722a7a471c8e3135e07544394bed861a0c645ac4be3a4ae023a11fc1f3047d2f6692a8bd3879212225c4cb8901312ede95f8bd6975f2af407b8bdc972b17ac2f78656971308545e64b5396a6395c0b18c8e96a705640b78c76968b2d146c9816f18b52d160b58b448ad7429c830856a96a33a6c647822b1d6108f610a823c968b05d46474b099dc23ea42a68fa295fb3d0477d822b198127f64fe8cc6956b00cc01880351b36324c0b38e9a955708544a64a5586262282524cebd02de32aa2a4c54b0a923e822e8c5cf0ba201ca4fecee102ce05546ee80fb1d2126ce6608e8d02b6375a4d8c61f17d926460c58ecf08463b52217c6290bd210bc32a498f8c520f7432c8af7088d262e2dd930490130c5c0e74805851a0b2c7a8474780da1d1a214c6b123c5052e34985b902950fee1298d3287770ccc5ec42cd86620ccc4fe419b87f606a40cd8b53000e20144c782cd066e14fc5db83bb14aa1d7c04f8d41065a2c221ddc2cd03362d4c2148b9507ae182c99c42cd982e0eec4c5819b16a6263c2148b951012295410e8ab51322305418b82cc93230c6c7a3867905f5263e1fd851517a5202660b819b16a6001c40281431011262e60b819b16a6001c4028143063e0cd452a8809961218848b68fd917b22fbc29d8bb6900b26c44d9819b16a610a45ca83fb1fbe418c5e991f7060a0c6c28a831f066e0b3460a442983362d4c1fd8429066e0cd460b8a55161218848b680071ffe20d486081a9101214ec5f7810920aa2f4a214c80507f6066c5a980070352202429f8428901302341fd851907c615145db8481089a32fc8ea8ed4900b066c5a989b1136647dc1f18805255e024c1f080070a19201604683fb0a32066c5a9800719611f6e7b28cb102e6372a0cdc2eb182e0cac0cd88331faa3eca127d0a32556093a2cec29316a10bae29f853d17de2c241498323176e0bac0e690a30ee242d41b18c0d10124312175cbb7100a025c0a487db14aa18d429e8bef161245941498323101243141368c0d041e0e3c2ce82ea9013)) (q (ReplayFast.packedGroup 6 0x274c2fb802710e2185c0188037082e143c553856d905214063f79048898b17c420c43e5838e0a9c4df84671286131441487ef07ca3f5c0e389d30bee009c4388617006200dc32085010892113c20b892087cb071c01388710b4a0f9449082750bf114067eb81c713a617dc01388710c2e19042278525124113160e382a7137e3f5c4e981dd093f1a344044467838e0a9c29f89bf03ba127c23389971fae071c4e985f7004e21c430b846510521fbc322864308b216941f28920893f071c013827510e1119e0e3853f006200dc24f892108ce0f4c3058418893f0a9c013805f0062018c1449354893717dc9b044938bee0de6190918486c3063c0cb8df283bb07740e388a70a7e0024013805f014e22341538897108e0194244908910fd07760138847038e229c02f8009001a018c29c80ab10fe09b40ee8891013e21d40ea8d2284db009c006800f00ca09b2153c36106f20a9c1828fd7038e126c4e989cd11c2124c4b385ff051a0b2c07b852117cd126e1bc849b00c6018416e8fd7066e480461c86750cfa14cc36084c5093e37e429644c580ca018427e895b117647e44a3449f80ca018427e806305ba3f5c01980371b6e3f9428984c489370a9c7eb831c86f31f8c3019324854f00dc1168fd7004e003403183791136271c18a82a703b623541468fd7138e1b840138867006600d401b8603093615fc4ad89a30b4a1aa40ea856d1e22127c6d0437980c2018c1bc82dd10ea3f5c450831900c6009c00681db00c2002c7a48f13056a0434713437980c601843f582dd00ca140429b84fd0fa20de416587fc86f300cc45d88c106f24e023fec00b00c204440198db31c3203dc45d8109128d1f467eb831714a91406031806105ba1f44031806105ba01942808f49059622ec8db8f748fd73f5c0e389d3062a009c4388061001a018c0ed88e105ba0b2c78581d5093626b23f1c6830cea3f5c0e38027114e228442392010bfe084443a8bf910f11f463f187d0845f3cd464e822f1dd91b06555898c8c5b059c0a98c6885d7085c05040f591ee0bac46680f512a912f630286270cad09b631686b30a6e0e6c77941c79fae09b436081c7004e017c01a806305123bb2136c26d038e26dc13a84bc8d8309b40e389b7097a09d436047bb82b639aa360c26d006600c43608db1193a08bc79a88a105423cbc3dd89608d83017c0e3802700c60a2219dc2a30542327a0e3c26d006600c436081c711420cec115896101ee316a19dc1c704da228401980351b3603dc4b041c78d8212f4136803300621fac3fe822b1956316c18d81c705420cec6518329067e32ca0e3c4bd0c42071c43c47fd8d821fac25e80351dea0c6c3fe8879156a0ca41a18ef68ffb00d477a831b006a00cc6cd84bd156a0d0c77b832901ee23b23f5c031006a08a23f1c033006a0a7414f8d9a8fa300cc01a8ef1054636f2360c4bd042218e41368fd7100a126c36089a68f7700cc07b834b1b611b9e147880e8d8309b44e386991142188446d8fe5065e0a3495644bd804e09b47eb886a87cb00d401b92f684db12f4013826d108e0c541f2426d84da17dc30986e711762214352832f0d811b9e1368639097a09d4373805f004e018c1448613006600d401b868b063236a4799860b0afe129c2d287e28dcf12f418283e58c16009c1f28859110a1a3437343e584da009c00680370d16073c41387650dce212442383e5261e219a373c26d039e20847de8613006a00dc382827522321f8c2d2857e897b1b9c19984bd04da1eec3e888af11aa4d042aa47d1897a0a9c40a826c8f7712f4153826d0c26242445d85230fd512f63dd85230f7612f4346826d0bee00d483893a3225a23223ddc26d121222bc3c7c68b10291b9e1368613004e214442c868b0a3a1b9c3f588488dcf009c1988848897b09b443a88850d1612f22d9c0f70f751366312898a84db09b42d984d88d831a349d345b3804e221423288211f7a1c1442c44d984da22ea153c6850d1a226a136c26d054e0d8426c449b8c06126a26cc0271092235431086990b6640fc43a831508ca20a47e684d9115e009c424821100c600340ed803300620de404692dd0482312226cc5b309b223522d9c8d5006200dc41988390e2e1c642aa88af0c0e44cc1eb823d236e44648b78418854f2334136c02704da218c153819b0e0a20d43b283e5112d0a9e013826d10c61c1441987170aaa16ca136c6a50dc609b41b0802710ce1a2c030803700c60b744238465062a0b2c41382a722a1126e01a80371c3509b65ef8704844f20cc38b8464804f246c360852112361b04345826d044e184c013837906621faa1bcc0f710e9089e01386c106f236ea0e3cc2710e9009e48d86c1004e126c18c851d236a20ac39f86e7044e068c0e346e7806600c4546449b89360de42d9c91707671a4c6fc437989360d8601b822c844f246c18286c10a3a46d4415873f0dce0c7419a8033006202346288c4503120602013cd0904da246c30985ff0d821a2c24d86b90dc600cc0188027006e316c6e78c1f045e08ac1138dc5039e36c4414834b069e42d43f787fd1b7a364c6cc836107d207c409380bb07660de43c7878b0fa21c7459885b28bcb3fb47de85e49a1300cc01a8d9a92373f5c24d86931bf2246c4508d090d8138d641b87ef22e937e601a80370c16160a6ddc0f7112d) (q (ReplayFast.packedGroup 6 0x25b41c68bf68713005c01c804900860f74223862f0cc20e244c29091071b20e438c81d3038a24521c4c667002e00e40e8804900860f7483e838912d2217c2d68333106a1dbc8be88c48713198401c81d1212220e438c838903a6071448643898cc2012402180170072424441c871907ba111c30782a500b2015c0e981b307120e340e2c4590a3207121c6c6670cc21a0c48e86ff060a435418d88e68713012402281a90a363b3c6ff84b90aa1074e00b804900860f7415283e50835074629d8016820f39046aa818b1dc1041672081911aa902760c38cf08073005c29d899b0072275428d899b002e0fa431b81a90c5e016402b80470366238c75140398092010c00b83e90bda0a9401c8923082a18bc314809d0fd225fc4d789c31336016402d805d139e3f0c27f85a709ba3e9a04ec09d07d217b40218049002e0a9401c8923082a18bc4d786291386266c02c805700b601742a3854b020a273c7e184ff0b4e06cc76d41058092010c00b82a50fd102761f485ed0086012400b82a50072248c20a86290c5e1fa44bf89af1386266c02c805b00ba273c7e184ff0b4e13747cf4039802e0fa431789af0c52270c31b8873108a266c22c853b12fe146402480470072010c0228e391e3a3e446a68105020e074c0e88389071a02742c643e9808601244068016854b179c2f48446802f005c4cd8945054a275402c8057036606a428d8484854b005c4a2899b0936270c22a82a507d2146449143e980ae004430683e88937005c02b80110c0a126c1f489228937005c4a2899b089a14641524485808612146884467831e065c6fd42a58086126a0e2c043008a38e46a6818b0aa5005e00b82a5038a220423388330e2e249c18b879888cf462c45b41c5854a005c28d8467002e0a9402185430936012422a81c51132452c44388930d16429c8398832838b115402484ab1232452c48a81c5214d12ae248860b26363f7c0458143062e06a40bf449b9a9a12160248fa308463e6a233c2a5002e145c02c80570092010c022844d1c7235340d9899087d3023c98d43b3809201141f442a5854a119c0ce89c90d26005c1d9801500b6126c24289ba8937004c00a8043008a115471d8d4f0a86027c0cb84910d6221b47bf8681066a0a6a233c017054a0ecc7c389c90936119c4dd449b802a016c242c1cb0019119e021804508aa38ec6a7818b032e3b5c1a18f7e87d3124411e43b39f0e24fa152c3b3127e22040ce82a5236e249a152c305116e1a24304869923160b2c14682a510690ece00b89b1106a1ed43b786990d720164024804500b63e1c45186890a8612441d984d30d6e237416e89a906620b2c8aa828d0d860afc2c38f530a8e3d521d9c68909aa1b0c16588dc802f24bc00b894e847b1ac42694017847a0ecc00b860b26360f9602b8011011d005e00b8043008a017448783831f0e265428e822d1312113c6a6818b1c710ece7c3805900ae01240218045132a14840d98d11132237fa1bdc445087e17ca1bcc4cb22690ab6098810d022613448e342a7854e32f41d58cb6854f0ea41da8cb884db1eb42228af6848716fc8824233801240020eec431015a02a42448483010618ac69b41c7801230b207ac35f074e0dea055c02901661c52032c06b00d2174a031c58921de1092030c2ad1f49017e1e88615084900de12282431e2900d66968d2104823502019c5fb042209d411940319b8a059c655402788b2113c593400f89661994255400d8c0617144fa400b8b7a1952004c1c70012002c01a80370b024a7c2bf400b838e002486282a7001a00dc03180650ba64a9c2f3930e8013071c7eb8337001e00244e3868712c10026005806300c2071c00782dd01ea0cdc004805f004e119c05581dd006223a484a88fa806300cc2fb800b01ea0de40ee400b80c601840e3800f05ba077407a828d0016043419b831f0066002402f802708ce02ac7eb886b10ce279c42785f705960c2c8708d350322387a007c1dd01ea0a340e380610016043419b831f0066002402f802708ce02ac1538fd700ca00c4244800f10d6215442e884f0d1a17dc22a830b1c7643840c88d4e801f003c29e81c6801f019423381c701ea0184005810d066e00cc013800d001e0e6c94583e4806303d40e380610016043419b803308ce09b429b83e50062009c1d9885087cb119c032800f073a00c41f283b312250f96004805f004e119c0558fd707ca24f44bc809f071e042467543e583aa1aa430b81dd051a119c370868d092623a447688f1091e4c8207ac1c7066e00cc0ee8fd7004e236c424849b115500ce01882a7122e071c031806507663f8c862833701e900c62338033054e24d40188459125614cc0e3403188ce009c0198855054e24d430b8fd7127a17f40ee868d0dc2017c03283e3090a00c401b806304220c5413a828919323cec61083f107d24192019c05f00ca0a9c23383e3090a009c018803500c600cc431844f05122bf2019c1c7054e00cc1f2844d0a66261a1f2c2a700be019423383e3090a002401380ab1d1100ce02f8065054e119c1f184850012009c0558035089e00cc04f8d1a806700cc6eb81dd05423d640ee82a31ee200c41a68cc102ce3b5a0e3c46703ba0a9c7eb81c7004e017c032887113a626fc4a186170d1a17dc1f28997091211542fc89210ada3faa2fccfd7038e) (ReplayFast.packedGroup 6 0x22e41c781d51b49101e35386e10ad200bc015868b091e12bc3d88725080e22cc146887c880f00ac1c78dd287eb16940bd86930a6614c44a0896507ea1f8485a876311be1a2c37085690d520e2c39383b3091e10a44be43f5903e14bc4be43b3805a00ac16288a50d1a0aa21c5c28d11490e0645f8889092623ba15dc4c92485074614690b6809f05ec2b485330dc200a4016802f108a26f42e28603009a43c415d894110de247c2ff821107a21fc43a8879b046a4aa41fa404b82f60f9c02585310d4220fc30c81d1120a0aec499909110661c5c492868b009d0aee34985c517ca49fc2de84f50e290746014802d0bfa0aec49985c50c0622cc8788853065e084481f88371f9a074215dd09110661c5c2aa8924809f1484553404d8b8a43ea025c17b07ce17441c78823009622e434986190d4220dc85a85890b4a20f44198717106a43043c8868b091e4bec81b8555100e143c26a88ad07020e5a025c17b07ce17441c786190d42208c41b90b50b12169441a90c10f5215ac1d98693005200ac2c6804b00be013448388410c160e041c5857b1976374c203849d1f2618fc79f866110ad0136860848f05764c4a025c545009e01342da87af0f96042402542bb8576130a025c04b009e130c260848f09d51636197858c8ba30ecc30c86a1111219142e8896e8c8b1a342e28603117e43c42ff831523ae216a2e8c3b31112429c4198717093d0ece27683b309da1ac489b86930db20b1436a85a50ba2172c30c8645214e1964345868d110519662fb883710661fbc38b86410dd211246bf45d1805a00ac46588950d1a0a3415487611f7a45a21f3c3e70a5e25ca1f3d02b138a00bc01589590d1614c449b85331396208c41a879107cd12fe30c8ffe88e741140ea88d887cf1484258439785b60b6432284730acd074618c823882f70e5c4d2817b205626020bdc17b0a2a25420bdc5d113560e5c4d283e71222183429481d1126205ec39c8fbd13621fa44d0417b82f625ac25f895082f70e5c4d283e7122214a4014802b092205ec7ef44bf83a224c42e889ab005e00ac26b800f24fa1ec20e8c397134a0f9c48885d1135600bc015853b12d61a8c4a884d7001e1ec47de909103a226721f3c5d1135612fc4d0873d12620f7434c83e30a8a0e5c4d2802f005225443eb87b70f721e7c40c827307ce112422c85a50d2a18242bd899d24ca18a4223898f04a619620bdc143035205ea39ec029005e11344d8903304e512fe3f1873d0f460c1425f47e3872e2694014802f0f3e09cc2248459089a267449886050fbb18a42e286548f4700a4016802f0056060c0c081430c021e443d18fd10eb21e84139854d001e25423d1c397134a084c1088511184621822e8c397134a00a4017802b0a66260425f83050ba226848fa89110a7e1464498844d04e61e8c3a087d18352060a2e8c5331302174448885190fa225443ebc02f005646dc00747d18a66260428c84bf060a00b401787910c0117461cb920f134912fe1cb900313490fe622c8272872f17fc18c8029005a174488988291f9a08e41088861042614444108fbd0f3e0e5c49884bf07f2244430583d721064ce4463899d20ee26aa3a9c7910eca4bec33882aa858700a4015814926f60b0a1fcc029005e0fe238ac2db0db90e5e4a88397122217f418c8029005a00bc34585210de220a43cf8fcd1fe90e5e2ff89510d1612fc1cb899d0c52408c1078319005200b4378866d8fae20a225fc52112a10e5e18c8397122217dc014802f0a461bbc414879f04e611642988980872f0e5c28885f7005200b4187821304723f3441484bf12a10e5e1cb88290ba20c640e743979f9a0f4c2fb860b0cda2184014802d072d17463458950801300242e842078012081a32fc0090cbd1bfe0048b3a88e7002423946e78012439a361c00919ad1b0600492068d0f00248fb4667801247f2332c00923e119860048fee8c8b00247fc4643801244ba2fcc00921d5176e0048c2e8b7f00243f945bd801243322d6c00920c50096004802480e70024039458d83aa16322ceccab04563bd22c6c36320c216c20ffc1e1219207fc36e45818cf619dc90d457f80120f2485d456d9ec2065c0c78e0282ff0c5c0bf454b8646167203ec5ef00f9074e02081d28a6f0cb48be451d842a472a28bc68b169d067628a819c80bf113c02f44ff825e06ca259c12f249112ae34287dc85cf0c8417343898d1e0e221c8c3a7072112a612a8fd2893b04dc09c86dc89371b8424e4485861a4df21f4c5eb1eb50f9625a8aba871b0c3481a4389851e427a171c68f1c15000608f8000854b00bc927420980120f3410490da83a7030c75440b1813208545979211179602c451741d18c5211a430383d70a5214ec81441c58e2e3f5414791dd0bb60b8a0cec68f23b100e67ec8076802f010c0248017054a00e40e883dd088e41f4314862f038a26244328971133e0ccc409883510661e443b78fd50e2e074c4dd819d060a0b0c18d88f88587052416141d38666146c0e9866722fa01da0e9cfeb123210541b884a912ad071600b803903a2012402183dd088e18bc83e8389038a217c4c285ad10661c5c0e98995154e14844a741d392d21a8c0ce888f060a1b9c18d88f2838b074c01c81d1071a429c41c8719038a24343a9890a871b00e400b8049008607441ee84470c5e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbac766851085d73b34050883707aa184421b88350ede1d9485a875b157e1aa497f82eb0a02162c15f85a5058a3be2280d003060a1a4458a92f301ee131c17181c3058a0ad482986d90e5a359a21bc0a1106a1e443588ecd16322c5c0ce8b1487ab195c7668b1c83b31abc34886090b72076215fc6a5057d0bae7668b23201a280a050c0a10a020f540508437051e0baa21bcecd0a7e2c8a175c3d501420bac29f8b9285d70bac1ea80a10a7e4a643be87910c2a2e0c358843715b918560ce8b76886f4a643be876f0eca1e4418386910c12400c7c38b8f0a1e10dc36c84d516ee03dc263919b001d10de49186a9058a0cfc1a5823305ce0afc51081cd269106ee0dd858285d70f5476680a10cae2e1c58c8b8d060e403450e850104ea2e141758ad687ab028421b83d50a0241bc5c245018c5e079a1ead2991fda195c348850117ee415c33586970c2a14541ea46158a762daa280d2990efa1d943c88b71060e0a3c348851501ee0e24263819d058a070c5be86b10c12140221bc0a10cae3b3458e8bf70a762c5a050c0a116be10dc8b48ad6886f195c5c38ecd171a2c648068213253228743bf82750eb6453a050c6570cda0c1c10992990efe3f3421b8b630c2a2da48068a1704ea00cc0e190530b722d840508ad08c2b195c5b18613184e2b4221bc6570cda1a7432b84371732195c8068a1f018e2b6221bd2990efa1d943c88307051e1a4421b86b10a7a18247c3850f16ee03dc1c484c7058a070c280c6d90b0613541b8800e886f4a643be90c10efe3f34183843715ba2e0c35586151726140451080330b72233a30ac38f1fe22dda280c63103cf1abc2dc81e6886f115430a92990efa43048068501143627bc3558437143114062fd92990a021dfa336c6570cda1afc7668b1d164640343568a030a7a2c5c3228abf042218543ae809f070a0e3c1278511039a460235fc6570d3b187c7d2903f0d4a2b62336cecd162511ae235834b223a08ca32fc3ab153d196601080230535195e2e286050d2215ec3488fbf1ac6149c30291fb20a6195c1a587e50dba008c7a746578cba195c1e186290706120c01180690395191655f828d14e51806567828d150117864ec81d514bd177e19989d88bab1a8c38345d19bba051c7d44565836206bc2e8800909e6159432f45d1836206bc360800908fa48222c4c47f08fa08cc36e865306b112de34e90470f6a460c2c484b70d7d16d637d86fd0cf2450a2b5c31b0f2d155604680f70a3e316229cc06f1cd113ae7de8bf6899316940e687aa895f00a405e8fb0893b03243c34493823e0eac25c8c0c88e715a41c787a4838b0c2c0e2446f8d261a0221bc10920a910a619491be880f087419a826884ef1abc2dc827687f30ef421b8e2287cf47ec30283e687eb0c6c53e43e78d5e16ec883834b1df10f563d887610d1e03dc1c491df09590ece302865a84e702343cf8fcd220209ca161caa5051e084c18382c30f020ba2161c6090fd22a94183850f178603dc2948b83011a0f9a11cc275259d08c61ea836e8307024c362809482f7182c2f982230bc20092027c3372221012e0bd804b03060c1416183b3113e08c446c8239136a00b402789d1201a47b443486330066075449d8755208e0d8c29e8976809f227c146802d0056462c02788348473210c014802d040e171430189d121e2236443482110472479c3a8423190860c142fa85d50bf626d42e2820721e2274487288d912be21a43478231065e1be21d9c5ff0766222c3468faf104e08c44a543b387661d044168faf0de21a2c44143b3805200ac3e842c3858605ea027c765009e0aaa161c183060a0ecc47e82c313a2186461388d885874034161886887670ecc2ef82130422213480689010d4213ea1d9c5ff005200b433686ee83070c1418d91f503060ecc7c343e78e7e2f821d9c3050dea00a4016802f1296241c47582131fa21d643d083b304e63f9c4a984490fba24920c1c02d005e060c47288770d1e08c4300418383061a3c118802b00521cec5f04183805200b4017802b10f6222c30082130f223f4400787590e7e1e840c1854d04e50ece014802f07f10e2e35686d88703319466284b919750aa603d8150846300b4015875283a3207c8308822809705ec81583e700961a4c11889d10a724034356893b10d20aa436a86d9113e169416288d9065a0742154c4d509da257c4bb86a7071e40dc3e190b508e508c61f3817b2056012c3508619055225dc118895f091e135446c824d821209347ff42bb81a20a22118c17b2056012c1f382a912ee1864350823105761b72118c2a912ee1a4c2d285cb0b9a17144da83810db219f446c8619108600a401683311ffe20dc4198fcd216a3f543d5881f222e073449d8869071606bc1d9826f0bf608c411a8305070e084c47e43b386b20d6c19a83051c2a23f21c5c63700e6198423780a304ce17c470643818c321a8415dc2c5113e236414683310212438c7ff42a98c321a4c27686b10db2227c16288d922e20a34016802b0eca0aa4027c68f12bd012e1f3804b009e05ec1fa82bb0d260e04879897c8703237c1c586a90ad22594247868b0dc200bc01587250ec21ec41d988d3095d0aee0bd802b0a72403435686930daa1b5c26a84f309da43241d082bb080e216c45f832d03aa0e0419b8da2880f00ac203892510ae) (ReplayFast.packedGroup 6 0xc1434881b5165a2cdc7c3850f0c12184c2fd8fbf0a4e2c54597808d08b22fdc41b879f0fde09cc2f19166836b1a440da8aef1f0e3efc2938b77071a2f320dac19d0e16400c18286911f7e06d481586c115d106d6109878315ce2b4c3048bf70a320db20cec657033a2bac0ce865714da195c34781b5051e1b940ce80a10e162c3457a86a3091e3e1c13b8b030a4e15a457d87d7100106d60ce90030636195c565419d81421c2c801831b060a195c348913b033a185459983f5167a1b8c35280f70d1e123c13b8511035715a439287610f62131c0e186091f0e160c28792e4833b400c32b80a1060a067455c8325251a42e441d906f04ee2ac20ced0030cae02843858305033a2fcc2398325217220ec13b906f17d1067632b9003060a028418d913b033a06ac0da8277182106d6247868f0dca45742f041ab8d56195c801830501420c6c89d819d091e1a3c192931f106609dc25f902b133d06765eb928d217220ec25f8277179d02863859003060a195c34882c5067e3e1c0ec80a103560fdc14981e7033a2ae419286a504264a343bf877d21723f343b7883b1f7e0afc5438fd1085241bc0da41e783b2195c80183050e160b147c380a1067e06ac1fb8bd7251a0c9485c883b0a4e079c861419d87121d843b48fed0f7211cc293819c88e74a345f9419d9fda06749468c0487ef2bac57a8a6d07121da43dc819d0a4e2bea0d5d00d218a01dc8af81ab179e293c5588389245a440a0d5c2930dca15a41738a33147a27941c4848f0d1e448a050c0a103b21b94801834b067e0b1438583050d22084c0d5900d254e431431983f709d6299c5358a6308e63efc53044eb8c66431410990b30efa430427589e313b6277c300c48f0d564582275c27506423ce21fbc21309d506ae0ec82130142400c7c386f5058a1c2c18281ab07ee13ae1c4828f0ec23fb417443f78426143c3488a7114ce149c7df8a6907ee29820d5d0031f0e1bd438581ab09d517863be8e1489d713ac0ec829301421b947c3900306960cfc16c82c50e160c1434885e107121da43b587b90a4e0b0c347848f0d56067440d86728bc3084c5528ab305ce27ac55986e50bc22a4431b904d012e1fda2f0c4730ae73efc54444eb83b2400c182878285c70e3c40187bf206d02860ec8f870d22149c7df80a115062a541c68a6481431a447df8f870a4e076410982e320061bd42878305051e13ac05092990d361dfc3cf905b0ae6403429f8a228ae72f3422c827289d7076417186911f7e0c8c5778ad3201a1d744f942e383b2400c7c386f50a1e1c2c182869105c60c9457382130a4e3efc5748ad307ef2fdc1b6c45904e620da171c70b03ce1ebc0ec9003060a1d0494c90b91076415a11bcd731c9a059c63741e7a0061c2c7c386f503571a440d541d9a0063e1c37a834b067e1c2c18d83050cae1a440ec823705c62cda0d5c5b903ce06ac2bd862f14a10b8e59985fb165a143c34885271f7e2cbc58a8bf708b202341fb8836846f2b0c5968b33201a1ab495390c5140e4324319851103aa09d45928b8f071e0db478141d99f0e143c8019227069a0d2c19f82c50e160c6c182865703b2403435692a7218a432430786330a2208dc347851101ee0b8c5658b3d2276283c8af8b2b03aa123c2b942e381ee14441718ac51412075413a8d9c85c703dc28882e304ea13aa2b9c38f183a4942275c5111b56367412381d519a22b04922838f1b590b8e24789ed140a0a3417187270ece1694976423794f229f44ec8a750bc217ec108827506c63a746ce87e102ce08da0ecd0031f0e143c385831b0cae15cc0ec8a8114f229f427587d30a4e29ec22c8fe083b315cc1f182c50e16400c18d83050cae1a3c30086e30c8a2b2c59e913b03b21a9424782e3244a1442300cf87058a1c2c801831b060a2cfc30082e30ed21ee40ce852716911916162870b20060c6c1828645158a0a3417187611f7a41da322c0f70ae60f8c7c39003244e0b1418d83050fa20234293873d0e7515ce801831b0e161f0c16283050c8a2cfc3008b2305c615cc3b48b490faf1ee40ce46458e16400c18d86910c8a3efc58b4645a006489c162831b060a1a443e88fbf0c891f46351848f0dc603dc34782e30ec2307c39247c38d221ede7df8a728cb33b0c6e581531d010a6e00d829a81430284541439f820644840c2818b1a010db61b68659073d1ebe35286a10d462bca3d5c54d1d191cee147873a8f4b056c0aa8d868f47032c03947a19b2635ec0c28d668f373a343c3c1531bad1d8e75b8f5d0a9a3d62374ca95178e1ba4517475d864e1a6a3acc0c901960d623a9c3d30ea318bc22341c18382089414dc01905351d063c18a648e7b116462d80791bad1cee1468ac68e730e140d5472781ee1a3c3488ef90daa0b1426a92f08e2b06a40a4923305d11c2e358900306361a443048b8f1f7e476c0ddc65925920e0c0dd46f98c26309c53046e9851e1a6a258c48f25d612c2360c3070f051afe04f870a8b170cac2c546a982da31da34ec06b00e20a22336c66d23422d0a336c02716321154589466b9cd63a3431f8e928c2b3b345ab458b96020c8c5a4450186620ccc4eb4437886e2d245808321149910de21b8a0b065e2b1a21bc329064a27da1eac32d064e0ccc56742eb942a0cc44f640a1814220cc9ba82eb051a3b3455f42eb83b2)) (q (ReplayFast.packedGroup 6 0x76a3cec15302d239da3bfc14509ee44d48068ff30a7e02b43dd462d8c5a39122e1c7b90cd6170c0a9879c853b1dfc6d3829d1b291ede10787b70fc51fde107815302d63a42107c20f1cad1e863d087f722191ff60ad815d19551fde3d081530fe7059c63b47f19c86385c31f8e3a8fd70af415a8f4c8fd338cc70782b11c3d1e6e15882d4820b041474847838f061e6a3aac75504363af23f1cf7702ae3a423a0c7550e823aea3eec7b90cd6061427586450c7e390a3ecc7c31cae380c0c98ec68faf3274664863f19811f0e3e18e85031a37ba3e1c189207910fe3e18db087f710fc1fd47c39bbe18fc6eb473d830e35122c4c66b0b121cf40c4863f1efd1e1e7d18f450c7e3eb23c1c7870f06362a3ddc57b0f761f0a3e9c0270a591e1e3c3879a8fa3081488f47c39a06062c6f747bb830e061467a4769968a1da23cecdb10c7e377a322c6451cd51e6e7458dd502a63b523c3c16b02b235d23b5c79b1dad0e7e3dd8eb0813b1dac1cf809d22411da63b48ee08b8719ac3c387b8806f170c0394035806e00d43ce8f368f7736c40a98e6a8f73406c75847b782d605c40ac8d708f6737fc0cb8d108e7b1cf474181851c611d7675f8dfb03263942262c5eb09891d563aa875d1952055473a475582ae05c43aa47158e2a1ebe3d7816f02d6312a3b3d2bd063918b63b3862d02aa312a3d8c15302ce31c2392c72519b51ebe64d81671b5d1e8e11180248f3b091c782478382be39423bfc6f905460a7c77344fd80ba016427e477180d6019c27e476b873e37aa34dc69b1da91da64058d7902aa31623b3c62d1ad91d8663581671add1d760b7815918d91d560b68c748e8332340b08e548e7b06240c68dec806f00dc01a473b98aa05bc6ea47159d5a1c546c0472985660b52331c73b0e52198c62281791b1d1cee39d816d02d205c462c473ba5b605ac0b78c4e8cc705dc3318c8c8e5332043318d84877f0efc1d0472782b63222392c16702d630fa042c085015d1c560ba8c7c8df33ba479382a11b51020e00d808324450db61b680988183030437c470b831a062c69e45898b1206240c28e128b13399c0c68de2818303042c446f98b12031405e8c888dcb00ac0168029188d1a8668986a11c011b061e984468d43065c76242c39ab2361c0cb8cce857f0b0c15f469b9d5a18fc76f446799da119c71542bf91ea0afc67b81971bc102ae0558d8a83df07bc0f98e968157360431f8d9080eb02ac39480748ce734c473581911c2d195e7588d310316385a322ceb1030a385a2b6c56d1a8a3b1c0c58e328c4702fc0598d4e8c2b049447f46099bd2063473f45e3a00e1c442f3826c8bc3010c3d142c3857e0b0c0c7818d19bd176e1918a008b3b0ad416945898b1202ec0618c988b1331f405f8eaa8ae715cc686457b9cae34540c88e028ae7119c75f44bf9a9e062c71d4485897e121466544eb9d1a3b5c0c28e3a89bf037408544cd9c86062c6ab44bf8316063c6b044b1831a33ca243c18b031e38c2242c18d19a911ce267811488531a4c2bd43f7805e137a1fac041007e3a821f8c3f11e5607bc77743f183e207cc77543ed9e1a07a479743eb899a160216bc1f105ad07ee0fd81da85a34974168424d8d4609321c6c333066227ca1c4c33324290db60cd845908aa2d92192c6b709a50b166838e4b032237da161cde51c9a062c67c42bf857e06540c4819319c10afe47a8187030a33a212ec25d0b550a4e68c8d2b045630ea13bc2770526331c1f58cb485270fb41f78f8e84ef3e2c66083f11f4508be0f881f31dd908a611782290b3909ce3dd8c9c83b307541c781d8849f1fec8d2421b9dc205e4647420f9dc2057c6c941e78b1211f423f85db04660a141ac41c78276035c0e341d9813e188c851824f0ee2178c45441c18372072a092c125025204ac6c141b5990a08ac74c41ad8dc2451a0d5c6312599028603b82cb0335009e34890030636028401386ad207618247c38fbf037606b20cec681038217ca013d00306360c14348819d036a076434780f70356009c8fa81e7164617ec046851f0c123e1c2938b49227e116461541e7a05606740da81d90d1e03dc01382930dc6123c0d580a120060c6c13b851103ce1cec97141e78356400c18d80a123ea06740da81d90d1e03dc013829304ee14442b486091632147c35186e30eaa1e744f0905b14162c9c3ab873b043612c41b8930e804f1a447df9003063606ac38581d9036a03dc0ce8657162e02343048f8703ce083c1088a09162e149c3ab8481004e375c0c18cc083cf06ac385900306362cfc05081b5162e09dc28886a11f0e182428f819d060a1a4429381e7167106ae815870b04e60b0c13981d9036a028480183050d220afc13b8bff0d4e123c14786e501ee1a3c0d542bf842606d40ec828f01ee400c18285150e290a4e28a8bf70f6644fa139c19d0c2642fc0ec81b501ee1c2c3488f870a1e09cc7df8c17090909ce0508277033a1c2c80183050d221e0c1098f870a1e18243d78fbf15aa079e22c8273106e42420ecd02b033a400c182831b0e1606d40ec861303ce147c14982bf217e2a7215fc459057e1e0c53342bf89ae121c5fb429394f229ec26b87d917ed079e34887b70d223efc37c41d98d222a04538857320560e3455741b5833a06d454d9003063629dc1828740836b067438590030636) (ReplayFast.packedGroup 6 0x1c9468845e1973211345dd45d18c520eca2c1caff05962ab22bdc60b1cb1155607882210f460c0a0eec0cd03b9131e0ca81971bd512b631593aa891b12340c6818b1a811236717818f19e1111e34c868923160b2c9054371986e111a155c341057d09fe31486c0801b003427884ef069e0d04155827f0cc21784022856c855700341a78341099614ec3d6856c837f1a3454a400f8c3249ba006c53d0d62003c277800d0d26180c0df924110b1003600786b109de0aac32e847b001a1a4c36b8233002a080a155c5c5001d087e00d821e801f020418284d5001e0aac1b88147091a1cb45e3448d8bfe009c29686b1060a1a2c29086f1104e1e442638aa9170e03dc2aa84ad01261234237807f0ecd131e18286cc86e3003c040802717aa300c28a852d09aa2adc07b85d08557009c040830517f630645eb8b990d1617f437888290f3e2e64602853b2385003e040830509aa0aac41d81470b061cb457d8aa9178e14848ab80f7051a209c3c88765001e131c1b8857a8e5b1b3454b8aeb0a364a8c8ab46cda2f61e622c1c0270102300c55b8bd50a2a03dc2c183430d6e0cc458546b7800e372a2c1c02717aa03dc60185150352001c6c742ab804e020418284d517f630645eb868b176e2ae48ab88270f221d9400784ad06e219c4155857b8386182c83341bf801a1a4c116911f037d094e5fa825284b309643d6440d881a21ac22a8b68897f0acc6de40818a7602041a0834f069612fc3ac84cb20162c1c4dc801924861f0c43a910b10ed12fe265808106820d3c2b644198bee1d2c4a6432f86460cbc175440d88b221aa1e4d1310482091469140818792141c04043ff9b9a32cc0ad8e8484e709cc6d8413d9cfa32b40ad8dc6810312fc040813d21b21cb42658261868604fe09f82610326065467a42619a06065c6f7413f9a8a38cc0c88e84810315ec25f813f01024364099881484bb026410a8b6c827f12fc04083cd21b204cc92a8419027e0e0c29d801d04b702a43dd413f897e0f341e480810c7210642b790d9027e0d6403685d3026649543dd83ff04b6097405682610819096e835825b06f5106636684bf0102436431c83cd00da174c35b83c9083214b437986f510aa160a20cc60b07ae1062366c08110e50e4e1af83a70725096e12d87e2810312fc366885f097e1ac436680810f4220568e287ba8f4301ec40a40818792020428387ba81031ac425f86cd028e1e84040881490ab447c8ed481581de054417991da897f18e442a84bf102921ee0ad866a897f13c425f8eaf10ab12fc42a887b0fad21561e48147087e056c283866a8e5b13c460a44bf899612fc2bdc507079112fe31c84bf0f7221542bd44bf8c721cb425f81850316215468144bf8c7237bc0c3885519e90f261e484bf10fa0f3493a487f998205d46eb487d90fa0f2443f92550f8121fe25f83c921b204e4107487d897e0f2486c8139101d21ee0678e0890f318ec407487798ee31940c98cb290eb37346bd81931acd215621d8854897f0f2492a8e09099621d425f88750792495470487d70f0e05bc3dc4875879221ce31c88158a762f62402c685224d1a862488fde87931a841e486cd10bd1a8635083c90da60d6401384f100a206cc06485899f0a39040cb8d5487930f243c386a1004e1ac402883590f72124436888050d02162417988728e5b132c3ee46a186861ac42488147102a1b3439688750d42203a43ac7bb238a203a40ac34307922052439c0ef1ead18560b584848243048430a42d782460b5a025c6b9009508e62fd823890e304bc60a486f81c640ba20fc119083d210e067884289bf046426f486d826a381a101c2030395166e35b859a80c7186c031486b9766113c5c643c98a760f22434cc7704563972433cd551dc2061c748486585e20d621e4c4ef0c7243b41e48863828e203a1b0cd2906c233940c68d0490c30ccc19582ea900b1b4442f46a18d0203bc40244b18d42121c258485f89e220423caced10f2a3b2242ec60d0be5216e79582a11dd5216634985cd0dad0f261e4885781ae122228ec0990a3a2e2242ac0cd17a5214e62e81751ab1214661a8175199d213e62e822b1be121366688d250542345a3bfc275149907be0f78e9503e23a9a39dc5e70bd6099238ad0270cc5102e205869ba432023a055c7150efe18fc055873b02ce05ac65f40ab8e2a1dfc31f869b015605d4644484980564452423c5a105fd21165a98ee1198e05547484843a456464225fd1c5097d20563dc843f02d61e1a409c813102a364a409c16b102521063eb843f02ea1e1a3f9c0bd017e3d02018c0311d7914ae887852b0fe635ea41fcc6502ce359a41dc027063920b60b6816918b5206e18e835a8ec31d840aa815318991ec67488ddd02b6331a393c7271aea1ec472847278e4e1ec40aa8c548e4f1c9c6c546f9a50a3af214ec29d0df120660e085f2899b14cc26684f68eff2d147d644cd8a661dfa25fc7b9099a195c31f84be902b05c46e2481382ee3af2407cb452665203614b802490171a4c0774809a04e0d62403c60b26351dfe3bf8509100e1a4c35680ef10121a02403d00d0a7e1dfc5ed8145100d202619b8f56900f1d7c2b641d9865a0762402c07b05e6054225fc4bf1dad200e570809f13ed1fde75b8e03056a3a92107c7f7041e37740ac8d7a8eff14cc3bf47e3837a))) (q (q (ReplayFast.packedGroup 6 0x24767b88f350c7e3de248dc1cb266d246615e8f0c8d531aa46978e568d53055c35449179d6e39bc0aa8ca292233d7c6de8175194522a691b8179915224640bc817718b5059648b891102ca05dc6bd4919995605d46e249179cee37140af8f7681130224416479d8f3a057472b482d806220b464781731b2524560ab8d7a922718fc7d549119bba3a440ae8f76917f22fc4ba490f9b623ac40b58f44921b0f2479c8f09048e34c2485c507101d24263cf85d8920f3bfc7a249058bd643fa480cdef02aa319247fc3ab07623e2247ed0971ec923ee08080ff11f3019c93848f782de05ac61848f59aba367c15e8db491cb0904472412583e6049213ec24504f907a60f48c7a91b332a446c8e7491e708545e348f19c9a057c6c348ef876a0ea47ca48ed91da05c40b58d5e91db35947124591805600b46be40658b22019245fc8bf18ae05546bb48bf82ce054c63941e983d231240aa8d6a83d3059c0a98c66824b07a472f412182420494476479f863222fa094c1290f3d23b675a81238246049c6c648eb987a23ac68744f194b606dc82544ef89e213bc03945c19d7239c40a98dbe806f170401b48eb82ce3362474c68d2745239e7398ca702b63702472c2451a3d0cee19d822b1b2d1c9610281ca881b103439248e38132085451748e19d36026246fc3b509d1236e64a8d268d37034434d48d982b6370a46acdbd1cde056c65145d98bb239da469c2051033182c40c45d98ffa371228ac51b0a2a2bb228cc51b0a31093e82385d9049d16a62d48b5d08b22ea22d4c4550b5123367d48ddb198a141c0ad8e8e91972c548528ad29193322c0ba8d8c918f376476c81671985126691780ff09323f7a20cc275083111362268b968ecb1d9418b831113b123068ea8183041d18c618c8630917f0c4c1868a7e91670c6445948bd8126007400d92c891771da41789124900320ac3468faf0bae200220dc4770c0e106a45ccc5f194922ce1898abc915f0c4c547463186262a8a134c63104d122b675e8cab02aa39da455c63b0a5522a66638f7702e63772453ccb31f0a05d46e643958c5e0e542e09304826304c48e948a5936240c48de424380e616f412144b78d261b52229c68b08a50abe97c82af096d228e33e86d889371aac24d48a198021b52031c38f00c5227e2d281d090e717fc889474f891e1d3a0d6c68d035906fe34581be8ec31d844394411812a023c069919d0822181c03f8414910b371475e81531ced1b7e36f8eb08f4b32ac4428f768d971b2c1ac4237846e1e94641815318a121ce6c18c7f02b63922409c81310e63dda44dc0d117c522663518af0912f17a42f68654912b19f436b48938c7e3e72448c6770cf61b5a447ce711b7e056c652487b812a1a6e209869a8faf10fc43d87d6812317a42f683d70121222e0f581f31e1122064458d868ebb1a1c28644e191021382244c06f00ce122219dcc4f06763242396c72d0eb913865b584e116fd131e2638d411c5e064474044c7898e34040c98cf0911b223427084d71541223654984dd1531222e66781951ad11eae96a82708c1318247298ec1032637f22e4c88b0b9238b40c88d3e8b93064c0ca8cee8ae31eac72b42678c6e07042b8837b04cd171e2e485c700e511c62388ec108e2394c0ca8d0e85ef465c17b822301e20092445ccff1cfe065c6f44889831e065472a426783f2099a3e1c7c31cc9221e45e810912911b2614190248d031b3c36486809103137426b8b728e83395c68a81951d8d1cb63968189030a38aa396ce7d031a379a304d14d0c1111c62388e7f030e34fa238c189031e33fa061c0c31d9a11c40618461804e1472061c0c308c222048e2874088c3030c440872d0932045404e40c3905e11c444388810a86110c21091c5212621f47b98ebb1c4a3dbc6548f6b076a030c24987cb011a118243ec31910f9221e4178881020d1ece24687b3265522064408471094e3f7c24c85ad0a3a1edc20e82db01f92206440821b149122160b78ebc91071a14952458b8b162d241988ac691031f0494a881290fb0c4c55644a7a5022e2c28f8bca861f0c3c18a84a6861f2ab41878a7a894f0c1c5a3440b894e376a06cc0d9081521ae15980008f3f047c3cf40d381a6102a3cfc12b1be9046e093811b1c39102e20580788a733ea472084b91f3511c63cf853908e21524435850d0cee1bea29cc5490f3e16b4238886b0a1a19dc33d87b70a8201bc0338539091210e4205874117f6146c28a88590c262cd485f8bc08437086c0b68171198d21ce4098ee102d2377241dc57d0ad91e7e2a492c10f3d09e613c883a90d70f5c1ee848090bf146c28a8a3690b3146c28a8bd490ab38d47d245e181a62702206c40d0bc120ee8ad807684cf070413347c3831a063c67745db84ea28e2175c5db05d51e8608e8dfc8e971d2c27084d7147d1d2e51a84dd145911c62a487a108e21d2c2d647a3843a0cd44b144718a9211c43d0c4690a8511c62a1847107ba143424c80ff0f6d11c62a18471138218a433187f501c20d6c32880868f3f48bc3314799a2722c823b3c68523311d964f48a128e9748bc95786628e5b14341ee85428e4b103460245198a322e022a4c54916111bc600486d488f711ec23a80728d9b01bc8f445498a923b742a38ed68d8317a42f6865a86e318a423483711609036e23d80da8bfb) (ReplayFast.packedGroup 6 0x786361826a806b141c050834f214241fc00e82f106360c3c9008627218a1ad48e880ef1dfa424c02887ff03c200d2187c0a1069e0c3c8499291088a03ba187c01d0f4618e4050834d069e428483f923705e20c6c284805107fa0ecc314854306521974187857508210c3e1f886e50a86229c488833b087a16243378f451f4604ac26780b9061d10468bf84d10b110ece285801d0c064cb2194c6c30b110c3e477827c858b0b14892818f032e214c3d942c58bfa23dc42840618ae23a3a010cf170fd638ca00ec061058a008447d801d115a1aa2010c061003a0d3c47d82c5063a040407f806f00da008400f81cb061e0e0c42286f5266d0c3e2948498858b48bc030419d9a86121c7624061803a0b1403080d509fe06748e28349027d0b160ce8061003a0d3c8018908833b0074813819c84b73ddc7ba85471ee10676283801d00c20d3c0bc406180c2067411dc8850f3a24546c9419d80c201fe283881280c3007418e8061204e235c968807f04750186485852a803b0074030891f244e018400e819d1e46471404a808f003207b412d87230f3e2484162851c84b70f5c12d41bb80de01c416e41b99d8e37340a98e84833b018400e8f230f8102c65f683290ec901ee913852a80c300747e0801d244e14ac00e87f50a0e01841a6817880c300743fa890a803b06e40ce886d0162018429e907f1dfa01ec29f926723aa007400d807f073606ec1a9825b863a08ee2948fc91f7d06ee83f885721420d0c19c87972516174c0dd419d833a143c030853f037241fc05888570a7a3bf4850807b047643142e992350fae1164466423b837201ec1a190030f3e48d42ec419d80c214fc0dc907f0162215c29e8efd214201ec0ce8353218a0c742e9923504761f5c388900708b217b48e7928f0b9108ee33a867b18521bda0cec1b900f60d0c7c3879f246a177a058c1b900c2189c05880cf082102c603081b900f614fc12d80b106a60c3c75789310d9902c6030807b037214f412d86270a7e0c7c1a183390e1a02c448283b3204614b2058c5030a0a143c83f8efd21423abc09a823b0d9a1e5c3cf819d1032239c341829d0161096e29f825b06a643e4187867b1d5e3f7c366425b86861c349bc879f0bbe04d412d8eaf0d8106e61ac835b037224c4030835b0e1e06e421f831d01261bd490c4459833646ac479443f80f6018429f8359067214ac1b6c25d055318ec3dd425d815e1b1405641b980f606e4030853f0a7a0d6418f870f06721c3442289b904ba024403381130f750976069850d04b613dc33b881b0f0615247df836d0cda0854374825c837301841ad81b9097a0c720dcc06106b60c3c1ac870d0c4e01ec29f83cb055214140dc840924410aa606982a8861f189c1d9831c8373193429592c7037201b408041b9a47a0d6c2f9830f03724cdc18e430f86b648f448d831c81630264058821502922cba154c76904b60f5c36086cd0201096e286867725e501ee03d82a9246e092e2838225a50e05e2077c6030cb500d601a88e30e963e046a881971c7901ee1ad821f0a160184050807b06b21c3c19c831d0126089442e40e181f6203a050d22f1215018605090030142124412d80ef20fe42840d180e106a6059418f85050a06018448480cf09fe38248e281bb0ba61d442c785a1233a47520ddc5d1087e19ac0ae891c80c30594287844922c617645f6830f00c244a2050c49104b603bc07083430d2a0c74050824b23a902861fe907f21423e1c28785290dea1bcc4d988d5119a1d4c2e980a10a3a06ec22c917709c11d4619287510a851e6606784ff238a04fa3a9c7d703361af46648e9302b6377a34ad07f21421b0c42b843b04c117460cd912926ad10e621c885687fb4954704433b9f5233140ba8dda84b703bc248825b06760ff48ea860712660d4a1fec0cf09fe4714130433b819e41fc1fe8cb10e4211a404a425b8d2a096c801429d911a0c4c19d829c84b71a54302849101de0d0c3a985d10d8242342a18721239e1bcc12d812f1269096e846825a8ea71a5424880ef20fe42843618f870a523e5c09f4695863a124407089088bbf014446c4329865247bc18b85de8c1b1b34757449181de4a1c24845938f322e72248c2a90a0e03840bc42a98a0e1e82135c0510b1103be07788bd0a0e038440740ef917a141c248853b0552007c00989370f824b048e292af00d209ac0e580c3063a183434a9053256e03bc2c98752926f0aa400985070a7618a43e092c104d60ecc18e80c2917b038445e852a9247248c64348bd81c20d6c18e88bd041d206e18e87b689231244283835b0f433e1c18e449181c214ac1ad85430922206c3d088bd8dea22f23cac71f203a1e5249ac4d1202922f629486f3117924ce846833c8f431a849a940e1a45e48d4070425b867a04fa070c93306b6038407f8021003e039409483dd0a1a1bcc37a92c88253040431d80ff0032019c12d40e1926603842968844823704a408d87a11d6924ce91a849906b624c6294831c858b06a4162492f87ba4732070c0e110da18ec40a492b896a150a070c0e10551249604084cc915b035477d46a98d5222b2050c8d501420ffa491c15b1b1124861ab87b70e1e3c8c43d44118b42104248fc0cf21b904de09b82dc9113222468848e58872034a050c0a100ee0c8c53e48db91ca236a489c9131f41)) (q (ReplayFast.packedGroup 6 0x6403380a8859b4724166429d8ce20a721f4c82f0ad90b3616682be87a70a340ec42af8d0a2a9c41387b50dc218442d382af09550ece30987091299094e3d680cb04a50cee178856c82531c04430406f80de14c42838128864b0c94295406f867601ba1b9c67911450cee2978507064b47243dd82cd82264bd408a42bb8d9e0ab2049c31f0125079e2b281e684fb158421c412b823a09f2091c12b02450a763538ff685131c543db427d83d61672139c303063909b621d9260801b13b4006422f802608ba135c02918f108be02c80fc8377141c45341b992ba12b20c1d1d1027d05ee7bf854d1f0504de3f482b31231049e1968327158d041623d890481df049c19240a180320452037c5070a55000600e8001006a01bc00b85b5014219e47a380ee81431c4c18085ef0446168434d92671e9501be00b831b0039005e00088fb00de00d400e9197002e0004050840f0476033c2d083010cf215ea078c88b07d903be8ea809525a23d2a050c52d002d01be03780170002007419b80a110da060c787840308264ce40bd82bb026e0d62050c035003a01bc19b8001238a03c400e800100de0cdc01a80ef02f6005c8628cb101420d640dd907b0b86001a050c01d000201bc19b803501de05ec8e091c511ae1d1c00c810d057d01be0008035238a01bc05080f1819e13fc09f40a180de000447d8035000247140dc80938e82063c0c48d0280df0074000809306860bbc1a0810511f6005c0008409006a007400385c3006a00048e287bb002e104c204840f07c602840788543022624bc037806d0ba5041600b80930002104c204840f07c600d48e2830f11f60284078c4b50f7606a41bc84cf0f29024e0008035238a475404a809300ce006408687ba802f005c01a801d01e2041400b80350002007405783d3045e03442d08fb6845f00d400b800102ca21b4913835a820b000401a8017003a48e42d64017803a005c19b803500024704077817b020a235c1a78747003203f41074105803a000400b8337006a471411780cf09fe0144082422f86b23c8c0478019205e083a0bdc6270c0e034c962865a81df475404a92d11e460d6200bc01d000200d446080af11ca005c1e9875d068623ec10740af8d42150a01ac001250e00d2050c099042a2e249088ae911c22f2c18b888280f7409c1ab40358002471401a880907b615b201ac01d05e248bc03f4001815e48d400080350d510006057863b00f600d400e8001066e0afc19b91c104ba18cc21d84430e2219f418183e91e461d62000c01d0c7600d442280070fb200d431d8147267e2d4c3dd801d06360c1418f8335067e0d0412e89170dbe108421d844303e603043ee801b1ffa02840d48e031da21fdc000401b8036007c8c980a6815f00d400e80af01de03c619b91b281df09f48508035003a02bc8428fc100f603bc1a980d5051103be8508035003a465c84281db1f8241fc0d1831f0692400c00e8179000e05e428780350bb200748cb88b3039621f43098fa506e620e422484550e321f5c12285510ba641ac14e40af803a09f48508035068608840e5834f00f609cc057821d06060a644fd887510ee056c43440af869a00d400e88d521420d0c11081cb069e08bc83f80af120e001c07889fb01de0a648cf40f187fe04fc43a88770192473c21d844302b61fcc70484211bde3a3c4358e8681df1b0c8e884d1099e1f5c77985d2815f007418d8050810b17cc1bd808480f701ec3138035003a406490083370cea19f433d86b52366470411083030bd617c411180af04d60d3c8e880ef067603c4757805902f6014429684c684d7007403d803523820cdc900867d060617ac11180af04fa18ec15f40af815e09b488e80a68143026435d85830dda20847de91af04d62c0203dc2cd003a00d403d9197076642840e583f105fa0bfc05086790cfa19fc14c8223050e13fc70481b309a60164012836517690fc601a801d0692465c85081cb04510b361d9923500f600d400e83b320fe3bf484281650a1e104417e8679213a0fc42ec88cd07fe18c445984dd0599104600e8ecd0a860ecc1a48b05006a01ec296816487e321f42ec43b3806a01ec3544325823a04ac6fe430fa0ea150a041cbc91cd901ee01a801d061e088403d907f21420d3c1d9813f0086032470483f1239e4d7c0ee85430c56087413280830cba1a1c19243f18c5210ec077433b826a03f4757829906750ece361812f120a1c6c0864325a3ca0c92135c2cb155d01ee01a807b04d50cee482830284d70c3c1ac8283006a007418d826b06762d04136433b8a560ca631d856c861f007418d8035066a0d0c1a0826b04fa18ec187825d0f750c3e582852c84fb00d4295426b908a00d62838034848b0c6445741e181ae407a050d0a1211e0d4a01ac035115200d403ac21b0f4900d628380a1069e007417880352522111490682f504ca07e421080c91c1221c424e9093069a48dc18d88a712220cec1178051198e39047d18f9b017e21aa01ac03501420d341a790a120fe48dc00e82f1063601d486285d303c2091402887870336244419d86bd1f59091683f853f10ad078683f853d1df901d6050834d069e428483f9237003a0bc418d88a712220ff419d81e100a204ac21e8ddd198e3d146aa8fa30056188c0f98245076a3ec403a827d0f96108422a892b1819) (q (ReplayFast.packedGroup 6 0x124022853887cf010c00a8049008a33f471b43c988460052100c0430401082e340820a877f1ac4237437181da20340a8435f877e434436a42d18a4e0002150c8630acd09fe2b9870b08cd08d631b840682f705ec763422f9d8e1cf474241d381923bea0b6d32d010d04ae290801680fb403400e404780fa150a00ac12b1a76005468a8169045e337200ac0151a6a011c691804519ea0d441a380df1a8a098c1e4884a8257005469a834d1a2a04ac00a8d35008a33d4009902f19ba06340a98d450fbe340a095c12b002a34d4022816d067e15b20b6c12b1a2a31040b68d3a8257310400a8d35002604ac8178cdc8257005469a834d02e634ea00ac015045e33740228cf50256011c11a84df023a348c0f582d0802b005402d835f03a504ae02c80130f1a04ac00a805b0542074e0e58d1c8257011467a80491a9612e46a984b5008e348c1b881d30eea04ac35c84fc83a701246a58d4f0752011c0228235107a33d425c8d531a4607ac08e843d03a63ec468a855f118a115c22f845b116e234413f88b086e3011467a80491a9612e46a984b500b201742ae84f886bf0164009889c864f471435440df86e23ac406f8e17064e0f9c3398e6b03263ce406483431df60d7c79a43e786e23ac42838f45064e0144013803487af006492343b78b1e110486843af8876077206fc12f064e06cc06f83431e724a4c73580c9032a34c206fcf35252639ac06f835f82ba36c206fc0df23210c9e1af8e17064e0e7c7a2815f1cd60f5c1db439f8ab601ba1afc3b70ab615841eb8f450abe3d0c1f38db1084e0d7c79e8f411cd60e7c1d782130856100440e43af87c60fbc4218c9c86bf3d0408f8e6b02060ebc1af86731e7e49ec21544279cd6109c215c1631939109e25c8f3f020649ec339441b80e207941cd835d07ed0f9e1eb8e6b02be3d121ebd2371b62156c7a28175250e32721dbc3711d610e7e1cf83711d6248dc08186730a6a324c9af439f8c76385a1b8c1a3073e191432b91c5193a05bc1b8439f834618ec4878507073d0dc62838f44864f18ec6d8431b836206bc03942e98ca6159a04ec09d05e24b2a148cbdd20de2f42100c0450f7500ce356803321f103462e280d10aca2f9423b88970a4a106c02c805b00ba226a068cbe508ee225c292841b0ace13d427980d100b6226a068cbe508ee14942b388970836181c06885f9040227d211acd23056a33d2019c08d068a00ca10ac6ad08c508462c0850c83871acc2d1409982121242046c533000100ce29e86ad099a118a00ec099042a005e0468bcd003a2cbc80c808d179a00745978033178e013c00b4033864e28bc13a8bcb06322a54108849f10523f343f792dd006608e45b681c30b4a182c4fa8016837f0c6c9bc408d89a62f2c0468bc7064e28bc19982e910661c5c24f8a94811b0074597808d0ad62f2c1938a2f0666188490881bf063208d20dfc07d173e2ba41938a2f0422209414881be846b026434c880480fb11a46a4860707ae480c1b8807d0a76112a046c327145e0ccc310921116da0f9c04686290422134c5e584a7063214ec5de83b70ece20dc04c8fcd25ba09bc92d408d978e2db41938a2f0666484484c88371f9a1fbc2138bcb0422023413a8239046a16944674427a5020c641d943e796da0c9c5178621173e027c1e883e7178e113c21387a920090f9e54a8b6d173e0f441938a2f013e0ccc31086e3242211845e583e7106e1ea421583850a0a2f142b486ea8a0b136400043e7864e28bc199918720de1a645e283e7013111865b683d1064e28bc3108317250245ac4528829104202643d48fbd085641bc1c284d917890c9e54a830b179a0c9c5e5846116da45ac4108fbd0a0a2e7c8b48ae88a0b2a541938bcb08c22db48b588211f7a0c2c5e6801d165e087429d8757177a2fdc3018bc688c30c9c5e5830b179a2a5400e8b2f043a2d345e3849f10423ef483b8ae8864f00747668b2e86174034000401d803a2a520dfc8b5178900760df8bcb003a0b7c23041bf864e00745e6832b051e06fc185859e864f463c00ed211003a009c8068bcb145e461400e900d064e28ba00ec2df00390ba66098b9f0a7617545de421385d22e047c382e91702149c10942e985d22e0c276c53304251066037856685d32b541748b17062216543458b6a85d30ba45be841904de0a0c50d821315aa0844276853116b913b6198902d22d110661748b7d0c060ba45be8419143612663d1908d0862420a20ccad504260ba45be910916ba0a447928b7a85d32b54198878f16d5084e5bc84d30a322e045428317093220847de8fed04262c5c1748b8323162b52174c4d317022a1418b801716f2134c28c8b81201a013c29f8a1b16fa16a420c4213851e084c17444d3804e00020e2c32b061617940e2882110663f6a25ec6e70b7a196a256c5690d4e1d3c40f42e58c0a401c84686750ab24d3a0dcc605050642c419c908d05ca06e2255c1091c7e0f9429f882f021e3b7474783d5830e354a0fec1fd218d04a609482eb87aa0baa24cd1571509124634f87728833185c20c42ad855a1b62044c0890475121e178848480c71a9c031445986661afa21fc3db082510e61a2834b05f5104e432835a80df149403744118c02410c40f4409865a45021b6c36d0e3e103c29544038a0e395a1f8c5eb0bde19521f6c1150226) (ReplayFast.packedGroup 6 0x1e648e28157057e054c08988f90229055e31d886d057d054e17282bf099611c4183800102a6009c0ab8189031e33340b58d01002e14b4252840f19f5055e01382bf099611c44408017094a128c444852d081e393c0ca8d0a82a70b94763815702a6061c66a415785ca06e40008307057e132c23884d11ae6055c34882ac82af005c29684a5081e39e2027c04f02ae05a46b9430785ca14aa173c2e706620cb452642e793ee0ccc58042e580021ac4172800d069a118a172c001004e41fc850853d002e014417284c70a5a0b9c0678233081e211c2e483070b1640247b142e78a7a0b9c86e8e09060e223c2c5837305f90c1e013887c85cf009c850853d01aa21f4447858b05fe42143f188db149a0cc44fb42e5825e0004171c69310210ade91d852a853b053c01241d983b204241c7829c80bb01bc02e424d8ac601ba026c24d13b214cc2988a15140a281c026902b142626c4419871726e1093602681e78d720002026ca11056e0b8c507804d140e0b8c507852f1412123c1578a15231227b4126833d09aa079a171c02714260abc50a89dd10423ef483b89ec83cf0f240f38418856f284450589ed140e0abc50a80271426462c41987171f9d0abe1578207141d0abe29e8533141614fc5028a09004e284c49c8a0684872d2c2898c24838b123c2b486a705c506e632c909b11e1013e726815d1b0d002e0278b77001614f4276400b80160adc5ba85f703722864569832d038a2c548c28a82838b013c5bb800b0372286425a8243002e0adc5ba82e516b618cc5698337038a43145b792a7055e2dca172c6390842027c22a84810595090e02782428597353c8e7810f0ebe13aa15bc04f16ee089c0278b77096a2b4c0dc8027099a138425541b9856e06e45b542b7809e1de45bb41b9809e2ddc19c84b503723b3458a8ad302120c8c719863b23a220bc19241b98372013c29f8b768373013c5bb81b9044f14cc00b41b980162d6c0278b77201a2dcc5ba8685096a151427081c50a9d013e56981b916e61a64005861306122c5454183311da620cc766804e83732a0c0138b750d1a002c5698331037107169298b7483730c5c15b404f8e2e127c5ba400b809e009c5b98b711506002c5b781c516ee3b3458a8ad3059606e450c830705cd06e617281b8838b2b4c02790a51d9a2c52027c1c504862b4c0278b7316ea002c5b7861915060cc4234404f96e207140058b6f079201bc1138b15009e2ddc56986191ffe20dc85a831514320cd40f38370862b2dc42978b6b00162dbc88b858d0b4a2d6c23684a6844f071411382438a662dda113cad300162dbc195906f10663f548a98b74838b089c5ba81c516e2013c5bb8ad3231620cc38b84651505071658a822716ea002c5b7824316d62a0c0e28b77201a14fc5698a1907a62d6a121c01716ea14f47e28b76844f002c5b78b7516e6089c29e8b77214e20cc38b8db8844f005c5b98b7116d613dc270822716ee2b4c116c10907ca38fc76e8115022647cc417801900ce0fcc74780a707a9089e342800b16de429c0dfc8330e2e1252005cb71045a2dcc0df8b770d32002c5418227143216dc9a5859b16b5089e113822d16e61a242fa860516ea0c549528ad2844f126446541bf8a7a002e0058b770d662dac541822d16e62b4c87c9201063e2c54084849126ea1db2005c22d16e6002c5ba8b6b150606fc00b84e1088e2b4a0dfca83037e2d6c23691b8837f089c411400b96d608b43028001001606bc8dc846d16b6187c85f8b1500de06fa005c00b0c4a090c03484568017189423e800a845b1364932822c894f0f2432e8567050e0a1402d447b866a0a0c0f3865c86132a0c147830921a911ae48281c7172911a634486990975119e18182fd069e2412230c2870011116e099833a86e30a0c846865d09921cea008c01106e10c6e008831a88af004425e4105802204120e3c011038d00de0088036889f004427742438022090a17bc01105ed112e00885c6887b00443ae442b80221bc2061c0110185109e008847a880300442aa43e7802211aa0f3c01103cd0f260088564872f00441cb433b802215fa119c01124e5082600882088013004400442078022081a100c0110dfd075e00886e683170044925417180221a1a07ec0110ccd0226008866480e70044330405d8022190a02dc0110bf1016600885be80af00442de4049802216b2012c0110049011600880728087004411940159c7e380c2a68e3a80270224409401180b2015c02d805d17c6016402b80150366004c021804500220afc28380fd009100460b8801500ae004402c81b30a0e054617880748023016402b80150366004c0088043008a05420b8c05900ae00540d98200802b0f2400980110086011400a815182a21eea00ac0150aae0f24021804502e21eec909881282e30f24021804506761002024c01300221da41f38150802b075c1e480490026004402180450f76422c00a856d02a2141c0c582f1020e05c471341d78792010c02287bb0792075c2134401879208020ebc1d70a5e25ec290894887cf010c02287690cc60bc416243c98ac2156c2af852f0a620f247c3840108561484493888707cd10ae49f88dd02120f9a1e4c94912520f247c3897a8793012402185211f460f247cd44278a0e010c02281068847189c2f944079c1e3c6c25c8f208803))))) (q (q (q (ReplayFast.packedGroup 6 0x42143bc833106462a02069c0b701a60a7c05940d385620acc1a7834901a6485c28081fb065a27ac8d992931c1d034e191832d009902de05b80b101aa13fa05bc3491b9a359c1a884be81630d3c06a83510692068c0d780b702020e7c058921704e242b40fd820102864a4c00980f902ee034c47a80e51b460ad46b040e585660ac46ad40d382ee034c299852f0a6203d4072831725362b9207cc34901aa0d3c05b80b104e20e7c10092930b1103d66038b1081a727fc29089f2817b3d9471281971a7102c605b834f069202cc06980bd0a6602c2069c53301660d3c1cf80f501f206bc08080b70692034a07cc6fd0df617a433b90aa81eb02cc0d781010692409c05d40e594ce29c44eb8a630d460eea05ec0bd02510376943884681b30bf414c89fa81a702c406940d78f3e004a069ce8502ba373205ec39f254102ee65981731b9902e62f1813e816f02dc29381af069e02dc080905d23aa05e205bc34f01661e7c8429287246e02d61cf817881670d3c00940538d62003436c4013802600c405a8ebc8063004c0188d3b017202cc05b8f7119563cd42b0805301a641fc13e40538c960362018d1c5002632ac05f8f710876158483f81dc80270554018801304b6014c69d811f1c4e0644092401380a6047c37c80310a8a02f407a80bb1eda0ef40aa8f75023e389c0728dc501ba046401e80d703c2120c1f18013096a136c528839b000a0dac7b4835d0c4a106c1fb8377008a1e1409d872f1e9203e40fb8e4711a63de2009c0310a8a02ec7b681e101ae03d40aa8f75023e389c0728dc5023200f4009811521ba3d240f981f71e6a194c7bc40bb817a014c018854502aa3dd408f8e2701ca371408c803d075612e407a81150216035c05d8f690c1a0f8c3a6878b0f92045a07ac1551eea03946e2933b09463ddc20280f4817b014c69d81551eea047c71380e51b8a064473b80bd0946055a05ec053023e05547ba8e2708663db425c842101ca371405e86f901ae00c42a28119007a045405d8f6907221e4c3e3811783ce139a08ac02b03ce46b205ec1551eea0eac2198f6c81770f0c08a40538062055405d8f6d017a096c2838e77238a014c655411583ca045c09d8044817b05547ba811f1c4e1514072843b13720ebc65583c307964cec05e40bb8062055408f8e2702a63af47dc90930175014e072815b1b8900c60aa8f7501ca047c713805309723db408a803102a703946e2927b093a054a08ac11f021634ec71380e50322092c73b410b823e1be2029c11f1c4e014c0858d3b0df2065c0b4410b81ca06148e280c902f2156c86e4053802605547ba811f1c4e03946e28119005600f40298d47153e128c8db839f1eed014e7a481551eea047c71380e51b8a046408b8f69267613943e387c90e621cac26f82c72375004e0aa8f75023e389c0728dc501ba046402983b507620ee41d58f711ed23de47b68013038e3d2408a810b0e6e1ccc3bb872b0aee391c20f84e305a5045608f8e27056a04547894169868e3d9a0aac1550abe05a2018d1c5006105a608f81690df2061607291c5105905a608f8e271c120ff406480271a7601440c881251eed055e2838f7681cb055408f8e2702ae39dc07280c9032234ea072c0e51d660552072c0e519563ddc0ab81631ced03960ab815510da210c8c880e5159105862b18eae82af48dc0aac155023e141c03a91c50df1055673b8ebd023e061471340bb830a39da05ac0bb016a32aa0a9c7fd1ced047e0a99293023d054e08f863b1b8a39dc0b287fd019e12ca08bcf4903e2045c77a41258a0e39da08fc63b00ff01fc11d40f5a00614b205ec11f09723da47bc83ad005200f405e8f3501ea16643c487850f260e4c1c885850b0e16bc2108f1300aa48fc0598d3a817b0eb401480bd03ea1c743c580f4816b02d48e28d3a822f3d240fb85771ef104561b283c10ade47942cb81bd085a17ca089c50d0bda0f749538542818b0b3c0b581771d71024612a9024810748bc01dc03b246a03140418de5007641fc850801d0d7235cc08991c5019e247c1198e6d0b92054c04881151cf6124c25c87cd15e21ddc15a82d71cc6396c52d81b701a641f492f4115819e47140a9907f214208cc48f80910dba10741db887b0a19044e06280831bca35cc08c802b007a00ec83f801d0d7231bc0b981751ce23a041a6834f1cda399c0f980bd022603247048e7f0dba045473d81171cc60ad416a83b5076239f473c840507f1045e8f285970046110c1ce4115823200ac01e83ab17dd044e09f8083807641fc850863b23a204bc0d9818b022d00ee062801d0d7239340d381a5010618ec6b98237037200ac8e28cf90076054c1bc82cd23e6044c08a8471081e01b4033801f003239e443d88d7094a0ec44f88e67024a434a041ce4d034a069c35c82bf1bca471463782370052489c041815702aa0e941d781470e5a0ed4304415783e207ac72d81f91cc5055601e82d502122a7c0a38608818b03140ab82370c763b1c0c2815518c104f633e8540818b055c00e80c50c76474409781b3022f032418340c5a0fe1ae409f80c91df606cc86e8e09022e0ebc09e8169007a05846288ca1195e00ac0ae83b5111e0d3c64b81f3018a061c4244161807a00a40b0815b017e223c6e48db5069e0ed46d58f2d03e6061e0848a9e82d335840ad8c6082af) (ReplayFast.packedGroup 6 0x4f62b6875f0fb104ee28d86ee8273115442a413781ee005a073c0e701fb03f49a3840b1f1904ce2e6831a82530c441ba4125a362306208fc63b07fd04660108076804f3e1c01382d0822f0c9c3dd400980121972076c093045d039e20b80f481c718ec107401182760042069c0ed0db902f631c84888177007c06f40b58a8e128c00b408782c6057c62d401181a64a1c0699237069a038c00f801108d6021c1a390cb01a648dc1a6865d016a009c1e49111057602f445980bb0a0e009c02887da817b0f24013850700a202f205ac0d3246e0d3405a40e382c205e2008c11701a648dc00f80e30232039c00841198ac23aba073c34d068e485c101801f045102d605a800080234b8428385091082004410540e381a64a4c1a6812501ce009c1a3801f1f96047c90b80e30231047e10f81db0233080c099408781a60d348e280872419045e09282dc8007098c001826481a7045c064834d02320d1c009879f01a604fa08bc11702320d341a3811e824b04a408c8124826701dc45c8e0504563cc470882bd1e0104a6034834d250e48dc924817881770cc405d412585b23c8c1a683470026047e3cf80d30f5604fa08cc34d2005045e1a6801281cf039c043c347003e021c10e811705ba04640718262822f01a40fe4087843e007c1a3811f21ba42840648f23022e098c0ef89f10d5e202c043411fa46e004c3cf852702f1046600f834705ba009c064811901ce431c10e80b082330b7401380e30161045e1a3801f05ba1cec4ae80e301920114073821f25220e540ef40e785ba009c84280b081c7007c1a3921703b6077c10e908504d24a440648395008901e65458adf17422e8c4748ba480af1fd481780e305f900c603c81470062045c00f880e80630a1c2d092d1011e0f64303842300620d048138117003e01e402b81b9050610f409440578272339a018c079022e0a1400f82890272015c19d83c5079a225c073803125a1039e03c801f022e0a24909875480f3045c1428033003e00042b3865108ee01e432581d70232007c144876906960504073850b02d9046600f80330002045c2b3863b050610d423b8079245e0aac3aa411780660e7c000411580660d6207ec117268d03d613b800a81db0f2420c847f08fa010a068c50f01a216ec019811301da4a72068c0f50a1e358c07e80d10a662f72068c5310a1e358c07a80fd17a214bc5e08ba3113e143c25381150a1e358c29780f501fa2f045e886a701a2002c224846d17460f441c7861b0a66018c21285a50f4e1ea436e90c1208e20dc26a83630522130415e8aec822b143c08940fd81a2042a07ac50f1ac6034429783c9022603f42d285bb01ea159c23681150529044e1e4852f05b60b6408981d724d6106208bc4a309410456290851f15b62d9c2088b9082270b6c0eb84a68223468c716410b8a46148400540f58b8a00cc076c55d0cb9004614d801081d31ab425b40d7835e06c400f844b0cb902de47f8f8d074e3e62058c31d01ad00d624b836e806700cc01a405b808200fc78d40478cf2225201ac047006a007c1438285016e016c3e94047816e02c400f8287050a016c02340e5819a09b2027c04f0b81031606288fc81bb22ec33140b985de02e2059c4450165036633c813c80e315840f0405d80d601c402e40d586a6007c1aa40c38dc2200205cc2f905ed02ce06583fa806b02cc00f80b706aa00d414280b1050e016c14180b9226a030c059801f016e0d5401a80b1050e0a1402d85430c5210bc02486031e0d030e324864f1a661eec17c830e806b00d4059c0b901620a1401383410166116c926813308c204441f880e904e502ce0618629003e0d042b68341050e0a1400f80b700b602c4141907915ee193c05940c3850e0a1400f80b700b602c42a140b9803e0a1c14280b700b602c414180c30dba0d0432486530c9e152405c8437258a020c89240b9803e02dc36e86530a92193c3248287050a016c05880c306820a0c96282e7010622ea02dc05b00de0ba436e40b7850e010c2e780b707e2225c16d8345069602e490b82fb05fe19e433e867f01da10ac895829c81730d2c01a40b785b60d2c0588285004e007c0eb833b084e14b406140b1850a0a1c22786b1226d00d601380d68063181c20a401f803e03540588efb069e409c2838178803f007c058834901aa06cc09780310cea02e2018c01f01620d440728000803f0d3c018801f016e00d406c40bb8666042a01ac35101aa02c477d834f016e00c400f834901ba22cc05d833302160e1c84280f50069042e4ff83170a0103e61898e6081b30c3418c8acc803f02c406a8efb003d02ce4488112804304dc010401f869e0d441a4801f0166034c018802104a20bfc94380ba81a74a4c06c40b3816602de01380b1000102ce1a780d6803f0d3c06a8351069202cc00f80b70026034c94989fb003203a405382fd1e1a39bc69a82e1048e0132069c34906a20d3c059801f016e034a072c6ad01ca0e2a069c9191c3d02de0fd9011242e431419782ea803f0d3c00980b3016e0d4406982a31de207e43f28f0d003e0af44fd8e1e81eb0dcc33c867d01cb082436b40d386a20d3c0728e1f057a3c3412a81971a6902ce06980b3016e0a7c1a780e5056603d4943817318c903d61a780b701660a7c06980e505660d441a487e904aa04fa072d29323a2)) (q (ReplayFast.packedGroup 6 0x17c2d2804d0bde133436a86790a0e0c0c093803a817f169426680e880bf1a2c02686ad0e2218cc888853300be2eb45538829216a018e88b8ae080bf1a2c37084ad0516140c237404d8a7a1ab438886331636431429980fd099a01340eb8a45144a17dc08c881f0fc21c5c02f8beb002d017e29e80fd099a1ab4299804d16361c440eb90c5148a18cc5128119103e0e3c3f390bd00be287430785f7208e1fec320844901d243447be87c50d4e1b842879059002e43a4247868b095a352c26182b91005013629e80fd099a1ab458d90c5009a02fc03181198b4a03a205fc22f127228c2031c45500c6093c40f404d8d5a2c6c05f804d01fa1c4431990c5144e04644ed411d8ef63df208cc6a70ad2071c2fb81ad091e288a05fc0fd0a7a1ab438886330bde2c6c862811d04aa071c22a80bf0a0e09c408c411d81fa1ab438886331636146c08e8455144606a4121411d8d5a14f426687110c6617b42f78b1b22224314299811d0a0e02fe1819017017d04767d18489000a03ac29c40bf824a473c05f41199f3600147d140fd8a7a1ab43888633163644442998a47032203f4026800700b21d7c28d81831c52162207ec6ad16361c443199111145243145278533148e28cc0c886e109ae1a2c0e2828f13c901ee96a80d500ae004403d882c819747cc12440bf90621d7c39640b3869a1a4c02940a1909e37ca00cc019014d003e4c18999001e080a048c67906b20dcc0298138805300a4050834b0682007c05f809104b6032a048c0b30bd602443ec830306f20dcc0004091a38a0244849850710f2218c01085491601032e0768507030502fe00080290142096c00f8341014200a405f81490696045418280cb035207d460285f70dde20847f691531601032e2018ee0817f06dc5a4851b03523b8428387d9041e03b2014c02902e9016e7d291af033500a6018800101420d2c1a0801f0196087435c80fd03523adc7638331005200341b982850606141c77040298a8604ec221843b09524714768805b1dae3a9464783a9017e07ac014884905aa364c08e812d1c0503f6137830503960cc40fd8a6900ee1a342ff8613023203f20e5cec70076020c813904e816702cc12941198bee0c1400680530dba1a0c2d281cf0ff23662065c747019502861858341023230e4143801f02761b2405380a10fb104660008341218a0d2c10a892506f2404408c418b8ada2f6c07641658272157c00683fc828b075c0fd908103ed04e62af814481130d0c044412f8316147c0fe40b9844a0592005c00b06220a22044c1650022007c8cb90a103960cdc06f8001025e0c7c83f80890a76215c13b80470b4a004c4d9827d046609b4122863d02710226044816d028a0dcc18080b90d263b9213bc30102ca05b404484c506fe02e2097c12f05c509ae06a801106ad028e14080a3046908b62e5837d08510836421827680c3141c030402d805a09aa062c34b0189032e06580ed041a15b2065c747204a032c60487d884270d0406f420780e60d620dcc1b9258203720e8c3db0e3607b20c1cee11ff63e120b4c1b300ee06440ca81d902ed04ee1f480ec824b060c07640d3824a1d7c18140338d5a0232005cabf02762c7c069800b163a18a4019925a8277081c591833102d20c640b4820716461a14352917910e5034e0b48319040e2c8c3528b1305222c642978213104620d4860876f040e2c8c3528b13045a144409d8b1d05222c642978213071e07442d283310212130c260867109aa0b0406986bd163d0a461038b230c3e0a540b4413b827620847de829a827705a42fb813b052108b61168b1d001705a42fb829b10661c5c229800a8537081c83b8b22845b05a418c85b7040e2c8c58981690c3e1a941168b1f0bfe4a0a116c20716462c4c0b4861f09b208b458c82958a3613ea116c52f01a6155c82f9258840f081c2998b1883b3075430e81d8840f081c58f853d042613740b485450a7e2c4c00584f712722c741168abe840f081c58e8169052a0a461488b18852b14fc58986390a8a1154240900d009a027c29e82ca8523002c299868b0a422c8c7ee8abe841f47144554087810e47541074087810e1ec2092c21d0b55009e01381248163009c0584079804e01e2144c0270b250a1601385148507009c226427d804e22ca122c027048909ce013885884e3009c42f426d804e21f2132c027175d096e0138bfa8393009c0e44255804e1142128c027052908ce0138fca845f009c5294229804e290210fc027173508260138c028407009c4c94201804e2ada0fec02717b907ee0138afe83ef009c5fe41f5804e302a0f8c02713fd07960138ae483c3009c58841df804e2c3a0eec0271835076e0138bb083af009c52541c7804e28aa0dec02714b906de0138b588367009c5f84197804e2c2a0cac027177106460138a568317009c5ce4187804e30620c2c02716a905de0138c0e82eb009c18e4173804e29ba0b7c027157905b6013852c82d3009c5904163804e2bb20b0c02717a9057e0138bc080b30164110843d06060f7c1f080258532009207ec89923fd03d607e80f4813b02743d940d9937202b43af85ab0ed2019c06c830282bb20c48e7856682b7424c948856682af23240b5816f18ad021e0438d7b02ea31da0aac71906d10146013805082a71aac3de41418f0204240a481a923c1) (ReplayFast.packedGroup 6 0x171400240778c9a0012037c6470009018e315800480c3180c002405f88fe001202dc4750009013632e80048073224c7c94025852e009201bc4b1033900660338018806700cc046403582ae231a017c03117c9009e1ef8034803b08141334007805e4c1a002c007003a009c002819b0d0a01dc2998bd7037e462a00ec00700c62efc00280170336009c02f882b0a360552002c077000e00140198bd7003a018400b401d80ee001c0028063177e00cc5eb83310212009c54b868d003a0e7c00380270a6201645d083350b6228cc4198839013e1c5c3a48fc7033e05640d0401d804e001c002807700c62efc54b831700662f5c1988109028620bc917801d00de03748e2809d0a622e8430f803911da05ac243401d800e00cc5eb81a30abe06c40d7801100721b7401b801c800b001c599805b201a001c519805b000e089c02d853f00c6009c002804d17510016013807700b6001418f808280b7016c2988077000e009c5998bd7174245a44198fd522a5016e03b802700fa2d5c5a1918b10661c5c02d407d80ee09e4031802700fa2fcc60280838282454a03ec2790732009a031c0770a7a14bc003801717ae01868c588330e2e017e013805b8a360862026c1a90251007630c8bce800f016c003804d004e0074289868b1f762c32003c07700c20134003806300be462a031c027003a144c5f981a902a5001e0268027003a08cc0318bb7003a01340d480270a26151434586ed10561c6439f90a902fa050c29d8007015e1032031ca0d231501860268027003a144c3458b5704f21a94669404d809a066c8068005066e01dc29f853d00c20abc59e8b2b03b2052c2884061804e0074030900d147a031c5d440618a261a2c89e8ba70f7e175c38b8bea809b00742a281e6803b0074026805ba2f6016a02fc8330e2e016e3f68026803b14cc00e404d957201345f980270a420c5c02d819b0b661e4441391b480b72ae40268bf300ee009c290848f051a1aac06187c50bfe126c2b487448047008c1ad404d8a5e007602680270fda20847f6801d148e01f46028fb316860cd455480f715f60cc404186b6803b009c2ff851716861fb44108fbd003a2bec382803318090136290802680670cdc0024027806614ec0ca804d030e187c03b8fff004e017c198814310663f5402d405f809a061c019853b032a01dc19886a5004e050c297820903520eec0c880270a0e00cc2978209066a08040b0922f04e64c32013c0330a7606542978209009a061c013800700b21c8435083cf050601dc3528459066a0642013c04d004d016e86b8184809b14f4019c19700b6061c026803300be0cdc86287110c6605a2026c5330412061402680610335016e02d81b30402058414683310dc61aac247868f22e6018c0bb819103560734851876d0ede290c41a85dd2409016e19881b30336080404c876f106a016a031c28d02121aac8c388350ede430429b84c30e7205da030c07705be06cc26e80270292042435580610982018c0c882170a96027c29f819480c70e14191863521ae1df43b7853f059206540e6838f038605da030c3230f7e3f5486b405f806641a2026c005067201dc0c281910a7e065429980c70411008e01180d480570e7c02440238682007c01586a900460aa411d402b803e0d0481380130a0e086a011c2572475005601580f721a5001629e84cd0d5a2c6c862801503fe001429e87110c6614cc065813d239e243409282291476141c2c4851314590056356801f0a7a1c443198259027500160118015009a1ab458d90c503fe102400a805f071e1ab4002804d0e2218cc2998a6300c2004c014827501bd01863888633062e079202fc0230d5a2c6c86281ff009a1c4431985e7017e3df478d8241048e037c1298d4a800b008c00a805f009a14f435687110c662c6c88890c503fe001426b8f831e4207541238ae31aa60e3c9228f98800b008c3568b1b218a07fc00a804d0e2218cc888800500c20e3c5d0400580461ab458d90c503fe017c026853d0e2218cc2f79111000a4914868835f121a1b7433c801f15d610e40bd83211665018678d81d500ed008e29e8022808b03540148358802b14f400a802382721ab43888633163614cc7f980ad03150056011804d0a7a1ab4388863316364314022801501be07fc48691cf06b21b3c030813104820472030c6cf026207fc20340158d5a017c29e87110c6614cc90f801f005205ec06a86cf0262422c0c68014808b1b7435686d5218a017c02687110c662c6c88882db05b207fc03080df121a018c02280c9019a05ec1208f211e3e1534752406380d602b2030c6790c6617bc8628533005210e400985110d3a007c90e80f9064205ea011c05f009a14f435687110c6617bc58d90c50a66001492283a321a20d7c01186dd0cf24b0c486801f005210e40bd854900261444170806080bf14f435687110c66179c86280630a66431402f804d01fa03a47be40fd8a7a14cc862805f099a1ab438886331756013458d809f01d23e0c6a284b9021e38ca074c32d15f1017e026853d0d5a1c4431991110a66017c10481db099a03a42d280fd103d02fe29e86ad0e2218cc2f390c500c70e8c11683a080bf14cc095804d0a7a1ab4388863322224314299805f017e3eb48688f9b071e2eb403180fda08e1fec11c405f8a661ab4388853d002e))) (q (q (ReplayFast.packedGroup 6 0x3425a831f02e2001c35c8305000608740078679052e0a6417986d500b21f442878591004e005408181d1099e043409081ef1d9601b40338c630152253404b91c51042030400b862d0e4e1d843a18199006a228412f85850ade0154020892280ab16448d687350f2606d41c984a51b1100d61fa879b03d1005618f82bf238a0052013c31f017a04343ec400f800200cc2a1800d060a08741818507029a003c84992c1017a0434162400f843a003c0e88358801f02748e2800e804b01740008033003a150c358831f043a00949178302804b19e4979401d800e00e402e8001043a0c7c0518235088610ec1bd80a5238a002400e81490606051c012886f004e1b6a00ec1710002005602287b90a560bcc3404009822a0b6c004400f968a0492003c03900ba00041828003043a0c7c01981a90312063c00e868d00ca18ec0e88115092a20847de800f238a00d413d80070a7620bc40b4007800218ec1f58379002e06a40d281a70d72150c25a86b1099e01bc00383a5076a0eac1d781671ba1001e00384e90f961f3c257801500aa314c62186e50af245fa037c92d133245a4461403581a218b200bc8bf0a0e00d2007c68d043a074424a882b0e7e000408a83790c7617fc0d481a5034e1ae40198263046a09a4278884d0a86003c13d84b5099e005c14988eb0dca197a00bc1a9011604dc00b8521030101960c6818f063e0194131836109e20afc67185070456123461988fb0c2901960c6831f238a1f640a4883e80bb0e7c01c852f00ba0c7c1ac80cb00ca3c8c2988059201605243e082c480cb0c7c1ac852f02260b6c0b8805905e603ec0a7868100ca20ea02ec31f073e002e29880592522002a01cc31f04d5009e2b78026803b2abc1988a6880070c7c0b880330006023c00e807b012a0e7c2978059029e0bcc02f803908320174037810509ea01cc032883b040d025618f801d043a01140e887d90066000c047831f003a011416d807b0052040410e81d102e2053c28382f30416025407492790099025618f80650ad9007601980110006023c00f8095043a0c7c094816501221b741819237250e053c283801d013614c40288127120603dc132833102c5026e10e8011003e0244181814f00664d7c00580b2803b07e400e935f04c502560b7833102e5023e0ee833103bd01968e292790155000e00180618066012605a8094807f00fc8e78531000100fe0008531073e0362001c6b9063e00041cf853100b2053c03086b900020c7c1cf805900be142c0a7852f043a0124005809b011e235c0018067209603ac032803e81371ae418f800101360e7c02c805f100d026e18f800100160e7c02c852f255e48bc18f882f0589002e1cf805900be06c40054061a38a4d7c805806701c1012635c831f00c203a4000852f073e14c4024805880c301840198095837a0cb40f0406186660cc40f8806101f901d631786af1de5002e03a800a810f04ec1f687d9073e1424805902102b61d641ab86cb0da245fa03ac7c120b2007c82540438086104a02fc07500be01de17880b080bf15841cf80130436017c2f04075a12615841cf92c10652203a037d2130acd017e1cf84790f8201d201cc6c70acd001629785310072035c02f8335073e057405680050ee1017e018852f0a620d641cf80e30226012604d815a807303a4018852f0a62002c01c804906b100e6005852f00721064126805f006201bc057809502a208443dd406f849a002c03b806f0cd2038a01cc0310aba021c026400580160014297853109ea00e44dc89fc81371dc48054087a26a296420987ba809304f42be80ec8073041c8d38866801714bc29985310ac2157c2ad80d700164a4491b8e2924d200e407a8a510092007c2fd88410b4a021c2c482f102f1021e08e808710fe042c0e440878c2609441c086a30e0620dc41a87ef0f6a45d477183ef210e087a024c00b24d248dc06b855b0abe158402486dd06a22102024c5610abe156c0059269246e03d41e381328073002c934923701ae156c2af856101ea007c9708383078e2102005c1b10072026c2ad855f0ac214bc2998531001500e606b855b0abe158429785330a6201ac00f80df23a2002c52883c70f0e1fc4489803909720944085815e801747440058305025a47545fa881d01e9002e024801300160834043409b81360d9c85540d78ac2035a05ac333066207c204ec111013a054c05a827e81c7038c40a884482cf3b2c0b382a682c30c0c2f585ef043a4c8a0acc30306860c020abd1c50a55033621880cc82ab00cc05841118f8604420a9c485058504de0d4813682974a4c38d89fa82931fd491b841282831404538832d13d500fe13f8361006f18fc01b403d807e00f4707413194b20132097c3af07ae49e2096c261002502ce0598542825700f4394412980220352093c85b1b5d04967708e41031a3e1208ec10b025d034628387ae811318e4044400581a20012089c1130009045608a80048013002400240798c7201e206bc0d70009046698e8004821f119c002402f805e0012082c47b000903f624c8004806300c400240718c7201c207cc1050009019631c806481d31e8c00240db81b60012066c6c10009032631c848a818f18e43a340c387ce001205fc7d5000902be7948004813f2ca400240999a920012046d25b0009020e582800480fb) (ReplayFast.packedGroup 5 0x1e003839f000a14bc41780090062007c81280c7204e03ec1624009800a14bc417805f073e000c0048067036203ec06e91c5255e09fc1b0800b006e00ba005d2af036201ac4048f2314b20e5a004c0050a5e20bc003839f20f21f0400481490589002600287c1073e000c91b88a6800f0e7c0058005073e14bc4178003000e019c07d80dd238a1ecc30a8ec6800f00141cf800d00061f040a49124800b00141cf8058800b016400080070062001400890a120fe03540488161021e1b0c09f4005800e00c400080030076001408a813102f5001e0018007003e00a4842804f018e0402003c0010006001c0028011214241fc7578e2100e203243618135083a0dcc20282310801001e001803b03520004003801101aa02441818161044604fc933811e800f01140bd8a590f71001665882370c7604bc15f4003801e000c00480052476024a002c00700660014001801305ce01240d4851b0bfe05047d7882b0e32003c004855308be11742a884d500020c7c110873f00520c1400b8299002a1ae436d87d11ffa0074079863b02fa064c050401d83de00b43b081210c5a04ac01a8473109d005e01980050006004c173800f001206a4014831f0606088c04980a700d207045a840098066000c0098049000a0b9c2ff81410a363ebc415873f03520c14007814302fe05f404580f31215001e0198003002601242ff8141000a0b9c28d8faf10561cfc0d48029060a003c18f801702860bcc17a817f1f6a022c003809901a6036c0028029001e0c7c000800900b6010a00bc033000a000c0098029001e0c7c000804505b20b6c00a8299060617ac2f880f9018605b43904015a05e07b415b82be801f003c1a68013800600cc00983190091003e007801f000a000c18f803301aa059400086dd017605040248275093e20847de80150662429c2dc89f8802b1b7406a8a010d2616e402981ff01960082007c005063e004406a8165000201f436e4005801e0014001831f0a5e00fc09d400f863e00142978531010d0016297855b063e0164943800f02320012007c31f00b238a4001920d003e00cc03080df0b1214841c685da800f0e24918400380060c7c003839f00b2003600f902700be0a82003c003003e0c7c0148045210a0c7c81380571059000e10e831f00ba000c0a58007246e074c09f4007863e00e4001805d0002026c01c800302ca004402e800700021b7410e856f0ead001e02e80010072000c008831f043a052c02e809106060144003850721261622003c0390006087418f801101220c0c94381650a0e039a001c05d0002000c031808c8007009401c805d000200cc00e85430d62)) (q (ReplayFast.packedGroup 4 0x1f2c46f400f828e140c11e800f0f75000e008852b1962000c3b54011801602c41788004801f110c12e400b8012008c004800b0c761fd408b400b801201fa003c00702e9000e0b680030a0e00240a3837902ae1eea001c4490006000401880be8007140c2878155001e000400580b1001a000c00282ed08de0c1434b86af04261dfc0088706801702c422a845f0352003c014850700120554224800d00060014177833f01be1d8c00581f30026005431d810101fe00643dd401587c614ac207919d0e3e3b2422082a51da1004e287836d00f100461d988370eb60512007c507001208ec31d8116801b0cd4002400b81de18ec09140098162001e0038009000a0d0c91b8001073e02e2004c0050686001c0158000800f00141a380070dba011c44883bf0271001e0048007000a0d1c91a807d0016382404483730b420562005c0cf0111002600283430056001e91b80050686092a002c005000e4a1c00f8149000606ea003c00b06ae002c002843f000a0c14004800700060034283922f01ba06e404e87c101023fca006c005001605248e2800320a10026003800900160014001811507b61fd41ab800d019a003c8e2809f02da0372007d23b0ebe0374041816c801b0c1428381b9013a1b4c026400b800e001400180450fea141c06240098002) (q (ReplayFast.packedGroup 2 0xe7c00480e2800700042b08001049a017c07140018002002c0018011000e038a001c00b000e02c400580290022000c31d850f0d7200cc002800d028e0cfc17786dd0236003c2a188fb0f7603942218445010a006c06080750ade1c940f1804b016e00f40788b5104264cfc48b84eb047e3ec448081a90212) (ReplayFast.packedGroup 1 0x4001839f000a002420c80071026203c8e280770315001e00080030012051c20c40058002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30719 : (runProg 6 (evenMask 217) (s30719,get4 s30719 0) p30719).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z727 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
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
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4325 := (m.poolC true [26, 38] [1] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4527 := (m.poolC true [38, 47] [2] 0 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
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
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 18] [60] 0 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6709 := (m.poolC false [51, 63] [48] 0 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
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
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h14 h15 h22 h64 h78 h86 h90 h91 h96 h106 h109 h111 h114 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u79 := (R u15 Z705 15)
  have u32 := (R u96 Z1606 96)
  have u47 := (R u111 Z2401 111)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s30719 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3833,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u68 Z1008 68),(R Z5221 u91 91),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1957,Z5847,Z1957,Z1957⟩,⟨(R u53 (R u22 Z2763 22) 53),Z7200,(R u53 (R u22 Z2763 22) 53),(R u53 (R u22 Z2763 22) 53)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4272 u90 90),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u96 Z1216 96),(R Z5339 u90 90),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2077,Z6783,Z2077,Z2077⟩,⟨(R (R u121 (R Z2945 u113 113) 121) u125 125),Z7366,(R (R u121 (R Z2945 u113 113) 121) u125 125),(R (R u121 (R Z2945 u113 113) 121) u125 125)⟩⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),Z4417,(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨(R Z1498 u125 125),(R Z5493 u91 91),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2294 u106 106),Z6928,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3211,Z7568,Z3211,Z3211⟩⟩,⟨⟨(R u14 Z677 14),Z4653,(R u14 Z677 14),(R u14 Z677 14)⟩,⟨(R u114 Z1750 114),Z5678,(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨(R u114 (R Z2610 u113 113) 114),Z7070,(R u114 (R Z2610 u113 113) 114),(R u114 (R Z2610 u113 113) 114)⟩,⟨Z3595,Z7787,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3873,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1067 117),Z5257,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1977,Z6469,Z1977,Z1977⟩,⟨(R u53 Z2821 53),Z7248,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z304,(R Z4306 u90 90),Z304,Z304⟩,⟨Z1302,(R Z5387 u90 90),Z1302,Z1302⟩,⟨Z2147,Z6830,Z2147,Z2147⟩,⟨(R u57 Z3010 57),Z7416,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4510,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1564,Z5530,Z1564,Z1564⟩,⟨(R u14 Z2367 14),Z6967,(R u14 Z2367 14),(R u14 Z2367 14)⟩,⟨Z3353,(R (R Z7626 u64 64) u128 128),Z3353,Z3353⟩⟩,⟨⟨(R (R u15 Z731 15) u47 47),Z4697,(R (R u15 Z731 15) u47 47),(R (R u15 Z731 15) u47 47)⟩,⟨Z1816,(R Z5713 u106 106),Z1816,Z1816⟩,⟨(R Z2663 u113 113),Z7097,(R Z2663 u113 113),(R Z2663 u113 113)⟩,⟨Z3677,(R (R Z7836 u64 64) u128 128),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z3934 u106 106),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1134,Z5283,Z1134,Z1134⟩,⟨(R u111 Z2020 111),(R (R Z6730 u64 64) u128 128),(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨(R Z2880 u64 64),(R (R Z7289 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4334 u91 91),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1364,(R Z5420 u91 91),Z1364,Z1364⟩,⟨(R Z2214 u47 47),(R (R Z6873 u64 64) u128 128),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R Z3074 u64 64),Z7456,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z595,Z4549,Z595,Z595⟩,⟨(R u96 Z1634 96),Z5567,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u111 Z2444 111),Z7005,(R u111 Z2444 111),(R u111 Z2444 111)⟩,⟨Z3458,(R (R Z7677 u64 64) u128 128),Z3458,Z3458⟩⟩,⟨⟨(R u65 Z854 65),Z4719,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u68 Z1854 68),(R Z5759 u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2700,Z7132,Z2700,Z2700⟩,Z3719⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4233,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1175,(R (R Z5315 u90 90) u91 91),Z1175,Z1175⟩,⟨Z2052,Z6755,Z2052,Z2052⟩,⟨(R u57 Z2914 57),Z7322,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4366 u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1450,(R Z5457 u91 91),Z1450,Z1450⟩,⟨Z2254,Z6902,Z2254,Z2254⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7485 u64 64) u128 128),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u14 Z660 14),(R Z4582 u106 106),(R u14 Z660 14),(R u14 Z660 14)⟩,⟨(R u1 Z1666 1),Z5658,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u111 Z2489 111),Z7044,(R u111 Z2489 111),(R u111 Z2489 111)⟩,⟨Z3563,(R (R Z7732 u64 64) u128 128),Z3563,Z3563⟩⟩,⟨⟨(R Z968 u91 91),(R Z5201 u90 90),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u117 (R u109 Z1917 109) 117),Z5798,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u53 Z2732 53),Z7173,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3840,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1015 68),Z5226,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1965,Z5851,Z1965,Z1965⟩,⟨(R u117 (R u114 Z2784 114) 117),Z7215,(R u117 (R u114 Z2784 114) 117),(R u117 (R u114 Z2784 114) 117)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4277 u90 90),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R Z1231 u86 86),(R Z5362 u90 90),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2081,Z6787,Z2081,Z2081⟩,⟨(R u57 Z2950 57),Z7383,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u15 Z512 15),(R Z4474 u106 106),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R u14 Z1506 14),(R Z5503 u91 91),(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R u111 (R u109 Z2334 109) 111),Z6937,(R u111 (R u109 Z2334 109) 111),(R u111 (R u109 Z2334 109) 111)⟩,⟨(R (R Z3235 u47 47) u64 64),(R (R Z7577 u64 64) u128 128),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u15 Z708 15),Z4660,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1773,Z5690,Z1773,Z1773⟩,⟨Z2634,Z7075,Z2634,Z2634⟩,⟨Z3632,(R (R Z7802 u64 64) u128 128),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3877,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u22 Z1087 22),Z5264,(R u22 Z1087 22),(R u22 Z1087 22)⟩,⟨(R Z2002 u47 47),(R (R Z6597 u64 64) u128 128),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u117 Z2835 117),Z7258,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R Z329 u79 79),(R Z4311 u90 90),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1312,(R Z5399 u90 90),Z1312,Z1312⟩,⟨Z2157,Z6844,Z2157,Z2157⟩,⟨(R u57 Z3014 57),Z7425,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4520,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1568,Z5537,Z1568,Z1568⟩,⟨(R u109 Z2382 109),Z6973,(R u109 Z2382 109),(R u109 Z2382 109)⟩,⟨Z3382,Z7638,Z3382,Z3382⟩⟩,⟨⟨(R u15 (R u14 Z762 14) 15),Z4704,(R u15 (R u14 Z762 14) 15),(R u15 (R u14 Z762 14) 15)⟩,⟨(R u4 Z1825 4),Z5721,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2672,Z7108,Z2672,Z2672⟩,⟨Z3684,(R (R Z7845 u64 64) u128 128),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4194 u91 91),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1151,Z5295,Z1151,Z1151⟩,⟨Z2030,Z6735,Z2030,Z2030⟩,⟨Z2892,Z7296,Z2892,Z2892⟩⟩,⟨⟨(R u68 Z365 68),(R Z4350 u91 91),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1397,(R Z5426 u91 91),Z1397,Z1397⟩,⟨(R u111 Z2221 111),(R (R Z6883 u64 64) u128 128),(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨Z3087,(R (R Z7467 u64 64) u128 128),Z3087,Z3087⟩⟩,⟨⟨(R u15 (R u14 Z602 14) 15),(R Z4556 u106 106),(R u15 (R u14 Z602 14) 15),(R u15 (R u14 Z602 14) 15)⟩,⟨(R u96 Z1640 96),Z5571,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2467,Z7017,Z2467,Z2467⟩,⟨Z3465,(R (R Z7696 u64 64) u128 128),Z3465,Z3465⟩⟩,⟨⟨(R Z888 u50 50),Z4724,(R Z888 u50 50),(R Z888 u50 50)⟩,⟨(R u68 Z1862 68),(R Z5771 u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u114 Z2705 114),Z7140,(R u114 Z2705 114),(R u114 Z2705 114)⟩,Z3726⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4245,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1179,(R (R Z5320 u90 90) u91 91),Z1179,Z1179⟩,⟨Z2059,Z6767,Z2059,Z2059⟩,⟨(R u57 Z2920 57),Z7341,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4378,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1472,(R (R Z5466 u91 91) u106 106),Z1472,Z1472⟩,⟨Z2267,Z6908,Z2267,Z2267⟩,⟨(R Z3179 u64 64),Z7502,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u14 Z664 14),Z4596,(R u14 Z664 14),(R u14 Z664 14)⟩,⟨(R u65 Z1694 65),Z5662,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7053,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3569,(R (R Z7747 u64 64) u128 128),Z3569,Z3569⟩⟩,⟨⟨(R u4 Z976 4),(R Z5206 u90 90),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1931,Z5807,Z1931,Z1931⟩,⟨(R u117 Z2740 117),Z7183,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3859,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u53 (R u22 Z1027 22) 53),Z5232,(R u53 (R u22 Z1027 22) 53),(R u53 (R u22 Z1027 22) 53)⟩,⟨Z1969,Z5865,Z1969,Z1969⟩,⟨(R u53 Z2807 53),Z7228,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z277 u86 86),(R Z4294 u90 90),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨(R u57 Z1244 57),(R Z5372 u90 90),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 (R u109 Z2121 109) 121),Z6796,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u121 Z2973 121),(R (R Z7394 u64 64) u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z543 u91 91),Z4493,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u14 Z1510 14),(R Z5508 u91 91),(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨Z2359,Z6942,Z2359,Z2359⟩,⟨(R (R Z3259 u125 125) u128 128),Z7589,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u15 Z716 15),Z4664,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1787,Z5700,Z1787,Z1787⟩,⟨Z2646,Z7080,Z2646,Z2646⟩,⟨Z3641,Z7819,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3881,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u22 Z1097 22),(R Z5272 u106 106),(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨Z2007,Z6713,Z2007,Z2007⟩,⟨(R u117 Z2845 117),Z7263,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z334,(R Z4324 u91 91),Z334,Z334⟩,⟨Z1346,(R Z5408 u90 90),Z1346,Z1346⟩,⟨Z2161,Z6852,Z2161,Z2161⟩,⟨(R u121 Z3028 121),(R (R Z7433 u64 64) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4533,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u15 Z1572 15),(R Z5546 u106 106),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R u111 (R u109 Z2429 109) 111),(R (R Z6981 u64 64) u128 128),(R u111 (R u109 Z2429 109) 111),(R u111 (R u109 Z2429 109) 111)⟩,⟨Z3422,Z7643,Z3422,Z3422⟩⟩,⟨⟨(R u96 Z804 96),Z4710,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u4 Z1833 4),Z5736,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2689 u50 50),(R (R Z7117 u64 64) u128 128),(R Z2689 u50 50),(R Z2689 u50 50)⟩,Z3707⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4206,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1156,Z5304,Z1156,Z1156⟩,⟨Z2034,Z6739,Z2034,Z2034⟩,⟨Z2901,Z7301,Z2901,Z2901⟩⟩,⟨⟨(R u68 Z372 68),(R Z4356 u91 91),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1415 u32 32),(R Z5443 u91 91),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u111 Z2234 111),Z6889,(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨Z3094,(R (R Z7473 u64 64) u128 128),Z3094,Z3094⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4569 u106 106),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u96 Z1649 96),Z5580,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R Z2477 u47 47) u64 64),Z7027,(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨Z3527,Z7708,Z3527,Z3527⟩⟩,⟨⟨Z924,Z4729,Z924,Z924⟩,⟨(R u53 Z1874 53),(R Z5781 u106 106),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2710,Z7152,Z2710,Z2710⟩,Z3756⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4250,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u22 Z1183 22),(R (R Z5326 u90 90) u91 91),(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨Z2066,Z6773,Z2066,Z2066⟩,⟨(R u57 Z2928 57),Z7353,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z436,Z4386,Z436,Z436⟩,⟨Z1476,(R Z5474 u91 91),Z1476,Z1476⟩,⟨Z2278,Z6913,Z2278,Z2278⟩,⟨Z3183,(R (R Z7521 u64 64) u128 128),Z3183,Z3183⟩⟩,⟨⟨(R u14 Z668 14),Z4608,(R u14 Z668 14),(R u14 Z668 14)⟩,⟨Z1712,(R Z5668 u106 106),Z1712,Z1712⟩,⟨(R u114 Z2599 114),Z7058,(R u114 Z2599 114),(R u114 Z2599 114)⟩,⟨Z3577,(R (R Z7758 u64 64) u128 128),Z3577,Z3577⟩⟩,⟨⟨(R u4 Z984 4),(R Z5211 u91 91),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1942,Z5812,Z1942,Z1942⟩,⟨(R u117 Z2751 117),Z7188,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3863,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u53 Z1039 53),(R Z5248 u106 106),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z1973,Z5871,Z1973,Z1973⟩,⟨(R u53 Z2817 53),Z7238,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u15 Z289 15),(R Z4300 u90 90),(R u15 Z289 15),(R u15 Z289 15)⟩,⟨(R u121 Z1280 121),(R (R Z5379 u90 90) u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6823,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u57 Z3000 57),Z7403,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4500,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u22 (R u14 Z1520 14) 22),Z5525,(R u22 (R u14 Z1520 14) 22),(R u22 (R u14 Z1520 14) 22)⟩,⟨(R u14 Z2363 14),Z6952,(R u14 Z2363 14),(R u14 Z2363 14)⟩,⟨Z3337,Z7613,Z3337,Z3337⟩⟩,⟨⟨(R (R u15 Z727 15) u47 47),Z4671,(R (R u15 Z727 15) u47 47),(R (R u15 Z727 15) u47 47)⟩,⟨Z1808,Z5704,Z1808,Z1808⟩,⟨Z2659,Z7091,Z2659,Z2659⟩,⟨Z3651,(R (R Z7826 u64 64) u128 128),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z88,Z3885,Z88,Z88⟩,⟨(R u22 Z1101 22),(R Z5276 u106 106),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨(R u111 Z2011 111),Z6722,(R u111 Z2011 111),(R u111 Z2011 111)⟩,⟨Z2859,Z7279,Z2859,Z2859⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4329 u91 91) u106 106),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1353,(R Z5414 u90 90),Z1353,Z1353⟩,⟨Z2198,Z6864,Z2198,Z2198⟩,⟨Z3052,Z7444,Z3052,Z3052⟩⟩,⟨⟨(R u68 Z587 68),Z4542,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 Z1588 96),Z5552,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u111 Z2435 111),Z6997,(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨Z3451,(R (R Z7659 u64 64) u128 128),Z3451,Z3451⟩⟩,⟨⟨(R u65 Z843 65),Z4715,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1838 4),Z5748,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u114 Z2694 114),Z7123,(R u114 Z2694 114),(R u114 Z2694 114)⟩,Z3713⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4214 u106 106),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1165,Z5309,Z1165,Z1165⟩,⟨Z2044,Z6744,Z2044,Z2044⟩,⟨Z2908,Z7310,Z2908,Z2908⟩⟩,⟨⟨(R u68 Z379 68),(R Z4361 u91 91),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u96 Z1438 96),(R Z5450 u91 91),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2245,Z6896,Z2245,Z2245⟩,⟨(R Z3101 u128 128),Z7479,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u14 Z656 14),(R Z4577 u106 106),(R u14 Z656 14),(R u14 Z656 14)⟩,⟨(R (R u96 Z1657 96) u128 128),Z5586,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R u111 Z2482 111),Z7038,(R u111 Z2482 111),(R u111 Z2482 111)⟩,⟨Z3533,(R (R Z7722 u64 64) u128 128),Z3533,Z3533⟩⟩,⟨⟨Z956,(R Z5194 u90 90),Z956,Z956⟩,⟨(R u117 Z1907 117),(R Z5786 u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2724 53),Z7163,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4258 u90 90),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1192,(R Z5331 u90 90),Z1192,Z1192⟩,⟨Z2071,Z6779,Z2071,Z2071⟩,⟨(R u121 Z2934 121),Z7362,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z464,Z4408,Z464,Z464⟩,⟨Z1487,(R Z5489 u91 91),Z1487,Z1487⟩,⟨(R Z2290 u106 106),Z6923,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R (R Z3206 u125 125) u128 128),(R (R Z7551 u64 64) u128 128),(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩,⟨⟨(R u14 Z672 14),Z4614,(R u14 Z672 14),(R u14 Z672 14)⟩,⟨(R Z1735 u50 50),Z5673,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u114 Z2606 114),Z7064,(R u114 Z2606 114),(R u114 Z2606 114)⟩,⟨Z3589,(R (R Z7768 u64 64) u128 128),Z3589,Z3589⟩⟩,⟨⟨(R u68 Z999 68),(R Z5217 u91 91),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1949,Z5843,Z1949,Z1949⟩,⟨(R u53 Z2756 53),Z7193,(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3835,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u68 Z1010 68),Z5223,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1959,Z5848,Z1959,Z1959⟩,⟨(R u117 (R u114 Z2780 114) 117),(R (R Z7201 u64 64) u128 128),(R u117 (R u114 Z2780 114) 117),(R u117 (R u114 Z2780 114) 117)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4273 u90 90) u106 106),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u96 Z1217 96),(R (R Z5353 u90 90) u106 106),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2078,Z6784,Z2078,Z2078⟩,⟨Z2946,Z7368,Z2946,Z2946⟩⟩,⟨⟨Z493,Z4418,Z493,Z493⟩,⟨(R Z1499 u125 125),(R Z5499 u91 91),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u111 (R u109 Z2322 109) 111),(R (R Z6931 u64 64) u128 128),(R u111 (R u109 Z2322 109) 111),(R u111 (R u109 Z2322 109) 111)⟩,⟨(R (R Z3232 u47 47) u64 64),Z7571,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u14 Z678 14),Z4655,(R u14 Z678 14),(R u14 Z678 14)⟩,⟨(R Z1760 u106 106),Z5679,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u114 (R Z2611 u113 113) 114),Z7071,(R u114 (R Z2611 u113 113) 114),(R u114 (R Z2611 u113 113) 114)⟩,⟨Z3596,(R (R Z7790 u64 64) u128 128),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3874,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1069 117),(R Z5258 u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1984,Z6501,Z1984,Z1984⟩,⟨(R u53 Z2822 53),Z7250,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z317,(R Z4308 u90 90),Z317,Z317⟩,⟨Z1305,(R Z5388 u90 90),Z1305,Z1305⟩,⟨Z2149,(R (R Z6838 u64 64) u128 128),Z2149,Z2149⟩,⟨(R u57 Z3011 57),Z7419,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4512,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u15 Z1565 15),Z5531,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u14 Z2368 14),(R (R Z6970 u64 64) u128 128),(R u14 Z2368 14),(R u14 Z2368 14)⟩,⟨Z3355,(R (R Z7629 u64 64) u128 128),Z3355,Z3355⟩⟩,⟨⟨Z758,Z4698,Z758,Z758⟩,⟨Z1817,(R Z5715 u106 106),Z1817,Z1817⟩,⟨(R Z2665 u113 113),Z7098,(R Z2665 u113 113),(R Z2665 u113 113)⟩,⟨Z3679,(R (R Z7839 u64 64) u128 128),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3966,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1135,Z5284,Z1135,Z1135⟩,⟨(R u111 Z2021 111),Z6732,(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R Z2881 u64 64),(R (R Z7292 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4343 u91 91),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1367,(R (R Z5421 u91 91) u106 106),Z1367,Z1367⟩,⟨(R Z2215 u47 47),Z6874,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R Z3075 u64 64),Z7457,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z599,Z4550,Z599,Z599⟩,⟨(R u96 Z1635 96),Z5568,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R u111 (R Z2452 u79 79) 111),Z7007,(R u111 (R Z2452 u79 79) 111),(R u111 (R Z2452 u79 79) 111)⟩,⟨Z3460,(R (R Z7681 u64 64) u128 128),Z3460,Z3460⟩⟩,⟨⟨Z864,Z4720,Z864,Z864⟩,⟨(R u68 Z1857 68),(R Z5760 u106 106),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2701,Z7133,Z2701,Z2701⟩,Z3721⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4238,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1176,(R (R Z5316 u90 90) u91 91),Z1176,Z1176⟩,⟨Z2055,Z6759,Z2055,Z2055⟩,⟨(R u57 Z2916 57),Z7323,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4368 u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1469,(R Z5460 u91 91),Z1469,Z1469⟩,⟨Z2256,Z6903,Z2256,Z2256⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7488 u64 64) u128 128),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u14 Z661 14),(R Z4584 u106 106),(R u14 Z661 14),(R u14 Z661 14)⟩,⟨(R u1 Z1674 1),Z5659,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2495,Z7048,Z2495,Z2495⟩,⟨Z3564,Z7733,Z3564,Z3564⟩⟩,⟨⟨(R Z969 u91 91),(R Z5203 u90 90),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1924,Z5799,Z1924,Z1924⟩,⟨(R u53 Z2735 53),Z7176,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3841,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1016 68),Z5228,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1966,Z5852,Z1966,Z1966⟩,⟨(R u117 (R u114 Z2785 114) 117),Z7218,(R u117 (R u114 Z2785 114) 117),(R u117 (R u114 Z2785 114) 117)⟩⟩,⟨⟨Z228,(R Z4285 u90 90),Z228,Z228⟩,⟨Z1235,(R (R Z5363 u90 90) u106 106),Z1235,Z1235⟩,⟨Z2082,Z6788,Z2082,Z2082⟩,⟨(R u57 Z2952 57),Z7384,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z517,(R Z4476 u106 106),Z517,Z517⟩,⟨Z1507,(R Z5504 u91 91),Z1507,Z1507⟩,⟨(R u111 (R u109 Z2336 109) 111),Z6938,(R u111 (R u109 Z2336 109) 111),(R u111 (R u109 Z2336 109) 111)⟩,⟨(R Z3237 u47 47),Z7578,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u15 Z710 15),Z4661,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1776,Z5691,Z1776,Z1776⟩,⟨Z2635,Z7076,Z2635,Z2635⟩,⟨Z3633,(R (R Z7807 u64 64) u128 128),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3878,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u22 Z1088 22),Z5266,(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨(R Z2003 u47 47),(R (R Z6685 u64 64) u128 128),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 Z2836 117),Z7259,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z330,(R Z4314 u91 91),Z330,Z330⟩,⟨Z1313,(R Z5400 u90 90),Z1313,Z1313⟩,⟨Z2158,(R (R Z6847 u64 64) u128 128),Z2158,Z2158⟩,⟨(R u57 Z3015 57),Z7428,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4526,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u15 Z1569 15),Z5538,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2388,Z6975,Z2388,Z2388⟩,⟨Z3413,Z7639,Z3413,Z3413⟩⟩,⟨⟨(R u15 Z765 15),Z4705,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u4 Z1827 4),Z5733,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2673,Z7109,Z2673,Z2673⟩,⟨Z3686,(R (R Z7848 u64 64) u128 128),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),(R Z4196 u91 91),(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1153,Z5296,Z1153,Z1153⟩,⟨Z2031,Z6736,Z2031,Z2031⟩,⟨Z2895,Z7297,Z2895,Z2895⟩⟩,⟨⟨(R u68 Z366 68),(R Z4353 u91 91),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1398,(R Z5427 u91 91),Z1398,Z1398⟩,⟨(R u111 Z2222 111),Z6884,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨Z3088,Z7468,Z3088,Z3088⟩⟩,⟨⟨(R u14 Z607 14),(R Z4561 u106 106),(R u14 Z607 14),(R u14 Z607 14)⟩,⟨(R u96 Z1643 96),Z5577,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2469,(R (R Z7021 u64 64) u128 128),Z2469,Z2469⟩,⟨Z3467,Z7700,Z3467,Z3467⟩⟩,⟨⟨(R (R Z911 u86 86) u90 90),Z4725,(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨(R u68 Z1863 68),(R Z5772 u106 106),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u114 Z2706 114),Z7141,(R u114 Z2706 114),(R u114 Z2706 114)⟩,Z3729⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4246,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1180,(R (R Z5322 u90 90) u91 91),Z1180,Z1180⟩,⟨Z2062,Z6768,Z2062,Z2062⟩,⟨(R u57 Z2921 57),(R (R Z7342 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4381 u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1473,(R (R Z5469 u91 91) u106 106),Z1473,Z1473⟩,⟨Z2268,Z6910,Z2268,Z2268⟩,⟨(R Z3180 u64 64),Z7508,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u14 Z665 14),Z4601,(R u14 Z665 14),(R u14 Z665 14)⟩,⟨(R u65 Z1698 65),(R Z5663 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7055,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3570,Z7750,Z3570,Z3570⟩⟩,⟨⟨(R u4 Z978 4),(R Z5207 u90 90),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1935,Z5809,Z1935,Z1935⟩,⟨(R u117 Z2741 117),Z7184,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3860,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u53 (R u22 Z1032 22) 53),Z5233,(R u53 (R u22 Z1032 22) 53),(R u53 (R u22 Z1032 22) 53)⟩,⟨Z1970,Z5866,Z1970,Z1970⟩,⟨(R u53 Z2808 53),Z7229,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R Z4296 u90 90),(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,⟨(R u57 Z1248 57),(R (R Z5373 u90 90) u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2123 121),(R (R Z6805 u64 64) u128 128),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 (R u114 Z2974 114) 121),(R (R Z7397 u64 64) u128 128),(R u121 (R u114 Z2974 114) 121),(R u121 (R u114 Z2974 114) 121)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z4494,(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R u22 (R u14 Z1517 14) 22),Z5521,(R u22 (R u14 Z1517 14) 22),(R u22 (R u14 Z1517 14) 22)⟩,⟨Z2360,Z6944,Z2360,Z2360⟩,⟨Z3317,(R (R Z7596 u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z717 15),Z4667,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1789,Z5701,Z1789,Z1789⟩,⟨Z2647,(R (R Z7081 u64 64) u128 128),Z2647,Z2647⟩,⟨Z3642,(R (R Z7822 u64 64) u128 128),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3882,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u22 Z1098 22),(R Z5273 u106 106),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨(R u111 Z2008 111),Z6714,(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u117 Z2846 117),(R (R Z7264 u64 64) u128 128),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4325 u91 91),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1347,(R Z5411 u90 90),Z1347,Z1347⟩,⟨Z2162,(R (R Z6855 u64 64) u128 128),Z2162,Z2162⟩,⟨(R u121 Z3036 121),Z7435,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4537,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u15 Z1573 15),(R Z5547 u106 106),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R u111 (R u109 Z2430 109) 111),Z6985,(R u111 (R u109 Z2430 109) 111),(R u111 (R u109 Z2430 109) 111)⟩,⟨Z3424,Z7644,Z3424,Z3424⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4712,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u4 Z1834 4),Z5737,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2690 u50 50),Z7118,(R Z2690 u50 50),(R Z2690 u50 50)⟩,Z3708⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4209,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1158,Z5305,Z1158,Z1158⟩,⟨Z2035,Z6740,Z2035,Z2035⟩,⟨Z2904,Z7302,Z2904,Z2904⟩⟩,⟨⟨(R u68 Z373 68),(R Z4357 u91 91),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1418,(R (R Z5444 u91 91) u106 106),Z1418,Z1418⟩,⟨Z2239,Z6891,Z2239,Z2239⟩,⟨Z3098,Z7474,Z3098,Z3098⟩⟩,⟨⟨(R u14 Z653 14),(R Z4573 u106 106),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R (R u96 Z1654 96) u128 128),Z5581,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R (R Z2478 u47 47) u64 64),(R (R Z7030 u64 64) u128 128),(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,⟨Z3528,Z7712,Z3528,Z3528⟩⟩,⟨⟨Z930,Z4730,Z930,Z930⟩,⟨(R u117 Z1900 117),(R Z5783 u106 106),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2717,(R (R Z7157 u64 64) u128 128),Z2717,Z2717⟩,Z3758⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4252,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u22 Z1185 22),(R Z5328 u90 90),(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨Z2067,Z6774,Z2067,Z2067⟩,⟨(R u57 Z2929 57),Z7357,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z440,Z4396,Z440,Z440⟩,⟨Z1479,(R Z5476 u91 91),Z1479,Z1479⟩,⟨Z2285,Z6915,Z2285,Z2285⟩,⟨Z3203,Z7522,Z3203,Z3203⟩⟩,⟨⟨(R u14 Z669 14),Z4609,(R u14 Z669 14),(R u14 Z669 14)⟩,⟨Z1717,(R Z5669 u106 106),Z1717,Z1717⟩,⟨(R u114 Z2600 114),Z7059,(R u114 Z2600 114),(R u114 Z2600 114)⟩,⟨Z3578,Z7759,Z3578,Z3578⟩⟩,⟨⟨(R u4 Z987 4),(R (R Z5212 u91 91) u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1946,Z5813,Z1946,Z1946⟩,⟨(R (R u117 (R Z2752 u113 113) 117) u125 125),Z7190,(R (R u117 (R Z2752 u113 113) 117) u125 125),(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3864,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1062 117),Z5249,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1974,Z5872,Z1974,Z1974⟩,⟨(R u53 Z2818 53),Z7239,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u15 Z290 15),(R Z4302 u90 90),(R u15 Z290 15),(R u15 Z290 15)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z5381 u90 90) u106 106),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2137,Z6825,Z2137,Z2137⟩,⟨(R u57 Z3001 57),(R (R Z7410 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4506,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u96 Z1530 96),Z5527,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u14 Z2364 14),Z6953,(R u14 Z2364 14),(R u14 Z2364 14)⟩,⟨Z3341,(R (R Z7617 u64 64) u128 128),Z3341,Z3341⟩⟩,⟨⟨(R (R u15 Z728 15) u47 47),Z4672,(R (R u15 Z728 15) u47 47),(R (R u15 Z728 15) u47 47)⟩,⟨Z1813,Z5705,Z1813,Z1813⟩,⟨(R Z2660 u113 113),(R (R Z7094 u64 64) u128 128),(R Z2660 u113 113),(R Z2660 u113 113)⟩,⟨Z3671,(R (R Z7829 u64 64) u128 128),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3886,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u22 Z1102 22),Z5278,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨(R u111 Z2012 111),Z6724,(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨Z2869,(R (R Z7282 u64 64) u128 128),Z2869,Z2869⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4330 u91 91) u106 106),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1355,(R Z5416 u90 90),Z1355,Z1355⟩,⟨Z2204,(R (R Z6868 u64 64) u128 128),Z2204,Z2204⟩,⟨Z3068,Z7449,Z3068,Z3068⟩⟩,⟨⟨(R u68 Z589 68),Z4545,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1594,Z5554,Z1594,Z1594⟩,⟨(R u111 (R u109 Z2438 109) 111),(R (R Z7000 u64 64) u128 128),(R u111 (R u109 Z2438 109) 111),(R u111 (R u109 Z2438 109) 111)⟩,⟨Z3454,Z7661,Z3454,Z3454⟩⟩,⟨⟨(R u65 Z845 65),Z4716,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1848 68),Z5749,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2697,Z7124,Z2697,Z2697⟩,Z3715⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4217,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1166,Z5310,Z1166,Z1166⟩,⟨Z2045,(R (R Z6747 u64 64) u128 128),Z2045,Z2045⟩,⟨(R Z2909 u128 128),Z7311,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨Z384,(R Z4362 u91 91),Z384,Z384⟩,⟨(R u96 Z1439 96),(R Z5452 u91 91),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2247,Z6897,Z2247,Z2247⟩,⟨Z3102,Z7481,Z3102,Z3102⟩⟩,⟨⟨(R u14 Z657 14),(R Z4578 u106 106),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z5653 u106 106),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u111 Z2484 111),Z7040,(R u111 Z2484 111),(R u111 Z2484 111)⟩,⟨Z3540,Z7723,Z3540,Z3540⟩⟩,⟨⟨(R Z964 u91 91),(R Z5197 u90 90),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u117 Z1909 117),(R Z5787 u106 106),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2725 53),(R (R Z7166 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z4265 u90 90),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u22 Z1195 22),(R Z5333 u90 90),(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨Z2072,Z6780,Z2072,Z2072⟩,⟨(R u121 Z2937 121),Z7363,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4410,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R Z1495 u125 125),(R Z5490 u91 91),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2291 u106 106),Z6924,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R (R Z3207 u125 125) u128 128),(R (R Z7556 u64 64) u128 128),(R (R Z3207 u125 125) u128 128),(R (R Z3207 u125 125) u128 128)⟩⟩,⟨⟨(R u14 Z674 14),Z4616,(R u14 Z674 14),(R u14 Z674 14)⟩,⟨(R Z1736 u50 50),Z5675,(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R u114 (R Z2607 u113 113) 114),(R (R Z7067 u64 64) u128 128),(R u114 (R Z2607 u113 113) 114),(R u114 (R Z2607 u113 113) 114)⟩,⟨Z3591,Z7777,Z3591,Z3591⟩⟩,⟨⟨(R u68 Z1002 68),(R Z5218 u91 91),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1950,Z5844,Z1950,Z1950⟩,⟨(R u53 (R u22 Z2757 22) 53),Z7196,(R u53 (R u22 Z2757 22) 53),(R u53 (R u22 Z2757 22) 53)⟩,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3837,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u68 Z1012 68),Z5224,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1961,Z5849,Z1961,Z1961⟩,⟨(R u117 Z2781 117),Z7205,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4274 u90 90) u106 106),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u96 Z1226 96),(R Z5354 u90 90),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2079,Z6785,Z2079,Z2079⟩,⟨(R u57 Z2947 57),(R (R Z7369 u64 64) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u15 Z500 15),Z4469,(R u15 Z500 15),(R u15 Z500 15)⟩,⟨Z1500,(R Z5500 u91 91),Z1500,Z1500⟩,⟨(R u111 (R u109 Z2323 109) 111),Z6934,(R u111 (R u109 Z2323 109) 111),(R u111 (R u109 Z2323 109) 111)⟩,⟨(R Z3233 u64 64),Z7574,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u15 Z706 15),Z4656,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1765,Z5688,Z1765,Z1765⟩,⟨Z2613,Z7072,Z2613,Z2613⟩,⟨Z3613,(R (R Z7793 u64 64) u128 128),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3875,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1070 u86 86),Z5261,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z1998 u47 47),Z6581,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2833 117),Z7253,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z323,(R Z4309 u90 90),Z323,Z323⟩,⟨Z1310,(R Z5389 u90 90),Z1310,Z1310⟩,⟨Z2151,Z6839,Z2151,Z2151⟩,⟨(R u57 Z3012 57),(R (R Z7422 u64 64) u128 128),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4513 u106 106),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1566,(R Z5532 u106 106),Z1566,Z1566⟩,⟨(R u109 Z2376 109),Z6971,(R u109 Z2376 109),(R u109 Z2376 109)⟩,⟨Z3357,(R (R Z7632 u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨(R u15 (R u14 Z759 14) 15),Z4701,(R u15 (R u14 Z759 14) 15),(R u15 (R u14 Z759 14) 15)⟩,⟨Z1818,(R Z5716 u106 106),Z1818,Z1818⟩,⟨Z2666,Z7100,Z2666,Z2666⟩,⟨Z3682,(R (R Z7842 u64 64) u128 128),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3970,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1137,Z5293,Z1137,Z1137⟩,⟨(R u111 Z2023 111),Z6733,(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨(R Z2883 u64 64),Z7294,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4344 u91 91),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1394,(R Z5422 u91 91),Z1394,Z1394⟩,⟨(R u111 Z2216 111),(R (R Z6877 u64 64) u128 128),(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨Z3076,Z7459,Z3076,Z3076⟩⟩,⟨⟨(R u15 (R u14 Z600 14) 15),Z4552,(R u15 (R u14 Z600 14) 15),(R u15 (R u14 Z600 14) 15)⟩,⟨(R u96 Z1637 96),Z5569,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2454,(R (R Z7008 u64 64) u128 128),Z2454,Z2454⟩,⟨Z3462,(R (R Z7684 u64 64) u128 128),Z3462,Z3462⟩⟩,⟨⟨(R u22 Z869 22),Z4721,(R u22 Z869 22),(R u22 Z869 22)⟩,⟨(R u68 Z1859 68),(R Z5769 u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u114 Z2703 114),(R (R Z7136 u64 64) u128 128),(R u114 Z2703 114),(R u114 Z2703 114)⟩,Z3722⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4240,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1177,(R (R (R Z5317 u90 90) u91 91) u106 106),Z1177,Z1177⟩,⟨Z2056,(R (R Z6763 u64 64) u128 128),Z2056,Z2056⟩,⟨(R u57 Z2917 57),(R (R Z7331 u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4373,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1470,(R Z5462 u91 91),Z1470,Z1470⟩,⟨Z2264,Z6905,Z2264,Z2264⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7491,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u14 Z662 14),(R Z4585 u106 106),(R u14 Z662 14),(R u14 Z662 14)⟩,⟨(R u65 Z1689 65),Z5660,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2498,Z7049,Z2498,Z2498⟩,⟨Z3566,Z7737,Z3566,Z3566⟩⟩,⟨⟨Z970,(R Z5204 u90 90),Z970,Z970⟩,⟨Z1926,Z5800,Z1926,Z1926⟩,⟨(R u53 Z2736 53),Z7179,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3854,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1018,Z5230,Z1018,Z1018⟩,⟨Z1967,Z5863,Z1967,Z1967⟩,⟨(R u117 Z2787 117),Z7225,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u22 (R u14 Z248 14) 22),(R Z4286 u90 90),(R u22 (R u14 Z248 14) 22),(R u22 (R u14 Z248 14) 22)⟩,⟨(R u57 Z1239 57),(R Z5366 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2083,Z6789,Z2083,Z2083⟩,⟨(R u57 Z2953 57),(R (R Z7387 u64 64) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4480,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R u22 (R u14 Z1508 14) 22),(R Z5505 u91 91),(R u22 (R u14 Z1508 14) 22),(R u22 (R u14 Z1508 14) 22)⟩,⟨(R (R u109 Z2346 109) u125 125),Z6940,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨(R u111 Z3256 111),(R (R Z7587 u64 64) u128 128),(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩,⟨⟨(R u15 Z711 15),Z4662,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1779,Z5692,Z1779,Z1779⟩,⟨Z2639,Z7077,Z2639,Z2639⟩,⟨Z3637,(R (R Z7811 u64 64) u128 128),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3879,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u22 Z1090 22),(R Z5268 u106 106),(R u22 Z1090 22),(R u22 Z1090 22)⟩,⟨Z2004,(R (R Z6697 u64 64) u128 128),Z2004,Z2004⟩,⟨(R u117 Z2843 117),Z7260,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z332 u79 79),(R Z4321 u91 91),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1314,(R Z5401 u90 90),Z1314,Z1314⟩,⟨Z2159,Z6850,Z2159,Z2159⟩,⟨(R u121 Z3026 121),Z7430,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4527,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u15 Z1570 15),(R Z5542 u106 106),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R (R Z2400 u78 78) u106 106),Z6978,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3418,Z7641,Z3418,Z3418⟩⟩,⟨⟨(R u15 Z767 15),Z4706,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u4 Z1828 4),Z5734,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2674,Z7111,Z2674,Z2674⟩,⟨Z3691,(R (R Z7851 u64 64) u128 128),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z4197,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1154,Z5297,Z1154,Z1154⟩,⟨Z2032,Z6737,Z2032,Z2032⟩,⟨Z2897,Z7298,Z2897,Z2897⟩⟩,⟨⟨(R u68 Z367 68),(R Z4354 u91 91),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1403,(R Z5429 u91 91),Z1403,Z1403⟩,⟨(R u111 Z2228 111),Z6885,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨Z3092,Z7469,Z3092,Z3092⟩⟩,⟨⟨(R u109 Z644 109),(R Z4562 u106 106),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u96 Z1644 96),Z5578,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2472,Z7023,Z2472,Z2472⟩,⟨Z3488,(R (R Z7704 u64 64) u128 128),Z3488,Z3488⟩⟩,⟨⟨Z917,Z4726,Z917,Z917⟩,⟨(R u68 Z1864 68),(R Z5773 u106 106),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u114 Z2707 114),(R (R Z7144 u64 64) u128 128),(R u114 Z2707 114),(R u114 Z2707 114)⟩,Z3730⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4248,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1181,(R (R Z5323 u90 90) u91 91),Z1181,Z1181⟩,⟨Z2064,Z6769,Z2064,Z2064⟩,⟨(R u57 Z2922 57),Z7344,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4382 u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1474,(R (R Z5471 u91 91) u106 106),Z1474,Z1474⟩,⟨Z2274,Z6911,Z2274,Z2274⟩,⟨(R Z3181 u64 64),(R (R Z7511 u64 64) u128 128),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u14 Z666 14),Z4604,(R u14 Z666 14),(R u14 Z666 14)⟩,⟨(R u65 Z1700 65),(R Z5665 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7056,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3574,(R (R Z7753 u64 64) u128 128),Z3574,Z3574⟩⟩,⟨⟨(R u4 Z980 4),(R Z5208 u91 91),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1937,Z5810,Z1937,Z1937⟩,⟨(R u117 Z2744 117),Z7186,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3797⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3861,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u53 Z1036 53),Z5234,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1971,Z5869,Z1971,Z1971⟩,⟨(R u53 Z2809 53),Z7236,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R Z4297 u90 90),(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨(R u57 Z1250 57),(R (R Z5375 u90 90) u106 106),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u121 Z2125 121),Z6808,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 (R u114 Z2977 114) 121),Z7399,(R u121 (R u114 Z2977 114) 121),(R u121 (R u114 Z2977 114) 121)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z4496,(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R u22 Z1518 22),(R Z5522 u106 106),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u14 Z2361 14),(R (R Z6945 u64 64) u128 128),(R u14 Z2361 14),(R u14 Z2361 14)⟩,⟨Z3319,Z7601,Z3319,Z3319⟩⟩,⟨⟨(R u15 Z719 15),Z4668,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1797,Z5702,Z1797,Z1797⟩,⟨Z2648,Z7083,Z2648,Z2648⟩,⟨Z3644,Z7823,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3883,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u22 Z1099 22),(R Z5274 u106 106),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z2009,Z6716,Z2009,Z2009⟩,⟨(R u117 Z2847 117),Z7273,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4326 u91 91),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1349,(R Z5412 u90 90),Z1349,Z1349⟩,⟨Z2189,(R (R Z6862 u64 64) u128 128),Z2189,Z2189⟩,⟨(R u121 Z3037 121),Z7439,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4538,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u96 Z1581 96),(R Z5549 u106 106),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u111 Z2432 111),(R (R Z6991 u64 64) u128 128),(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨Z3427,(R (R Z7651 u64 64) u128 128),Z3427,Z3427⟩⟩,⟨⟨(R u1 Z814 1),Z4713,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1836 4),Z5743,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2692 u50 50),Z7119,(R Z2692 u50 50),(R Z2692 u50 50)⟩,Z3710⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4210,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1161,Z5307,Z1161,Z1161⟩,⟨Z2038,Z6742,Z2038,Z2038⟩,⟨(R Z2906 u128 128),Z7303,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4358 u91 91),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1419 u32 32),(R Z5445 u91 91),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2242,Z6892,Z2242,Z2242⟩,⟨(R Z3099 u128 128),Z7475,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u14 Z654 14),(R Z4574 u106 106),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R (R u96 Z1655 96) u128 128),Z5582,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨(R (R Z2479 u47 47) u64 64),(R (R Z7033 u64 64) u128 128),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3530,Z7714,Z3530,Z3530⟩⟩,⟨⟨Z935,Z4732,Z935,Z935⟩,⟨(R u117 Z1903 117),(R Z5784 u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2721 53),Z7159,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z4254 u90 90) u91 91),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u22 Z1186 22),(R Z5329 u90 90),(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨Z2068,Z6775,Z2068,Z2068⟩,⟨(R u121 Z2930 121),Z7358,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u14 Z447 14),Z4402,(R u14 Z447 14),(R u14 Z447 14)⟩,⟨Z1481,(R Z5477 u91 91),Z1481,Z1481⟩,⟨Z2287,(R (R Z6916 u64 64) u128 128),Z2287,Z2287⟩,⟨Z3204,(R (R Z7530 u64 64) u128 128),Z3204,Z3204⟩⟩,⟨⟨(R u14 Z670 14),Z4610,(R u14 Z670 14),(R u14 Z670 14)⟩,⟨Z1723,(R Z5670 u106 106),Z1723,Z1723⟩,⟨(R u114 Z2601 114),Z7062,(R u114 Z2601 114),(R u114 Z2601 114)⟩,⟨Z3585,(R (R Z7762 u64 64) u128 128),Z3585,Z3585⟩⟩,⟨⟨(R u4 Z989 4),(R Z5213 u91 91),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1947,Z5814,Z1947,Z1947⟩,⟨Z2753,Z7191,Z2753,Z2753⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3866,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1064 117),Z5251,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1975,Z6119,Z1975,Z1975⟩,⟨(R u53 Z2819 53),Z7243,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u15 Z295 15),(R Z4303 u90 90),(R u15 Z295 15),(R u15 Z295 15)⟩,⟨Z1299,(R Z5383 u90 90),Z1299,Z1299⟩,⟨Z2140,(R (R Z6828 u64 64) u128 128),Z2140,Z2140⟩,⟨(R u57 Z3002 57),Z7411,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4508,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R (R Z1551 u78 78) u86 86) u90 90),Z5528,(R (R (R Z1551 u78 78) u86 86) u90 90),(R (R (R Z1551 u78 78) u86 86) u90 90)⟩,⟨Z2365,(R (R Z6958 u64 64) u128 128),Z2365,Z2365⟩,⟨Z3351,Z7619,Z3351,Z3351⟩⟩,⟨⟨(R (R u15 Z729 15) u47 47),Z4693,(R (R u15 Z729 15) u47 47),(R (R u15 Z729 15) u47 47)⟩,⟨Z1814,Z5707,Z1814,Z1814⟩,⟨(R Z2661 u113 113),Z7095,(R Z2661 u113 113),(R Z2661 u113 113)⟩,⟨Z3674,(R (R Z7832 u64 64) u128 128),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z3914 u91 91),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1129,Z5281,Z1129,Z1129⟩,⟨(R u111 Z2014 111),Z6726,(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨Z2875,Z7283,Z2875,Z2875⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4332 u91 91) u106 106),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1358,(R Z5417 u90 90),Z1358,Z1358⟩,⟨(R Z2210 u47 47),Z6869,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3072,(R (R Z7452 u64 64) u128 128),Z3072,Z3072⟩⟩,⟨⟨(R u68 Z590 68),Z4546,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R Z1605 u79 79) u91 91),Z5555,(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨(R u111 (R u109 Z2439 109) 111),Z7003,(R u111 (R u109 Z2439 109) 111),(R u111 (R u109 Z2439 109) 111)⟩,⟨Z3455,(R (R Z7666 u64 64) u128 128),Z3455,Z3455⟩⟩,⟨⟨(R u65 Z849 65),Z4717,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1851 68),(R Z5754 u106 106),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2698,(R (R Z7127 u64 64) u128 128),Z2698,Z2698⟩,Z3716⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4226,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1169,Z5312,Z1169,Z1169⟩,⟨Z2047,Z6749,Z2047,Z2047⟩,⟨(R Z2910 u128 128),(R (R Z7319 u64 64) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4364 u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1444 u90 90) u91 91),(R Z5453 u91 91),(R (R Z1444 u90 90) u91 91),(R (R Z1444 u90 90) u91 91)⟩,⟨Z2248,(R (R Z6900 u64 64) u128 128),Z2248,Z2248⟩,⟨(R Z3103 u128 128),(R (R Z7482 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u14 Z658 14),(R Z4579 u106 106),(R u14 Z658 14),(R u14 Z658 14)⟩,⟨Z1659,Z5654,Z1659,Z1659⟩,⟨(R u111 Z2485 111),Z7042,(R u111 Z2485 111),(R u111 Z2485 111)⟩,⟨Z3542,(R (R Z7726 u64 64) u128 128),Z3542,Z3542⟩⟩,⟨⟨Z966,(R (R Z5198 u90 90) u106 106),Z966,Z966⟩,⟨(R u117 (R u109 Z1911 109) 117),(R Z5788 u106 106),(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u53 Z2726 53),(R (R Z7169 u64 64) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z4269 u90 90),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R Z1207 u32 32),(R Z5336 u90 90),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2073,Z6781,Z2073,Z2073⟩,⟨(R u121 Z2938 121),Z7364,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z4413,(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R Z1496 u125 125),(R Z5491 u91 91),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2292 u106 106),Z6925,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R (R Z3208 u125 125) u128 128),(R (R Z7560 u64 64) u128 128),(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩,⟨⟨(R u14 Z675 14),Z4617,(R u14 Z675 14),(R u14 Z675 14)⟩,⟨(R u114 Z1741 114),Z5676,(R u114 Z1741 114),(R u114 Z1741 114)⟩,⟨(R u114 (R Z2608 u113 113) 114),Z7068,(R u114 (R Z2608 u113 113) 114),(R u114 (R Z2608 u113 113) 114)⟩,⟨Z3593,(R (R Z7781 u64 64) u128 128),Z3593,Z3593⟩⟩,⟨⟨(R u68 Z1004 68),(R Z5219 u91 91),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1954,Z5845,Z1954,Z1954⟩,⟨(R u53 Z2761 53),Z7197,(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3839,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1013 68),(R Z5225 u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1963,Z5850,Z1963,Z1963⟩,⟨(R u117 Z2782 117),Z7206,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4276 u90 90) u106 106),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u96 Z1228 96),(R Z5359 u90 90),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2080,Z6786,Z2080,Z2080⟩,⟨(R u57 Z2949 57),(R (R Z7382 u64 64) u128 128),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u15 Z506 15),(R Z4473 u106 106),(R u15 Z506 15),(R u15 Z506 15)⟩,⟨(R u22 Z1505 22),(R Z5501 u91 91),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u111 (R u109 Z2325 109) 111),Z6936,(R u111 (R u109 Z2325 109) 111),(R u111 (R u109 Z2325 109) 111)⟩,⟨(R (R Z3234 u47 47) u64 64),Z7576,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u15 Z707 15),Z4658,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1770,Z5689,Z1770,Z1770⟩,⟨Z2623,Z7073,Z2623,Z2623⟩,⟨Z3620,(R (R Z7796 u64 64) u128 128),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z35,Z3876,Z35,Z35⟩,⟨(R u22 Z1082 22),Z5263,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R Z2001 u47 47),Z6585,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u117 Z2834 117),(R (R Z7256 u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R Z328 u79 79),(R Z4310 u90 90),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1311,(R Z5398 u90 90),Z1311,Z1311⟩,⟨Z2154,Z6843,Z2154,Z2154⟩,⟨(R u57 Z3013 57),Z7423,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4516 u106 106),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u15 Z1567 15),Z5535,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u109 Z2377 109),Z6972,(R u109 Z2377 109),(R u109 Z2377 109)⟩,⟨Z3359,Z7633,Z3359,Z3359⟩⟩,⟨⟨(R u15 (R u14 Z760 14) 15),Z4702,(R u15 (R u14 Z760 14) 15),(R u15 (R u14 Z760 14) 15)⟩,⟨(R u4 Z1822 4),Z5718,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2671,Z7107,Z2671,Z2671⟩,⟨Z3683,Z7844,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4190 u90 90),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1146,Z5294,Z1146,Z1146⟩,⟨Z2026,Z6734,Z2026,Z2026⟩,⟨Z2891,Z7295,Z2891,Z2891⟩⟩,⟨⟨(R u68 Z361 68),(R Z4349 u91 91),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1396,(R Z5424 u91 91),Z1396,Z1396⟩,⟨(R u111 Z2220 111),(R (R Z6880 u64 64) u128 128),(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨Z3086,(R (R Z7460 u64 64) u128 128),Z3086,Z3086⟩⟩,⟨⟨(R u15 (R u14 Z601 14) 15),(R Z4554 u106 106),(R u15 (R u14 Z601 14) 15),(R u15 (R u14 Z601 14) 15)⟩,⟨(R u96 Z1638 96),Z5570,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2465,(R (R Z7015 u64 64) u128 128),Z2465,Z2465⟩,⟨Z3463,(R (R Z7687 u64 64) u128 128),Z3463,Z3463⟩⟩,⟨⟨(R u22 Z875 22),Z4722,(R u22 Z875 22),(R u22 Z875 22)⟩,⟨(R u68 Z1860 68),(R Z5770 u106 106),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u114 Z2704 114),Z7139,(R u114 Z2704 114),(R u114 Z2704 114)⟩,Z3725⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4242,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1178,(R (R Z5318 u90 90) u91 91),Z1178,Z1178⟩,⟨Z2058,Z6766,Z2058,Z2058⟩,⟨(R u57 Z2918 57),Z7334,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4376,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1471,(R (R Z5464 u91 91) u106 106),Z1471,Z1471⟩,⟨Z2266,Z6907,Z2266,Z2266⟩,⟨Z3158,Z7501,Z3158,Z3158⟩⟩,⟨⟨(R u14 Z663 14),(R Z4586 u106 106),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R u65 Z1692 65),Z5661,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2506 u128 128),(R (R Z7052 u64 64) u128 128),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3568,(R (R Z7740 u64 64) u128 128),Z3568,Z3568⟩⟩,⟨⟨(R u4 Z973 4),(R Z5205 u90 90),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1929,Z5801,Z1929,Z1929⟩,⟨(R u117 Z2737 117),Z7182,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3858,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1023,Z5231,Z1023,Z1023⟩,⟨Z1968,Z5864,Z1968,Z1968⟩,⟨Z2806,(R (R Z7226 u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R Z4288 u90 90),(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨(R u57 Z1242 57),(R Z5371 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2086 57),(R (R Z6792 u64 64) u128 128),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2956 57),(R (R Z7391 u64 64) u128 128),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z541 u79 79),Z4488,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u22 Z1509 22),(R Z5506 u91 91),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨Z2348,Z6941,Z2348,Z2348⟩,⟨(R u111 Z3257 111),Z7588,(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨(R u15 Z713 15),Z4663,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1782,Z5698,Z1782,Z1782⟩,⟨Z2645,Z7078,Z2645,Z2645⟩,⟨Z3639,(R (R Z7814 u64 64) u128 128),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3880,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u22 Z1093 22),(R Z5270 u106 106),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨(R u111 Z2005 111),(R (R Z6709 u64 64) u128 128),(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨(R u117 Z2844 117),Z7261,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R Z333 u79 79),(R Z4322 u91 91),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1343,(R Z5402 u90 90),Z1343,Z1343⟩,⟨Z2160,Z6851,Z2160,Z2160⟩,⟨(R u121 Z3027 121),Z7432,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4528,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1571,(R Z5544 u106 106),Z1571,Z1571⟩,⟨(R u111 (R u109 Z2428 109) 111),Z6980,(R u111 (R u109 Z2428 109) 111),(R u111 (R u109 Z2428 109) 111)⟩,⟨Z3420,(R (R Z7642 u64 64) u128 128),Z3420,Z3420⟩⟩,⟨⟨(R u96 Z803 96),Z4708,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u4 Z1831 4),Z5735,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2675,Z7114,Z2675,Z2675⟩,Z3692⟩⟩,⟨⟨⟨(R u4 Z151 4),Z4198,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z1155,Z5303,Z1155,Z1155⟩,⟨Z2033,Z6738,Z2033,Z2033⟩,⟨Z2898,Z7299,Z2898,Z2898⟩⟩,⟨⟨(R u68 Z371 68),(R Z4355 u91 91),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1404,(R Z5430 u91 91),Z1404,Z1404⟩,⟨(R u111 Z2233 111),Z6886,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨Z3093,Z7470,Z3093,Z3093⟩⟩,⟨⟨(R u109 Z645 109),(R Z4564 u106 106),(R u109 Z645 109),(R u109 Z645 109)⟩,⟨(R u96 Z1646 96),Z5579,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R (R Z2475 u47 47) u64 64),(R (R Z7026 u64 64) u128 128),(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨Z3498,Z7707,Z3498,Z3498⟩⟩,⟨⟨Z922,Z4728,Z922,Z922⟩,⟨Z1871,(R Z5779 u106 106),Z1871,Z1871⟩,⟨Z2709,(R (R Z7151 u64 64) u128 128),Z2709,Z2709⟩,Z3732⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4249,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1182,(R (R Z5325 u90 90) u91 91),Z1182,Z1182⟩,⟨Z2065,Z6770,Z2065,Z2065⟩,⟨(R u57 Z2927 57),(R (R Z7352 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4385,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1475,(R (R Z5472 u91 91) u106 106),Z1475,Z1475⟩,⟨Z2276,Z6912,Z2276,Z2276⟩,⟨(R Z3182 u64 64),Z7518,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u14 Z667 14),Z4605,(R u14 Z667 14),(R u14 Z667 14)⟩,⟨(R Z1706 u113 113),(R Z5667 u106 106),(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨(R u114 Z2598 114),Z7057,(R u114 Z2598 114),(R u114 Z2598 114)⟩,⟨Z3575,Z7755,Z3575,Z3575⟩⟩,⟨⟨(R u4 Z982 4),(R Z5210 u91 91),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1939,Z5811,Z1939,Z1939⟩,⟨(R u117 Z2745 117),(R (R Z7187 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3862,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u53 Z1038 53),Z5247,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1972,Z5870,Z1972,Z1972⟩,⟨(R u53 Z2810 53),(R (R Z7237 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z281,(R Z4298 u90 90),Z281,Z281⟩,⟨(R u121 Z1279 121),(R (R Z5378 u90 90) u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z6820,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨Z2999,Z7400,Z2999,Z2999⟩⟩,⟨⟨Z546,Z4498,Z546,Z546⟩,⟨(R u14 Z1519 14),Z5523,(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨Z2362,Z6947,Z2362,Z2362⟩,⟨Z3331,(R (R Z7604 u64 64) u128 128),Z3331,Z3331⟩⟩,⟨⟨(R u15 Z722 15),Z4670,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1805,Z5703,Z1805,Z1805⟩,⟨Z2649,Z7085,Z2649,Z2649⟩,⟨Z3647,Z7825,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3884,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u22 Z1100 22),(R Z5275 u106 106),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z2010,Z6721,Z2010,Z2010⟩,⟨(R u117 Z2848 117),(R (R Z7277 u64 64) u128 128),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4328 u91 91),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1352,(R Z5413 u90 90),Z1352,Z1352⟩,⟨Z2191,Z6863,Z2191,Z2191⟩,⟨(R u121 Z3039 121),(R (R Z7443 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4541,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u96 Z1583 96),(R Z5550 u106 106),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u111 Z2433 111),Z6994,(R u111 Z2433 111),(R u111 Z2433 111)⟩,⟨Z3428,Z7656,Z3428,Z3428⟩⟩,⟨⟨(R u65 Z840 65),Z4714,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1837 4),Z5747,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u114 Z2693 114),Z7120,(R u114 Z2693 114),(R u114 Z2693 114)⟩,Z3712⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4213 u106 106),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1163,Z5308,Z1163,Z1163⟩,⟨Z2039,Z6743,Z2039,Z2039⟩,⟨(R Z2907 u128 128),(R (R Z7306 u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4359 u91 91),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1420 u32 32),(R Z5447 u91 91),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2243,Z6894,Z2243,Z2243⟩,⟨(R Z3100 u128 128),(R (R Z7478 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u14 Z655 14),(R Z4576 u106 106),(R u14 Z655 14),(R u14 Z655 14)⟩,⟨(R (R u96 Z1656 96) u128 128),Z5583,(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨(R u111 Z2481 111),(R (R Z7036 u64 64) u128 128),(R u111 Z2481 111),(R u111 Z2481 111)⟩,⟨Z3531,(R (R Z7717 u64 64) u128 128),Z3531,Z3531⟩⟩,⟨⟨Z940,(R (R Z5193 u90 90) u91 91),Z940,Z940⟩,⟨(R u117 (R u109 Z1905 109) 117),(R Z5785 u106 106),(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨(R u53 Z2722 53),(R (R Z7162 u64 64) u128 128),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z182 1),(R Z4257 u90 90),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1189,(R (R Z5330 u90 90) u106 106),Z1189,Z1189⟩,⟨Z2070,(R (R Z6778 u64 64) u128 128),Z2070,Z2070⟩,⟨(R u121 Z2933 121),(R (R Z7361 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u14 Z459 14),Z4406,(R u14 Z459 14),(R u14 Z459 14)⟩,⟨Z1484,(R Z5478 u91 91),Z1484,Z1484⟩,⟨(R Z2289 u106 106),Z6917,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R (R Z3205 u125 125) u128 128),(R (R Z7538 u64 64) u128 128),(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩,⟨⟨(R u14 Z671 14),Z4613,(R u14 Z671 14),(R u14 Z671 14)⟩,⟨Z1734,(R Z5671 u106 106),Z1734,Z1734⟩,⟨(R u114 Z2602 114),Z7063,(R u114 Z2602 114),(R u114 Z2602 114)⟩,⟨Z3586,(R (R Z7765 u64 64) u128 128),Z3586,Z3586⟩⟩,⟨⟨(R u4 Z990 4),(R Z5215 u91 91),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1948,Z5816,Z1948,Z1948⟩,⟨(R u53 Z2755 53),Z7192,(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3868,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1065 117),Z5254,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1976,(R (R Z6165 u64 64) u128 128),Z1976,Z1976⟩,⟨(R u53 Z2820 53),(R (R Z7247 u64 64) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u15 Z301 15),(R Z4305 u90 90),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1300,(R Z5386 u90 90),Z1300,Z1300⟩,⟨Z2145,Z6829,Z2145,Z2145⟩,⟨(R u57 Z3003 57),Z7412,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4509,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1553,Z5529,Z1553,Z1553⟩,⟨(R u14 Z2366 14),Z6961,(R u14 Z2366 14),(R u14 Z2366 14)⟩,⟨Z3352,(R (R Z7622 u64 64) u128 128),Z3352,Z3352⟩⟩,⟨⟨(R (R u15 Z730 15) u47 47),Z4694,(R (R u15 Z730 15) u47 47),(R (R u15 Z730 15) u47 47)⟩,⟨Z1815,(R Z5710 u106 106),Z1815,Z1815⟩,⟨(R Z2662 u113 113),Z7096,(R Z2662 u113 113),(R Z2662 u113 113)⟩,⟨Z3675,Z7835,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3930,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1130,Z5282,Z1130,Z1130⟩,⟨(R u111 Z2018 111),Z6727,(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨Z2878,(R (R Z7286 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R u4 Z347 4),(R Z4333 u91 91),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1363,(R Z5419 u91 91),Z1363,Z1363⟩,⟨(R Z2212 u47 47),Z6870,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R Z3073 u64 64),Z7455,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u68 Z592 68),Z4548,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u96 Z1633 96),Z5558,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R u111 (R u109 Z2441 109) 111),Z7004,(R u111 (R u109 Z2441 109) 111),(R u111 (R u109 Z2441 109) 111)⟩,⟨Z3456,(R (R Z7672 u64 64) u128 128),Z3456,Z3456⟩⟩,⟨⟨(R u65 Z851 65),Z4718,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1853 68),(R Z5757 u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2699,Z7128,Z2699,Z2699⟩,Z3718⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4228,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1174,(R (R Z5313 u90 90) u91 91),Z1174,Z1174⟩,⟨Z2050,Z6754,Z2050,Z2050⟩,⟨(R Z2911 u128 128),Z7321,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4365 u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1447,(R (R Z5454 u91 91) u106 106),Z1447,Z1447⟩,⟨Z2249,Z6901,Z2249,Z2249⟩,⟨(R Z3104 u128 128),Z7484,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u14 Z659 14),(R Z4581 u106 106),(R u14 Z659 14),(R u14 Z659 14)⟩,⟨(R u1 Z1663 1),Z5656,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u111 Z2487 111),Z7043,(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨Z3550,(R (R Z7729 u64 64) u128 128),Z3550,Z3550⟩⟩,⟨⟨(R Z967 u91 91),(R Z5199 u90 90),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u117 (R u109 Z1914 109) 117),Z5797,(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u53 Z2729 53),(R (R Z7172 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z4270 u90 90),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u96 Z1213 96),(R Z5338 u90 90),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2076,Z6782,Z2076,Z2076⟩,⟨(R u121 Z2944 121),Z7365,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),Z4414,(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨(R Z1497 u125 125),(R Z5492 u91 91),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2293,Z6927,Z2293,Z2293⟩,⟨(R Z3209 u125 125),(R (R Z7563 u64 64) u128 128),(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨(R u14 Z676 14),Z4620,(R u14 Z676 14),(R u14 Z676 14)⟩,⟨(R u114 Z1744 114),Z5677,(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R u114 (R Z2609 u113 113) 114),Z7069,(R u114 (R Z2609 u113 113) 114),(R u114 (R Z2609 u113 113) 114)⟩,⟨Z3594,(R (R Z7786 u64 64) u128 128),Z3594,Z3594⟩⟩,⟨⟨(R u68 Z1006 68),(R Z5220 u91 91),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1955,Z5846,Z1955,Z1955⟩,⟨(R u53 (R u22 Z2762 22) 53),Z7198,(R u53 (R u22 Z2762 22) 53),(R u53 (R u22 Z2762 22) 53)⟩,Z3830⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30719 ok30719)
